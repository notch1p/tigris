import Tigris.typing.ttypes
import Tigris.typing.tsyntax
import Tigris.typing.exhaust
import Tigris.typing.scc
import Tigris.typing.kinds
import Tigris.typing.freshen

namespace ConstraintInfer open MLType Rewritable Pattern Expr

inductive Constraint where
  | eq (t₁ t₂ : MLType)
  | pr (eid : Nat) (p : Pred)
deriving Repr
instance : Rewritable Constraint where
  fv
  | .eq t₁ t₂ => fv t₁ ∪ fv t₂
  | .pr _ p => fv p
  apply s
  | .eq t₁ t₂ => .eq (apply s t₁) (apply s t₂)
  | .pr e p   => .pr e (apply s p)
open Std.Format Std.ToFormat in
instance : Std.ToFormat Constraint where
  format
  | .eq t₁ t₂ => group $ format t₁ ++ " ~ " ++ format t₂
  | .pr eid p => group $ paren (format p) ++ "@" ++ format eid
in instance : Std.ToFormat $ List (Nat × Pred) where
  format xs :=
    sbracket (xs.foldr (fun (idx, pred) acc => Std.Format.paren (format pred) ++ "@" ++ format idx ++ "," ++ line ++ acc) .nil )
in instance : Std.ToFormat Subst where
  format xs :=
    sbracket (xs.foldl (fun acc tv ty => acc ++ Std.Format.paren (format tv ++ " ↦ " ++ format ty) ++ "," ++ line ) nil)

/-- better than inlining all of these inside CState.sigs -/
structure PartialSig where
  /-- its variables, by their names, and the mvs standing for them -/
  vars : List (String × MLType)
  /-- its context at those mvs -/
  ctx  : List Pred
  /-- its type at those mvs, holes instantiated -/
  ty   : MLType
deriving Inhabited

/--
  proper skolems with levels. Skolems are introducted by checking C-(Skol,Ascribe).
-/
structure Skolem where
  id  : Nat
  /-- the type it resolves to -/
  out : MLType
  lo  : Nat
  hi  : Nat
deriving Inhabited

/-- the first mv created outside a skolem's scope and solved to a type mentioning it,
with that type. GHC's level check (see underSkolems). -/
def skolemLeak (chk : List Skolem) (sub : Subst) (solved : MLType -> MLType) : Option (TV × MLType) := do
  unless chk.isEmpty do
    for s in sub do
      let (v@(.mv j _), _) := s | continue
      let outside := chk.filter fun sk => j < sk.lo || sk.hi <= j
      if outside.isEmpty then break
      else
        let t := solved $ .TVar v
        if outside.any fun {id,..} => occursT (.sk id) t
        then return (v, t)
        else break
  none

structure CState where
  next                  := nat_lit 0
  nextEv                := nat_lit 0
  cst : List Constraint := []
  log : Logger          := ""
  ke  : KindEnv         := ∅
  /-- stack of skolems from checking. See underSkolems. -/
  chk : List Skolem     := []
  /-- the toplevel declaration's primed type variables (freshen.lean) -/
  pinned : List TV      := []
  /-- Is this a toplevel let? If yes then we allow generalizing pinned. E.g.

        let f = let g (x : 'a) = x in (g 1, g true) is rejected but
        let f = let g (x : 'a) = x in g generalizes 'a since it appears in f.

      also somewhat related to [vytiniotis2010] "Let Should Not Be Generalised."-/
  topLet : Bool         := false
  /-- partial signatures waiting to be checked (checkSigs) after solving constraints -/
  sigs : List PartialSig := []
deriving Inhabited

/-- see Env.pinned -/
@[inline] def _root_.Env.pin (Γ : Env) (vs : List TV) : Env :=
  if vs.isEmpty then Γ else {Γ with pinned := vs.map TVar ++ Γ.pinned}

/-- wanted-pool solve result -/
structure SolveResult where
  sub      : Subst
  ke       : KindEnv
  next     : Nat
  wants    : List (Nat × Pred)       -- leftover preds for generalization
  leftover : List (MLType × MLType)  -- leftover eqs
deriving Inhabited

abbrev InferC σ := StateRefT CState (EST TypingError σ)
local instance : MonadLift (Except TypingError) (InferC σ) where
  monadLift
  | .error e => throw e
  | .ok res => return res
variable {σ}

@[inline, always_inline] def fresh : InferC σ MLType :=
  modifyGet fun ctx@{next,..} => (TVar (.mv next), {ctx with next := next + 1})

@[inline, always_inline] def freshEvidence (p : Pred) : InferC σ Nat :=
  modifyGet fun st => (st.nextEv, {st with nextEv := st.nextEv + 1
                                           cst := .pr st.nextEv p :: st.cst})

/-- rule Inst1, implements |-ᵢ in inference mode. See also comments above checkExpr.
binds the scheme's quantified vars to fresh mvs, registers the ctx preds as
evidence, and returns the instantiated body plus the instantiation args for Var nodes.

elimForall is the same as instantiate, but for outermost TSch i.e. polytype.
Together they deal with the two shapes a scheme takes at inference sites.

Previously they are defined independently but there's no reason to do so.
Now it is clearer and from a theoretic perspective they both reduce to Inst1.
-/
def instantiate : Scheme -> InferC σ (MLType × List MLType × List (Nat × Pred))
  | .Forall as ps t => do
    let subst : Subst <- as.foldlM (fun a s => a.insert s <$> fresh) ∅
    let t := apply subst t
    -- collect instantiation args for the Var node
    let tArgs := as.map (apply subst ∘ TVar)
    let preds <- ps.foldlM (init := []) fun a p => do
      let p := apply subst p
      let eid <- freshEvidence p
      return (eid, p) :: a
    return (t, tArgs, preds)

def elimForall : MLType -> InferC σ MLType
  | .TSch sch => Prod.fst <$> instantiate sch
  | t => return t

/-- elimForall at an inference premise, keeping the instantiation of a variable of
polytype (a mono scheme whose body is a TSch) in its tArgs,
so that the F stage applies them. Other variables (e.g. methods) already carry theirs. -/
def elimForallTE : TExpr -> MLType -> InferC σ (TExpr × MLType)
  | .Var x [] _, .TSch sch => do
    let (t, tArgs, _) <- instantiate sch
    return (.Var x tArgs t, t)
  | te, t => (te, ·) <$> elimForall t

@[inline] def addEq (t₁ t₂ : MLType) : InferC σ Unit := do
  modify fun st@{cst,..} => {st with cst := .eq t₁ t₂ :: cst}

partial def hasWild : MLType -> Bool
  | .TVar (.named s) => s == MLType.wildName
  | .TVar _ | .TCon _ => false
  | a ->' b | a ×'' b => hasWild a || hasWild b
  | .TApp h as => hasWild h || as.any hasWild
  | .TyLam _ b => hasWild b
  | .TSch (.Forall _ ps t) => ps.any (·.args.any hasWild) || hasWild t

/-- instantiate all holes (?_) -/
partial def instWild : MLType -> InferC σ MLType
  | t@(.TVar (.named s)) => if s == MLType.wildName then fresh else pure t
  | t@(.TVar _) | t@(.TCon _) => pure t
  | a ->' b => (· ->' ·) <$> instWild a <*> instWild b
  | a ×'' b => (· ×'' ·) <$> instWild a <*> instWild b
  | .TApp h as => .mkApp <$> instWild h <*> as.mapM instWild
  | .TyLam x b => .TyLam x <$> instWild b
  | .TSch (.Forall vs ps t) =>
    (.TSch $ .Forall vs · ·) <$> ps.mapM (fun p => Pred.mk p.cls <$> p.args.mapM instWild)
                             <*> instWild t

def binderScheme : MLType -> InferC σ Scheme
  | .TSch (.Forall vs ps t) => if ps.isEmpty then return .Forall vs [] t else throw .NoRankN
  | t => return .Forall [] [] t

/-- Checking partial sigs after the group the signatures belong is solved. The mvs the holes
mentioning must have stayed rigid and not escaping. This is an additional check that verifies their
rigidity without making them skolems. As of now there's no superclass so they must not introduce
predicates not in the signature (whose context is `ctx` and solved like `wants`).

The context's variables must occur in the type, or nothing determines them (ambiguity).
For a partial signature this is decided only now: a hole may become such a variable through an
annotation in the body (scoped type variables), as in `let f [Sh a] x = sh (x : a)`.
-/
def checkSigs (sigs : List PartialSig) (solved : MLType -> MLType)
  (outer : Std.TreeSet TV) (wants : List Pred) : Except TypingError Unit := do
  for {vars, ctx, ty} in sigs do
    let mut seen : Std.HashMap TV String := ∅
    for (name, t) in vars do
      match solved t with
      | .TVar w@(.mv ..) =>
        if outer.contains w then
          throw $ .RigidSig s!"Rigid type variable\n  {name}\nof the annotation would be a type of the enclosing scope."
        if let some other := seen[w]? then
          throw $ .RigidSig s!"Rigid type variables\n  {other} and {name}\nof the annotation would be the same type."
        seen := seen.insert w name
      | t' =>
        throw $ .RigidSig s!"Rigid type variable\n  {name}\nof the annotation would be\n  {t'}\n\
                             (an annotation's plain type variables are rigid, a primed one is flexible)."
    -- shown with the annotation's names
    let names : Subst := seen.fold (fun s w name => s.insert w (.TVar (.named name))) ∅
    let ty := solved ty
    let tyFV := fv ty
    for q in ctx do
      for w in fv q do
        if h : w ∈ seen ∧ w ∉ tyFV then
          throw $ .Ambiguous s!"the type variable {seen[w]'h.1} of the context {apply names ctx} \
                                does not occur in the type {apply names ty}\n"
    for p in wants do
      if let some w := fv p |>.find? seen.contains then
        unless ctx.contains p do
          throw $ .RigidSig s!"Rigid type variable\n  {seen[w]!}\nof the annotation would need the context\n  {apply names p}\n\
                               which the annotation does not give: add the binder `[{apply names p}]`."

/-- check for well-formedness. Previously in the parser we simply didn't do that (for instances). -/
def wfType (E : Env) (ke : KindEnv) (t : MLType) : Except TypingError KindEnv := do
  if let .TSch (.Forall _ ps _) := t then
    for {cls,..} in ps do
      unless E.clsInfo.contains cls do throw (.NotInScope "Class" cls)
  let (ke, k) <- kindOf ke t
  KindEnv.kindUnify ke k .type

def wfAnnot (E : Env) (t : MLType) : InferC σ Unit := do
  let st <- get
  let ke <- wfType E st.ke t
  set {st with ke}

/-- Runs the check kont k under fresh rigid skolems for the binders vs (every skolemization
gets its own), given the binder |-> skolem subst and the skolem ids, in order.

The check respects the scope of the skolem. No mv created outside it may solve to a type
mentioning them. The mvs created during k are exactly ?m.lo ... ?m.(hi - 1).
Each ?sk.n is recorded in chk with that range and (out v n),
the type replacing it in the TExpr once solved (binder v);
both are dealt with at the end of the enclosing let group (see inferGroup).

This replaces the rigid set of lambda/pattern-bound vars,
which only guarded the rank-1 Ascribe's local Spec solve.
See also GHC (TcLevel).
-/
def underSkolems (vs : List TV) (out : TV -> Nat -> MLType) (k : Subst -> List Nat -> InferC σ α)
  : InferC σ α := do
  let (skSub, ns) <- vs.foldrM (init := (∅, [])) fun v (s, ns) => do
    let TVar (.mv n _) <- fresh | unreachable!
    return (s.insert v (TVar (.sk n)), n :: ns)

  let lo <- get <&> (·.next)
  let r <- k skSub ns
  let hi <- get <&> (·.next)
  modify fun st => {st with chk := List.zipWith (fun v n => ⟨n, out v n, lo, hi⟩) vs ns
                                ++ st.chk}
  return r

@[inline] def userName? : TV -> Option String
  | .mv _ nm => nm
  | .named s => some s
  | _ => none

private def bindTV (a : TV) (t : MLType) : Except TypingError Subst :=
  if t == TVar a then pure ∅
  else
    match a with
    | .sk _ =>
      -- rigidity says that only a bindable MV (anything execpt skolems)
      -- on the RHS may absorb LHS (Obviously, RHS needs to be a TV first).
      -- previsouly skolems become TCons which rejects in the unification engine
      -- which is a rough hack.
      match t with
      | .TVar w =>
        match w with
        | .sk _ => throw (.NoUnify (TVar a) t)
        | _ => pure ({(w, TVar a)}) -- fv (TVar a) is erased for skolems: no occurs
      | _ => throw (.NoUnify (TVar a) t)
    | _ =>
      if a ∈ fv t then throw (.Duplicates a t)
      else pure {(a, t)}

/-- the binders of two polytypes/type lambdas being unified (α-renamed to a shared list of binders)
are still rigid. previously we forgot this check. Within the body we may not let
unification solve those binders nor reference them in another variable's solution (as that escapes the scope).

Or something like
forall a, a -> a ~ forall b, b -> Int with a |-> Int could happen.
-/
private def rigidBinders (bs : List TV) (t₁ t₂ : MLType) (r : Except TypingError (Subst × KindEnv))
  : Except TypingError (Subst × KindEnv) := do
  let (s, ke) <- r
  for (w, t) in s do
    if bs.contains w || bs.any (fv t).contains
    then throw $ .NoUnify t₁ t₂
  return (s, ke)

partial def unifyGo (ke : KindEnv) : MLType -> MLType -> Except TypingError (Subst × KindEnv)
  | t₁ ×'' t₂, u₁ ×'' u₂
  | t₁ ->' t₂, u₁ ->' u₂ => do
    let (s₁, ke) <- unifyGo ke t₁ u₁
    let (s₂, ke) <- unifyGo ke (apply s₁ t₂) (apply s₁ u₂)
    return (s₂ ∪' s₁, ke)
  | TVar a, t | t, TVar a => (·, ke) <$> bindTV a t
  | TCon a, TCon b => if a == b then return (∅, ke) else throw (.NoUnify (TCon a) (TCon b))
  | t₁@(TyLam x₁ b₁), t₂@(TyLam x₂ b₂) =>
    -- α-equiv.
    let renameSub : Subst := {(x₂, (TVar x₁))}
    rigidBinders [x₁] t₁ t₂ $ unifyGo ke b₁ $ apply renameSub b₂
  | t₁@(TApp h₁ as₁), t₂@(TApp h₂ as₂) => do
    -- Claude: Spine unification with peeling. Length-equalize from the right so the
    -- shorter spine is matched against a prefix of the longer one's head.
    let m₁ := as₁.length
    let m₂ := as₂.length
    if m₁ == m₂ then
      let (headSub, ke) <- unifyGo ke h₁ h₂
      List.foldlM2
        (fun (acc, ke) x y => (· ∪' acc, ·).uncurry <$> unifyGo ke (apply acc x) (apply acc y))
        (headSub, ke)
        as₁ as₂
    else if m₁ > m₂ then
      -- Claude: Length-equalize: fuse the prefix of `as₁` into the head and unify
      -- the resulting "fused head" against `h₂`, then zip the suffix args
      -- with `as₂`. Do NOT rebuild the LHS via `mkApp` -- that re-flattens
      -- and recurses on the same input, looping forever.
      let d := m₁ - m₂
      let (as₁, as₁') := as₁.splitAt d
      let h₁' := mkApp h₁ as₁
      (do let (headSub, ke) <- unifyGo ke h₁' h₂
          List.foldlM2
            (fun (acc, ke) x y => (· ∪' acc, ·).uncurry <$> unifyGo ke (apply acc x) (apply acc y))
            (headSub, ke) as₁' as₂)
        <|> throw (.NoUnify t₁ t₂)
    else unifyGo ke t₂ t₁

    /- we now solve ?m args≠[] ~ t only after the tycon ?m is computed from
       the instance rule (satisfying queued pred & deferred eq & unique match)
       or a literal MV binding (then through bindTV it's trivial).

       This is mostly GHC-like first-order unification instead of
       the higher-order pattern fragment we had before.

       See examples/typeclass0.tig for the reason (it's unsound).
       Note: ``inert'' in GHC jargon. It falls through the last NoUnify case but
       is not actually a failure but returns to the wanted pool. -/
  | TApp h₁ [], t₂ => unifyGo ke h₁ t₂
  | t₁, t₂@(TApp ..) => unifyGo ke t₂ t₁
  | ts₁@(.TSch (.Forall tvs₁ ps₁ t₁)), ts₂@(.TSch (.Forall tvs₂ ps₂ t₂)) => do
    if ps₁.length != ps₂.length || tvs₁.length != tvs₂.length then throw (.NoUnify ts₁ ts₂)
    let renameSub : Subst := List.foldl2 (·.insert · $ .TVar ·) ∅ tvs₂ tvs₁
    let ps₂ := apply renameSub ps₂
    if ps₁ != ps₂ then throw $ .NoUnify ts₁ ts₂
    rigidBinders tvs₁ ts₁ ts₂ $ unifyGo ke t₁ $ apply renameSub t₂

    /- We used to have U-Inst1 here (∀vs, ρ ~ t => ρ[vs |-> fresh] ~ t) for rank-n functions
       hiding behind a metavariable (apply g 1 id). In the middle of writing the formal description (at formal/)
       I found it to be unsound: subsumption |-ᵢ σ ==> ρ is directional i.e.
       a σ-value may be used at ρ and only valid at the top of a provided/expected check,
       whereas an equation commutes and the rule descends into List, (· × ·) or (· -> ·)
       domains where the direction flips. Which means that it also instantiated polytypes
       that _must be poly_.

        let k : (∀a, a -> a) -> Int = fun g => if g true then g 1 else 0
        let h : (Int -> Int) -> Int = k -- ∀a, a -> a ~ Int -> Int in the domain
        let main = h (1 + _)            -- (1 + _) true at runtime

       and with MVs that are poly: List (Int -> Int) ~ List (∀a, a -> a) (see examples/unsound2.tig).

       Now, a polytype that is only known after solving (hidden behind an MV
       when the term was checked) can be passed around, but neither instantiated nor
       skolemized; see Inst1/Skol at checkExpr.

       Previously, we also boasted about how having U-Inst1 let us (erroneously)
       obtain impredicativity for free, unlike GHC. That statement is only partially true now
       since the removal of it also severely restricts impredicativity,
       esp. compared to Quick Look (Serrano et al. ICFP'20)
    -/

  | t, u => throw $ .NoUnify t u

/--
check and unifying for kind first then structural unifying MLType.

an important assumption worth noting is that subterms of well-kind types are well kinded.
therefore it suffices to check kinds at toplevel and pattern unification need not
to be mutually recursive with it. Faster.
-/
def unify (ke : KindEnv) : MLType -> MLType -> Except TypingError (Subst × KindEnv) :=
  fun t₁ t₂ => do
    let (ke, k₁) <- kindOf ke t₁
    let (ke, k₂) <- kindOf ke t₂
    let ke <- KindEnv.kindUnify ke k₁ k₂
    unifyGo ke (ηNF t₁) (ηNF t₂)

def unifyHead (ke : KindEnv) (goalArgs : List MLType) (instArgs : List MLType) : Except TypingError (Subst × KindEnv) := do
  if goalArgs.length != instArgs.length then
    throw (.NoUnify (mkApp (MLType.TCon "_goal") goalArgs)
                    (mkApp (MLType.TCon "_inst") instArgs))
  else
    List.foldlM2
      (fun (s, ke) g i => (· ∪' s, ·).uncurry <$> unify ke (apply s g) (apply s i))
      ((∅ : Subst), ke)
      goalArgs instArgs

/-- refines 1 pred if there exists exactly 1 matching instance.
Returns on multiple matches to solveAll which, in this case,
does nothing and let SysF elab paas handles it. -/
def refineStep (env : Env) (ke : KindEnv) (n : Nat) (p : Pred) : Except TypingError (Subst × KindEnv × List Pred) := do
  let some insts := env.instInfo[p.cls]?
    | throw $ .NoSynthesize s!"{p}: no matching instance found\n"

  let found : Option (Subst × KindEnv × List Pred) <- insts.foldrM (init := none) fun info found => do

    let qs := info.args.foldl (· ∪ fv ·) ∅ ∪ info.ctx.foldl (· ∪ fvP ·) ∅
    let (ren, _) : Subst × Nat := qs.foldl (init := (∅, 0)) fun (s, i) q =>
      (s.insert q $ .TVar $ .inst n i, i + 1)

    match unifyHead ke p.args (apply ren info.args) with
    | .error _ => return none
    | .ok (sub, ke) =>
      match found with
      | some _ => throw $ .Ambiguous s!"{p}: multiple instances match\n" -- return to solveAll.
      | none => return some (sub, ke, apply (sub ∪' ren) info.ctx)

  match found with
  | some r => return r
  | none => throw $ .NoSynthesize s!"{p}: no matching instance found\n"

/--
Solve equations and refine pending class predicates, similar to GHC's
wanted-pool (goals, really) model of interleaving solving/resolution.
each round retries the deferred (previsouly failed, or worklist in GHC jargon) equations
with the current substitution, then refines one predicate when exactly one
instance matches then we recursively work on its context (subgoals) together with others.
see also the classic OutsideIn(x).

Below we describe the need for this approach.
Consider example/statem.tig. To type the program, we must solve

  ?m Int ~ Int -> Int × Int (*)

One easily sees that ?m |-> StateM Int being a valid solution yet this equivalence
can't be solved under HM pattern unification because of principality requirement
as ?m args ~ t₂ only unifies iff args are TVs (or skolems, see unify).
(Note that realistically StateM has gone because of expander. We keep it for brevity)

Since RHS is fixed, we can only eliminate the synonym TApp on the LHS, which,
simply means that ?m |-> StateM Int must be known (from unification) before
the TApp occurence of ?m Int -- To solve that is to match the predicate
Monad (m |-> ?m) against Monad (StateM s), which, must come earlier (through refinement)
since previously it only happens in SysF elab. We now describe refinement controlling.

It's not always a good idea to refine predicates. Consider tests/cases/error/amb.tig.
Tigris/Lean/GHC all blocks instance resolution when there are MVs -- indeed ambiguous.
Though, the unique instance (HAdd Int Int Int) matches, gets picked up and
fixes c to Int which otherwise is impossible to deduce since the concrete return
type of (hadd 2 3) can't be known without type ascription. Thus, we permit refinement
iff all of the conditions below is true for a given pred p, a list of deferred equations eqs:

1. eqs is nonempty: the whole point of refinement in advance: to solve equations;
2. refineStep succeeds (unique match -- it throws .Ambiguous otherwise).

We have removed condition 3 (a result-fv view protecting to-be-generalized vars from
monomorphization, to solve listEq) in the first order unification refactoring
since it's no longer needed. Now, a nested let whose generalized var is both pred-shared and
equation-blocked is considered ``residual'' (See the paper below) and we generalize
them carefully using a similar strategy already presented in inferInstanceDecl a long time ago.

And thanks to AI's confirmation, it coincides with what
GHC's been using (simplifyInfer, Tc/Solver.hs:~932).
For details, see notes in inferGroup.

> Vytiniotis D. et al, "Let Should Not Be Generalised."
(I quoted this just because some ideas are from it, let-generalization policy is neither changed
 nor needed since we don't have open type family or indexed family at the moment.)

However, a combination of removal of pattern fragments and views rendered
the exact example (statem) above invalid again. Why is that?
Just by looking at the failing eq: ?m ?sk ~ ?sk' -> ?sk' × ?sk (**), one might assume
it is the same equation as (*) -- it is NOT. This is the provider's
internal equation that failed (i.e. not caused by the calls within main, but at instdecl) -- and it
had skolems -- all TVs, which, got passed the pattern fragments
(meanwhile, Int is a concrete type which makes sure it got deferred), then
in Miller style solves by binding ?m |-> Λ?sk. ?sk' -> ?sk' × ?sk which is the MGU with only skolem args.
Now we've removed such guessing, through tracing we found out that though (**) is deferred to be solved here,
refineStep (Monad ?m) throws NoSynthesize since we are checking the instance being declared
(thus not in instInfo yet) and ?m stays unresolved throughout the process then fails;
Although it is clear that ?m := StateM ?sk since that is what the user writes,
the solution to ?m isn't seen by inner applications since that arises from
the outermost ascription (refer to inferInstance* for why that is the case).

------- untrue -------
Thus, we use a flag `bestEffot` to toggle the behavior: instead of reporting the first
unsolved equation, we solve what we can and returns the partial substs and the leftover
preds so that Ascribe branch's two local solves can use it. Since their equations are
non-consuming, the outer pool solves the whole leftovers, which contains ?m |-> StateM ?sk.
---------------------- see below

Those two local solves and the flag are gone. The best-effort Skol solve dropped its
leftovers, so a failing check against the annotation's skolems was never reported
(B 1 : ∀m, m Int solved m |-> Boxed). The check now goes to the pool like any other
equation (see Ascribe), where the outer ascription pins ?m before the end, so statem
needs no lax mode either. bestEffort remains for solvePure (inferGroup's first phase).

Decidability. Table resolution with ground predicates (canonical) is decidable, as is done in SysF elab. see also
> Selsam D. et al "Tabled typeclass resolution."
> https://lean-lang.org/doc/reference/latest/Type-Classes/Instance-Synthesis/#The-Lean-Language-Reference--Type-Classes--Instance-Synthesis--Instance-Search-Summary

However, the direct implication of refine in advance is that we have to
deal with non-ground predicates (otherwise why refine at all). For cycles at this stage
we must set a maximum recursion depth though cycles surpassing this depth
still get handled by SysF elab so correctness unaffected. Besides, its likely
not going to loop for most programs (must satisfy (1) first).
-/
partial def solveAllWith (bestEffort : Bool) (refine : Bool) (env : Env) (ke : KindEnv) (n₀ : Nat) (cs : List Constraint)
  : Except TypingError SolveResult :=
  let (sub₀, eqs₀, pending₀) := cs.foldr (init := (∅, [], []))
    fun | .eq t u  , (sub, eqs, pending) => (sub, (t, u) :: eqs, pending)
        | .pr eid p, (sub, eqs, pending) => (sub, eqs, (eid, p) :: pending)
  go 64 sub₀ ke n₀ ∅ eqs₀ pending₀ []
where
  mkRes (sub : Subst) (ke : KindEnv) (n : Nat) (done : List $ Nat × Pred) (eqs : List $ MLType × MLType)
    : SolveResult := ⟨sub, ke, n, done.map fun (eid, q) => (eid, apply sub q), eqs⟩

  go (fuel : Nat) (sub : Subst) (ke : KindEnv) (n : Nat) (seen : Std.HashSet Pred)
     (eqs : List $ MLType × MLType) (queue : List $ Nat × Pred) (done : List $ Nat × Pred)
    : Except TypingError SolveResult :=

    let (sub, ke, eqs) := eqs.foldl (init := (sub, ke, [])) fun (sub, ke, rest) (t, u) =>
      match unify ke (apply sub t) (apply sub u) with
      | .ok (s, ke) => (s ∪' sub, ke, rest)
      | .error _ => (sub, ke, (t, u) :: rest)
    match queue with
    | [] =>
      match eqs with
      | [] => return mkRes sub ke n done []
      | (t, u) :: _ =>
        -- re-run to recover the true failure (a kind error would otherwise
        -- be masked by the retry loop deferring every failure)
        match unify ke (apply sub t) (apply sub u) with
        | .error err =>
          if bestEffort
          then return mkRes sub ke n done eqs
          else throw err
        | .ok _ =>
          if bestEffort
          then return mkRes sub ke n done []
          else throw (.NoUnify (apply sub t) (apply sub u))
    | (eid, p) :: rest =>
      let p := apply sub p
      if p ∈ seen || fuel == 0 || eqs.isEmpty || !refine
      then go fuel sub ke n seen eqs rest ((eid, p) :: done)
      else match refineStep env ke n p with
        | .error _ => go fuel sub ke n (seen.insert p) eqs rest ((eid, p) :: done)
        | .ok (sub', ke, ctx) =>
          let sub := sub' ∪' sub
          go (fuel - 1) sub ke n.succ (seen.insert p) eqs (rest ++ ctx.map (0, ·)) ((eid, apply sub' p) :: done)

@[macro_inline] def solveAll := solveAllWith (bestEffort := false) (refine := true)

/-- solve all w/o refinement, thus does not consume predicates. Used by the pure phase
of generalize-first (GHC's simplifyInfer adapted): -/
@[macro_inline] def solvePure := solveAllWith (bestEffort := true) (refine := false)

/-- Invariant: mkSkol n = ?sk.n. counter is shared. -/
private def mkSkol := MLType.TVar ∘ .sk ∘ TV.id
@[inherit_doc mkSkol] theorem mkSkol_eq : mkSkol tv = TVar (.sk tv.id) := by simp[mkSkol, TV.id]
/-- skolemize over a set (or list) of vars to make instance refinement structurally unable to
touch them. Cf. MLType.unSkolem in ttypes. -/
def rigidize (tvs : Std.TreeSet TV) : Subst := tvs.foldl (fun s v => s.insert v (mkSkol v)) ∅
@[inherit_doc rigidize] def rigidize'(tvs : List TV) : Subst := tvs.foldl (fun s v => s.insert v (mkSkol v)) ∅
def extend (Γ : Env) (x : String) (sch : Scheme) : Env := {Γ with E := Γ.E.insert x sch}
attribute [inline] rigidize rigidize' mkSkol extend

/-- Ambiguity. Every variable of a residual predicate must be determined, as in
being used somewhere; otherwise nothing determines its dictionary. Previously we classified
these predicates as vacuous and dropped then during generalization then F elab fails to synthesize them
(which is one way of rejecting them). Returns the firrst problematic pred with its undetermined variables. -/
def undetermined? (envFV tyFV : Std.TreeSet TV) (ps : List Pred) : Option (Pred × List TV) := do
  for p in ps do
    let vs := fv p |>.foldr (fun v acc => if v ∈ envFV || v ∈ tyFV then acc else v :: acc) []
    unless vs.isEmpty do return (p, vs)
  none

@[inherit_doc undetermined?]
def ambiguityError (what : String) (ty : MLType) (p : Pred) (vs : List TV) : TypingError :=
  -- an mv |-> a user's variable (primed, or a partial signature's) shown by its name
  let names : Subst := (fv ty ∪ fv p).foldl (init := ∅) fun s v =>
    match v with | .mv _ (some n) => s.insert v (.TVar (.named n)) | _ => s
  let (it, occur) := if vs.length == 1 then ("it", "occurs") else ("them", "occur")
  .Ambiguous s!"the constraint {apply names p} of {what} mentions \
                {", ".intercalate (vs.map (toString ∘ apply names ∘ TVar))}, which {occur} neither in \
                its type {apply names ty} nor in the environment: nothing determines {it}\n"

def generalize (Γ : Env) (t : MLType) (res : List Pred) : Scheme :=
  let envFV := fv Γ
  let tFV   := fv t
  -- predicate free vars
  let pfv := res.foldl (· ∪ ·.args.foldl (· ∪ fv ·) ∅) ∅
  let allFV := tFV ∪ pfv
  let qs := (allFV \ envFV).toList
  let keep (p : Pred) :=
  -- Keep a predicate only if it mentions at least one quantified variable
  -- that also appears in the result type (otherwise it is vacuous / removable).
    let pvs := fv p
    let qVars := pvs.filter $ not ∘ envFV.contains
    !(qVars.filter tFV.contains).isEmpty
  let ctx := res.filter keep |>.rmDup
  .Forall qs ctx t

/-- match (oneway) a constructor's instantiated result type T ?a₁ .. ?aₙ (fresh ?aᵢ)
against a known scrutinee type T σ₁ .. σₙ: ?aᵢ |-> σᵢ, polytypes as-is. Empty when the
scrutinee's type is not (syntactically) known yet. -/
def matchCtorRes : MLType -> MLType -> Subst
  | .TApp h as, .TApp h' as' =>
    if h == h' && as.length == as'.length then
      List.foldl2 (fun s a σ => match a with | .TVar v => s.insert v σ | _ => s) ∅ as as'
    else ∅
  | _, _ => ∅

partial def recordHead? (Γ : Env) : MLType -> Option String
  | .TSch (.Forall _ _ t) | .TyLam _ t => recordHead? Γ t
  | .TCon T | .TApp (.TCon T) _ => if Γ.tyDecl[T]?.any (·.record?) then some T else none
  | _ => none

/-- Resolves a structure based on the following order:
1. Check the "fake" type-directed annotation directly on the literal. This is captured
   by the parser whose TCon head is recorded in the raw syntax. In case that's missing,
2. Check the expected/scrutinee type (actual type-directed).
3. Otherwise fallbacks to pure syntactic fields matching.
   Multiple matches is ambiguous and is an error.

Returns the record's constructor and, for each declared field in order, its index in `fs`.
Raw record literals must not appear after typechecking.

Moved from parser to here.
-/
def resolveRecord (Γ : Env) (what : String) (tycon? : Option String) (ty? : Option MLType)
  (fs : Array String) : Except TypingError (String × Array Nat) := do
  let _ <- fs.foldlM (init := (∅ : Std.HashSet String)) fun seen f =>
    if seen.contains f then throw $ .BadRecord s!"field {f} is given twice in a record {what}"
    else pure (seen.insert f)
  -- a record's constructor and its fields in declaration order
  let declared (T : String) : Option (String × Array String) := do
    let td <- Γ.tyDecl[T]?
    guard td.record?
    let (ctor, fields, _) <- td.ctors[0]?
    return (ctor, fields.foldl (Array.push · ·.1) #[])
  let T <- match tycon? with
    | some T =>
      match recordHead? Γ (MLType.expandT (Γ.synTy[·]?) (.TCon T)) with
      | some T => pure T
      | none =>
        if KindEnv.ofEnv Γ |>.tycon T |>.isSome then throw $ .BadRecord s!"{T} is not a record type"
        else throw $ .NotInScope "Type" T
    | none =>
      match ty?.bind (recordHead? Γ) with
      | some T => pure T
      | none =>
        let cands := Γ.tyDecl.fold (init := #[]) fun acc T _ =>
          match declared T with
          | some (_, fields) =>
            if fields.size == fs.size && fields.all fs.contains then acc.push T else acc
          | none => acc
        match h : cands.size with
        | 1 => pure cands[0]
        | 0 => throw $ .BadRecord s!"no record type has exactly the fields {fs.toList}"
        | _ + 1 => throw $ .BadRecord s!"the fields {fs.toList} are those of several record types, \
                                      {(cands.qsort (· < ·)).toList}; annotate the record {what}"
  let some (ctor, fields) := declared T | throw $ .Impossible s!"record {T}"
  for f in fs do
    unless fields.contains f do throw $ .BadRecord s!"{f} is not a field of record {T}"
  let idx <- fields.mapM fun f =>
    match fs.findIdx? (· == f) with
    | some i => pure i
    | none => throw $ .BadRecord s!"missing field {f} of record {T}"
  return (ctor, idx)

@[inline] def recordApp (ctor : String) (idx : Array Nat) (fs : Array (Symbol × Expr)) : Expr :=
  idx.foldl (fun e i => .App e fs[i]!.2) (.Var ctor)

/-
Patterns are checked against the scrutinee's type expt.
Polytype expt is instantiated first (Inst1, at the top of a provided type),
the fields are matched arg-by-arg when expt is prod/ctor shape
polytype args are matched as-is.

expt not known yet goes to the pool as an equation. Even if it solves to a polytype later,
the branch can't know that (no quicklook) i.e. (g : ?a at its uses).

see C-Prod, GHC (matchExpectedTyConApp).

Raw record patterns must not appear after typechecking.
-/
partial def inferPattern (Γ : Env) (expt : MLType) : Pattern -> InferC σ (Env × Pattern)
  | PWild => return (Γ, PWild)
  | p@(PVar x) => return (extend Γ x (.Forall [] [] expt), p)
  | p@(PConst (.PInt _)) => addEq expt tInt $> (Γ, p)
  | p@(PConst (.PBool _)) => addEq expt tBool $> (Γ, p)
  | p@(PConst (.PStr _)) => addEq expt tString $> (Γ, p)
  | p@(PConst (.PUnit)) => addEq expt tUnit $> (Γ, p)
  | PProd' p q => do
    let (a, b) <- elimForall expt >>= fun
      | a ×'' b => pure (a, b)
      | expt => do
        let a <- fresh
        let b <- fresh
        addEq expt (a ×'' b)
        pure (a, b)
    let (Γ₁, p) <- inferPattern Γ a p
    let (Γ₂, q) <- inferPattern Γ₁ b q
    return (Γ₂, PProd' p q)
  | PRecord tycon? fs ps => do
    let (ctor, idx) <- resolveRecord Γ "pattern" tycon? (some expt) fs
    inferPattern Γ expt (PCtor ctor (idx.map (ps[·]!)))
  | PCtor cname args => do
    match Γ.E[cname]? with
    | none => throw (.Undefined cname)
    | some sch =>
      let expt <- elimForall expt
      let (ctorTy, _, _) <- instantiate sch
      let rec peel (acc : Array MLType)
        | .TSch (.Forall _ _ t) => peel acc t
        | a ->' b               => peel (acc.push a) b
        | r                     => (acc, r)
      let (argTys, resTy) := peel #[] ctorTy
      -- check against declared arity in `TyDecl`
      let declaredArity? : Option Nat :=
        Γ.tyDecl.valuesArray.findSome? fun td =>
          td.ctors.findSome? fun (n, _, ar) =>
            if n == cname then some ar else none
      let expectedArity := declaredArity?.getD argTys.size
      if expectedArity != args.size then
        throw $ .InvalidPat
          s!"constructor {cname} expects {expectedArity} argument(s), \
             pattern provides {args.size}"
      if expectedArity != argTys.size then -- should not happen
        throw $ .Impossible
          s!"constructor {cname}: declared arity {expectedArity} disagrees \
             with arrow-peeled arity {argTys.size} from its scheme"
      -- known expt fixes the ctor and its fields' type instantiation
      let known := matchCtorRes resTy expt
      let argTys := apply known argTys
      addEq expt (apply known resTy)
      let (Γ, args) <- Array.foldlM2 (fun (Γ, args) ty arg => do
          let (Γ, arg) <- inferPattern Γ ty arg
          return (Γ, args.push arg))
        (Γ, #[])
        argTys args
      return (Γ, PCtor cname args)

mutual
/--
> `[jones2007]` Jones SP, et al. "Practical type inference for arbitrary-rank types."
Bidirectional check mode similar to [jones2007] but simpler since some rules (e.g. lambda with annotated param)
require syntax we currently do not have. The rule (Fig. 8, pp 24) from that paper we concern,

Γ, x : σ |-ₚ t <== σ'
---------------------- Abs2
Γ |- λx, t <== σ -> σ'

the parameter is bound with the raw domain σ (it may itself be a forall), which
is what lets a rank-n argument instantiate at each use.
Top-level foralls are skolemized rigid. See also Ascribe branch.

Note: the judgement |-ₚ (t · σ) reads: t is (checked/inferred to)
have a polytype σ. where the hole [·] ::= ==>     infer
                                        | <==     check
                                        | :       insensitive to either

similarly |-ᵢ σ ==> ρ says σ instantiates to ρ (we only have this direction), as in

tvᵢ ∈ tvs for i ∈ |tvs|
-----------------------------  Inst1
|-ᵢ ∀tvs, ρ ==> ρ[tvᵢ |-> τᵢ]

Inst1 is important as it is used in several part of the constraint solver through
instantiate (Scheme/Var) and elimForall (polytypes). Rule Spec from Ascribe branch's
inst-view is also an instantiation. It is not used by unification anymore (see unifyGo).

Inst1 peels only outermost foralls per the paper. an inference premise producing
an arrow is precisely because this instantiation has exposed it (see App branch),
whereas foralls embedded in the arrow's components are the check mode's job
(skolemization below), never inst.
-/
partial def checkExpr (Γ : Env) (exp : MLType) (e : Expr)
  : InferC σ (TExpr × MLType × List Pred) := do
  match exp with
  | .TSch (.Forall vs ps body) => -- Also the Skol rule
    if ps.isEmpty then do
      let rn v n := TVar (.mv n (userName? v)) -- ?sk.n |-> ?m.n
      underSkolems vs rn fun skSub ns => do -- fresh skolems
        let ren : Subst := List.foldl2 (fun s v n => s.insert v (rn v n)) ∅ vs ns
        let (te, _, p) <- checkExpr Γ (apply skSub body) e
        let σ := TSch (.Forall (List.zipWith (fun v n => .mv n (userName? v)) vs ns) [] (apply ren body))
        return (.Ascribe te σ, σ, p)
    else throw .NoRankN
  | _ =>
    match exp, e with
    | a ->' b, Fun x e => do
      -- the domain is bound as-is (free mvs stay that way). See Abs2
      let sch : Scheme <- match a with
        | .TSch (.Forall vs ps t) =>
          if ps.isEmpty then pure (.Forall vs [] t) else throw TypingError.NoRankN
        | t => pure (.Forall [] [] t)
      let (tBody, tB, pB) <- checkExpr (extend Γ x sch) b e
      return (.Fun x a tBody (a ->' tB), a ->' tB, pB)
    | a ->' b, FunAnn x t e => do
      /- AAbs2 without subsumption (we don't compare which is more general)
         thus the annotation must be the expected domain.
         (unification never instantiates) See also GHC extension

         Γ, x : t |- e <== b
         ----------------------- AAbs2'
         Γ |- λx : t, e <== t -> b
         [DeepSubsumption](https://downloads.haskell.org/ghc/latest/docs/users_guide/exts/rank_polymorphism.html#extension-DeepSubsumption). -/
      wfAnnot Γ t
      addEq a t
      let (tBody, tB, pB) <- checkExpr (extend Γ x (<- binderScheme t)) b e
      return (.Fun x t tBody (t ->' tB), t ->' tB, pB)
    | a ×'' b, Prod' e₁ e₂ => do
      /- Since the intro rule for prod is purely syntactic, we simply check
         all components one-by-one is checked against its own type.
         (This needs no polytype-valued mv, hence no impredicativity)
         (Previously it is inferred then equated which fails)

          Γ |- p <== t₁ | C₁   Γ |- q <== t₂ | C₂
          --------------------------------------- C-Prod
          Γ |- (p, q) <== t₁ × t₂ | C₁, C₂

         Ref from AI: GHC's tuple rule: matchExpectedTyConApp then tcCheckPolyExpr component-wise. -/
      let (tE₁, t₁, p₁) <- checkExpr Γ a e₁
      let (tE₂, t₂, p₂) <- checkExpr Γ b e₂
      return (.Prod' tE₁ tE₂ (t₁ ×'' t₂), t₁ ×'' t₂, p₁ ++ p₂)
    | _, Record none fs => do
      let (ctor, idx) <- resolveRecord Γ "literal" none (some exp) (fs.map Prod.fst)
      checkExpr Γ exp (recordApp ctor idx fs)
    | _, _ => do
      let (te, t, p) <- inferExpr Γ e
      let (te, t) <- elimForallTE te t
      addEq t exp -- subsumption unify for rank-n
      return (.Ascribe te exp, exp, p)

partial def inferExpr (Γ : Env) : Expr -> InferC σ (TExpr × MLType × List Pred)
  | Var x => do
    match Γ.E[x]? with
    | none => throw (.Undefined x)
    | some sch =>
      let (t, tArgs, preds) <- instantiate sch
      let preds := preds.map Prod.snd
      return (.Var x tArgs t, t, preds)

  | CI i => return (.CI i tInt, tInt, [])
  | CS s => return (.CS s tString, tString, [])
  | CB b => return (.CB b tBool, tBool, [])
  | CUnit => return (.CUnit tUnit, tUnit, [])

  | Fun x body => do
    let tv <- fresh
    let Γ := extend Γ x (.Forall [] [] tv)
    let (tBody, tB, pB) <- inferExpr Γ body
    let fnTy := tv ->' tB
    return (.Fun x tv tBody fnTy, fnTy, pB)

  | FunAnn x t body => do
    -- an annotated binder (jones2007's AABS1): bound at its annotation, a polytype one too
    /-
      Γ, x : t |- b ==> tb
      -------------------------------- AAbs1
      Γ |- λx : t, body ==> t -> tb
    -/
    wfAnnot Γ t
    let (tBody, tB, pB) <- inferExpr (extend Γ x (<- binderScheme t)) body
    let fnTy := t ->' tB
    return (.Fun x t tBody fnTy, fnTy, pB)

  | Fix (Fun f body) | Fixcomb (Fun f body) => do
    let tv <- fresh
    let Γ := extend Γ f (.Forall [] [] tv)
    let (tBody, tB, pB) <- inferExpr Γ body
    addEq tv tB
    return (.Fix (.Fun f tv tBody (tv ->' tB)) tv, tv, pB)

  | Fix e => do
    let (te, t, p) <- inferExpr Γ e
    return (.Fix te t, t, p)
  | Fixcomb e => do
    let (te, t, p) <- inferExpr Γ e
    let tv <- fresh
    addEq t (tv ->' tv)
    return (.Fix te tv, tv, p)

  | App e₁ e₂ => do
    let (tE₁, t₁, p₁) <- inferExpr Γ e₁
    let (tE₁, t₁) <- elimForallTE tE₁ t₁
    match t₁ with
    | a ->' b => do
      /-                |-ᵢ t₁
                        -------
            Γ |- e₁ ==> a -> b;  Γ |-ₚ e₂ <== a ;  |-ᵢ b : ρ
            ------------------------------------------------  App
            Γ |- e₁ e₂ : ρ

         (Recall that ρ ::= τ | σ -> σ'; We subst σ, σ' for a, b for better readability)
         rule App consumes the arrow (σ -> σ') eagerly (since t₁ can be break into
         an arrow between schemes, the judgement implicitly instantiates t₁)
         so the result type of a sub-application (e₂) keeps its syntactic shape instead of
         hiding behind a fresh result metavariable, then Γ |-ₚ u <== σ checks
         the argument against the domain. This solves

                             |----- subapp -----|
          let g x f : Int -> (∀ a, a -> a) -> Int = f x
           in g 1 fun x => x -- use site typable

         this way subapp isn't aliased to a mv, which then goes through the
         fall back branch in check mode then fail. -/
      let (tE₂, _, p₂) <- checkExpr Γ a e₂
      return (.App tE₁ tE₂ b, b, p₁ ++ p₂)
    | _ =>
      /- the function's type is not yet an arrow, probably an unsolved metavariable.
         A forall that surfaces here only after solving is neither instantiated nor
         skolemized as the equation needs it to be literally equal (see unifyGo), so
         for the previously unannotated apply g 1 id to type
         we must write it as (apply g 1 : (∀a, a -> a) -> Int) id.
      -/
      let (tE₂, t₂, p₂) <- inferExpr Γ e₂
      let tv <- fresh
      addEq t₁ (t₂ ->' tv)
      return (.App tE₁ tE₂ tv, tv, p₁ ++ p₂)

  | Prod' e₁ e₂ => do
    let (tE₁, t₁, p₁) <- inferExpr Γ e₁
    let (tE₂, t₂, p₂) <- inferExpr Γ e₂
    return (.Prod' tE₁ tE₂ (t₁ ×'' t₂), t₁ ×'' t₂, p₁ ++ p₂)

  | Cond c t e => do
    let (tcE, tc, pc) <- inferExpr Γ c
    addEq tc tBool
    let (ttE, tt, pt) <- inferExpr Γ t
    let (teE, te, pe) <- inferExpr Γ e
    addEq tt te
    return (.Cond tcE ttE teE tt, tt, pc ++ pt ++ pe)

  | Let binds body => inferLet Γ binds body

  | Match discr br => inferMatch Γ discr br

  | Record tycon? fs => do
    let (ctor, idx) <- resolveRecord Γ "literal" tycon? none (fs.map Prod.fst)
    inferExpr Γ (recordApp ctor idx fs)

  | Ascribe e (.TSch $ .Forall vs ps t) => do
    /- an annotation (let-annotation parser wraps all polys in a top TSch):
       check mode -- the paper's annot/checkSigma, rank-1 or not.

        sk fresh;  Γ |- e <== ρ[tvs |-> sk];  sk ∉ Γ
        ------------------------------------------- Gen2
        Γ |-ₚ e <== ∀tvs, ρ

        Γ |-ₚ e <== σ;  |-ᵢ σ ==> ρ'
        ---------------------------- Annot
        Γ |- (e : σ) : ρ'

       NOTE: parenthesized formula (x : α) is type ascription syntax. not a judgement.
       See also underSkolems.

       This replaces the double best-effort solveAll (Spec against the instance in the
       pool, Skol against the skolems only locally) since the local Skol's leftovers were
       dropped, so the annotation's forall was never actually rigid.

       The pr (prenex conversion, floating foralls) is
       the coercion counterpart of its deep skolemization (|-dsk)
       Since we don't do deep skolemization (lambda parameters bind their raw domain,
       other positions unify structurally), so nothing is floated and no pr is needed.
       Thus ∀a b, a -> b -> b ≅/≅ ∀a, a -> ∀b, b -> b, in our unification -- and no,
       it's not because of value restriction since we don't have that either,
       we just don't allow that isomorphism _HERE_ (nor in unification, which
       never instantiates).

       Partial signatures (containing holes from MLType.wild) is checked differently.
       Holes of a signature may reference skolems (e.g. let f (x : a) = x ==> a),
       and in this case they can't be skolems and must stay mv.

       Thus we check their rigidity with an additional checkSig after solving.
        (reference by AI: matches what GHC does)

       Scoped type variables. The binders scope over e (freshen.lean) and annotations
       inside may e mention them. These variables are either skolems from their parents'
       sigs, or mvs (if they are partial sigs). But obivously both of them are rigid.

       A variable of the context must occur in the type, otherwise nothing determines it.
       For a complete sig the check is syntactic. A partial one's holes may become the variable
       through an annotation inside e and we delay that check to checkSigs after solving.
    -/
    if hasWild t then
      let t <- instWild t
      wfAnnot Γ $ .TSch $ .Forall vs ps t
      let mvs <- vs.mapM fun _ => fresh
      let inst : Subst := List.foldl2 (·.insert · ·) ∅ vs mvs
      let ctx := apply inst ps
      let ty := apply inst t
      let vars := List.zipWith (fun v m => (userName? v |>.getD $ toString v, m)) vs mvs
      modify fun st => {st with sigs := ⟨vars, ctx, ty⟩ :: st.sigs}
      let (te, _, p) <- checkExpr {Γ with pinned := mvs ++ Γ.pinned} ty (e.mapTypes (apply inst))
      for q in ctx do () <$ freshEvidence q
      return (.Ascribe te ty, ty, p)

    let tFV := fv t
    if let some v := vs.find? fun v => !tFV.contains v && ps.any (Std.TreeSet.contains (a := v) ∘ fv)
    then
      let names : Subst := vs.foldl (fun s v => s.insert v (.TVar (.named $ userName? v |>.getD $ toString v))) ∅
      throw $ .Ambiguous s!"the type variable {apply names (TVar v)} of the context {apply names ps} \
                            does not occur in the annotated type\n"

    wfAnnot Γ $ .TSch $ .Forall vs ps t
    let inst : Subst <- vs.foldlM (·.insert · <$> fresh) ∅
    let (te, _, p) <- underSkolems vs (fun v _ => apply inst (TVar v)) fun skSub _ =>
      checkExpr Γ (apply skSub t) (e.mapTypes (apply skSub))
    for q in ps do () <$ freshEvidence (apply inst q)
    let ty := apply inst t

    if ty matches .TSch .. then return (te, ty, p)
    else return (.Ascribe te ty, ty, p)

  | Ascribe e ty => do
    wfAnnot Γ ty
    if containsTSch ty then do -- the TSch branch above keeps its wanted-pool structure
      let (te, _, p) <- checkExpr Γ ty e
      return (.Ascribe te ty, ty, p)
    else do
      let (e, te, p) <- inferExpr Γ e
      addEq te ty
      return (.Ascribe e ty, ty, p)

/--
infers/checks/generalizes a group in topo order from dependency analysis.

Previously we used a overapproximation heuristics that
transform every non-Fun head RHS to a normal let-binding,
which is dumb and has a fixed order, leading to problems.

Consider the example in `examples/where.tig`. main and boxedAdd are
in the same let group, therefore when typechecking main, boxedAdd is
undefined since `where` group binding are inserted before main.
And the fact that boxedAdd can reference (^) and (`on`) really is
because they are Fun-headed, therefore belong in the rec group,
which, was processed first in the previous version of `inferLet`.
-/
partial def inferGroup (Γ : Env) (binds : Array (String × Expr))
  : InferC σ (Env × Array (String × Scheme × TExpr)) := do
  let startCs <- get <&> (·.cst.length)
  let startChk <- get <&> (·.chk.length)
  let startSig <- get <&> (·.sigs.length)
  /- primed tvs aren't generalized by inner lets.
     The group does if that is what those tvs belong to. -/
  let {topLet, pinned, ..} <- get
  modify ({· with topLet := false})
  let (recs, nonrecs) := binds.partition $ isRecRhs ∘ Prod.snd
  let (Γrec, recTyVars) <-
    recs.foldlM (init := (if topLet then Γ.pin pinned else Γ, show Std.HashMap String MLType from ∅))
      fun (Γrec, recTyVars) (n, _) => do
        let tv <- fresh
        return (extend Γrec n (.Forall [] [] tv), recTyVars.insert n tv)

  let tyRec <-
    recs.foldlM (init := #[]) fun tyRec (n, rhs) => do
      let evStart <- get <&> (·.nextEv)
      let (te, tr, ps) <- inferExpr Γrec rhs
      let evEnd <- get <&> (·.nextEv)
      let tv := recTyVars[n]!
      addEq tv tr
      return tyRec.push (n, te, tr, ps, evStart, evEnd)

  let tyNon <-
    nonrecs.foldlM (init := #[]) fun tyNon (n, rhs) => do
      let evStart <- get <&> (·.nextEv)
      let (te, tr, ps) <- inferExpr Γrec rhs
      let evEnd <- get <&> (·.nextEv)
      return tyNon.push (n, te, tr, ps, evStart, evEnd)
  modify ({· with topLet}) -- the declaration's other groups (inferLet)

  let csAll <- get <&> (·.cst)
  let localCs := csAll.take (csAll.length - startCs)
  let {ke, next, chk, ..} <- get
  let localChk := chk.take (chk.length - startChk)

  /- GHC's simplifyInfer adapted to the deferred pool. It is simplified because
     we don't have eager instance rules (Cf. hkt-dict-parametricity.tig & hkt-eager-specialize.tig)
     which matches what Lean does. (see also similar approach in inferInstanceDecl)

     1. solvePure solves the equations to exhaustion without refinement so that
        everything the equations alone can determine (including the rec names' mvs) is fixed;
     2. skolemizes all TVs (TVᵣ) shared between the result types
        (subst'd from step 1) and the pending predicates,
        minus the environment's and the leftover equations'. Concretely,

          TVᵣ := fv [sub₁]trs ∩ fv wants \ fv Γ \ fv leftover

        TVᵣ is now effectively _untouchable_ (see OutsideIn(X)), preventing them from being
        refined/specialized/monomorphized to a concrete instance head in step 3 (see bindTV)
        (parametric instances still bind their ?inst TVs to the skolem, unchanged)

     3. normal solving as before (*) on the skolemized constraints.
     (*) except that we must undo 2 (unSkolem) before generalization since it
         relies on fvT which doesn't count skolems.

     Above is mostly standard procedure; Most importantly, we must consume the constraints
     after this. Otherwise this leads to a new problem examined in let-gen.tig which previously
     blocked by views, described below.

     1. the group (f x, g y) infers and generalizes to f : ∀α β [C α]... which is correct
     2. but in this process the constraints are non-consuming, outer toplevel solve re-solves
        them again, where, in the outer pool, from g we yield ?m |-> Λa. a, it is then used
        to rewrite f's body with tArgs become that.
     3. We now have a desync between the body and the scheme in f. While we quantified α
        in the scheme, in the body it is a groud, concrete Λa. a. SysF elab thus
        directly synthesizes C Id instead of using the dict parameter (not even there
        in the program since the goal is erroneously solved already)
     4. Previously an implicit assumption is that re-solving constraints is harmless
        thanks to the views. Now that's unsound.

     Consuming them must not lose information for the enclosing scope: the outer
     vars (fv Γ) may be solved here, e.g.

       let bad = fun y => let z = y + 1 in if y then z else 0

     where y ~ Int only exists in z's group (it used to typecheck, with y : Bool) and wanteds
     may be left on them. We hand them back to the pool where each outer var's solution becomes an equation, and the wanteds
     whose vars are all outer. For the same reason, generalization (and step 2) must use
     [sub]Γ: in fun y => let g x = y x in (g 1, g true), g's vars are y's after solving
     (generalizing them gave f : ∀α β γ, α -> β × γ).

     Finally, the level check of the skolems introduced by checking in this group (see
     underSkolems): no mv from outside a skolem's scope may mention it once solved. We check the
     group's types and the outer vars first for more readable error messages. -/
  let ⟨sub₁, ke, next, wants₁, leftEqs₁⟩ <- solvePure Γ ke next localCs
  let trs := Array.seq2 (Prod.fst ∘ .snd ∘ .snd) tyRec tyNon
  let resFV := Array.foldl (· ∪ fv ·) ∅ $ apply sub₁ trs
  let predFV := wants₁.foldl (· ∪ fv ·.snd) ∅
  let eqFV := leftEqs₁.foldl (fun acc (t, u) => acc ∪ fv t ∪ fv u) ∅
  let rigidTVs := ((resFV ∩ predFV) \ fv (apply sub₁ Γ)) \ eqFV
  let cs₂ := apply (rigidize rigidTVs) localCs
  match solveAll Γ ke next cs₂ with
  | .error err => throw err
  | .ok {sub, ke, next, wants, ..} =>
    -- undo step 2 (the exact inverse of rigidize, unlike unSkolem it leaves other skolems alone)
    let undo : Subst := rigidTVs.foldl (fun s v => s.insert (.sk v.id) (TVar v)) ∅
    let solved (t : MLType) := apply undo $ apply sub t
    -- the group's checking skolems, replaced once solved
    let repl : Subst := localChk.foldl (fun s {id, out,..} => s.insert (.sk id) out) ∅
    let finalP (p : Pred) := apply undo $ apply sub $ apply repl $ apply sub p
    let finalTE (te : TExpr) := (apply sub $ apply sub te |>.mapTypes (apply repl) (apply repl))
                             |>.mapTypes (apply undo) (apply undo)
    let escapes t := localChk.any fun {id,..} => occursT (.sk id) t

    for (n, _, ty, _) in tyRec do
      if escapes $ solved ty
      then throw $ .SkolemEscape s!"the type of {n}" $ solved ty
    for (n, _, ty, _) in tyNon do
      if escapes $ solved ty
      then throw $ .SkolemEscape s!"the type of {n}" $ solved ty

    let outer := fv Γ

    for v in outer do
      if escapes $ solved $ TVar v
      then throw $ .SkolemEscape s!"the type variable {v}" $ solved $ TVar v

    if let some (v, t) := skolemLeak localChk sub solved then
      throw $ .SkolemEscape s!"the type variable {v}" t

    let envFV := fv $ apply undo $ apply sub Γ

    -- checking partial sigs after solving
    let {sigs, ..} <- get
    checkSigs (solved := solved)
      (sigs.take (sigs.length - startSig) |>.map fun s => {s with ctx := s.ctx.map finalP})
      envFV
      (wants.map (finalP ·.2))

    let predsFor evStart evEnd :=
      wants.foldr (init := []) fun (eid, p) acc =>
        if evStart <= eid && eid < evEnd
        then finalP p :: acc else acc

    let ambiguous? t :=
    -- ambiguity: a binding's predicate is about its type or the environment
      for (n, _, ty, ps, l, r) in t do
        let ty := solved ty
        if let some (p, vs) := undetermined?
                                envFV (fv ty)
                                (ps.map finalP ++ predsFor l r)
        then throw $ ambiguityError n ty p vs

    ambiguous? tyRec; ambiguous? tyNon

    -- consume the group's constraints (they are re-solved nowhere else) and hand back
    -- the relevant information to enclosing scope.
    modify fun st => {st with ke, next
                              cst := st.cst.drop (st.cst.length - startCs)
                              sigs := st.sigs.drop (st.sigs.length - startSig)}

    for v in outer do
      let t := solved $ TVar v
      if t != TVar v then addEq (TVar v) t

    for (eid, p) in wants do
      let p := finalP p
      let pfv := fv p
      if !pfv.isEmpty && pfv.all (· ∈ envFV) then
        modify fun st => {st with cst := .pr eid p :: st.cst}

    let gen := fun (Γacc, bindsTyped) (n, te, ty, ps, l, r) =>
      let sch := generalize (apply undo $ apply sub Γacc) (solved ty) $ ps.map finalP ++ predsFor l r
      (extend Γacc n sch, bindsTyped.push (n, sch, finalTE te))

    return Array.seq2fold gen (Γ, #[]) tyRec tyNon

partial def inferLet (Γ : Env) (binds : Array (String × Expr)) (body : Expr)
  : InferC σ (TExpr × MLType × List Pred) := do
  -- depOrder respects primed tvs sharing
  let {topLet, pinned, ..} <- get
  let (Γ, bindsTyped) <-
    depOrder binds (if topLet then pinned else []) |>.foldlM (init := (Γ, #[])) fun (Γ, acc) grp => do
      let (Γ, bt) <- inferGroup Γ grp
      return (Γ, acc ++ bt)
  modify ({· with topLet := false}) -- the body is inside the declaration
  let (tBody, tB, pB) <- inferExpr (if topLet then Γ.pin pinned else Γ) body
  return (.Let bindsTyped tBody tB, tB, pB)
partial def inferMatch (Γ : Env) (discr : Array Expr) (br : Array (Array Pattern × Expr))
  : InferC σ (TExpr × MLType × List Pred) := do
  let (discrTyped, discrTys, predsAll) <-
    discr.foldlM (init := (#[], #[], [])) fun (discrTyped, discrTys, predsAll) e => do
      let (te, t, p) <- inferExpr Γ e
      return (discrTyped.push te, discrTys.push t, predsAll ++ p)

  let ds := discr.size
  let tv <- fresh

  let (typedBrs, predsAll) <- br.foldlM (init := (#[], predsAll))
    fun (typedBrs, predsAll) (ps, rhs) => do
      let pss := ps.size
      if pss != ds then
        throw $ .InvalidPat s!"expected {ds} patterns instead got {pss}"

      let (Γ, ps) <-
        pss.foldM (init := (Γ, #[]))
          fun i _ (Γ, ps') => do
            let (Γ, p) <- inferPattern Γ discrTys[i]! ps[i]
            return (Γ, ps'.push p)
      let (tRhs, tR, pR) <- inferExpr Γ rhs
      addEq tR tv
      return (typedBrs.push (ps, tRhs), predsAll ++ pR)
    return (.Match discrTyped typedBrs tv none #[], tv, predsAll)

end

end ConstraintInfer

open MLType ConstraintInfer Rewritable

/--
  elim all type abbreviation. Now that we unify up to η-NF,
  η-expanded abbreviation bodies work as well.
  e.g. Apply Maybe where Apply f a = f a unifies
  with Maybe. β-redexes still never survive construction.

  - mapTypes additionally applies these to its body (for scoped type variables)
-/
def expandExpr (E : Env) : Expr -> Expr := Expr.mapTypes $ MLType.expandT (E.synTy[·]?)

def runInferConstraintT (e : Expr) (Γ : Env) (primed : List TV := []) (topLet := false)
  : Except TypingError (TExpr × Scheme × Logger × Nat) :=
  match runInfer1 with
  | .error err => .error err
  | .ok ((te, ty, preds), {log,cst,ke,next,chk,sigs,..}) =>
    match solveAll Γ ke next cst with
    | .error err => .error err
    | .ok {sub, next, wants, ..} =>
      -- the checking skolems outside any let group, as in inferGroup
      let repl : Subst := chk.foldl (fun s {id, out,..} => s.insert (.sk id) out) ∅
      let ty := apply sub ty
      if chk.any fun {id,..} => occursT (.sk id) ty
      then .error $ .SkolemEscape "the type of the expression" ty
      else
        if let some (v, t) := skolemLeak chk sub $ apply sub
        then .error $ .SkolemEscape s!"the type variable {v}" t
        else if let .error e :=
          checkSigs (sigs.map fun s => {s with ctx := apply sub s.ctx})
                    (apply sub) (fv Γ) (wants.map $ apply sub ∘ Prod.snd)
        then .error e
        else
          let te := apply sub $ apply sub te |>.mapTypes (apply repl) (apply repl)
          let ps := List.seq2map (apply sub ∘ apply repl ∘ apply sub) preds $ wants.map Prod.snd
          if let some (p, vs) := undetermined? (fv Γ) (fv ty) ps
          then .error $ ambiguityError "the expression" ty p vs
          else
            let sch := generalize Γ ty ps
            .ok (te, sch, log, next)
where runInfer1 :=
  runEST fun σ =>
    (show InferC σ $ TExpr × MLType × List Pred from do
      let st <- get
      let (e', fs) <- freshenE (σ := σ) (expandExpr Γ e) |>.run {next := st.next}
      let pinned := primed ++ fs.primed.values
      set {st with next := fs.next, pinned, topLet}
      inferExpr (if topLet then Γ else Γ.pin pinned) e')
    |>.run {ke := KindEnv.ofEnv Γ, next := Γ.nextTV}

namespace Helper

def methodScheme (cls : Symbol) (param : Array $ TV × Kind) (mty : MLType) : Scheme :=
  let binders := param.foldr (List.cons ∘ Prod.fst) []
  let args    := binders.map TVar
  .Forall binders [⟨cls, args⟩] mty

private def instQuantifiers (headArgs : List MLType) (ctx : List Pred) : List TV :=
  let (headArgs, ctx) := (headArgs, ctx)
  fv headArgs ∪ fv ctx |>.toList

private def orderInstanceMethods
  (ci : ClassInfo)
  (methods : Array (String × Expr))
  : Except TypingError (Array $ MethodInfo × Expr) := do
  let mp : Std.HashMap String Expr <- methods.foldlM (init := ∅) fun m (n, e) =>
    if m.contains n then throw $ .BadInstance s!"method {n} is defined twice"
    else if !ci.methods.any (·.mname == n) then
      throw $ .BadInstance s!"{n} is not a method of class {ci.cname}"
    else pure (m.insert n e)
  ci.methods.foldlM (init := #[]) fun a m =>
    if let some e := mp[m.mname]? then
      return a.push (m, e)
    else throw $ .BadInstance s!"missing method {m.mname} of class {ci.cname}"

private def paramSubst (ci : ClassInfo) (headArgs : List MLType) : Subst :=
  let binders := ci.params.foldr (List.cons ∘ Prod.fst) []
  List.foldl2 .insert ∅ binders headArgs

private def buildInstProvider
  (ci : ClassInfo) (orderedMethods : Array (MethodInfo × Expr))
  (headArgs : List MLType)
  : Expr :=
  let sub := paramSubst ci headArgs
  let dictCore :=
    orderedMethods.foldl (fun acc (m, e) => .App acc $ .Ascribe e (apply sub m.mty)) (.Var ci.ctorName)
  .Ascribe dictCore (MLType.mkApp (TCon ci.cname) headArgs)
end Helper

open Helper
in @[inline] private def methodSchemes (ci : ClassInfo) : Array (String × Scheme) :=
  ci.methods.map fun m => (m.mname, methodScheme ci.cname ci.params m.mty)
in private def inferInstanceDecl (E : Env) (ci : ClassInfo) (existingCount : Nat) (primed : List TV)
  : InstanceDecl -> Except TypingError (String × Scheme × TExpr × Logger × InstanceInfo × Nat)
  | {args, methods, ctxPreds,..} => do
    let iname := s!"i_{ci.cname}_{existingCount}"
    let ordered <- orderInstanceMethods ci methods
    let rigidTVs := fv args ∪ fv ctxPreds
    let rigidSub : Subst := rigidize rigidTVs
    let argsSk := apply rigidSub args
    -- the head's variables scope over the methods (freshen.lean), rigid there too
    let ordered := ordered.map fun (m, e) => (m, e.mapTypes (apply rigidSub))
    let rawBody := buildInstProvider ci ordered argsSk
    let (typedBody, inferredSch, l, n') <- runInferConstraintT rawBody E primed
    let (.Forall _ _ infRes) := inferredSch
    let wantHeadSk := MLType.mkApp (TCon ci.cname) argsSk
    let ke := KindEnv.ofEnv E
    match unify ke infRes wantHeadSk with
    | .error _ => throw (.NoUnify infRes wantHeadSk)
    | .ok (sub, _) =>
      let detectedSpecialized :=
        args.any fun
          | MLType.TVar v | MLType.TApp (MLType.TVar v) [] =>
            match apply sub (MLType.TVar v) with
            | MLType.TVar v' => v' != v
            | _ => true
          | _ => false
      if detectedSpecialized then
        throw $ .NoSynthesize s!"{Pred.mk ci.cname args}: body is too specific. Supply a specialized scheme instead.\n"

      let declaredCtx := apply sub ctxPreds
      let qs := instQuantifiers args declaredCtx
      let bodyTy := MLType.mkApp (TCon ci.cname) args
      let finalSch := .Forall qs declaredCtx bodyTy
      let typedBody := typedBody |>.mapTypes unSkolem unSkolemS
      return ⟨iname, finalSch, typedBody, l, ⟨iname, ci.cname, args, ctxPreds⟩, n'⟩

/-- kind inference based on the usage in tys.

The parser generates fresh kind metavariables for tvs, user-supplied kind annotation
constrains them; metavariables default to Type. -/
private def inferParamKinds (E : Env) (param : Array (TV × Kind)) (tys : List MLType)
  : Except TypingError (Array (TV × Kind)) := do
  let ke := param.foldl (init := KindEnv.ofEnv E) fun ke (tv, k) =>
    {ke with tv := ke.tv.insert tv k}
  -- the parser and kindOf both produces kind mvs; keep kindOf's fresh
  -- ones clear of the declared kvars so kind unification never conflates them
  let ke := {ke with nxt := param.foldl (fun m (_, k) => (Kind.fv k).foldl max m) ke.nxt + 1}

  let ke <- tys.foldlM (init := ke) fun ke t => kindOf ke t <&> Prod.fst
  return param.map fun (n, k) => (n, Kind.defaultKV (Kind.apply ke.ks k))

/-- Infer a group of typedecls. For mutual groups we first register the heads,
then infer the parameter kinds. Undefined types are rejected by kind inference whereas
unbound tvs are by the renamer. -/
private def inferTyGroup (E : Env) (tds : Array TyDecl) : Except TypingError (Array TyDecl × Env) := do
  let ke := KindEnv.ofEnv E
  let _ <- tds.foldlM (init := (∅ : Std.HashSet String)) fun seen {tycon,..} =>
    if (ke.tycon tycon).isSome || seen.contains tycon then throw $ .Redefined tycon
    else pure (seen.insert tycon)
  if let #[ty@{tycon, param, rhs := some rhs, ..}] := tds then -- synonym
    if occursCon tycon rhs then throw (.RecursiveAbbrev tycon)
    -- infer un-annotated param kinds from the RHS (kvar defaults, zonked)
    let param <- inferParamKinds E param [rhs]
    let ty := {ty with param}
    let tvs := param.foldr (List.cons ∘ Prod.fst) []
    -- register the declared kind
    return (#[ty], {E with tyDecl := E.tyDecl.insert tycon ty, synTy := E.synTy.insert tycon (tvs, rhs)})
  if tds.any (Option.isSome ∘ TyDecl.rhs) then throw $ .Impossible "type abbreviation in a declaration group\n"

  let syn := (E.synTy[·]?)
  let register (tds : Array TyDecl) (E : Env) : Env :=
    tds.foldl (fun E ty => {E with tyDecl := E.tyDecl.insert ty.tycon ty}) E
  let tds := tds.map fun ty => {ty with ctors := ty.ctors.map fun (cname, fields, ar) =>
                (cname, fields.map fun (f, t) => (f, MLType.expandT syn t), ar)}


  let params <- inferParamKinds (register tds E) (tds.flatMap (·.param)) $
    tds.toList.flatMap fun ty =>
      ty.ctors.toList.flatMap fun (_, fields, _) =>
        fields.map Prod.snd
  let (tds, _) := tds.foldl (init := (#[], 0)) fun (acc, i) ty =>
    (acc.push {ty with param := params.extract i (i + ty.param.size)}, i + ty.param.size)

  let E := register tds E
  for {tycon, param, ctors, ..} in tds do
    for (_, fields, _) in ctors do
      for (_, t) in fields do if badTSch t then throw .NoRankN
      let s := ctorScheme tycon (param.foldr (List.cons ∘ Prod.fst) []) fields
      () <$ kindOf (KindEnv.ofEnv E) s.body

  let E := tds.foldl (init := E) fun E {tycon, param, ctors, cls?, ..} =>
    let tvs := param.foldr (List.cons ∘ Prod.fst) []
    let E := ctors.foldl (init := E) fun E (cname, fields, _) =>
      {E with E := E.E.insert cname (ctorScheme tycon tvs fields)}
    if h : cls? ∧ ctors.size ≠ 0 then
      let (cname, fields, _) := ctors[0]
      let (methods, _) := fields.foldl (init := ((#[] : Array MethodInfo), 0)) fun (a, i) (mname, mty) =>
        (a.push ⟨mname, mty, i⟩, i + 1)
      let cls := ⟨tycon, cname, param, methods⟩
      { E with E := methodSchemes cls |>.foldl (fun E (n, sch) => E.insert n sch) E.E
               clsInfo := E.clsInfo.insert tycon cls }
    else E
  return (tds, E)

def inferToplevelC
  (b : Array TopDecl) (E : Env)
  : Except TypingError (Array TopDeclT × Env × Logger) :=
  b.foldlM (init := (#[], E, "")) fun (acc, E, L) b => do
    let syn := (E.synTy[·]?)
    -- bump tv counters
    let (b, fs) <- runEST fun _ => freshenTopDecl b |>.run {next := E.nextTV}
    let E := {E with nextTV := fs.next}

    let primed := fs.primed.values
    match b with
    | .extBind s n sch =>
      let sch@(.Forall qs _ _) := MLType.expandS syn sch
      () <$ wfType E (KindEnv.ofEnv E) (.TSch sch)
      pure (acc.push (.idBind #[(s, sch, .Var n (qs.map TVar) sch.body)]), {E with E := E.E.insert s sch}, L)
    | .idBind group =>
      let exprLet := Expr.Let group .CUnit
      let (.Let bs _ _, _, l, n') <- runInferConstraintT exprLet E primed (topLet := true)
        | throw $ .Impossible "unexpected shape after let inference\n"
      let (E, bs) := bs.foldl
        (fun (E, bs) (n, sc, te) =>
          ( {E with E := E.E.insert n sc}
          , bs.push (n, sc, te)))
        ({E with nextTV := n'}, #[])
      return (acc.push (.idBind bs), E, L ++ l)
    | .tyBind tds =>
      let (tds, E) <- inferTyGroup E tds
      return (tds.foldl (fun acc ty => acc.push (.tyBind ty)) acc, E, L)
    | .instBind inst => do
      let inst := {inst with ctxPreds := inst.ctxPreds.map (MLType.expandP syn)
                             args     := inst.args.map (MLType.expandT syn)}
      for a in inst.args do if badTSch a then throw .NoRankN
      let some ci := E.clsInfo[inst.cname]?
        | throw $ .NotInScope "Class" inst.cname

      () <$ wfType E (KindEnv.ofEnv E)
        (.TSch $ .Forall inst.vars inst.ctxPreds $ .mkApp (TCon inst.cname) inst.args)
      let existing := E.instInfo.getD ci.cname #[]
      let (iname, sch, te, l, info, n') <- inferInstanceDecl E ci existing.size primed inst
      let instInfo := E.instInfo.alter ci.cname $ some ∘
        fun
        | some arr => arr.push info
        | none => #[info]
      return ( acc.push $ .idBind #[(iname, sch, te)]
             , {E with E := E.E.insert iname sch, instInfo, nextTV := n'}
             , L ++ l)
