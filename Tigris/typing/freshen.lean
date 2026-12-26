import Tigris.typing.ttypes

/-! This module simply assigns new mvs to user-supplied binders (TV.named)
    produced by parser, run before typechecking for each TopDecl.
    the counter is seeded from Env.nextTV and continued by CState.next.
    but the map name |-> tv is fresh every call
    since binders are scoped to their declaration.

In short, the counter threading looks like this:

                                  ·---------- <- ---------·
                                  |                       |   ||
                                  ↓                       ↑   ||  (Eliminated)
Env.nextTV (init, 0)   -->   Env.nextTV -> FreshenM -> CState ||  -> FState.
                                  ↑            ↓              ||          \
                                  |            |              ||           \
                                  ·---- <- ----·                            \
                                         \            FState no more carries a counter. We've eliminated its
                                          \           scheme instantiation therefore unification and seeding.
                                           \
                        REPL's #synth query also get freshened.

Since substates (locally to the pass) do not interact with each other, they
update the global Env, we then seed the next substates with the new Env.

The kind system has a separate counter in KindEnv, directly. Though since
we assign default (Type) kvars at parsing time (which has its own counter),
we must merge the two counters, by bumping at declaration-kind inference once:

                                                          max(declared kvars) + 1
PEnv.nxtK (for unannotated) --> TyDecl.param (storing)  --> inferParamKinds
                                                                    |
                                                                    | bump
                                                                    ↓
                                                                 KindEnv

kinds stored in the Env are zonked kvar-free with defaulting rules defaultKV,
so the parser's kvars never persist past the declaration.

Now checking type decls and doing implicit quantifications. We support
both Lean/GHC and OCaml style forms.

- a free plain variable of an annotation (in a declaration, and letexp) is quantified at the annotation's top, rigid
  unless the annotation has an explicit outermost `forall` then it must be bound.
  - Elsewhere a free plain variable is an error;

- a free primed variable (`'a`). Just like in OCaml we don't quantify those, true mvs.
  These are inferred and thus may not appear in class/type decls. Works like normal tv
  if explicitly bound.

- scoped type variables (GHC/Lean Π-type style) :
  an annotation's outermost binders scope over the expression it
  belongs (also new implicit binder {α β}).
  A plain variable in scope refers to that binder and is not
  quantified again (though may be shadowed within the body). The checker substitutes what
  stands for the binders (skolems, or a partial signature's mvs) into the inner annotations.
  For instance decls, the head's are scoped over its methods.
-/

structure FreshenState where
  next     : Nat
  /-- binders in a scope -/
  scope    : Std.HashMap String TV := ∅
  /-- real mvs from primed tvs -/
  primed   : Std.HashMap String TV := ∅
  /-- can primed tvs appear here? -/
  primedOk : Bool := true

abbrev FreshenM σ := StateRefT FreshenState (EST MLType.TypingError σ)

variable {σ}

@[inline] def isPrimed (s : String) : Bool := s.startsWith "'"

@[inline] def locally (k : FreshenM σ α) : FreshenM σ α := do
  let {scope, primedOk, ..} <- get
  let r <- k
  modify fun st => {st with scope, primedOk}
  return r

/-- run k with freshened binders .mv _ name) _in scope_ under their names -/
@[inline] def inScope (binders : List TV) (k : FreshenM σ α) : FreshenM σ α := locally do
  modify fun st =>
    { st with scope := binders.foldl (init := st.scope)
                        fun | s, v@(.mv _ (some n)) => s.insert n v
                            | s, _ => s }

  k

/-- check validity and freshen free tvs -/
def freshenTV : TV -> FreshenM σ TV
  | .named s => do
    -- pretty weak contract here. match for ?_. these are instantiated during inference.
    if s == MLType.wildName then return .named s
    let st <- get
    if let some tv := st.scope[s]? then return tv

    if !isPrimed s then throw (.NotInScope "Type variable" s)
    if !st.primedOk then throw (.PrimedOutside s)

    if let some tv := st.primed[s]? then return tv
    let tv := .mv st.next (some s)
    set {st with next := st.next + 1, primed := st.primed.insert s tv}
    return tv
  | tv => return tv

/-- chekc validity and freshen explicit binders -/
def freshenBinder : TV -> FreshenM σ TV
  | .named s => do
    let st <- get
    let tv := .mv st.next (some s)
    set {st with next := st.next + 1, scope := st.scope.insert s tv}
    return tv
  | tv => return tv

@[inline] private def named : TV -> List String | .named s => [s] | _ => []

mutual
/-- implicit fvs -/
partial def implicitT (bound : List String) (acc : Array String) : MLType -> Array String
  | .TVar (.named s) =>
    if isPrimed s || s == MLType.wildName || bound.contains s || acc.contains s
    then acc else acc.push s
  | .TVar _ | .TCon _ => acc
  | a ->' b | a ×'' b => implicitT bound (implicitT bound acc a) b
  | .TApp h as => as.foldl (implicitT bound) (implicitT bound acc h)
  | .TyLam x body => implicitT (named x ++ bound) acc body
  | .TSch sch => implicitS bound acc sch
partial def implicitS (bound : List String) (acc : Array String) : Scheme -> Array String
  | .Forall vs ps t =>
    let bound := vs.flatMap named ++ bound
    implicitT bound (ps.foldl (fun acc p => p.args.foldl (implicitT bound) acc) acc) t
end

mutual
partial def freshenT : MLType -> FreshenM σ MLType
  | .TVar v => .TVar <$> freshenTV v
  | t@(.TCon _) => return t
  | a ->' b => (· ->' ·) <$> freshenT a <*> freshenT b
  | a ×'' b => (· ×'' ·) <$> freshenT a <*> freshenT b
  | .TApp h as => .mkApp <$> freshenT h <*> as.mapM freshenT
  | .TyLam x body => locally do -- the binder is scoped to the tylam
    let x' <- freshenBinder x
    return .TyLam x' (<- freshenT body)
  | .TSch sch => .TSch <$> freshenS sch

partial def freshenP : Pred -> FreshenM σ Pred
  | {cls, args} => Pred.mk cls <$> args.mapM freshenT

partial def freshenS : Scheme -> FreshenM σ Scheme
  | .Forall tvs ps t => locally do -- the binders are scoped to the forall
    let tvs' <- tvs.mapM freshenBinder
    let ps' <- ps.mapM freshenP
    let t' <- freshenT t
    return .Forall tvs' ps' t'

/-- implicit inference (including predicates). We don't mix explicit ∀s with it.
-/
partial def freshenAnnot (t : MLType) : FreshenM σ MLType := do
  let {scope, ..} <- get
  let implicit (t : MLType) : List TV :=
    implicitT [] #[] t |>.foldr (fun s vs => if scope.contains s then vs else .named s :: vs) []
  match t with
  | .TSch (.Forall (_ :: _) _ _) => freshenT t
  | .TSch (.Forall [] ps body) => .TSch <$> freshenS (.Forall (implicit t) ps body)
  | t =>
    match implicit t with
    | [] => freshenT t
    | vs => .TSch <$> freshenS (.Forall vs [] t)

partial def freshenE : Expr -> FreshenM σ Expr
  | c@(.CI ..) | c@(.CS ..) | c@(.CB ..) | c@(.CUnit) | c@(.Var ..) => return c
  | .App e₁ e₂ => .App <$> freshenE e₁ <*> freshenE e₂
  | .Cond c t e => .Cond <$> freshenE c <*> freshenE t <*> freshenE e
  | .Let ae e₂ => .Let <$> ae.mapM (fun (s, e) => (s, ·) <$> freshenE e) <*> freshenE e₂
  | .Fix e => .Fix <$> freshenE e
  | .Fixcomb e => .Fixcomb <$> freshenE e
  | .Fun a e => .Fun a <$> freshenE e
  -- lambdas don't do implicit quants
  | .FunAnn a t e => .FunAnn a <$> freshenT t <*> freshenE e
  | .Prod' e₁ e₂ => .Prod' <$> freshenE e₁ <*> freshenE e₂
  | .Match aginst discr =>
    .Match <$> aginst.mapM freshenE <*> discr.mapM (fun (ps, e) => (ps, ·) <$> freshenE e)
  | .Ascribe e ty => do
    let ty <- freshenAnnot ty
    let binders := match ty with | .TSch (.Forall vs _ _) => vs | _ => []
    return .Ascribe (<- inScope binders (freshenE e)) ty -- the body is inScope of the current annotation
  | .Record t fs => .Record t <$> fs.mapM fun (f, e) => (f, ·) <$> freshenE e
end

/-- an annotation-like scheme (an extern's, an instance head's): see freshenAnnot -/
@[inline] def freshenAnnotS (sch : Scheme) : FreshenM σ Scheme :=
  freshenAnnot (.TSch sch) <&> fun
    | .TSch sch => sch
    | t => .Forall [] [] t

/-- note that the parameters are binders scoped to their declaration (NOT to its group as
the declarations of a mutual block each have their own)

method decls allow implicit quantifications.
-/
def freshenTyDecl (ty : TyDecl) : FreshenM σ TyDecl := locally do
  modify ({· with primedOk := false})
  let param <- ty.param.mapM fun (tv, k) => (·, k) <$> freshenBinder tv
  let field := if ty.cls? then freshenAnnot else freshenT
  let ctors <- ty.ctors.mapM fun (n, fields, ar) =>
    (n, ·, ar) <$> fields.mapM (fun (f, t) => (f, ·) <$> field t)
  let rhs? <- match ty.rhs with
    | some rhs => some <$> freshenT rhs
    | none => pure none
  return {ty with param, ctors, rhs := rhs?}

def freshenTopDecl : TopDecl -> FreshenM σ TopDecl
  | .idBind group => .idBind <$> group.mapM (fun (s, e) => (s, ·) <$> freshenE e)
  | .tyBind tds => .tyBind <$> tds.mapM freshenTyDecl
  | .extBind s n sch => .extBind s n <$> locally do
    modify ({· with primedOk := false})
    freshenAnnotS sch
  | .instBind inst => do
    -- instance decls allow implicit quantifications
    let head := MLType.mkApp (.TCon inst.cname) inst.args
    let .Forall vars ctxPreds head <- locally do
        modify ({· with primedOk := false})
        freshenAnnotS (.Forall inst.vars inst.ctxPreds head)
    let args := match head with | .TApp _ args => args | _ => []
    -- (inferInstanceDecl rigidizes them in the methods too)
    let methods <- inScope vars do inst.methods.mapM (fun (n, e) => (n, ·) <$> freshenE e)
    return .instBind {inst with vars, ctxPreds, args, methods}
