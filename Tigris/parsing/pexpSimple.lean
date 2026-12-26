import Tigris.utils
import Tigris.typing.ttypes
import Tigris.parsing.ppat
import Tigris.parsing.ptype
open Expr Lexing Parser Parser.Char Pattern

namespace Parsing
variable {σ}
def intExp      : TParser σ Expr := CI <$> (spaces *> intLit)
def strExp      : TParser σ Expr := CS <$> (spaces *> strLit)

def transMatch (pat : Array Pattern) (e : Expr) : Expr :=
  if pat.isEmpty then e else
    let (ep, pat') := pat.size.fold (init := (#[], #[])) fun i _ (ep, pat') =>
      match pat[i] with
      | PVar .. | PWild => (ep, pat')
      | p => (ep.push (Var $ hole i), pat'.push p)

    let hd := if ep.isEmpty then e else Match ep #[(pat', e)]
    pat.size.foldRev (init := hd) fun i _ a =>
      if let PVar s := pat[i] then Fun s a
      else Fun (hole i) a

--                  discriminant                        branch            guard        RHS
def transPatMatrix (discr : Array Expr) (brs : Array ((Array Pattern × Option Expr) × Expr))
  : Expr := Match discr $ go discr brs.size #[] Nat.le.refl
where go discr i (acc : Array (Array Pattern × Expr)) (h : i <= brs.size) :=
  match h' : i with
  | 0 => acc
  | i' + 1 =>
    match brs[brs.size - i] with
    | ((br, none), e) => go discr i' (acc.push (br, e)) $ Nat.le_of_succ_le h
    | ((br, some g), e) =>  --  wrong for effectful discr since it is inlined here.
      let k := Cond g e $ Match discr $ go discr i' #[] $ Nat.le_of_succ_le h
      acc.push (br, k)

def pointedExp (discr : Array $ (Array Pattern × Option Expr) × Expr) : Expr :=
  if h : discr.size = 0 then CUnit
  else let s := discr[0].1.1
    s.size.foldRev (fun i _ a => Fun (hole i) a) $
    transPatMatrix (s.mapIdx fun i _ => Var $ hole i) discr

def mkStmtsExpr (stmts : Array Expr) :=
  match h : stmts.size with
  | 0 => CUnit | 1 => stmts[0]
  | n@(_ + 2) => stmts[:n - 1].foldr (fun s acc => Let #[("_", s)] acc) stmts.back

open TConst in
@[inline] def funBinderID : TParser σ Pattern := withExpected "binder" $ spaces *> first'
  #[ patRecordTyped
   , patRecord
   , PConst <$> PInt <$> intLit
   , PConst <$> PStr <$> strLit
   , ID <&> fun i => if i.isUpperInit then PCtor i #[] else PVar i
   , parenthesized patProd
   , parenthesized parsePattern]
  -- simpErrorCombine
in
@[inline] def funBinder' : TParser σ Pattern := withExpected "binder" $ spaces *> first'
  #[ patRecordTyped
   , patRecord
   , PConst <$> PInt <$> intLit
   , PConst <$> PStr <$> strLit
   , parenthesized patProd
   , parsePattern]
  -- simpErrorCombine

/-!
We have now unified all types of bindings. Applies to let and where block.

- `(op) p₁ .. pₙ`  defines the operator `op` (parentheses cannot be operator characters);
- `p₁ op p₂`       defines the infix operator `op` (`x :: xs` is pattern since (::) is ctor);
- `f p₁ .. pₙ`     defines a function, or a variable if n = 0;
- `p`              pattern binding. no parameters and not recursive (OCaml), and

followed by an optional type annotation of the RHS (note that this differs from previous semantics)
or alts (`| p => e ..`, not for a pattern binding). Parameters may be annotated as well. The
prefix forms take `{a b}` binders first, quantifying the binding's type variables, and `[C a, ..]`
binders among their parameters for the binding's context (`params`). -/

def annParam : TParser σ (Pattern × Option MLType) := parenthesized do
  let p <- parsePattern; COLON
  let t <- PType.tyForall
  return (p, some t)

/-- an atomic parameter, or an annotated one -/
def param : TParser σ (Pattern × Option MLType) := annParam <|> ((·, none) <$> funBinderID)

/-- p₁ and p₂ in p₁ op p₂ / (op) p₁ p₂ -/
def operand : TParser σ (Pattern × Option MLType) := annParam <|> ((·, none) <$> funBinder')

/-- {a b : K} or shorthand {a b}. Implicit binders. Note that kind annotations are fake here.
We parse but drop them. They are always inferred. Ambiguous grammar between this and
record pattern is solved by making a binding with just one brace binder to be
the latter. Unlike Lean, they are only permitted to appear first in the binding. 1+ consecutively. -/
def typeBinder : TParser σ (Array String) := braced do
  let names <- takeMany1 PType.binderID
  let k? <- option? (COLON *> PType.parseKind)
  if names.size == 1 && k?.isNone then throwUnexpected -- a record pattern special rule
  return names

@[inherit_doc typeBinder] def typeBinders : TParser σ (List TV) := do
  let names := (<- takeMany typeBinder).flatten
  if names.hasDuplicates id then
    error "duplicate type parameter name\n"; throwUnexpected
  if names.any String.isUpperInit then
    error "bound type variables must begin with a lowercase letter\n"; throwUnexpected
  return names.foldr (List.cons ∘ .named) []

/-- typeclass resolution binders. Lean-like. There's no difference between
  [C₁ ..., C₂ ...] and [C₁] [C₂]. The former does not indicate uncurried-ness. Whether
  multiple dictionaries get applied as a whole or curried-ly depends on the actual usage.
  Similarly the positions of these binders do not entail the actual ones. Dictionaries
  also appear before user args. (Unlike Lean if you check its IR)
-/
def params : TParser σ (List TV × List Pred × Array (Pattern × Option MLType)) := do
  let tvs <- typeBinders
  let items <- takeMany $ (Sum.inl <$> PType.tyPreds) <|> (Sum.inr <$> param)
  let (ctx, ps) := items.foldl (init := ((#[] : Array Pred), (#[] : Array (Pattern × Option MLType))))
    fun (cs, ps) item => match item with
      | .inl c => (cs ++ c, ps)
      | .inr p => (cs, ps.push p)
  if <- test (lookAhead typeBinder) then
    error "type binders `{a b}` come first, before the other parameters\n"; throwUnexpected
  return (tvs, ctx.toList, ps)

/-- op in p₁ op p₂ -/
def defOp? : TParser σ (Option Symbol) := do
  let pos <- getPosition
  match <- option? (spaces *> potentialOp) with
  | some op =>
    if op ∈ ["=", ":=", ":", "|"] || startsLikeId op
    then setPosition pos
         return none

    if reservedOp.find? op |>.isSome
    then error s!"operator {op} may not be redefined\n" *> throwUnexpected

    return some op
  | none => setPosition pos *> return none

inductive Lhs where
  /-- id {a b} [C a] p₁ ... pₙ = ... -/
  | fn (name : Symbol) (tvs : List TV) (ctx : List Pred) (params : Array (Pattern × Option MLType))
  /-- p = ... -/
  | pat (p : Pattern)

/-- Lhs parser. the flag controls whether we are also defining a new operator, or just
merely parsing an existing one. -/
def bindingLhs (defines : Bool) : TParser σ (Lhs × Option MLType) := do
  -- `(op) p₁ ..` defines op, unless op is a constructor: then it is a pattern (`(::) x xs = e`)
  let pos <- getPosition
  if let some op <- option? opToken then
    if let .none <- ctorOp? op then
      if reservedOp.find? op |>.isSome
      then error s!"operator {op} may not be redefined\n" *> throwUnexpected
      if defines then updateIfKnownD op (Var op)
      let (tvs, ctx, ps) <- params
      return (.fn op tvs ctx ps, none)
    setPosition pos
  let (p, t?) <- operand
  let (tvs, ctx, ps) <- if p matches .PVar _ && t?.isNone
                        then params else pure ([], [], #[])

  if tvs.isEmpty && ctx.isEmpty && ps.isEmpty then
    let afterOperand <- getPosition
    if let some op <- defOp? then
      try
        let rhs <- operand
        if defines then updateIfKnownD op (Var op)
        return (.fn op [] [] #[(p, t?), rhs], none)
      catch e => if op.startsWith "=" -- heuristics for non-spaced eq-then-rhs. e.g. =1 in let x=1
                 then setPosition afterOperand
                 else throw e

  match p with
  | .PVar f => return (.fn f tvs ctx ps, t?)
  | p => return (.pat p, t?)

/-- Build the scheme out of the result type and all that of componenet. Those aren't
annotated become holes (denoted by MLType.wild).

See also freshenAnnot in the renamer and I-Ascribe.
-/
def sigAnnot (tvs : List TV) (ctx : List Pred) (params : Array (Pattern × Option MLType))
  (res? : Option MLType) (core : Expr) : Expr :=
  if tvs.isEmpty && ctx.isEmpty
                 && params.all (Option.isNone ∘ Prod.snd)
                 && res?.isNone
  then core
  else
    match params.foldr ((· ->' ·) ∘ Option.getD (dflt := MLType.wild) ∘ Prod.snd) (res?.getD .wild)
    with | .TSch (.Forall vs ps t) => .Ascribe core $ .TSch $ .Forall (tvs ++ vs) (ctx ++ ps) t -- no parameters
         | t => .Ascribe core $ .TSch $ .Forall tvs ctx t

def freshAux : TParser σ Symbol :=
  modifyGet fun (pe, l) => ( s!"?p{pe.nxtAux.toSubscriptString}"
                           , ({pe with nxtAux := pe.nxtAux + 1}, l))

def varTuple? : Pattern -> Option (Array String) := go #[]
where go acc
  | .PVar x => acc.push x
  | .PProd' (.PVar x) q => go (acc.push x) q
  | _ => none

/-- Pattern binding desugaring.
p = e ≡ ?pₙ = match e with p =>
A pattern binding `p = e` as bindings of the group, so that its variables are generalized like
any let-bound name: with one variable `x = match e with p => x`; otherwise an auxiliary
`?pₙ = match e with p => (x, y, ..)` and the projections `x = match ?pₙ with (x, y, ..) => x`.
The auxiliary does not see the pattern's own variables, as a non-recursive binding does not see
itself (depOrder knows this shape).
-/
def desugarPatBind (p : Pattern) (e : Expr) : TParser σ (Array Binding) := do
  let m (rhs : Expr) := Match #[e] #[(#[p], rhs)]
  let vs := p.vars
  match p, h : vs.size with
  | .PWild, _ => return #[("_", e)]
  | _, 1 => return #[(vs[0], m (Var vs[0]))]
  | _, 0 => return #[(<- freshAux, m CUnit)]
  | _, n@(_ + 1) =>
    let aux <- freshAux
    let vs' := vs[:n-1]
    let tupE := vs'.foldr (Prod' ∘ Var) (Var vs.back)
    let tupP := vs'.foldr (PProd' ∘ PVar) (PVar vs.back)
    let auxRhs := if varTuple? p == some vs then e else m tupE
    return #[(aux, auxRhs)]
        ++ vs.map fun x => (x, Match #[Var aux] #[(#[tupP], Var x)])

/-- atom (op). technically one can also use «op» if op really is bound to the implementation.
  I called it section despite we don't have operator sectioning here. Lean's shorthand syntax
  is implemented instead which is much more flexible.
  -/
def opSection : TParser σ Expr := do
  let op <- opToken
  let ({ops, pre, post, ..}, _) <- get
  let (l, r) := ("?l", "?r")
  if let some {impl, ..} := ops.find? op then
    match impl (Var l) (Var r) with
    | App (App h@(Var f) (Var l')) (Var r') =>
      if l' == l && r' == r && f != l && f != r then return h
      else return Fun l (Fun r (impl (Var l) (Var r)))
    | e => return Fun l (Fun r e)

  let un : Option UnaryEntry := pre.find? op <|> post.find? op
  let some {impl, ..} := un | throwUnexpected
  match impl (Var l) with
  | App h@(Var f) (Var l') =>
    if l' == l && f != l then return h
    else return Fun l (impl (Var l))
  | e => return Fun l e

/-- like transMatch, binding an annotated parameter with FunAnn (`fun (x : t) => e`) -/
def transMatchAnn (ps : Array (Pattern × Option MLType)) (e : Expr) : Expr :=
  let core := transMatch (ps.map Prod.fst) e

  let rec ann (i : Nat) : Expr -> Expr
    | Fun x b =>
      if h : i < ps.size then
        match ps[i].2 with
        | some t => FunAnn x t (ann (i + 1) b)
        | none => Fun x (ann (i + 1) b)
      else Fun x b
    | e => e
  if ps.isEmpty then e else ann 0 core

mutual
partial def parseExpr : TParser σ Expr := withExpected "term" parsePratt

partial def atom : TParser σ Expr := withExpected "atom" spaces *>
  first' #[ recordExpTyped
          , opSection
          , prodExp
          , letDispatch
          , seqExp
          , funDispatch
          , recordExp
          , fixpointExp , condExp
          , matchExp    , intExp
          , strExp      , varExp]
         -- simpErrorCombine

/--
Funapp but respects crossLine called from `spaces`.

- spaces may or may not consume vspaces, depending on crossLine.
  - if it does, then cursor skips directly to
    the next token (across multiple lines), which is the original funapp behavior;
  - otherwise, spaces consumes blanks up to the first vspace, that is, the cursor
    must sit at a vspace. In this case we escape with throwUnexpected.

This makes consecutive (sequential) letexps parse correctly so that

```lean
let x = 1
let y = 2
x + y
```

is what you thought it would be instead of `let x = App 1 (let y = 2 in x + y)`.

Note: We may test `atEol` and escape directly in `atom` as well, but that is too strong
and blocks the valid form of

```lean
let x =
  atom
```

since in the case we would like to parse the atom starting at a newline.

Prefix/Infix mixing: If the next token after is also a prefix operator then
we let it naturally fall through so parsePratt can pick it up as infix.
-/
partial def appSep : TParser σ (Expr -> Expr -> Expr) := do
  spaces
  if <- atEol then throwUnexpected
  else if let some tok <- option? (lookAhead potentialOp) then
    let ({pre,..}, _) <- get
    if pre.matchPrefix tok 0 |>.isSome then throwUnexpected

  pure App

/-- fused type ascription -/
partial def prodExp : TParser σ Expr := parenthesized do
  let es <- sepBy COMMA (parsePratt 0)
  test COLON >>=
  fun
  | true =>
    match h : es.size with
    | 1 => Ascribe (transShorthand es[0]) <$> PType.tyForall
    | _ => error "type ascription applies to a single expression" *> throwUnexpected
  | false =>
    match h : es.size with
    | 0     => pure CUnit
    | 1     => pure $ transShorthand es[0]
    | n@(_ + 2) => pure $ transShorthand $ es[:n - 1].foldr Prod' es.back

partial def seqExp : TParser σ Expr := withExpected "do/begin block" $
  mkStmtsExpr <$> first [DO *> doBlock, beginBlock]
partial def blockExp : TParser σ Expr :=
  test (lookAhead LET) >>= fun | true  => letDispatch true
                               | false => parseExpr
partial def doBlock : TParser σ (Array Expr) := alignedBindings blockExp -- layout aware
partial def beginBlock : TParser σ (Array Expr) := do -- non-layout-aware begin...end
  BEGIN; let ({indentStack, ..}, _) <- get
  modify fun (pe, log) => ({pe with indentStack := [0]}, log)
  try
    let xs <- sepBy SEMICOLON blockExp <* END
    modify fun (pe, log) => ({pe with indentStack}, log)
    return xs
  catch e =>
    modify fun (pe, log) => ({pe with indentStack}, log)
    throw e

partial def varExp      : TParser σ Expr :=
  ID <&> fun
         | "true"                => CB true
         | "false"               => CB false
         | v                     => Var v

partial def appAtom     : TParser σ Expr := chainl1 primaryAtom appSep

partial def bareAtom    : TParser σ Expr := chainl1 atom appSep

/-- temporarily turns off layout for operator applications, like Lean. Note that
This applies first token ONLY. Within the operand the layout applies as usual, so

```lean
  f $
  (g x)    -- the operand, though not indented past f
  h        -- a new item of the block
```
-/
partial def afterOp (p : TParser σ Expr) : TParser σ Expr := dumbspaces *> p

partial def parsePratt (minPrec := 0) : TParser σ Expr := loop =<< appAtom where
  loop lhs := do
    let some {prec, assoc, impl, ..} <- takeInfixOp? minPrec
      | return lhs
    let nextMin := if assoc matches .leftAssoc then prec + 1 else prec
    loop =<< impl lhs <$> afterOp (parsePratt nextMin)

partial def atomPrefix (minPrec := 0) : TParser σ Expr := do
  let some {impl, prec,..} <- takePrefixOp? minPrec | bareAtom
  impl <$> afterOp (parsePratt prec)

partial def primaryAtom (minPrec := 0) : TParser σ Expr := loop =<< atomPrefix where
  loop lhs := do
    let some {impl,..} <- takePostfixOp? minPrec | return lhs
    loop $ impl lhs

partial def matchDiscr  : TParser σ $ (Array Pattern × Option Expr) × Expr := do
  let p <- (·, ·) <$> sepBy1 COMMA parsePattern <*> (option? $ WHERE *> parseExpr)
  ARROW let body <- parseExpr     return (p, body)
partial def matchExp    : TParser σ Expr := do
  let (_, m) <- kwFloor "match"
  let e <- sepBy1 COMMA parseExpr; WITH
  let br <- barBranches matchDiscr m
  return transPatMatrix e br

/--
Local column overriding for `= <indented-rhs>` form. Applies to let/where block.

Consider (1) GHC's aligned binding and (2) Lean's indent-n form

```lean
let x = 1 -- (1) let...and... replacement
    y = 2
 in ...

let x =
  expr    -- (2) indent 2 (or n), common for big expr.
```

Tigris supports both (1) and (2) yet they do NOT mix well.
The wrapper `alignedBindings` achieves (1), requiring RHS to indent past bound symbol (GHC behavior);
Thus, to additionally parse (2), we must locally override baseline -- we determine this by checking
whether the next token (judging by how `eqRhs` is called, RHS in this case)
starts after a newline so that (1) still parses.

> Though, it is worth noting that because of this override subsequent bindings are consumed together
> as a whole under the first one (Lean behavior). Which, since (=) is simultaneously
> a kw and the eq operator, may still parse successfully but doesn't make sense
> or straight up a parse error if (:=) is used instead.

- The quoted paragraph is no longer true as the problem is solved.
  See withInlineBlock's docstring.

Note that toplevel letdecl does not even supports aligned bindings
(mandatory AND-separated) so it is not a problem there.

See also Parsing.barBranches from Tigris.lexing: same logic but specialized for Lean-style
pointed functions.

NB. crossline funapp does not work for indent-n pattern for the same reason, e.g.

```lean
let prog = f -- whether ($) or not does not matter.
  x
```

Do this instead:
```lean
let prog = f   ..or..   let prog = f
         $ x                       x
```

-/
partial def eqRhs (letCol : Nat) : TParser σ Expr :=
  EQ *> hspaces *> atEol >>= fun
  | true  => withInlineBlock letCol parseExpr
  | false => parseExpr

/-- Binding group parser. Since it is now unified we can mix id/pat binding.
Note that `floorCol` is the let/where keyword's column, for the indent-n forms (eqRhs, barBranches).
-/
partial def binding (floorCol : Nat) (rec? : Bool) (warnNonRec := false) (defines := true)
  : TParser σ (Array Binding) := do
  let (lhs, own?) <- bindingLhs defines
  let res? <- match own? with
    | some t => pure (some t) -- (x : t) is annotated already
    | none => option? (COLON *> PType.tyForall)
  match lhs with
  | .pat p =>
    if rec? then
      error "Only variables are allowed as left-hand side of `let rec'\n"; throwUnexpected
    unless <- test (lookAhead EQ) do throwUnexpected
    let e <- eqRhs floorCol
    desugarPatBind p (sigAnnot [] [] #[] res? e)
  | .fn name tvs ctx params =>
    if let some (.TSch (.Forall _ (_ :: _) _)) := res? then
      unless params.isEmpty do
        error "Predicates may not appear here: give them as a binder, `f [C a] ..`\n"
        throwUnexpected
    let (pointed, body) <-
      if <- test (lookAhead BAR) then (true, ·) <$> pointedExp <$> barBranches matchDiscr floorCol
      else (false, ·) <$> eqRhs floorCol
    let core := transMatch (params.map Prod.fst) body
    let core <-
      if !rec? then pure core
      else if !pointed && params.isEmpty && !(body matches Fun .. || body matches FunAnn ..) then
        if warnNonRec then warn s!"Use let instead of letrec for nonrecursive definition of '{name}'\n"
        pure core
      else pure (Fix $ Fun name core)
    return #[(name, sigAnnot tvs ctx params res? core)]

/-- field binding for record literals and instances -/
partial def fieldBinding (floorCol : Nat) (what : String) : TParser σ Binding := do
  match <- binding floorCol false (defines := false) with
  | #[b@(f, _)] => if f.startsWith "?" || f == "_" then bad else return b
  | _ => bad
where bad : TParser σ Binding := do
  error s!"{what} is a definition of its name, not a pattern binding\n"; throwUnexpected

/--
The body of a letexp, in one of the two forms:

1. prefixed by a explicit IN, or
2. a newline followed by an expression aligned to LET

Behaviors should be similar to Lean's do-notation.
-/
partial def letBodyOrIn (letCol : Nat) (block? : Bool) : TParser σ Expr :=
  if block? then
    mkStmtsExpr <$> ((IN *> dumbspaces *> (beginBlock <|> (Array.singleton <$> parseExpr)))
                 <|> (vspaces *> colEq letCol *> doBlock))
  else (IN *> dumbspaces *> parseExpr) <|> (vspaces *> colEq letCol *> parseExpr)

partial def letDispatch (block? := false) : TParser σ Expr := withExpected "let-expression" do
  let (letCol, floor) <- kwFloor "let"
  let rec? <- test REC
  let grp <- alignedBindings (binding floor rec? (warnNonRec := rec?))
  let e₂ <- letBodyOrIn letCol block?
  return Let grp.flatten e₂

partial def fixpointExp : TParser σ Expr := do
  REC;
  match <-option? parseExpr with
  | some e =>                     return Fixcomb e
  | none   =>                     return Var "rec"

partial def funDispatch : TParser σ Expr := do
  let (_, f) <- kwFloor "fun"
  match <- test (lookAhead BAR) with
  | true => let args <- barBranches matchDiscr f; return pointedExp args
  | false =>
    let ps <- takeMany1 param; ARROW let e <- parseExpr
    return transMatchAnn ps e

partial def condExp     : TParser σ Expr := do
  IF   let c <- parseExpr
  THEN let e₁ <- parseExpr
  ELSE let e₂ <- parseExpr        return Cond c e₁ e₂

partial def recordExp   : TParser σ Expr := withExpected "record literal" $ -- raw
  (transShorthand ∘ Record none) <$> (braced $ sepBy COMMA (fieldBinding 0 "a record's field"))

partial def recordExpTyped : TParser σ Expr := parenthesized do withExpected "record literal" do
  let fs <- braced $ sepBy COMMA $ fieldBinding 0 "a record's field" <|> ((fun f => (f, Var f)) <$> fieldName)
  COLON
  match <- PType.tyExp with
  | ty@(.TCon s) | ty@(.TApp (.TCon s) _) => return .Ascribe (Record (some s) fs) ty
  | ty => return .Ascribe (Record none fs) ty

end
end Parsing
