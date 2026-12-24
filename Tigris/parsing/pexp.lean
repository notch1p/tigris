import Tigris.utils
import Tigris.typing.ttypes
import Tigris.parsing.pexpSimple

open Expr Lexing Parser Parser.Char Pattern Associativity
namespace Parsing
variable {σ}

/-- Like updateIfKnownD but for the prefix table. -/
def updateIfKnownPre (sym : Symbol) (impl : Expr)
  : TParser σ Unit :=
  modify fun (s@{pre, ..}, l) =>
    if let some ⟨_, prec, _⟩ := pre.find? sym
    then ({s with pre := pre.insert sym ⟨sym, prec, η₁ impl⟩}, l)
    else
      let l := l ++ Logging.warn "No prior prefix declaration found, using prec 80.\n"
      ({s with pre := pre.insert sym ⟨sym, 80, η₁ impl⟩}, l)

def updateInfix (sym : Symbol) (prec : Nat) (assoc : Associativity) (impl : Expr -> Expr -> Expr)
  : TParser σ Unit :=
  modify fun (s@{ops, ..}, l) =>
    let ops := ops.insert sym ⟨sym, prec, assoc, impl⟩
    ({s with ops}, l)

def infixlDecl : TParser σ Binding := withExpected "infixl operator declaration" do
  let kwCol <- kwCol "infixl"
  let i <- intExp let s <- strExp
  match s, i with
  | CS op, CI i =>
    let op := op.trimAscii.toString
    if reservedOp.find? op matches some _
    then error s!"this operator {op} may not be redefined\n"; throwUnexpected
    if let some e <- option? $ ARROW *> withInlineBlock kwCol parseExpr then
      updateInfix op i.toNat .leftAssoc $ η₂ e
      return (s!"({op})", e)
    else
      updateInfix op i.toNat .leftAssoc $ η₂ $ Var s!"{op}"
      return (s!"({op})", CUnit)

  | _, _ => return ("_", CUnit)

def infixrDecl : TParser σ Binding := withExpected "infixr operator declaration" do
  let kwCol <- kwCol "infixr"
  let i <- intExp let s <- strExp
  match s, i with
  | CS op, CI i =>
    let op := op.trimAscii.toString
    if reservedOp.find? op matches some _
    then error s!"this operator {op} may not be redefined\n"; throwUnexpected
    if let some e <- option? $ ARROW *> withInlineBlock kwCol parseExpr then
      updateInfix op i.toNat .rightAssoc $ η₂ e
      return (s!"({op})", e)
    else
      updateInfix op i.toNat .rightAssoc $ η₂ $ Var s!"{op}"
      return (s!"({op})", CUnit)
  | _, _ => return ("_", CUnit)

def prefixDecl : TParser σ Binding := withExpected "prefix operator declaration" do
  let kwCol <- kwCol "prefix"
  let i <- intExp let s <- strExp
  match s, i with
  | CS op , CI i =>
    let op := op.trimAscii.toString
    if reservedOp.find? op |>.isSome
    then error s!"this operator {op} may not be redefined\n" *> throwUnexpected
    ARROW let e <- withInlineBlock kwCol parseExpr
    modify fun (s@{pre,..}, l) =>
      let pre := pre.insert op ⟨op, i.toNat, η₁ e⟩
      ({s with pre}, l)
    return (s!"(ₚ{op})", e)
  | _, _ => return ("_", CUnit)

def postfixDecl : TParser σ Binding := withExpected "postfix operator declaration" do
  let kwCol <- kwCol "postfix"
  let i <- intExp let s <- strExp
  match s, i with
  | CS op , CI i =>
    let op := op.trimAscii.toString
    if reservedOp.find? op |>.isSome
    then error s!"this operator {op} may not be redefined\n" *> throwUnexpected
    ARROW let e <- withInlineBlock kwCol parseExpr
    modify fun (s@{post,..}, l) =>
      let post := post.insert op ⟨op, i.toNat, η₁ e⟩
      ({s with post}, l)
    return (s!"({op})ₚ", e)
  | _, _ => return ("_", CUnit)

/--
> Note that toplevel let has relaxed layout requirement and may not be _syntactically toplevel_
> thus the parser is heavier due to letdecl/letexp backtracking.
> Without suffering toplevel syntactic flexibility we
> provide alternative kw to avoid letdecl/letexp backtracking.
> Besides, using OCaml-style `;;/end` is much welcomed as it does the same thing.

To further address the performance issue above we fence the binding group at letCol.
Toplevel has no aligned bindings (*) and has a subsingleton indent stack `[0]`,
where crossLine may cross freely; the fence requires an inline RHS's continuation
indent pass letCol, so a following col-letCol line (another toplevel decl) is not
greedily eaten as an application argument only to backtrack for lack of an letexp body.

Meanwhile, toplevel letdecls can still be indented and parsed but then it's just
the same old situation where backtracking is unavoidable. There's a reason Haskell
prohibits it (indented toplevel must align), we just don't enforce it.

(*) because of this we permit indent-n form in the middle of a application at toplevel i.e.
```lean
(letdecl)  ...whereas...  (letexp)
let x = f                 let x = f
  a -- correct                 a -- correct
```
-/
def letDeclDispatch : TParser σ $ Array Binding := withExpected "let-declaration" do
  let (letCol, floor) <- kwFloor "def" <|> kwFloor "let"
  let rec? <- test REC
  -- unified letexp and letdecl
  let b <- Array.flatten <$> (withInlineBlock letCol $ sepBy1 AND $ binding floor rec?)

  option? (IN *> parseExpr) >>= fun -- only for REPL, avoids backtracking. not "true" letexp
  | some body => return #[("_", Let b body)]
  | none => do
    -- recursive, binds names only
    let some b' <- option? $ whereBindings (binding · true) | pure b
    return b'.flatten ++ b

def value p := show TParser σ Binding from ("_", ·) <$> p

def externDecl : TParser σ TopDecl := withExpected "extern declaration" do
  EXTERN; let id <- ID let name <- spaces *> strLit
  COLON let sch <- PType.tyScheme
  return .extBind id name sch

def instanceBinder (floorCol : Nat) : TParser σ Binding :=
  fieldBinding floorCol "an instance's method"

open PType in
/-- Reordering methods happens in the typechecker now. -/
def instanceDecl : TParser σ TopDecl := withExpected "instance declaration" do
  INSTANCE; optional COLON
  let (.Forall vars ctxPreds ty) <- tyScheme
  let (cname, args) <-
    match ty.getRightmost with
    | .TApp (.TCon cname) args => pure (cname, args)
    | .TCon cname              => pure (cname, [])
    | _ => error "not a valid class" *> throwUnexpected
  let methods <- first
    [ EQ *> braced (sepBy COMMA (instanceBinder 0))
    , whereBindings instanceBinder ]
  return .instBind {vars, ctxPreds, cname, args, methods}

end Parsing
