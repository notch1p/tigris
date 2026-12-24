import Tigris.typing.ttypes
import Tigris.parsing.types
import Tigris.lexing

/-! We have moved all semantic-related stuffs to the typechecker. The type parser
is now purely syntactic.

AI: an uppercase name is a `TCon`, a lowercase one a `TVar (.named _)`.
Whether they are in scope is checked by the typechecker: type constructors
by kinding (`kindOf`), type variables by the renamer (freshen.lean), redefinitions and
recursive abbreviations by the declaration pass (`inferToplevelC`). Forward references in a
mutual block need nothing here either, since the block is one declaration group.
A record declaration is only marked (`TyDecl.record?`): literals and patterns are resolved
against it by the typechecker.

AI: Previously the parser kept a table of declared types (`PEnv.tys`, forward references in
`undTy`) and threaded the binders in scope (`ParamInfo`) to do those checks itself, and a
table of record fields (`PEnv.recordFields`) to desugar records. -/

namespace Parsing
namespace PType open Parsing Lexing MLType Parser Parser.Char Lexing
variable {σ}

mutual
partial def kindAtom : TParser σ Kind :=
  (kw "Type" $> Kind.type) <|> parenthesized kindArrow

partial def kindArrow : TParser σ Kind := do
  let lhs <- kindAtom
  (ARROW *> kindArrow >>= fun rhs => pure (.karr lhs rhs)) <|> pure lhs
end

/-- Parse a kind expression. -/
@[inline] def parseKind : TParser σ Kind := kindArrow

/-- kind mv, denoted ?k.{n}. it is to be constrained by kind inference. -/
def freshKV : TParser σ Kind := do
  let n <- modifyGet fun (pe@{nxtK,..}, s) => (nxtK, ({pe with nxtK := nxtK + 1}, s))
  return .kvar n

/-- OCaml style 'a 'b ... Note that these w/o a forall are just mvs.
see also freshen.lean. -/
def binderID : TParser σ String := PRIMED <|> ID

def parseKV : TParser σ (String × Kind) := binderID >>= fun id => (id, ·) <$> freshKV

def parseParam : TParser σ (String × Kind) := parseKV <? parenthesized do
  let id <- binderID
  if <- test COLON then
    spaces
    let k <- parseKind
    pure (id, k)
  else (id, ·) <$> freshKV

/-- binders of a declaration or a `forall`, with their kinds (a kind mv when unannotated). -/
def parseParams : TParser σ (Array (String × Kind)) := do
  let ps <- takeMany parseParam
  if ps.hasDuplicates Prod.fst then
    error "duplicate type parameter name\n"
    throwUnexpected
  if ps.any (String.isUpperInit ∘ Prod.fst) then
    error "bound type constructors/variables must begin with lowercase letter\n"
    throwUnexpected
  return ps

def binders (ps : Array (String × Kind)) : List TV :=
  ps.foldr (.cons ∘ .named ∘ Prod.fst) []
def declParams (ps : Array (String × Kind)) : Array (TV × Kind) :=
  ps.map fun (n, k) => (.named n, k)
attribute [always_inline] binders declParams

mutual

partial def tyCtor : TParser σ MLType := ((TVar ∘ .named) <$> PRIMED) <|> do
  let id <- ID
  return if id.isUpperInit then TCon id else TVar (.named id)

partial def tyApps : TParser σ MLType := withExpected "type term" do
  let hd <- tyAtom
  match hd with
  | .TCon _ | .TVar _ => .mkApp hd <$> Array.toList <$> takeMany tyAtom -- btype
  | _ => return hd

partial def tyProd : TParser σ MLType := do
  let t₁ <- tyApps
  let tn <- takeMany (ws (char '×' <|> char '*') *> tyApps)
  return (t₁ :: tn.toList).foldr1 TProd (List.cons_ne_nil _ _)

partial def tyArrow : TParser σ MLType := do
  let lhs <- tyProd
  (ARROW *> tyArrow >>= pure ∘ TArr lhs) <|> pure lhs

/-- Currently only the outermost tyforall can have predicates. -/
partial def tyForallN : TParser σ MLType :=
  (optionD ((FORALL <|> FORALL') *> parseParams) #[]) >>= fun ps =>
    if ps.isEmpty then tyCtor <|> parenthesized tyArrow
    else do
      COMMA
      .TSch <$> .Forall (binders ps) [] <$> tyArrow

partial def tyAtom : TParser σ MLType := tyForallN
end

def tyEmpty : TParser σ TyDecl := do
  TYPE let tycon <- ID let ps <- parseParams;
  return {tycon, param := declParams ps, ctors := #[]}

@[inline, always_inline]
def tyExp : TParser σ MLType := tyArrow

def tyPred : TParser σ Pred := do
  let ty <- tyArrow
  match ty with
  | .TApp (.TCon s) l => return ⟨s, l⟩
  | .TCon s           => return ⟨s, []⟩
  | _ => error s!"not a valid predicate" *> throwUnexpected
@[inline] def tyPreds : TParser σ (Array Pred) := sbrack $ sepBy1 COMMA tyPred

def tyForall : TParser σ MLType := do
  let ps <- optionD ((FORALL <|> FORALL') *> parseParams) #[]
  let pred <- optionD tyPreds #[] <&> Array.toList
  if ps.isEmpty && pred.isEmpty then tyArrow
  else
    COMMA
    .TSch <$> .Forall (binders ps) pred <$> tyArrow

/-- field decl allows new operators. -/
def tyField (cls? : Bool) : TParser σ (Symbol × MLType) := do
  let id <- fieldName; COLON; let ty <- tyForall
  if cls? && !startsLikeId id then updateIfKnownD id (.Var id)
  return (id, ty)

def tyScheme : TParser σ Scheme := do
  let ps <- optionD ((FORALL <|> FORALL') *> parseParams) #[]
  let pred <- optionD tyPreds #[] <&> Array.toList
  if !ps.isEmpty || !pred.isEmpty then COMMA
  .Forall (binders ps) pred <$> tyExp

def tyRecord (tycon : String) (ps : Array (String × Kind)) (offside? : Bool) (cls? : Bool)
  : TParser σ TyDecl := withExpected "structure declaration" do
  let fields <-
    if offside? then alignedBindings (tyField cls?)
    else sepBy COMMA (tyField cls?)
  let (fids, tys) := fields.unzip
  if fids.hasDuplicates id then
    error "duplicated fields not allowed in structure definition\n"
    throwUnexpected
  return  { tycon
          , param := declParams ps
          , ctors := #[(tycon, fields.toList, tys.size)]
          , record? := true }

def tyDecl : TParser σ TyDecl := withExpected "type declaration" do
  let cls? <- TYPE?
  let tycon <- ID
  if tycon.isUpperInit then
    let ps <- parseParams;
    first
      [ EQ *> do
          if <- test (kwOpExact "{") then
            let tydecl <- tyRecord tycon ps false cls? <* kwOpExact "}"
            return {tydecl with cls?}
          else
            let hd <- (optional BAR *> ctor)
            let tl <- takeMany (BAR *> ctor)
            return {tycon, param := declParams ps, ctors := #[hd] ++ tl, cls?}
      , WHERE *> tyRecord tycon ps true cls? <&> ({· with cls? : TyDecl})
      , pure {tycon, param := declParams ps, ctors := {}} ]

  else
    error "type constructor must begin with an uppercase letter\n"
    throwUnexpected
where
  ctor : TParser σ (Symbol × List (Symbol × MLType) × Nat) := do
    -- allows new operators. Same as let.
    if let some (l, op, r) <- option? infixCtor then
      markCtorOp op
      return (op, [(s!"{op}_0", l), (s!"{op}_1", r)], 2)
    let (isOp, cname) <- ((true, ·) <$> opToken) <|> ((false, ·) <$> ID)
    if isOp then markCtorOp cname
    if isOp || cname.isUpperInit then
      -- atype
      let args <- takeMany (parenthesized tyForall <|> tyAtom)
      let (namedArgs, _) := args.foldr (fun s (a, i) => ((s!"{cname}_{i}", s) :: a, i + 1)) ([], 0)
      return (cname, namedArgs, args.size)
    else
      error "value constructor must begin with an uppercase letter\n"
      throwUnexpected
  /-- `t₁ op t₂` -/
  infixCtor : TParser σ (MLType × Symbol × MLType) := do
    let l <- tyApps
    let op <- hspaces *> potentialOp
    if startsLikeId op || (reservedOp.find? op).isSome || op ∈ ["=", ":="] then throwUnexpected
    return (l, op, <- tyApps)

/-- recursive abbreviations are rejected by the declaration pass. -/
def tySyn : TParser σ TyDecl := withExpected "type abbreviation" do
  ABBREV
  let tycon <- ID
  if tycon.isUpperInit then
    let ps <- parseParams; EQ
    let rhs <- tyExp
    return { tycon, param := declParams ps, ctors := #[], rhs := some rhs }
  else
    error "type constructor must begin with an uppercase letter\n"
    throwUnexpected

end PType

end Parsing
