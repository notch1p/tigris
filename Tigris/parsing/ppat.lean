import Tigris.utils
import Tigris.typing.ttypes
import Tigris.parsing.ptype
open Expr Lexing Parser Parser.Char Pattern

namespace Parsing

@[inline] def mkPRecord (tycon : Option String) (fs : Array $ String × Pattern) : Pattern :=
  let (fields, pats) := fs.unzip
  .PRecord tycon fields pats

variable {σ}

def opCtorPat : TParser σ Pattern := do
  let some c <- ctorOp? =<< opToken | throwUnexpected
  return PCtor c #[]

mutual
partial def patAtom : TParser σ Pattern := ws $ first' $
  #[ patRecordTyped
   , patRecord
   , opCtorPat
   , parenthesized patProd
   , UNDERSCORE $> PWild
   , intLit <&> (PConst ∘ .PInt)
   , (string "true") $> (PConst $ .PBool true)
   , (string "false") $> (PConst $ .PBool false)
   , strLit <&> (PConst ∘ .PStr)
   , ID <&> fun id =>
      if id.isUpperInit then PCtor id #[]
      else PVar id
   ]

partial def patProd : TParser σ Pattern := do
  let es <- sepBy COMMA parsePattern
  return match h : es.size with
         | 0 => PConst .PUnit
         | 1 => es[0]
         | _ + 2 => es[0:es.size - 1].foldr PProd' es[es.size - 1]

partial def patRecord : TParser σ Pattern :=
  mkPRecord none <$> (braced $ sepBy COMMA $ fieldName >>= fun f =>
    option? (EQ *> parsePattern) <&>
      fun
      | none => (f, PVar f)
      | some e => (f, e))

partial def patRecordTyped : TParser σ Pattern := do
  let ps <- braced $ sepBy COMMA $ fieldName >>= fun f =>
    option? (EQ *> parsePattern) <&>
      fun
      | some e => (f, e)
      | none   => (f, PVar f)
  COLON
  match <- PType.tyCtor with
  | .TCon s | .TApp (.TCon s) _ => return mkPRecord (some s) ps
  | _ => return mkPRecord none ps
partial def patApp : TParser σ Pattern := do
  let hd <- patPrimary
  match hd with
  | PCtor n #[] =>
    PCtor n <$> takeMany patPrimary
  | _ => return hd

partial def patAppBare : TParser σ Pattern := do
  let hd <- patAtom
  match hd with
  | PCtor n #[] =>
    PCtor n <$> takeMany patAtom
  | _ => return hd

partial def patPrefix (minPrec := 0) : TParser σ Pattern := do
  let some {impl, prec, ..} <- takePrefixOp? minPrec | patAppBare
  let expr :=  η₂' $ impl $ Var "·"
  match expr with
  | Var ctor => (PCtor ctor ∘ Array.singleton) <$> parsePattern prec
  | _ =>
    error s!"{repr expr} does not reduce to a (applicable) pattern\n"
    throwUnexpected

partial def patPrimary (minPrec := 0) : TParser σ Pattern := loop =<< patPrefix where
  loop lhs := do
    let some {impl, ..} <- takePostfixOp? minPrec | return lhs
    let expr := η₂' $ impl $ Var "·"
    match expr with
    | Var ctor => loop (PCtor ctor #[lhs])
    | _ =>
      error s!"{repr expr} does not reduce to a (applicable) pattern\n"
      throwUnexpected

partial def parsePattern (minPrec : Nat := 0) : TParser σ Pattern := withExpected "pattern" $ loop =<< patApp where
  loop lhs := do
    let pos <- getPosition
    let some {assoc, prec, impl, ..} <- takeInfixOp? minPrec true
      | return lhs
    let nextMin := if assoc matches .leftAssoc then prec + 1 else prec
    let expr := η₂' $ impl (Var "·") (Var "·")
    match expr, lhs with
    | Var "·", PCtor ctor args =>
      let rhs <- parsePattern nextMin
      loop (PCtor ctor $ args.push rhs)
    | Var ctor, lhs =>
      -- capitalized, or explicitly declared ctor op). otherwise backtrack and ends it.
      let ({ctorOps, ..}, _) <- get
      if ctor.isUpperInit || ctorOps.contains ctor then
        let rhs <- parsePattern nextMin
        loop (PCtor ctor #[lhs, rhs])
      else setPosition pos *> return lhs
    | CUnit, lhs => setPosition pos *> return lhs
    | _, _ =>
      error s!"{repr expr} or {lhs} does not reduce to a (applicable) pattern\n"
      throwUnexpected
end
end Parsing
