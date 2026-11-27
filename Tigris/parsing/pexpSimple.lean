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
@[inline] def funBinder : TParser σ Pattern := withExpected "binder" $ spaces *> first'
  #[ patRecordTyped
   , patRecord
   , PConst <$> PInt <$> intLit
   , PConst <$> PStr <$> strLit
   , parenthesized patProd
   , parenthesized parsePattern]
  -- simpErrorCombine
in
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

def reorderRecord (ctor : Symbol) (fs : Array $ String × Expr)
  : TParser σ Expr := do
  let ({recordFields,..}, _) <- get
  let some order := recordFields.get? ctor | error s!"unknown record {ctor}\n"; throwUnexpected
  let mut mp : Std.HashMap String Expr := ∅
  for (f, e) in fs do
    if f ∈ mp then
      error s!"duplicate fields '{f}' for record {ctor} literal\n"
      throwUnexpected
    mp := mp.insert f e
  if order.any (not ∘ mp.contains) || mp.size != order.size then
    error s!"record literal does not match field set of {ctor}\n"
    throwUnexpected
  return order.foldl (App · $ mp.get! ·) (.Var ctor)

def resolveBareRecord (fs : Array $ String × Expr) : TParser σ Expr := do
  let ({recordFields,..}, _) <- get
  let fids := fs.map Prod.fst
  let set : Std.HashSet String := fids.foldl .insert ∅
  letI cand := Std.HashMap.toList <| recordFields.filter fun _ order =>
    order.size == fids.size && order.all set.contains
  match cand with
  | [(ty, _)] => reorderRecord ty fs
  | [] => error "no record type matches the given field set\n" *> throwUnexpected
  | %[(ty, _) | _] => warn
    s!"ambiguous record literal (using default '{ty}'), consider adding type ascription;\n\
       as we currently do not have type-directed parsing.\n\
       candidates are {cand}\n" *> reorderRecord ty fs

mutual
partial def parseExpr : TParser σ Expr := withExpected "term" parsePratt

partial def atom : TParser σ Expr := withExpected "atom" spaces *>
  first' #[ recordExpTyped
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
    | 1 => Ascribe (transShorthand es[0]) <$> PType.tyForall false ∅
    | _ => error "type ascription applies to a single expression" *> throwUnexpected
  | false =>
    match h : es.size with
    | 0     => pure CUnit
    | 1     => pure $ transShorthand es[0]
    | n@(_ + 2) => pure $ transShorthand $ es[0:n - 1].foldr Prod' es.back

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

partial def parsePratt (minPrec := 0) : TParser σ Expr := loop =<< appAtom where
  loop lhs := do
    let some {prec, assoc, impl, ..} <- takeInfixOp? minPrec
      | return lhs
    let nextMin := if assoc matches .leftAssoc then prec + 1 else prec
    loop =<< impl lhs <$> parsePratt nextMin

partial def atomPrefix (minPrec := 0) : TParser σ Expr := do
  let some {impl, prec,..} <- takePrefixOp? minPrec | bareAtom
  impl <$> parsePratt prec

partial def primaryAtom (minPrec := 0) : TParser σ Expr := loop =<< atomPrefix where
  loop lhs := do
    let some {impl,..} <- takePostfixOp? minPrec | return lhs
    loop $ impl lhs

partial def matchDiscr  : TParser σ $ (Array Pattern × Option Expr) × Expr := do
  let p <- (·, ·) <$> sepBy1 COMMA parsePattern <*> (option? $ WHERE *> parseExpr)
  ARROW let body <- parseExpr     return (p, body)
partial def matchExp    : TParser σ Expr := do
  let m <- kwCol "match" let e <- sepBy1 COMMA parseExpr; WITH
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

partial def let1 (letCol : Nat) : TParser σ (Symbol × Expr) := do
  let id <- ID; let pre <- takeMany funBinderID
  let ann? <- option? (COLON *> PType.tyForall false ∅)
  match <- test (lookAhead BAR) with
  | true =>
    let br <- barBranches matchDiscr letCol
    let core := transMatch pre $ pointedExp br
    let rhs := match ann? with | some ty => Expr.Ascribe core ty
                               | none => core
    return Prod.mk id rhs
  | false =>
    let e₁ <- eqRhs letCol
    let core := transMatch pre e₁
    let rhs := match ann? with | some ty => .Ascribe core ty | none => core
    return Prod.mk id rhs

partial def letrec1 (letCol : Nat) : TParser σ (Symbol × Expr) := do
  let id <- ID; let pre <- takeMany funBinderID
  let ann? <- option? (COLON *> PType.tyForall false ∅)
  match <- test (lookAhead BAR) with
  | true =>
    let br <- barBranches matchDiscr letCol
    let core := Fix $ Fun id $ transMatch pre $ pointedExp br
    let rhs := match ann? with | some ty => .Ascribe core ty | none => core
    return Prod.mk id rhs
  | false =>
    let e₁ <- eqRhs letCol
    if pre.isEmpty && !e₁ matches Fun .. then
      warn s!"Use let instead of letrec for nonrecursive definition of '{id}'\n"
      let core := transMatch pre e₁
      let rhs := match ann? with | some ty => .Ascribe core ty | none => core
      return Prod.mk id rhs
    else
      let core := Fix $ Fun id $ transMatch pre e₁
      let rhs := match ann? with | some ty => .Ascribe core ty | none => core
      return Prod.mk id rhs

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
  let letCol <- kwCol "let"
  match <- test REC with
  | false =>
    match <- option? funBinder with
    | some pat =>
      EQ let e₁ <- withInlineBlock letCol parseExpr
      let e₂ <- letBodyOrIn letCol block?
      return Match #[e₁] #[(#[pat], e₂)]
    | none =>
      let grp <- alignedBindings (let1 letCol)
      let e₂ <- letBodyOrIn letCol block?
      return Let grp e₂
  | true =>
    match <- option? funBinder with
    | some pat =>
      EQ let e₁ <- withInlineBlock letCol parseExpr
      let e₂ <- letBodyOrIn letCol block?
      warn "found non-variable pattern on the left hand side,\nThis expression will be treated as a letexp\n"
      return Match #[e₁] #[(#[pat], e₂)]
    | none =>
      --let grp <- sepBy1 AND letrec1
      let grp <- alignedBindings (letrec1 letCol)
      let e₂ <- letBodyOrIn letCol block?
      return Let grp e₂
partial def fixpointExp : TParser σ Expr := do
  REC;
  match <-option? parseExpr with
  | some e =>                     return Fixcomb e
  | none   =>                     return Var "rec"

partial def funDispatch : TParser σ Expr := do
  let f <- kwCol "fun"
  match <- test (lookAhead BAR) with
  | true => let args <- barBranches matchDiscr f; return pointedExp args
  | false =>
    let pat <- takeMany1 funBinderID; ARROW let e <- parseExpr
    return transMatch pat e

partial def condExp     : TParser σ Expr := do
  IF   let c <- parseExpr
  THEN let e₁ <- parseExpr
  ELSE let e₂ <- parseExpr        return Cond c e₁ e₂

partial def recordExp   : TParser σ Expr := withExpected "record literal" $
  transShorthand <$> (resolveBareRecord =<< braced do sepBy COMMA do
    let f <- ID; EQ; let e <- parseExpr; return (f, e))

partial def recordExpTyped : TParser σ Expr := parenthesized do withExpected "record literal" do
  let fs <- braced $ sepBy COMMA $ ID >>= fun f =>
    option? (EQ *> parseExpr) <&> fun
                                  | some e  => (f, e)
                                  | _       => (f, Var f)
  COLON
  match <- PType.tyExp with
  | ty@(.TCon s) | ty@(.TApp (.TCon s) _) =>
    Ascribe (ty := ty) <$> reorderRecord s fs
  | ty => .Ascribe (ty := ty) <$> resolveBareRecord fs

end
end Parsing
