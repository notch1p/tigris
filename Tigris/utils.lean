import Tigris.lexing
import PP.dependentPP

open Expr Lexing Parser Parser.Char

def List.rmDup [BEq α] [Hashable α] (l : List α) : List α :=
  let s : Std.HashSet α := ∅
  let rec go s
    | [] => []
    | x :: xs => if x ∈ s then go s xs else x :: go (insert x s) xs
  go s l

def List.appendMap (f : α -> β) : List α -> List β -> List β
  | [], ys => ys
  | x :: xs, ys => f x :: appendMap f xs ys

def Array.hasDuplicates
  [BEq β] [Hashable β] (l : Array α) (f : α -> β) : Bool :=
  go 0 (∅ : Std.HashSet β) where
  go i acc :=
    if h : i < l.size then
      let x := f l[i]
      if x ∈ acc then true
      else go i.succ (acc.insert x)
    else false

def Array.foldlM2 [Monad m] (f : γ -> α -> β -> m γ) (init : γ) (xs : Array α) (ys : Array β) : m γ :=
  let minSz := Nat.min xs.size ys.size
  have ⟨h₁, h₂⟩ : minSz <= xs.size ∧ minSz <= ys.size :=
    ⟨Nat.min_le_left .., Nat.min_le_right ..⟩
  let rec go init i (h : i <= minSz) :=
    match h' : i with
    | 0 => return init
    | n + 1 =>
      (go · n $ by omega) =<< f init xs[minSz - i] ys[minSz - i]
  go init minSz Nat.le.refl

/-
  map 2 arrays with `f` then append them, in one go.
  `seq2 f as bs` is `map f as ++ map f bs`, but faster.
-/
def Array.seq2 (f : α -> β) (as bs : Array α) : Array β :=
  let ass := as.size
  let bss := bs.size
  ass + bss |>.fold (init := #[]) fun i h a =>
    if h' : i < ass then
      a.push $ f as[i]
    else
      a.push $ f bs[i - ass]

/-
  fold 2 arrays one-by-one with `f`, in one go.
  `seq2fold f z as bs` is `foldl f z (as ++ bs) `.
-/
def Array.seq2fold (f : β -> α -> β) (init : β) (xs ys : Array α) : β :=
  let xss := xs.size
  let yss := ys.size
  xss + yss |>.fold (init := init) fun i h a =>
    if h' : i < xss then f a xs[i]
    else f a ys[i - xss]

/-
  fold `xs` `ys` one-by-one, in parallel with another `zs` with `f`, in one go.
-/
def Array.seq2fold2 (f : β -> α -> γ -> β) (init : β)
  (xs : Array α) (ys : Subarray α) (zs : Array γ) : β :=
  let xss := xs.size; let yss := ys.size
  let minsz := min (xss + yss) zs.size
  minsz |>.fold (init := init) fun i h a =>
    if h' : i < xss then f a xs[i] zs[i]
    else f a ys[i - xss] zs[i]

def Array.foldr2 (f: α -> β -> γ -> γ) (init : γ) (xs : Array α) (ys : Array β) : γ :=
  let minSz := Nat.min xs.size ys.size
  have ⟨h₁, h₂⟩ : minSz <= xs.size ∧ minSz <= ys.size :=
    ⟨Nat.min_le_left .., Nat.min_le_right ..⟩
  minSz.foldRev (fun i h a => f xs[i] ys[i] a) init

def Array.foldl2 (f : γ -> α -> β -> γ) (init : γ) (xs : Array α) (ys : Array β) : γ :=
  let minSz := Nat.min xs.size ys.size
  have ⟨h₁, h₂⟩ : minSz <= xs.size ∧ minSz <= ys.size :=
    ⟨Nat.min_le_left .., Nat.min_le_right ..⟩
  let rec go init i (h : i <= minSz) :=
    match h' : i with
    | 0 => init
    | n + 1 =>
      go (f init xs[minSz - i] ys[minSz - i]) n $ by omega
  go init minSz Nat.le.refl

def List.mapReduce! [Inhabited β] (mapf : α -> β) (f : β -> β -> β) (xs : List α) : β :=
  match xs with
  | [] => panic! "empty list"
  | x :: xs => xs.foldl (flip $ flip f ∘ mapf) (mapf x)

def List.foldr1 (f : α -> α -> α) (xs : List α) (h : xs ≠ []) : α :=
  match xs with
  | [x] => x
  | x :: y :: xs => f x (foldr1 f (y :: xs) $ List.cons_ne_nil y xs)
def List.foldl1 (f : α -> α -> α) (xs : List α) (h : xs ≠ []) : α :=
  match xs with
  | [x] => x
  | x :: y :: xs => foldl1 f (f x y :: xs) (List.cons_ne_nil (f x y) xs)

def List.foldl2 (f : γ -> α -> β -> γ) (init : γ) : List α -> List β -> γ
  | x :: xs, y :: ys => foldl2 f (f init x y) xs ys
  | _, _ => init

def List.all2 (pred : α -> β -> Bool) : List α -> List β -> Bool
  | [], [] => true
  | a :: as, b :: bs =>
    if pred a b then as.all2 pred bs else false
  | _, _ => false

def List.seq2map (f : α -> β) : List α -> List α -> List β
  | [], bs => bs.map f
  | a :: as, bs => f a :: seq2map f as bs

def List.foldlM2 [Monad m] (f : γ -> α -> β -> m γ) (init : γ)
  : (xs : List α) -> (ys : List β) -> m γ
  | x :: xs, y :: ys => (f init x y) >>= (foldlM2 f · xs ys)
  | _, _ => return init
def List.foldr2 (f : α -> β -> γ -> γ) (init : γ) : List α -> List β -> γ
  | x :: xs, y :: ys => f x y (foldr2 f init xs ys)
  | _, _ => init

def Std.TreeSet.find? (ts : Std.TreeSet α cmp) (f : α -> Bool) : Option α := do
  for t in ts do
    if f t then return t
  none

section
variable {ε σ τ m α}
         [Parser.Stream σ τ]
         [Parser.Error ε σ τ]
         [Monad m]
/--
  `chainl1 p op` parses *one* or more occurrences of `p`, separated by `op`. Returns
  a value obtained by a **left** associative application of all functions returned by `op` to the
  values returned by `p`.
  - if there is exactly one occurrence of `p`, `p` itself is returned touched.
-/
partial def chainl1
  (p : ParserT ε σ τ m α)
  (op : ParserT ε σ τ m (α -> α -> α)) : ParserT ε σ τ m α := do
  let x <- p; rest x where
  rest x :=
    (do let f <- op; let y <- p; rest (f x y)) <|> pure x

partial def chainr1
  (p : ParserT ε σ τ m α)
  (op : ParserT ε σ τ m (α -> α -> α)) : ParserT ε σ τ m α := do
  let x <- p; rest x where
  rest x :=
    (do let f <- op; chainr1 p op <&> f x) <|> pure x
/- like `test`, but non-consuming -/
def test' (p : ParserT ε σ τ m α) : ParserT ε σ τ m Bool :=
  try lookAhead p $> true
  catch _ => return false

@[inline] def η₂ s := fun e₁ e₂ => App (App s e₁) e₂

@[inline] def η₁ s := fun e => App s e

@[inline] def η₂'
  | App s _ => η₂' s
  | Fun _ e => η₂' e
  | e => e

@[inline] def infixOp (op : Symbol) (e : α -> α -> α) : TParser σ $ α -> α -> α :=
  (kw op) *> pure e

@[inline] def link s := η₂ $ Var s

open Associativity in def opTablePrim : List (Symbol × BinaryEntry) :=
  [ (DOL , ⟨DOL, 1  , rightAssoc , App⟩)
  , (ATT , ⟨ATT, 1  , rightAssoc , App⟩)
  , ("=" , ⟨"=", 50 , leftAssoc  , link "eq"⟩)
  , (ADD , ⟨ADD, 65 , leftAssoc  , link "add"⟩)
  , (SUB , ⟨SUB, 65 , leftAssoc  , link "sub"⟩)
  , (MUL , ⟨MUL, 70 , leftAssoc  , link "mul"⟩)
  , (DIV , ⟨DIV, 70 , leftAssoc  , link "div"⟩)]

def opTable : BinaryTable := .ofList opTablePrim
def initState : PEnv := {ops := opTable}

namespace Parser.Error
def Simple.flatten
  [Parser.Stream σ τ]
  : Simple σ τ -> Stream.Position σ × Option τ × Array (Stream.Position σ × String)
  | .unexpected pos tok? => (pos, tok?, #[])
  | .addMessage e pos msg =>
    let (p, t, ms) := Simple.flatten e
    (p, t, ms.push (pos, msg))

def Simple.rebuild
  [Parser.Stream σ τ]
  (failPos : Stream.Position σ) (found? : Option τ) (msgs : Array (Stream.Position σ × String)) : Simple σ τ :=
  let base := Simple.unexpected failPos found?
  msgs.foldl (init := base) (fun acc (pos, m) => Simple.addMessage acc pos m)
end Parser.Error
section open Error
private def dedupMsgsAt
  (pos : Stream.Position String.Slice)
  (msgs : Array (Stream.Position String.Slice × String))
  : Array (Stream.Position String.Slice × String) :=
  let seen : Std.HashSet String := ∅
  (·.1) <| msgs.foldl (init := (#[], seen)) fun (out, seen) (p, m) =>
    if p == pos then
      if let (true, seen) := seen.containsThenInsert m then
        (out.push (p, m), seen)
      else (out, seen)
    else (out, seen)
def simpErrorCombine (e₁ : Simple String.Slice Char) (e₂ : Simple String.Slice Char) : Simple String.Slice Char :=
  let (p₁, f₁, m₁) := e₁.flatten
  let (p₂, f₂, m₂) := e₂.flatten
  if p₁ < p₂ then e₂ else if p₂ < p₁ then e₁ else
    let found := f₁ <|> f₂
    let merged := dedupMsgsAt p₁ (m₁ ++ m₂)
    Simple.rebuild p₁ found merged
end

def withExpected (msg : String) (p : ParserT ε σ τ m α) : ParserT ε σ τ m α := do
  try p catch e => throwErrorWithMessage e s!"expected {msg}"

def first'
  (ps : Array $ ParserT ε σ τ m α)
  (combine : ε → ε → ε := fun _ => id)
  : ParserT ε σ τ m α := do
  let rec go n (h : n <= ps.size) e s :=
    match _ : n with
    | 0 => return .error s e
    | m + 1 =>
      let pss := ps.size
      have : m <= pss := Nat.le_trans (Nat.le_succ _) h
      let savePos := Stream.getPosition s
      ps[pss - m.succ] s >>= fun
      | .ok s v => return .ok s v
      | .error s f =>
        go m this (combine e f) (Stream.setPosition s savePos)
  go ps.size Nat.le.refl (Error.unexpected (<- getPosition) none)

def treeParse
  (p : α -> ParserT ε σ τ m α)
  (root : Std.DTreeMap.Internal.Impl α (λ _ => β))
  (combine : ε -> ε -> ε := fun _ => id)
  : ParserT ε σ τ m (α × β) := getPosition >>= (go root $ Error.unexpected · none) where
  go rt (e : ε) s := do
    match rt with
    | .leaf => return .error s e
    | .inner _ k v l r =>
      match <- go l e s with
      | .ok s res => return .ok s res
      | .error s f =>
        let savePos := Stream.getPosition s
        match <- p k s with
        | .ok s res => return .ok s (res, v)
        | .error s f' =>
          go r (combine f f') (Stream.setPosition s savePos)

end

def Array.mapReduce! [Inhabited β] (mapf : α -> β) (f : β -> β -> β) (xs : Array α) : β :=
  if h : xs.size > 0 then
    xs[1:].foldl (flip $ flip f ∘ mapf) (mapf xs[0])
  else panic! "empty array"

def Array.mapReduce (mapf : α -> β) (f : β -> β -> β) (xs : Array α) (h : xs.size > 0) : β :=
  xs[1:].foldl (flip $ flip f ∘ mapf) (mapf xs[0])

def Array.foldl1 [Inhabited α] (f : α -> α -> α) (arr : Array α) : α :=
  let mf mx y := some $ match mx with | none => y | some x => f x y
  arr.foldl mf none |>.get!

def Array.map2 := @Array.zipWith

def Array.foldl1D (f : α -> α -> α) (arr : Array α) (dflt : α) : α :=
  let mf mx y := some $ match mx with | none => y | some x => f x y
  arr.foldl mf none |>.getD dflt

def Std.Format.joinSep' [Std.ToFormat α] (arr : Array α) (sep : Format)
  : Format :=
  if h : arr.size = 0 then nil
  else arr.toSubarray 1 |>.foldl (· ++ sep ++ format ·) (format arr[0])

def Array.foldr1 [Inhabited α] (f : α -> α -> α) (arr : Array α) : α :=
  let mf x my := some $ match my with | none => x | some y => f x y
  arr.foldr mf none |>.get!

def isNotOpInit
  | '_' | ',' | '(' | ')' | ' ' | '·'
  | '{' | '}' | '[' | ']' => false
  | c => not $ c.isDigit || c >= '\t' && c <= '\r'

def isNotOpInit'
  | '_' | ',' | '(' | ')' | ' ' | '=' | '·'
  | '{' | '}' | '[' | ']' => false
  | c => not $ c.isDigit || c >= '\t' && c <= '\r'

def isNotOpCand
  | '_' | ',' | '(' | ')' | ' ' | '·'
  | '{' | '}' | '[' | ']' => false
  | c => not $ c >= '\t' && c <= '\r'

def potentialOp' : TParser σ String := do
  let hd <- tokenFilter isNotOpInit'
  let tl <- takeMany $ tokenFilter isNotOpCand
  return tl.foldl String.push hd.toString

def potentialOp : TParser σ String := do
  let hd <- tokenFilter isNotOpInit
  let tl <- takeMany $ tokenFilter isNotOpCand
  return tl.foldl String.push hd.toString
infixl:40 " <? " => flip (· <|> ·)

def takeInfixOp? (minPrec : Nat) (inPattern := false) : TParser σ $ Option BinaryEntry := pure none <? do
  let tokSpan <- spaces *> lookAhead potentialOp
  let ({ops,..}, _) <- get
  match ops.matchPrefix tokSpan 0 with
  | none => throwUnexpected
  | some entry@{sym,prec,..} =>
    if prec < minPrec then throwUnexpectedWithMessage none "prec too low"
    if inPattern && sym == "=" then throwUnexpected
    if let some revop := reservedOp.matchPrefix tokSpan 0
    then
      if sym.length > revop.length then string sym $> some entry
      else throwUnexpectedWithMessage none "reserved"
    else string sym $> some entry

def takePrefixOp? (minPrec : Nat) : TParser σ $ Option UnaryEntry := pure none <? do
  let tokSpan <- spaces *> lookAhead potentialOp
  let ({pre,..}, _) <- get
  match pre.matchPrefix tokSpan 0 with
  | none => throwUnexpected
  | some entry@{sym,prec,..} =>
    if prec < minPrec then throwUnexpectedWithMessage none "prec too low"
    if let some revop := reservedOp.matchPrefix tokSpan 0
    then
      if sym.length > revop.length then
        string sym $> some entry
      else throwUnexpectedWithMessage none "reserved"
    else string sym $> some entry

def takePostfixOp? (minPrec : Nat) : TParser σ $ Option UnaryEntry := pure none <? do
  let tokSpan <- spaces *> lookAhead potentialOp
  let ({post,..}, _) <- get
  match post.matchPrefix tokSpan 0 with
  | none => throwUnexpected
  | some entry@{sym,prec,..} =>
    if prec < minPrec then throwUnexpectedWithMessage none "prec too low"
    if let some revop := reservedOp.matchPrefix tokSpan 0
    then
      if sym.length > revop.length then
        string sym $> some entry
      else throwUnexpectedWithMessage none "reserved"
    else string sym $> some entry

/-! Operator names `(op)`. may appear in binding/method decl/record literal/ctor def/exp/pat -/

@[inline] def startsLikeId (s : String) : Bool :=
  let c := s.front; c.isAlpha || c == '_' || c == '·' || c.isGreek || c.isSubscript

/-- `(op)`: an operator token in parentheses (not an identifier: `(x)` is no operator) -/
def opToken : TParser σ Symbol := parenthesized do
  let op <- spaces *> potentialOp <* spaces
  if startsLikeId op then throwUnexpected
  return op

def fieldName : TParser σ Symbol := opToken <|> ID

def updateIfKnownD (sym : Symbol) (impl : Expr)
  : TParser σ Unit :=
  modify fun (s@{ops, ..}, l) =>
    if let some {prec, assoc, ..} := ops.find? sym
    then ({s with ops := ops.insert sym ⟨sym, prec, assoc, η₂ impl⟩}, l)
    else
      let l := l ++ Logging.warn "No prior infix declaration found, using prec 50, leftAssoc.\n"
      ({s with ops := ops.insert sym ⟨sym, 50, Associativity.leftAssoc, η₂ impl⟩}, l)

def markCtorOp (op : Symbol) : TParser σ Unit := do
  updateIfKnownD op (Var op)
  modify fun (s@{ctorOps, ..}, l) => ({s with ctorOps := ctorOps.insert op}, l)

def ctorOp? (op : Symbol) : TParser σ (Option Symbol) := do
  let ({ops, ctorOps, ..}, _) <- get
  if ctorOps.contains op then return some op
  match ops.find? op with
  | some {impl, ..} =>
    match η₂' (impl (Var "·") (Var "·")) with
    | Var c => if c.isUpperInit then return some c
               else return none
    | _ => return none
  | none => return none

def hole i := s!"?x{Nat.toSubscriptString i}"

--instance prodSizeOf [SizeOf α] [SizeOf β] : SizeOf $ α × β where
--  sizeOf p := sizeOf p.fst + sizeOf p.snd + 1
--
--theorem prod_fst_lt_self [SizeOf α] [SizeOf β] (p : α × β) : sizeOf p.1 < sizeOf p := by
--  simp+arith[sizeOf]
--
--theorem prod_snd_lt_self [SizeOf α] [SizeOf β] (p : α × β) : sizeOf p.2 < sizeOf p := by
--  simp+arith[sizeOf]
section
local infixr:80 " <> " => Nat.lt_trans
open ST in
def transformPrim (e : Expr) : ST σ (Expr × Nat) := do
  let cnt : Ref σ Nat <- mkRef 0
  let rec go : Expr -> ST σ Expr
    | Var "_" | Var "·" =>
      cnt.modifyGet fun cnt => ((Var $ hole cnt), cnt + 1)
    | App f a =>
      App <$> go f <*> go a
    | Prod' l r => Prod' <$> go l <*> go r
    | Fun x e => Fun x <$> go e
    | FunAnn x t e => FunAnn x t <$> go e
    | Fix e => Fix <$> go e
    | Fixcomb e => Fixcomb <$> go e
    | Cond c t e => Cond <$> go c <*> go t <*> go e
    | Match e discr =>
      Match <$> e.mapM go <*> discr.attach.mapM fun ⟨pe, mem⟩ =>
        match h' : pe with
        | (ps, pexpr) => (ps, ·) <$> (
          have := h' ▸ prod_sizeOf_lt_snd ps pexpr;
          have := Array.sizeOf_lt_of_mem (h' ▸ mem);
          go pexpr)
    | Record t fs =>
      Record t <$> fs.attach.mapM fun ⟨fe, mem⟩ =>
        match h' : fe with
        | (f, fexpr) => (f, ·) <$> (
          have := h' ▸ prod_sizeOf_lt_snd f fexpr;
          have := Array.sizeOf_lt_of_mem (h' ▸ mem);
          go fexpr)
    | e => return e
  (· , ·) <$> (go e) <*> cnt.get
@[inline] def transShorthand (e : Expr) : Expr :=
  let (e, n) := runST fun _ => transformPrim e
  n.foldRev (fun i _ a => Fun (hole i) a) e
end
section
open Std.Format
@[inline] def fillBeside (f₁ f₂ : Std.Format) := f₁ ++ line ++ f₂
@[inline] def spaceBeside (f₁ f₂ : Std.Format) := f₁ ++ " " ++ f₂
infixl : 60 " <+> " => fillBeside
infixl : 60 " <> " => spaceBeside
@[inline] def templateREPLfmt id v t :=
  fill $ id <> "=" <+> v <+> "⊢" <> nestD t
@[inline] def templateREPL id v t := pretty (width := 160) $ templateREPLfmt id v t
end

@[inline] def liftEIO (act : IO α) : EIO String α := IO.toEIO IO.Error.toString act
