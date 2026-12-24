import Tigris.parsing.pexp
import Tigris.typing.fexpr
import Tigris.parsing.ptype
import Tigris.typing.ttypes
import Tigris.parsing.types
-- import Tigris.oldInterpreter.types
namespace Parsing open Lexing Parser PType TopDecl

def declaration : TParser σ TopDecl := first'
  #[ instanceDecl
   , externDecl
   , (tyBind ∘ Array.singleton) <$> tySyn
   , (tyBind ∘ Array.singleton) <$> tyDecl
   , idBind <$> letDeclDispatch
   , (idBind ∘ Array.singleton) <$> infixlDecl
   , (idBind ∘ Array.singleton) <$> infixrDecl
   , (idBind ∘ Array.singleton) <$> prefixDecl
   , (idBind ∘ Array.singleton) <$> postfixDecl
   , (idBind ∘ Array.singleton) <$> value parseExpr
   ]
--  simpErrorCombine

def tydecl : TParser σ TopDecl := first'
 #[ (tyBind ∘ Array.singleton) <$> tySyn
  , (tyBind ∘ Array.singleton) <$> tyDecl
  , (tyBind ∘ Array.singleton) <$> tyEmpty]
--  simpErrorCombine

def declarationFile : TParser σ TopDecl := first'
  #[ instanceDecl
   , externDecl
   , (tyBind ∘ Array.singleton) <$> tySyn
   , (tyBind ∘ Array.singleton) <$> tyDecl
   , idBind <$> letDeclDispatch
   , (idBind ∘ Array.singleton) <$> infixlDecl
   , (idBind ∘ Array.singleton) <$> infixrDecl
   , (idBind ∘ Array.singleton) <$> prefixDecl
   , (idBind ∘ Array.singleton) <$> postfixDecl
   ]
--  simpErrorCombine

/-- a mutual block is one declaration group: the typechecker registers its type
constructors together, which resolves the forward references among them. -/
def mutTyDecl : TParser σ $ Array TopDecl :=
  (Array.singleton ∘ tyBind) <$> takeMany1 tyDecl

def module : TParser σ $ Array TopDecl :=
  sepBy (optional END) declaration <* optional END

def moduleFile : TParser σ $ Array TopDecl :=
  sepBy (optional END) declarationFile <* optional END

def parse (s : String.Slice) (PE : PEnv) : Except String Expr :=
  match runST fun _ => parseExpr <* optional END <* spaces <* endOfInput |>.run s |>.run' (PE.startInput, "") with
  | .ok _ t    => pure t
  | .error _ e => throw (toString e)

def parseModule' (s : String.Slice) (PE : PEnv) : EIO String (PEnv × Array TopDecl) :=
  match runST fun _ => module <* spaces <* endOfInput |>.run s |>.run (PE.startInput, "") with
  | (.ok _ t, (pe, l))   => liftEIO (IO.print l) *> pure (pe, t)
  | (.error _ e, (_, l)) => liftEIO (IO.print l) *> throw (toString e)

-- a pattern binding is a let declaration's binding like any other (see Parsing.binding)
def lpOrMod : TParser σ TopDecl := withExpected "declaration" declaration

def lpOrModOrMut : TParser σ $ Array TopDecl := do
  if <- test MUTUAL then
    mutTyDecl <* END
  else Array.singleton <$> lpOrMod

def lpOrModOrMutFile : TParser σ $ Array TopDecl := do
  if <- test MUTUAL then
    mutTyDecl <* END
  else Array.singleton <$> withExpected "declaration" declarationFile

def toplevel : TParser σ $ Array TopDecl := withExpected "Toplevel" $
  let hd := lpOrModOrMut <* optional END
  (foldl (· ++ ·) · hd) =<< hd

def toplevelFile : TParser σ $ Array TopDecl := withExpected "Toplevel" $
  let hd := lpOrModOrMutFile <* optional END
  (foldl (· ++ ·) · hd) =<< hd

def parseModuleIR (s : String.Slice) (PE : PEnv) : EIO String (PEnv × Array TopDecl) :=
  match runST fun _ => toplevelFile <* spaces <* endOfInput |>.run s |>.run (PE.startInput, "") with
  | (.ok _ t, (pe, l))   => liftEIO (IO.print l) *> pure (pe, t)
  | (.error _ e, (_, l)) => liftEIO (IO.print l) *> throw (toString e)

def parseREPL (s : String.Slice) (PE : PEnv) : EIO String (PEnv × Array TopDecl) :=
  match runST fun _ => toplevel <* spaces <* endOfInput |>.run s |>.run (PE.startInput, "") with
  | (.ok _ t, (pe, l))   => liftEIO (IO.print l) *> pure (pe, t)
  | (.error _ e, (_, l)) => liftEIO (IO.print l) *> throw (toString e)
end Parsing

namespace MLType

def parseToplevel (s : String.Slice) (toplevel := `File) : IO Unit :=
  let p {σ} : TParser σ (Array TopDecl) := if toplevel matches `File then Parsing.toplevelFile else Parsing.toplevel
  match runST fun _ => (p <* Lexing.spaces <* Parser.endOfInput) s |>.run (initState, "") with
  | (.error _ e, (_, l)) => do
    println! l
    println! e
  | (.ok _ t, (_, l)) => do
    println! l
    println! repr t

def testTParser : String.Slice -> IO Unit := fun s =>
  match
    runST fun _ => (Parsing.letDeclDispatch <* Lexing.spaces <* Parser.endOfInput) |>.run s |>.run (initState, "")
  with
  | (.error _ e, (_, l)) => do
    println! l
    println! e
  | (.ok _ t, (_, l)) => do
    println! l
    println! repr t

def check1C (s : String.Slice) (E : Env := defaultE) : IO Unit :=
  match Parsing.parse s initState with
  | .error e => println! e
  | .ok e    =>
    match runInferConstraintT e E with
    | .error e' => println! toString e' ++ s!"AST: {reprStr e}"
    | .ok    (te, s, l, _) => println!
      reprStr te ++ "\n" ++
      toString s ++ "\n" ++ l
def check1C' (s : String.Slice) (E : Env := defaultE) : Option TExpr := do
  let e <- Parsing.parse s initState |>.toOption
  runInferConstraintT e E |>.toOption |>.map Prod.fst

def check1F (s : String.Slice) (E : Env := defaultE) : IO Unit :=
  match Parsing.parse s initState with
  | .error e => println! e
  | .ok e    =>
    match runInferConstraintF e E with
    | .error e' => println! toString e' ++ s!"AST: {reprStr e}"
    | .ok    (te, s, l) => println!
      reprStr te ++ "\n" ++
      toString s ++ "\n" ++ l

def checkFile (s : String.Slice) : IO Unit := do
  let (_, topdecl) <- Parsing.parseModuleIR s initState |>.toIO .userError
  let stage0 <- inferToplevelC topdecl defaultE' |> IO.ofExcept
  let (toplevel, logger, _) <- inferToplevelF stage0 |> IO.ofExcept
  println! logger
  println! Std.Format.pretty (width := 80) $ unexpandDeclsF toplevel
end MLType
