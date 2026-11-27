import Tigris.oldInterpreter.entrypoint
import Tigris.TCNF.interpreter.evalCEK

macro "t!" s:str : term =>
  let s := s.getString.trimAsciiStart.toString
  ``(MLType.checkFile $(Lean.Syntax.mkStrLit s))
macro "e!" s:str : term =>
  let s := s.getString.trimAsciiStart.toString
  ``(Functor.map toString (TCNF.Interpreter.check1 $(Lean.Syntax.mkStrLit s)))

/-- info:
let z : Int = 3 and x : Int = add z 1
and w : Int = 4 and y : Int = add w 2
and main : Int = add x y
-/
#guard_msgs in
#eval t!
"
let rec main = x + y
where
     x :=
  z + 1
     y :=
      w + 2
     z := 3; w := 4
"
example := x + y
where
     x :=
  z + 1
     y :=
      w + 2
     z := 3; w := 4

