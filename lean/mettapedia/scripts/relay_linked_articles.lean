import Mettapedia.Languages.MeTTa.Relay.LinkedArithmetic

/-! Generate linked examples from the source grammar. The answer column
is structural recursion, not a reading of the arithmetic summary. -/

open Mettapedia.Languages.MeTTa.Relay.LinkedEquations Arithmetic
open Mettapedia.Languages.MeTTa.Relay.EquationRecursion (Body)

private def operation {b : Bool} (held : Bool) (x : String) : Body b → String
  | .argument => x
  | .zero => "zero"
  | .previous => "$k"
  | .succ u => "(succ " ++ operation held x u ++ ")"
  | .call u =>
    (if held then "(App (rec.mix $k) " else "(rec.mix $k ") ++ operation held x u ++ ")"

private def source {b : Bool} (held : Bool) : Expr 2 b → String
  | .input => if held then "x" else "$x"
  | .act op e => operation held (source held e) op
  | .invoke i a u =>
    let helper := if i.val == 0 then "rec.times" else "rec.plus"
    "(" ++ helper ++ " " ++ source held a ++ " " ++ source held u ++ ")"

private def emit {b : Bool} (x : Expr 2 b) : Expr 2 b := .act (.succ .argument) x

private def record (plan : Option Form) : String :=
  match plan with
  | none => "-"
  | some p => s!"{p.start},{p.parameter},{p.increment},{p.mixed}"

def main : IO Unit := do
  let bases : List (Expr 2 false) := [.input, .act .zero .input, emit .input,
    .invoke 1 .input .input, .invoke 0 .input .input]
  let r : Expr 2 true := .act (.call .argument) .input
  let z : Expr 2 true := .act .zero .input
  let steps : List (Expr 2 true) := [r, emit r, .invoke 1 r .input, .invoke 1 .input r,
    .invoke 1 (emit .input) r, .invoke 1 r r, .invoke 0 .input r, .invoke 0 r (emit z),
    .invoke 1 r (.invoke 0 .input z), .invoke 1 r (.invoke 0 .input .input),
    .act .previous .input, .act (.call (.succ .argument)) .input]
  for base in bases do
    for step in steps do
      let l := arithmetic.extend ⟨base, step⟩
      let points := [(0,2),(1,3),(2,0),(2,2)]
      let values := points.map fun (n,x) => s!"{n},{x},{l.meaning 0 n x}"
      IO.println <| String.intercalate "\t" ([source false base, source false step,
        source true base, source true step, record (l.lower 0)] ++ values)
