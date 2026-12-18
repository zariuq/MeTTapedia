import Mettapedia.Languages.MeTTa.Relay.EquationRecursion

/-! Compare the methods actually emitted by the two compilers and
the two execution routes on the same closed calls. -/

open Mettapedia.Languages.MeTTa.Relay.EquationRecursion
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeNaturalVectorFamilies

private def source {b : Bool} : Body b → String
  | .argument => "$x"
  | .zero => "zero"
  | .previous => "$k"
  | .succ u => "(succ " ++ source u ++ ")"
  | .call u => "(rec.mix $k " ++ source u ++ ")"

private def render : {n : ℕ} → Presentation.Tower.Tm n → Option String
  | _, .var i => some s!"(idx {i.val})"
  | _, .const k => if k == zeroName then some "zero" else none
  | _, .lam v => do return s!"(Lam {← render v})"
  | _, .app (.const k) x => do
    guard (k == succName)
    return s!"(succ {← render x})"
  | _, .app f x => do return s!"(App {← render f} {← render x})"
  | _, _ => none

def main : IO Unit := do
  let zs : List (Body false) := [.zero,.argument,.succ .zero,.succ .argument]
  let ss : List (Body true) := [.argument,.zero,.previous,.succ .previous,
    .call .previous,.call .zero,.call .argument,addition,advance,
    .call (.call .argument),.succ (.call (.succ .argument))]
  for z in zs do
    for s in ss do
      let some l := render (base z) | throw (IO.userError "unexpected base")
      let some r := render (step s) | throw (IO.userError "unexpected step")
      let points := [(0,2),(1,3),(2,0),(2,3),(4,1),(3,2)]
      let values := points.map fun (n,x) => s!"{n},{x},{eval z s n x}"
      IO.println <| String.intercalate "\t" ([source z,source s,l,r] ++ values)
