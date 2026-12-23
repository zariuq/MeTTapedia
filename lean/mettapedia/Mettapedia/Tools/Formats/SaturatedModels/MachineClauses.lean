import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFreeNoComputableModel

/-! Emit the clauses using the actual machine patterns of the Lean development.
This is a transcription check, not a proof of the TPTP reader or clocked simulation. -/
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree

private def pat : BPat → String
  | .var n => "X" ++ toString n
  | .leaf => "l"
  | .pair a b => "p(" ++ pat a ++ "," ++ pat b ++ ")"

def main : IO Unit := do
  for i in List.finRange 18 do
    IO.println s!"cnf(m{i.val},axiom, step({pat (mL i)}) = {pat (mR i)})."
  for i in [0, 1] do
    IO.println s!"cnf(halt{i},axiom, step({pat (BPat.ofTree (cR .halt [i]))}) = h{i})."
