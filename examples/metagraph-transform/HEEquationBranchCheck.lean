import Mettapedia.Languages.MeTTa.SpaceTheory.HEAddressedEquationControls

/-! Executable transcript controls; no body evaluator is invoked here. -/
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Steps
open Mettapedia.Languages.MeTTa.SpaceTheory
open HEAddressedEquationBranch HEAddressedEquationControls

def main : IO Unit := do
  let s := FrontierControls.context
  let miss := Space.ofList [FrontierControls.missedRule]
  let read := fun live fuel word => check live fuel word
  let agreed := some true
  let disagreed := some false
  let claimedElsewhere := tickets id (99,[0,1]) claimed
  let verdicts : List (String × Bool) :=
    [("ordered copies",read s 24 claimed == agreed),
     ("one duplicate missing",read s 24 [FrontierControls.work 0] == disagreed),
     ("reordered equal bodies",read s 24 claimed.reverse == disagreed),
     ("changed frame",read s 24 [forged,FrontierControls.work 3] == disagreed),
     ("incomplete",read s 0 [] == none),
     ("completed miss",read miss 24 [] == agreed),
     ("stale alternatives",read miss 24 claimed == disagreed),
     ("wrong address",compareWord s call [] 0 24 id target claimedElsewhere == disagreed),
     ("wrong occurrence IDs",compareWord s call [] 0 24 id target (tickets (·+1) target claimed) == disagreed)]
  for (label,ok) in verdicts do
    unless ok do throw (IO.userError label)
  let lhs := Atom.expression [.symbol "f",.var "x"]
  let eqn := Atom.expression [.symbol "=",lhs,.var "x"]
  let user := Space.ofList [eqn]
  let query := Atom.expression [.symbol "f",.symbol "a"]
  let [w] := HEStoredEquationReceipts.scan ["x"] query 24 user.atoms
    | throw (IO.userError "expected one canonical open instance")
  unless w.body != .var "x" && HEStoredEquationReceipts.accepts ["x"] user query 24 w &&
      !(HEStoredEquationReceipts.accepts ["x"] user query 24 {w with pattern := lhs}) do
    throw (IO.userError "a stored variable cannot replace its fresh instance")
  IO.println "10 HE transcript controls: ordered occurrences, frame, address, coverage, live edit and fresh open schema"
