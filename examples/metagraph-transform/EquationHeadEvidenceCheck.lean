import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaHeadOccurrenceControls
import Lean.Data.Json

/-! Common observations of the entered clause goal. The Lean body-entry
mark is additional information; SWI's inner clause reference is additional
information in the other direction. Neither is manufactured for the other. -/
open Lean
open Mettapedia.Languages.MeTTa.PeTTa
open IntrinsicTypeFacts (TypeTerm named)
open ClauseHeadEvidenceControls

private def symbol (t : TypeTerm) : Option String := match t with | .const (.symbol x) => some x | _ => none

private def eventWord (es : List (Sum Mark String)) : Option (List String) := do
  let pieces ← es.mapM fun e => match e with
    | .inr text => some ["write:" ++ text]
    | .inl m => match m.site with
      | .beforeBody => some []
      | .goal 0 .call => some ["call"]
      | .goal 0 .yield => do
        let (caller,_) ← m.projection
        let [v] := caller | none
        let s ← symbol v
        some ["yield:" ++ s]
      | .goal 0 .redo => some ["redo"]
      | .goal 0 .next => some ["fail"]
      | _ => none
  return pieces.flatten

def main : IO Unit := do
  for (input, a) in [("ground",named "cooked"),("open",.var 40)] do
    for first_ in [false,true] do
      let demand := if first_ then "first" else "all"
      let t := if first_ then takeFirst [other,sample] [a] else traced [other,sample] [a]
      let some events := eventWord t.effects | throw (IO.userError "unexpected head event")
      let some values := t.answers.mapM (fun p => symbol p.value) | throw (IO.userError "unexpected body answer")
      let some bindings := t.answers.mapM (fun p => symbol (p.bindings.applyTerm a))
        | throw (IO.userError "unbound published argument")
      IO.println (Json.mkObj [("input",toJson input),("demand",toJson demand),("events",toJson events),
        ("answers",toJson values),("bindings",toJson bindings)]).compress

