import Mettapedia.Tools.Formats.MeTTa.LinkedPlan

/-! Numerical translation review for one immutable source or a family
of requests over it. Every input still gets a separate answer. -/

open Mettapedia.Tools.Formats.MeTTa.EquationMethod (J fields)
open Mettapedia.Tools.Formats.MeTTa.LinkedPlan

private def review (s : Source) (plans : Mettapedia.Languages.MeTTa.Relay.LinkedEquations.Decisions s.size)
    (request : List J) : Option String := do
  let [.str name, param, proposal] := request | none
  let i ← s.find name
  let x ← fixedInput param
  let code ← readPlan proposal
  match Mettapedia.Validation.MeTTa.Relay.LinkedPlan.review (plans i) x code with
  | none => return "Unresolved"
  | some true => return "Established"
  | some false => return "Rejected"

private def requests (packet : J) : Option (J × List (List J)) := do
  match ← fields packet with
  | .str "LinkedPlan" :: records :: request => return (records, [request])
  | .str "LinkedPlans" :: records :: first :: rest =>
    return (records, (first :: rest).map fun request => (fields request).getD [])
  | _ => none

private def check (line : String) : IO Unit := do
  let some (records, items) := (Lean.Json.parse line).toOption.bind requests |
    IO.println "Outside"
  let some source := readLibrary line.utf8ByteSize records | do
    for _ in items do IO.println "Outside"
    return
  let plans := source.lib.lower
  for item in items do
    IO.println ((review source plans item).getD "Outside")

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    check line
