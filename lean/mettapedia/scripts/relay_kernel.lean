module

import Mettapedia.Tools.Formats.MeTTa.KernelArticle
meta import Mettapedia.Tools.Formats.MeTTa.KernelArticle

open Mettapedia.Tools.Formats.MeTTa.Induction
open Mettapedia.Tools.Formats.MeTTa.KernelArticle
open Mettapedia.Validation.MeTTa.Relay.KernelReplay

private def group (direct higher : Lean.Environment) (line : String) :
    Option (String × List (Result Unit)) := do
  let .ok j := Lean.Json.parse line | none
  let some (.str mode :: block :: rest) := items j | none
  let some (.str "Declarations" :: rows) := items block | none
  if rows.isEmpty || rest.isEmpty then none else
    let lifts := mode == "KernelLift" || mode == "KernelLiftBranches"
    let label := if lifts then "LiftTranslated" else "KernelTranslated"
    let s : Snapshot Catalog := ⟨{},if lifts then higher else direct⟩
    if mode == "Kernel" || mode == "KernelLift" then
      return (label,[settle reader s ⟨rows,rest⟩])
    guard (mode == "KernelBranches" || mode == "KernelLiftBranches")
    let branches ← rest.mapM fun branch => do
      let .str "Branch" :: ds :: questions ← items branch | none
      let .str "Declarations" :: more ← items ds | none
      guard (!questions.isEmpty)
      return Branch.mk more questions
    return (label,fork reader s rows branches)

private def inspectOne (direct higher : Lean.Environment) (line : String) : Option J := do
  let .ok j := Lean.Json.parse line | none
  let some (.str mode :: block :: rest) := items j | none
  let some (.str "Declarations" :: rows) := items block | none
  guard (!rows.isEmpty && !rest.isEmpty && (mode == "Kernel" || mode == "KernelLift"))
  (display (if mode == "KernelLift" then higher else direct) rows rest).toOption

public def main (args : List String) : IO Unit := do
  let .ok start := basis (← Lean.mkEmptyEnvironment) | throw (IO.userError "basis")
  let .ok higher := withLifts start | throw (IO.userError "universe lift")
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    if args == ["--display"] then
      IO.println ((inspectOne start higher line).getD .null).compress
      (← IO.getStdout).flush
      continue
    let (label,results) := (group start higher line).getD ("Outside",[.error "Outside"])
    for result in results do
      match result with
      | .ok _ => IO.println label
      | .error msg =>
        if args == ["--trace"] then IO.eprintln msg
        IO.println (if msg == "Outside" then "Outside" else "Unresolved")
    (← IO.getStdout).flush
