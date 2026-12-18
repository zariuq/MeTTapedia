import Mettapedia.Tools.Formats.MeTTa.EquationMethod

/-! Inspect a lowered plan without executing the submitted code.
Four scoped records describe one source. A reuse request names both
the original source and its replacement. No sample answer is an input. -/

open Mettapedia.Tools.Formats.MeTTa.EquationMethod
open Mettapedia.Validation.MeTTa.Relay.EquationMethod

private def check (line : String) : Option Bool := do
  let j ← (Lean.Json.parse line).toOption
  let .str tag :: source :: param :: method :: tail ← fields j | none
  let (base,step) ← readSource line.utf8ByteSize source
  let x ← nat param
  let proposal ← readPlan method
  match tag, tail with
  | "EquationPlan", [] => return accepts base step x proposal
  | "EquationReuse", [fresh] =>
    let (b,s) ← readSource line.utf8ByteSize fresh
    return reuse base step b s x proposal
  | _, _ => none

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println <| match check line with
      | some true => "Established"
      | some false => "Rejected"
      | none => "Outside"
