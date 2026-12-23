import Mettapedia.Tools.Formats.MeTTa.IntegerRegion

/-! Replay independent source/target questions. No code generator is linked
to the decision. Outside includes incomplete and undecodable submissions. -/

open Mettapedia.Tools.Formats.MeTTa.IntegerRegion

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let result := (Lean.Json.parse line).toOption.bind (check line.utf8ByteSize)
    IO.println <| match result with
      | some true => "Established"
      | some false => "Rejected"
      | none => "Outside"
