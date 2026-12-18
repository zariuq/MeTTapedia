import Mettapedia.Tools.Formats.MeTTa.StagedApplication

open Mettapedia.Tools.Formats.MeTTa.StagedApplication

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println <| match replay line with
      | some .established => "Established"
      | some .changed => "ChangedSource"
      | some .unresolved => "Unresolved"
      | none => "Outside"
