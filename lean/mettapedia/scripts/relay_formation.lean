module

import Mettapedia.Tools.Formats.MeTTa.InductionPrinciple
meta import Mettapedia.Tools.Formats.MeTTa.InductionPrinciple

open Mettapedia.Tools.Formats.MeTTa.InductionPrinciple

public def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match review line with
    | .ok v | .error v => IO.println v.print
    (← IO.getStdout).flush
