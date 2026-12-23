module

import Mettapedia.Tools.Formats.MeTTa.MaterialSignature
meta import Mettapedia.Tools.Formats.MeTTa.MaterialSignature

open Mettapedia.Tools.Formats.MeTTa.MaterialSignature

public def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match review line with
    | .ok v => IO.println v
    | .error v => IO.println v.print
    (← IO.getStdout).flush
