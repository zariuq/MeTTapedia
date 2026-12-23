import Mettapedia.Tools.Formats.MeTTa.Induction
import Mettapedia.Languages.MeTTa.Relay.MaterialFormation

/-! Inspect a closed Relay induction article without installing a family. -/

open Mettapedia.Languages.MeTTa.Relay.InductionArticle
open Mettapedia.Tools.Formats.MeTTa.Induction

def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--material"] do
    throw (IO.userError "expected no arguments or --material")
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println (match article line with
      | some a =>
        if !verify a then "Rejected"
        else if args.isEmpty then "Established"
        else if (Mettapedia.Languages.MeTTa.Relay.MaterialFormation.compile a).isSome then
          "Established"
        else "Outside"
      | none => "Outside")
