import Mettapedia.Tools.Formats.MeTTa.Induction

/-! Inspect a closed Relay induction article without installing a family. -/

open Mettapedia.Languages.MeTTa.Relay.InductionArticle
open Mettapedia.Tools.Formats.MeTTa.Induction

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println (match article line with
      | some a => if verify a then "Established" else "Rejected"
      | none => "Outside")
