import Mettapedia.Tools.Formats.MeTTa.NaturalTerms

/-!
Input is one closed conversion judgment per line. Only the natural number
tower fragment is admitted. A failed search is not negative evidence.
-/

open Mettapedia.Tools.Formats.MeTTa.NaturalTerms
open Mettapedia.Languages.MeTTa.Relay.ConversionArticle

private def replay (line : String) : Option Bool := do
  let j ← (Lean.Json.parse line).toOption
  let [.str "Compare",level,budget,T,x,y] ← expression j | none
  let read := readTerm line.utf8ByteSize
  return accepts (.const (← level.getNat?.toOption)) (← budget.getNat?.toOption)
    (← read x) (← read y) (← read T)

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    output.putStrLn (match replay line with
      | some true => "Established"
      | some false => "Unresolved"
      | none => "Outside")
    output.flush
