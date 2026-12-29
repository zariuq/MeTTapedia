import Mettapedia.Tools.Formats.MeTTa.NaturalTerms
import Mettapedia.Tools.Formats.MeTTa.SignatureFormation

/-!
Input is one closed conversion judgment per line. A single level
selects the same universe for all three roles. A failed search is
not negative evidence.
-/

open Mettapedia.Tools.Formats.MeTTa.NaturalTerms
open Mettapedia.Languages.MeTTa.Relay.ConversionArticle
open Mettapedia.Tools.Formats.MeTTa.SignatureFormation (readOptions)

private def replay (line : String) : Option Bool := do
  let j ← (Lean.Json.parse line).toOption
  let (options,T,x,y) ← match ← expression j with
    | [.str "Compare",level,budget,T,x,y] =>
      some (Lean.Json.arr #[.str "Levels",budget,level,level,level], T,x,y)
    | [.str "Compare",spec,T,x,y] => some (spec,T,x,y)
    | _ => none
  let config ← (readOptions options).toOption
  let read := readTerm .conversion line.utf8ByteSize
  return accepts config.levels config.fuel (← read x) (← read y) (← read T)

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
