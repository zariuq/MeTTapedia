module

import Mettapedia.Validation.GSLT.TypedProofDiagram
meta import Mettapedia.Validation.GSLT.TypedProofDiagram
import Lean.Data.Json

open Mettapedia.Validation.GSLT.TypedProofDiagram

#eval show IO Unit from do
  let (count,actions) ← IO.ofExcept inspect
  IO.println s!"{count} checks passed for typed proof comparison before and after identification"
  if let some path ← IO.getEnv "PROOF_DIAGRAM_OUTPUT" then
    let sources := (List.finRange 4).map fun i => (rules i).input.main
    IO.FS.writeFile path (Lean.Json.mkObj [
      ("sources",Lean.toJson sources),("positions",Lean.toJson actions)]).compress
