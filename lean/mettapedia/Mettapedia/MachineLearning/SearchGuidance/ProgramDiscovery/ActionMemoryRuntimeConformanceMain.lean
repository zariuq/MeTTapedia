module

public import Mettapedia.MachineLearning.SearchGuidance.ProgramDiscovery.ActionMemoryRuntimeConformance

public meta import Mettapedia.MachineLearning.SearchGuidance.ProgramDiscovery.ActionMemoryRuntimeConformance
import all Mettapedia.MachineLearning.SearchGuidance.ProgramDiscovery.ActionMemoryRuntimeConformance
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
public section

/-!
# Verified-action-memory runtime conformance executable

The executable validates the semantic payload and independently hashes the
three Python implementations named by the fixed source layout.
-/

open Mettapedia.MachineLearning.SearchGuidance.ProgramDiscovery

private def usage : String :=
  "Usage: lake env lean --run " ++
    "Mettapedia/MachineLearning/SearchGuidance/ProgramDiscovery/" ++
    "ActionMemoryRuntimeConformanceMain.lean check <fixture.json> <repository-root>"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["check", fixturePath, repositoryRoot] =>
      let text ← IO.FS.readFile fixturePath
      match parseActionMemoryRuntimeFixture text with
      | .error message =>
          IO.eprintln s!"action-memory fixture parse failure: {message}"
          pure 1
      | .ok fixture =>
          if !fixture.check then
            IO.eprintln "action-memory fixture failed semantic conformance"
            pure 2
          else if !(← checkActionMemoryRuntimeSources repositoryRoot fixture) then
            IO.eprintln "action-memory fixture failed source-hash conformance"
            pure 3
          else
            IO.println "action-memory runtime fixture and source hashes conform"
            pure 0
  | _ =>
      IO.eprintln usage
      pure 4

end
