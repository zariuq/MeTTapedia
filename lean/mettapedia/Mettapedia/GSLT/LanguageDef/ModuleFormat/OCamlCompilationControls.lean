module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.OCamlProgramCompilation
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.OCamlExecutionData
public import Mettapedia.Languages.OCaml.Examples
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.CompleteEmission

public meta import Mettapedia.GSLT.LanguageDef.ModuleFormat.OCamlProgramCompilation
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.OCamlProgramCompilation
public meta import Mettapedia.GSLT.LanguageDef.ModuleFormat.OCamlExecutionData
import all Mettapedia.GSLT.LanguageDef.ModuleFormat.OCamlExecutionData
public meta import Mettapedia.Languages.OCaml.Examples
import all Mettapedia.Languages.OCaml.Examples
public meta import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.CompleteEmission
import all Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.CompleteEmission
import all Batteries.Data.List.Basic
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
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! Preparation controls for indexed OCaml programs. These check the actual
shared plan and emitted structural kernel. They do not assert the OCaml
source lowering, primitive service or complete controller correspondence. -/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.OCamlCompilation

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.Languages
open Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL

#guard OCaml.Examples.examples.all fun sample => (prepare sample.program).isOk
#guard OCaml.Examples.structuralExamples.all fun sample => (prepare sample.program).isOk

def preparationDiagnostics : List (String × List GeneralExecutionAdmission.Obligation) :=
  (OCaml.Examples.examples ++ OCaml.Examples.structuralExamples).filterMap fun sample =>
    match prepare sample.program with
    | .error _ => none
    | .ok prepared => some (sample.name, (plan prepared).obligations)

#eval preparationDiagnostics.filter (fun entry => !entry.2.isEmpty)
#guard preparationDiagnostics.all (fun entry => entry.2.isEmpty)

#guard OCaml.Examples.structuralExamples.all fun sample =>
  match prepare sample.program with
  | .error _ => false
  | .ok prepared => (CompleteEmission.emitText? (ExecutionData.spec prepared) "ml-prepared" .classes).isOk

end Mettapedia.GSLT.LanguageDef.ModuleFormat.OCamlCompilation

end
