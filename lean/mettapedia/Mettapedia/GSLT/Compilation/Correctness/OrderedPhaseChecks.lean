module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedPhaseJobs
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# The two installed continuation tests

A single kernel computation checks the new equations and the typed
continuation of each previous commitment. The first continuation
contains two commitments, the second contains one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedPhases

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)
open Native.Copying.Converting (Accepted)
open Native.Converted (b obj client server)
open ConvertedJobs (sites request route start stop pending resume before after old new choices
  original path question)
open Native.Receipts (index)
open TypedConversion renaming Tree → Receipt
open AuthoredCompilation (Declaration)
open ModuleGrammar


set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem tested : combined = some ([aliasLaw,joinLaw],some true) := by
  kernel_reflexivity

#print axioms tested

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedPhases
