module

public import Mettapedia.GSLT.Compilation.EvaluationMixedRuns
public import Mettapedia.GSLT.Compilation.EvaluationMixedForwardControls
public import Mettapedia.GSLT.Compilation.EvaluationBindingReaderControls
public meta import Mettapedia.GSLT.Compilation.EvaluationBindingReaderControls
public meta import Mettapedia.GSLT.Compilation.EvaluationMixedRuns

import all Init.Data.ByteArray.Lex
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.String
import all Init.Data.String.TakeDrop
import all Init.Data.Repr
import all Init.Data.String.Bootstrap
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Slice

/-! # Source-side conditions for complete traversal and contraction

The exchange uses both binder orders. The separate sorted box example
exercises an enclosing frame whose result and child sorts differ from
the bound key. A crossed output sort cannot supply subject reduction.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.RunControls
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (derive deriveModule)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedForwardControls (guest strategy)

set_option maxHeartbeats 1500000 in
theorem exchange_gates : mixedRunCheck guest strategy = true ∧ mixedForwardCheck guest strategy = true := by decide_cbv

private def cases_ : Option (List Bool) := do
  let src := {ReaderControls.BindingBodySorts.module with entry := some (["Boxes"],[])}
  let m ← (deriveModule [] src "(evaluation (values \"K\" \"Box\") (strict \"Wait\" 0))").toOption
  let bad := {m.language with «rewrites» := m.language.rewrites.map (fun r =>
    if r.name == "Unlock" then {r with right := .apply "Blank" []} else r)}
  let sibling ← (deriveModule [] ReaderControls.BindingBodySorts.module ReaderControls.strategy).toOption
  return [mixedRunCheck m.language m.spec, subjectReductionCheck bad (.base "Key"),
    mixedRunCheck bad m.spec, mixedRunCheck sibling.language sibling.spec]

#guard cases_ == some [true,false,false,false]
#print axioms exchange_gates
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.RunControls
