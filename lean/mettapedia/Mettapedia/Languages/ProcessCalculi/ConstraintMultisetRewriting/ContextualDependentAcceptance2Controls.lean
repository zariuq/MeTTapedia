module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentSpineEtaControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentClassificationControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentPatternFiringRowsControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentClassificationPairEtaControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentTwinsUnderControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentIdEndpointsControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentConstantHeadsProjectionsControls
import Mettapedia.Tools.KernelReflexivity
meta import Mettapedia.Tools.KernelReflexivity
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Repr
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentSpineEtaControls
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentClassificationControls
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentPatternFiringRowsControls
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentClassificationPairEtaControls
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentTwinsUnderControls
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentIdEndpointsControls
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentConstantHeadsProjectionsControls

/-!
# The classification controls under the flexible-base family

Every control store of the classification (R99, R107 and this layer), run by the flexible-base solver `flexOnly` at budget 16
for eight rounds. A commit is a principal answer and a refutation certifies that the store has no solution
(`Outcome.readout_eq_refuted`), so on these stores the readout is the right answer. The cumulative family, the last one,
acts only where the flexible-base round is stuck, so it has the same run on every store decided here
(`ContextualDependentCumulative.cumulative_run_of_flex`).

| Stores | Readout |
|---|---|
| inversion, older inversion, flex–flex adjacent, exchange, dependent, far, intersection, flexible, prunable, matching | commit |
| flexible base, nested and applied projections (R99), same heads, a projection spine, twins, homogeneous, endpoints | commit |
| the second projection spine, the projector (pair η) | commit |
| occurs, head-free, rigid out-of-scope, older rigid, swapped | refuted |
| nested clash, argument, deep argument, projections, formers, refl, local, pair η, pair constant, endpoint (constant heads) | refuted |
| clashing twins, nested endpoints, under a local, under, a clashing projection spine | refuted |
| the cumulative argument `λ x. F x ≐ λ x. x`, `F : U1 → U1` | suspended |
| the intersection equation twice (`twiceStore`) | suspended |

The two suspended stores are in the fragment and solvable (`cumulative_in_fragment`, `cumulative_solvable`,
`twice_in_fragment`, `twice_solvable`). The cumulative family reads the first
(`ContextualDependentCumulative.Controls.cumulative_committed`). The second, intersection when another equation mentions
the metavariable, is the open row at this budget.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
namespace ContextualDependentAcceptance2.Controls

open Mettapedia.TypeTheory
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation TypedEquality TypedEquality.Normalization TypedContextual
open ContextualDependentEta ContextualDependentWorklist ContextualDependentDynamicFragment
open ContextualDependentSpineEta.Controls
open ContextualDependentPatternFiring.Controls

/-! ## Commits -/

theorem inversion_last : (run flexOnly inversionStore 8).readout = .commit := by kernel_reflexivity
theorem olderInversion_last : (run flexOnly olderInversionStore 8).readout = .commit := by kernel_reflexivity
theorem adjacent_last : (run flexOnly adjacentStore 8).readout = .commit := by kernel_reflexivity
theorem exchange_last : (run flexOnly exchangeStore 8).readout = .commit := by kernel_reflexivity
theorem dependent_last : (run flexOnly dependentStore 8).readout = .commit := by kernel_reflexivity
theorem far_last : (run flexOnly farStore 8).readout = .commit := by kernel_reflexivity
theorem intersection_last : (run flexOnly intersectionStore 8).readout = .commit := by kernel_reflexivity
theorem flexible_last : (run flexOnly flexibleStore 8).readout = .commit := by kernel_reflexivity
theorem prunable_last : (run flexOnly prunableStore 8).readout = .commit := by kernel_reflexivity
theorem matching_last : (run flexOnly matchingStore 8).readout = .commit := by kernel_reflexivity

theorem flexibleBase_last : (run flexOnly ContextualDependentClassification.Controls.flexibleBaseStore 8).readout = .commit := by
  kernel_reflexivity
theorem nested_last : (run flexOnly ContextualDependentClassification.Controls.nestedStore 8).readout = .commit := by
  kernel_reflexivity
theorem applied_last : (run flexOnly ContextualDependentClassification.Controls.appliedStore 8).readout = .commit := by
  kernel_reflexivity
theorem sameHeads_last :
    (run flexOnly ContextualDependentConstantHeads.Controls.sameHeadsStore 8).readout = .commit := by decide +kernel
theorem projectionSpine_last :
    (run flexOnly ContextualDependentConstantHeads.Controls.projectionSpineStore 8).readout = .commit := by
  decide +kernel
theorem twin_last : (run flexOnly ContextualDependentTwinsUnder.Controls.twinStore 8).readout = .commit := by
  kernel_reflexivity
theorem homogeneous_last :
    (run flexOnly ContextualDependentTwinsUnder.Controls.homogeneousStore 8).readout = .commit := by decide +kernel
theorem endpointsCommit_last :
    (run flexOnly ContextualDependentIdEndpoints.Controls.endpointsCommitStore 8).readout = .commit := by
  decide +kernel
theorem secondSpine_last :
    (run flexOnly ContextualDependentConstantHeadsProjections.Controls.secondSpineStore 8).readout = .commit := by
  decide +kernel
theorem projector_last :
    (run flexOnly ContextualDependentClassificationPairEta.Controls.projectorStore 8).readout = .commit := by decide +kernel

/-! ## Refutations -/

theorem occurs_last : (run flexOnly occursStore 8).readout = .refuted := by kernel_reflexivity
theorem headFree_last : (run flexOnly headFreeStore 8).readout = .refuted := by kernel_reflexivity
theorem rigid_last : (run flexOnly rigidStore 8).readout = .refuted := by kernel_reflexivity
theorem older_last : (run flexOnly olderStore 8).readout = .refuted := by kernel_reflexivity
theorem swapped_last : (run flexOnly swappedStore 8).readout = .refuted := by kernel_reflexivity

theorem nestedClash_last :
    (run flexOnly ContextualDependentClassification.Controls.nestedClashStore 8).readout = .refuted := by decide +kernel
theorem argument_last : (run flexOnly ContextualDependentClassification.Controls.argumentStore 8).readout = .refuted := by
  kernel_reflexivity
theorem deepArgument_last :
    (run flexOnly ContextualDependentClassification.Controls.deepArgumentStore 8).readout = .refuted := by decide +kernel
theorem projections_last :
    (run flexOnly ContextualDependentConstantHeads.Controls.projectionsStore 8).readout = .refuted := by
  decide +kernel
theorem former_last :
    (run flexOnly ContextualDependentConstantHeads.Controls.formerStore 8).readout = .refuted := by decide +kernel
theorem refl_last : (run flexOnly ContextualDependentConstantHeads.Controls.reflStore 8).readout = .refuted := by
  kernel_reflexivity
theorem local_last : (run flexOnly ContextualDependentConstantHeads.Controls.localStore 8).readout = .refuted := by
  kernel_reflexivity
theorem pairEta_last :
    (run flexOnly ContextualDependentConstantHeads.Controls.pairEtaStore 8).readout = .refuted := by decide +kernel
theorem pairConstant_last :
    (run flexOnly ContextualDependentConstantHeads.Controls.pairConstantStore 8).readout = .refuted := by
  decide +kernel
theorem endpoint_last :
    (run flexOnly ContextualDependentConstantHeads.Controls.endpointStore 8).readout = .refuted := by decide +kernel
theorem clashTwin_last :
    (run flexOnly ContextualDependentTwinsUnder.Controls.clashTwinStore 8).readout = .refuted := by decide +kernel
theorem nestedEndpoints_last :
    (run flexOnly ContextualDependentIdEndpoints.Controls.nestedStore 8).readout = .refuted := by decide +kernel
theorem underLocal_last :
    (run flexOnly ContextualDependentIdEndpoints.Controls.underLocalStore 8).readout = .refuted := by decide +kernel
theorem under_last : (run flexOnly ContextualDependentIdEndpoints.Controls.underStore 8).readout = .refuted := by
  kernel_reflexivity
theorem clashSpine_last :
    (run flexOnly ContextualDependentConstantHeadsProjections.Controls.clashSpineStore 8).readout = .refuted := by
  decide +kernel

/-! ## The open rows -/

/-- **The cumulative argument stays suspended** under the last family: in the fragment, solvable, not read. -/
theorem cumulative_open :
    InFragmentStore cumulativeStore ∧ (frames setting.levels).Solvable cumulativeStore ∧
      (run flexOnly cumulativeStore 8).readout = .suspended :=
  ⟨cumulative_in_fragment, cumulative_solvable, by decide +kernel⟩

/-- **The intersection equation twice stays suspended** under the last family: in the fragment, solvable, not read. -/
theorem twice_open :
    InFragmentStore ContextualDependentIntersection.Controls.twiceStore ∧
      (frames setting.levels).Solvable ContextualDependentIntersection.Controls.twiceStore ∧
      (run flexOnly ContextualDependentIntersection.Controls.twiceStore 8).readout = .suspended :=
  ⟨ContextualDependentIntersection.Controls.twice_in_fragment, ContextualDependentIntersection.Controls.twice_solvable,
    by decide +kernel⟩

end ContextualDependentAcceptance2.Controls
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
