module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentElimReads
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentOccursBoundFamily

/-!
# A conditional decision for the family with the occurs rule at a bound variable, from the rows outside the rows read

The reduction of `ContextualDependentElimReads.tower_elimSigma_decided_of_uncovered`, for the family above it: the
remaining hypothesis asks a reader of **this** family, which has one reader more (the occurs rule at a bound
variable), on every classified head outside the rows read (`tower_bound_decided_of_uncovered`). At the tower the
hypothesis fails: the conclusion would decide `crossStore`, solvable and without principal answer
(`ContextualDependentSweep.Witnesses.fragment_without_principal_answer`). For every store, runs are exact; on
`crossStore` they stop postponed (`UnificationWithLevels.DependentFibre.cross_postponed`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
namespace ContextualDependentEtaDepth

open CategoryTheory Interface
open Mettapedia.TypeTheory
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation TypedEquality TypedEquality.Normalization TypedContextual
open ContextualDependentEta ContextualDependentUpdate ContextualDependentWorklist ContextualDependentDynamicFragment
open ContextualDependentRank ContextualDependentSpinesMany ContextualDependentCoverageReadersHalf
open ContextualDependentConstantHeads ContextualDependentMillerClosure
open ContextualDependentIntersectionGeneral.DeadControls ContextualDependentPatternFiring.Controls
open ContextualDependentAcceptance4

/-- **Conditional decision for the tower's family with the occurs rule at a bound variable, from the classification rows
outside the rows read**: if every classified head of a constant preparation whose η-long opened sides are of a classified kind
and outside the rows read is read by a reader of the family from some budget on, the family decides every store of the
dynamic pattern fragment, with a principal answer or a certified refutation, constant at every larger budget. At the
tower the hypothesis fails: the conclusion would decide `crossStore`
(`ContextualDependentSweep.Witnesses.fragment_without_principal_answer`,
`ContextualDependentSweep.Witnesses.acceptance_conclusion_false`). For every store, runs are exact; on `crossStore`
they stop postponed (`UnificationWithLevels.DependentFibre.cross_postponed`). -/
theorem tower_bound_decided_of_uncovered
    (uncovered : ∀ {Γ : Context setting.R} {problem : EquationStore (TotalTerm Γ)},
      PermutedMiller setting.levels problem → problem ≠ [] →
        TowerUncoveredHeadReads problem @MixedCoveredHead (fun larger => TowerBoundReads larger problem))
    {Θ : Context setting.R} {problem : EquationStore (TotalTerm Θ)} (inside : InFragmentStore problem) :
    boundTower.DecidesAtJointBudget problem :=
  tower_bound_decided_of_reads (fun permuted nonempty =>
      tower_eventually_reads_of_mixed permuted nonempty
        (fun read => .inl (.inl (read))) (uncovered permuted nonempty))
    inside

end ContextualDependentEtaDepth
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
