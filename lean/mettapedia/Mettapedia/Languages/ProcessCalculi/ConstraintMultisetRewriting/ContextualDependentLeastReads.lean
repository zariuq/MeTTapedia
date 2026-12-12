module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentOccursBoundReads
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualDependentLeastFamily

/-!
# A conditional decision for the family that reads every equation at its least annotation, from the rows not read

The reduction of `ContextualDependentEtaDepth.tower_bound_decided_of_uncovered`, for the family above it. The
remaining hypothesis asks a reader of **this** family on every classified head outside the rows read: a reader of the
family below on the store, **or on the store with every equation at its least annotation**
(`tower_least_decided_of_uncovered`). So a classified head whose annotation is raised above the universe of both its
sides no longer has to be read as it stands.

A reader of the family below is a reader of this family (`towerLeastReads_of_bound`), so the hypothesis of the
reduction for the family below implies the hypothesis here. Both are conditions only: at the tower the hypothesis
fails, since the conclusion would decide `crossStore`, solvable and without principal answer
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

/-- A reader of the family below is a reader of this family. -/
theorem towerLeastReads_of_bound {fuel : Nat} {Θ : Context setting.R} {problem : EquationStore (TotalTerm Θ)}
    (reads : TowerBoundReads fuel problem) : TowerLeastReads fuel problem := .inl reads

/-- A reader of the family below on the store at its least annotations is a reader of this family. -/
theorem towerLeastReads_of_lowered {fuel : Nat} {Θ : Context setting.R} {problem : EquationStore (TotalTerm Θ)}
    (reads : TowerBoundReads fuel (towerLower fuel problem).remaining) : TowerLeastReads fuel problem := .inr reads

/-- **Conditional decision for the tower's family that reads every equation at its least annotation, from the classification
rows outside the rows read**: if every classified head of a constant preparation whose η-long opened sides are of a
classified kind and outside the rows read is read by a reader of the family from some budget on, the family decides
every store of the dynamic pattern fragment, with a principal answer or a certified refutation, constant at every
larger budget. At the tower the hypothesis fails: the conclusion would decide `crossStore`
(`ContextualDependentSweep.Witnesses.fragment_without_principal_answer`,
`ContextualDependentSweep.Witnesses.acceptance_conclusion_false`). For every store, runs are exact; on `crossStore`
they stop postponed (`UnificationWithLevels.DependentFibre.cross_postponed`). -/
theorem tower_least_decided_of_uncovered
    (uncovered : ∀ {Γ : Context setting.R} {problem : EquationStore (TotalTerm Γ)},
      PermutedMiller setting.levels problem → problem ≠ [] →
        TowerUncoveredHeadReads problem @MixedCoveredHead (fun larger => TowerLeastReads larger problem))
    {Θ : Context setting.R} {problem : EquationStore (TotalTerm Θ)} (inside : InFragmentStore problem) :
    leastTower.DecidesAtJointBudget problem :=
  tower_least_decided_of_reads (fun permuted nonempty =>
      tower_eventually_reads_of_mixed permuted nonempty
        (fun read => .inl (.inl (.inl (read)))) (uncovered permuted nonempty))
    inside

end ContextualDependentEtaDepth
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
