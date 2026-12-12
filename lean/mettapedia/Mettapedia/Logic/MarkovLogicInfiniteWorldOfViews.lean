module

public import Mettapedia.Logic.MarkovLogicInfiniteInfluenceTransport
public import Mettapedia.Logic.MarkovLogicInfiniteBeliefLineExample
public import Mettapedia.Logic.MarkovLogicInfiniteBoundaryStability

/-!
# Infinite World-of-Views MLN

This module packages a simple heterogeneous "world of views" example:

- atoms are indexed by `Nat`, representing a countable family of agents;
- `bias n` is the local prior bias of agent `n`;
- `trust n` is the influence weight from agent `n` to agent `n + 1`.

Unlike the uniform belief line, the influence weights may vary from agent to
agent.  The semantics is still unique whenever the per-agent incoming trust
budget is uniformly bounded below the Dobrushin threshold.

Positive example: a distributed sense-making process with heterogeneous but
uniformly bounded trust weights has a unique global equilibrium.

Negative example: if some agents participate in an arbitrarily strong
reinforcing echo chamber, the present theorem does not guarantee uniqueness.
-/


@[expose] public section

namespace Mettapedia.Logic.MarkovLogicInfiniteWorldOfViews

open scoped BigOperators ENNReal
open MeasureTheory
open Mettapedia.Logic.MarkovLogicClauseSemantics
open Mettapedia.Logic.MarkovLogicClauseFactorGraph
open Mettapedia.Logic.MarkovLogicInfiniteFiniteVolume
open Mettapedia.Logic.MarkovLogicInfiniteSpecification
open Mettapedia.Logic.MarkovLogicInfiniteFixedRegionDLR
open Mettapedia.Logic.MarkovLogicInfiniteBoundaryStability
open Mettapedia.Logic.MarkovLogicInfiniteUniqueness
open Mettapedia.Logic.MarkovLogicInfiniteUniqueness.ClassicalInfiniteGroundMLNSpec
open Mettapedia.Logic.MarkovLogicInfiniteWorldModel
open Mettapedia.Logic.MarkovLogicInfiniteBeliefLineExample

/-- Heterogeneous world-of-views specification: one prior weight per agent and
one trust weight per directed neighbour influence edge. -/
noncomputable def worldOfViewsClassicalSpec
    (bias trust : Nat → ℝ) :
    ClassicalInfiniteGroundMLNSpec Nat BeliefClauseId where
  clause := beliefLineClause
  logWeight j := match j with
    | .prior n => bias n
    | .influence n => trust n
  regionSupport := beliefLineRegionSupport
  regionSupport_sound := fun hj => beliefLineRegionSupport_sound hj
  regionSupport_complete := fun hj => beliefLineRegionSupport_complete hj

/-- Each incident influence clause contributes its absolute trust weight.
The coincident predecessor index at zero is counted once. -/
theorem worldOfViewsClassicalSpec_atomTotalInfluence (bias trust : Nat → ℝ) (a : Nat) :
    (worldOfViewsClassicalSpec bias trust).atomTotalInfluence a =
      ∑ n ∈ ({a, a.pred} : Finset Nat), |trust n| := by
  let edge : Nat ↪ BeliefClauseId :=
    ⟨BeliefClauseId.influence, fun _ _ eq => BeliefClauseId.influence.inj eq⟩
  have edgeAt (n : Nat) : edge n = .influence n := rfl
  let indices : Finset Nat := {a, a.pred}
  have support : (worldOfViewsClassicalSpec bias trust).regionSupport ({a} : Finset Nat) =
      insert (.prior a) (indices.map edge) := by
    ext c
    cases c <;> simp [worldOfViewsClassicalSpec, beliefLineRegionSupport, indices, edgeAt]
  have fresh : BeliefClauseId.prior a ∉ indices.map edge := by simp [indices, edgeAt]
  rw [ClassicalInfiniteGroundMLNSpec.atomTotalInfluence, support, Finset.sum_insert fresh]
  simp only [Finset.sum_map, edgeAt]
  simp [indices, ClassicalInfiniteGroundMLNSpec.clauseInfluenceContribution,
    worldOfViewsClassicalSpec, beliefLineClause]

/-- A bound on the two incident trust weights bounds the Dobrushin row. -/
theorem worldOfViewsClassicalSpec_uniformSmallTotalInfluence
    {bias trust : Nat → ℝ}
    (htrust :
      ∃ C : ℝ, 0 ≤ C ∧ C < 1 ∧
        ∀ n : Nat, (|trust n| + |trust (Nat.pred n)|) / 2 ≤ C) :
    (worldOfViewsClassicalSpec bias trust).PaperUniformSmallTotalInfluence := by
  rcases htrust with ⟨C, nonneg, small, row⟩
  refine ⟨C, nonneg, small, fun a => ?_⟩
  rw [ClassicalInfiniteGroundMLNSpec.dobrushinRowSum_eq_half_total,
    worldOfViewsClassicalSpec_atomTotalInfluence]
  have sum_le : (∑ n ∈ ({a, a.pred} : Finset Nat), |trust n|) ≤ |trust a| + |trust a.pred| := by
    by_cases coincides : a = a.pred
    · have atStart : a = 0 := by
        by_contra notZero
        exact (Nat.ne_of_lt (Nat.pred_lt notZero)) coincides.symm
      subst a
      simp [abs_nonneg]
    · rw [Finset.sum_pair coincides]
  linarith [row a]

/-- Existence for the heterogeneous world-of-views MLN. -/
theorem exists_worldOfViews_fixedRegionCylinderDLR
    (bias trust : Nat → ℝ) (ξ : BoundaryCondition Nat) :
    ∃ μ : Measure (InfiniteWorld Nat),
      ∃ _ : IsProbabilityMeasure μ,
        FixedRegionCylinderDLR
          (worldOfViewsClassicalSpec bias trust).toStrictlyPositiveInfiniteGroundMLNSpec μ := by
  simpa using
    (worldOfViewsClassicalSpec bias trust).exists_fixedRegionCylinderDLR_of_equiv
      beliefLineExhaustion ξ (Equiv.refl Nat)

/-- End-to-end uniqueness for heterogeneous world-of-views models. -/
theorem worldOfViews_uniqueMeasure
    {bias trust : Nat → ℝ}
    (htrust :
      ∃ C : ℝ, 0 ≤ C ∧ C < 1 ∧
        ∀ n : Nat, (|trust n| + |trust (Nat.pred n)|) / 2 ≤ C) :
    (worldOfViewsClassicalSpec bias trust).PaperUniqueMeasure :=
  (worldOfViewsClassicalSpec bias trust).paperUniformSmallTotalInfluence_implies_paperUniqueMeasure
    (worldOfViewsClassicalSpec_uniformSmallTotalInfluence htrust)

/-- The WM bridge is specification-determined under the same trust-budget
hypothesis. -/
theorem worldOfViews_wmBridge_unique
    {bias trust : Nat → ℝ}
    (htrust :
      ∃ C : ℝ, 0 ≤ C ∧ C < 1 ∧
        ∀ n : Nat, (|trust n| + |trust (Nat.pred n)|) / 2 ≤ C)
    (μ ν : ProbabilityMeasure (InfiniteWorld Nat))
    (hμ : FixedRegionCylinderDLR
      (worldOfViewsClassicalSpec bias trust).toStrictlyPositiveInfiniteGroundMLNSpec
      (μ : Measure (InfiniteWorld Nat)))
    (hν : FixedRegionCylinderDLR
      (worldOfViewsClassicalSpec bias trust).toStrictlyPositiveInfiniteGroundMLNSpec
      (ν : Measure (InfiniteWorld Nat)))
    (q : ConstraintQuery Nat) :
    (infiniteMLNMassSemantics (worldOfViewsClassicalSpec bias trust) μ hμ).queryProb q =
    (infiniteMLNMassSemantics (worldOfViewsClassicalSpec bias trust) ν hν).queryProb q :=
  infiniteMLN_queryStrength_unique_of_uniform
    (worldOfViewsClassicalSpec bias trust)
    (worldOfViewsClassicalSpec_uniformSmallTotalInfluence htrust)
    μ ν hμ hν q

/-- Quantitative local boundary-insensitivity for world-of-views queries. -/
theorem worldOfViews_localQueryDiscrepancy_le_geometric
    {bias trust : Nat → ℝ}
    (htrust :
      ∃ C : ℝ, 0 ≤ C ∧ C < 1 ∧
        ∀ n : Nat, (|trust n| + |trust (Nat.pred n)|) / 2 ≤ C)
    (μ ν : ProbabilityMeasure (InfiniteWorld Nat))
    (hμ : FixedRegionCylinderDLR
      (worldOfViewsClassicalSpec bias trust).toStrictlyPositiveInfiniteGroundMLNSpec
      (μ : Measure (InfiniteWorld Nat)))
    (hν : FixedRegionCylinderDLR
      (worldOfViewsClassicalSpec bias trust).toStrictlyPositiveInfiniteGroundMLNSpec
      (ν : Measure (InfiniteWorld Nat)))
    (Δ : Region Nat)
    (q : LocalConstraintQuery Nat Δ) :
    ∃ C : ℝ, 0 ≤ C ∧ C < 1 ∧
      ∀ n : ℕ,
        (worldOfViewsClassicalSpec bias trust).finiteRegionLocalQueryDiscrepancy μ ν Δ q
          ≤ 2 * (Δ.card : ℝ) * C ^ n := by
  exact finiteRegionLocalQueryDiscrepancy_le_geometric_of_uniformSmallTotalInfluence
    (M := worldOfViewsClassicalSpec bias trust)
    (worldOfViewsClassicalSpec_uniformSmallTotalInfluence htrust)
    μ ν hμ hν Δ q

end Mettapedia.Logic.MarkovLogicInfiniteWorldOfViews
