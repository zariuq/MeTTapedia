module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ExchangeCase
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# What an exchange observation tells us about a sampled carrier

The sampling space need not enumerate structures or assign mass uniformly.
The measure inequalities also hold for outer measures of nonmeasurable
events. Read them as probabilities when the events are measurable and the
measure is a probability measure.
-/

@[expose] public section

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ExchangeCase

open MeasureTheory

theorem infinite_of_obsBAC (M : ExchangeModel) (h : M.SatisfiesRules) (obs : M.ObsBAC) :
    Infinite M.D :=
  not_finite_iff_infinite.mp fun _ => exchange_no_finite_model_obsBAC M h obs

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (sample : Ω → ExchangeModel)

/-- The laws need only hold almost surely. -/
theorem measure_obsBAC_le_infinite (lawful : ∀ᵐ ω ∂μ, (sample ω).SatisfiesRules) :
    μ {ω | (sample ω).ObsBAC} ≤ μ {ω | Infinite (sample ω).D} :=
  measure_mono_ae (lawful.mono fun ω h => infinite_of_obsBAC (sample ω) h)

/-- A positive report costs either an infinite carrier, a broken law, or a
false positive. No independence of these events is needed. -/
theorem measure_report_le (report : Set Ω) :
    μ report ≤ μ {ω | Infinite (sample ω).D} + μ {ω | ¬ (sample ω).SatisfiesRules} +
      μ {ω | ω ∈ report ∧ ¬ (sample ω).ObsBAC} := by
  let I := {ω | Infinite (sample ω).D}
  let B := {ω | ¬ (sample ω).SatisfiesRules}
  let F := {ω | ω ∈ report ∧ ¬ (sample ω).ObsBAC}
  have cover : report ⊆ I ∪ B ∪ F := by
    intro ω h
    by_cases obs : (sample ω).ObsBAC
    · left
      by_cases good : (sample ω).SatisfiesRules
      · exact Or.inl (infinite_of_obsBAC _ good obs)
      · exact Or.inr good
    · exact Or.inr ⟨h, obs⟩
  exact (measure_mono cover).trans ((measure_union_le (I ∪ B) F).trans
    (add_le_add_left (measure_union_le I B) _))

/-- Neither observation, even taken together, determines finiteness.
The singleton and an infinite identity algebra give the same two negatives. -/
theorem same_observations_different_finiteness :
    ∃ M N : ExchangeModel, M.SatisfiesRules ∧ N.SatisfiesRules ∧ Finite M.D ∧ Infinite N.D ∧
      (M.ObsBC ↔ N.ObsBC) ∧ (M.ObsBAC ↔ N.ObsBAC) := by
  let N : ExchangeModel := ⟨ℕ, id, id, id, id, 0⟩
  refine ⟨unitCollapseModel, N, unitCollapseModel_satisfies, ⟨fun _ => rfl, fun _ => rfl⟩,
    inferInstanceAs (Finite PUnit), inferInstanceAs (Infinite ℕ), ?_, ?_⟩
  · simp [ExchangeModel.ObsBC, unitCollapseModel, N]
  · simp [ExchangeModel.ObsBAC, unitCollapseModel, N]

#print axioms measure_obsBAC_le_infinite
#print axioms measure_report_le
#print axioms same_observations_different_finiteness

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ExchangeCase
