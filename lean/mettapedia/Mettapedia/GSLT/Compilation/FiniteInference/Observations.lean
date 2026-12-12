module

public import Mettapedia.GSLT.Compilation.FiniteInference.Quantum
public import Mettapedia.OSLF.Framework.DerivedModalities

@[expose] public section

/-!
# Possibility and event probabilities

The ungraded future modality of the support relation agrees with strictly
positive event probability for a finite stochastic kernel. The corresponding
amplitude calculation can have a zero Born readout even when both
contributions are nonzero.
-/

namespace Mettapedia.GSLT.Compilation.FiniteInference

open Mettapedia.InformationTheory
open Mettapedia.ProbabilityTheory.Hypercube.FiniteCredal
open Mettapedia.OSLF.Framework.DerivedModalities

variable {X : Type*} [Fintype X] [DecidableEq X]

def supportSpan (kernel : X → Prob X) : ReductionSpan X where
  Edge := {p : X × X // 0 < (kernel p.1).1 p.2}
  source p := p.1.1
  target p := p.1.2

theorem diamond_iff_positive (kernel : X → Prob X) (event : Finset X) (state : X) :
    derivedDiamond (supportSpan kernel) (· ∈ event) state ↔
      0 < eventProbability (kernel state) event := by
  rw [eventProbability_eq_sum, Finset.sum_pos_iff_of_nonneg (fun x _ => (kernel state).2.1 x)]
  constructor
  · rintro ⟨⟨⟨x, y⟩, probability⟩, same, inside⟩
    change x = state at same
    subst x
    exact ⟨y, inside, probability⟩
  · rintro ⟨y, inside, probability⟩
    exact ⟨⟨(state, y), probability⟩, rfl, inside⟩

theorem threshold_monotone (kernel : X → Prob X) (state : X) {a b : Finset X}
    (contained : a ⊆ b) (threshold : ℝ) (holds : threshold ≤ eventProbability (kernel state) a) :
    threshold ≤ eventProbability (kernel state) b := by
  rw [eventProbability_eq_sum] at holds ⊢
  exact holds.trans (Finset.sum_le_sum_of_subset_of_nonneg contained fun x _ _ => (kernel state).2.1 x)

theorem nonzero_paths_can_cancel (z : ℂ) (nonzero : z ≠ 0) :
    0 < Complex.normSq z ∧ 0 < Complex.normSq (-z) ∧ Complex.normSq (z + (-z)) = 0 := by
  exact ⟨Complex.normSq_pos.mpr nonzero, Complex.normSq_pos.mpr (neg_ne_zero.mpr nonzero), by simp⟩

end Mettapedia.GSLT.Compilation.FiniteInference

end
