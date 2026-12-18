module

public import Mettapedia.GSLT.Scope.ReadoutDescent
public import Mettapedia.GSLT.Dynamics.WeightedResumption
public import Mettapedia.Algebra.RationalComplexAmplitude

/-!
# Views of weighted contributions

Readouts use the existing descent law. Erasing coefficients preserves physical
occurrence existence. A total coefficient can forget multiplicity, and an
answer-only view can forget coefficient totals. Cancellation separates the
existence of contributing work from nonzero aggregate support.

Equal Born intensity does not determine interference with a later amplitude:
the phase distinction must remain available for that consumer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Scope.WeightedReadout

open scoped QuadraticAlgebra

open Mettapedia.GSLT.Core.NonFactorization
open Mettapedia.GSLT.Dynamics
open Mettapedia.GSLT.Dynamics.WeightedResumption
open Mettapedia.Algebra.RationalComplexAmplitude

universe u v

theorem occurrence_existence_factors_erasure {Answer : Type u} {V : Type v} :
    Factors (eraseCoefficients (Answer := Answer) (V := V))
      (fun answers => answers ≠ []) := by
  refine ⟨fun answers => answers ≠ [], fun answers => ?_⟩
  simp [eraseCoefficients]

def twoContributions : Contributions Unit Nat := [((), 2), ((), 3)]
def oneContribution : Contributions Unit Nat := [((), 5)]

theorem same_total_different_multiplicity :
    total twoContributions = total oneContribution ∧
      twoContributions.length ≠ oneContribution.length := by decide +kernel

theorem multiplicity_not_factors_total :
    ¬ Factors (total (Answer := Unit) (V := Nat)) List.length :=
  NonTrivialFiber.not_factors
    ⟨twoContributions, oneContribution, same_total_different_multiplicity.1,
      same_total_different_multiplicity.2⟩

theorem total_not_factors_answer_erasure :
    ¬ Factors (eraseCoefficients (Answer := Unit) (V := Nat)) total := by
  apply NonTrivialFiber.not_factors
  exact ⟨[((), 1)], [((), 2)], rfl, by decide +kernel⟩

/-- At total five, there may be two occurrences, but that is not certain. -/
theorem aggregate_liftings_disagree :
    total twoContributions ∈ total '' {answers : Contributions Unit Nat | 2 ≤ answers.length} ∧
      total twoContributions ∉ Set.kernImage total
        {answers : Contributions Unit Nat | 2 ≤ answers.length} := by
  refine ⟨⟨twoContributions, by decide +kernel, rfl⟩, ?_⟩
  intro allRepresentatives
  have tooShort := allRepresentatives (x := oneContribution)
    same_total_different_multiplicity.1.symm
  norm_num [oneContribution] at tooShort

def cancellingContributions : Contributions Unit Amplitude := [((), 1), ((), -1)]

theorem cancellation_retains_occurrences :
    total cancellingContributions = total ([] : Contributions Unit Amplitude) ∧
      eraseCoefficients cancellingContributions = [(), ()] := by
  simp [total, cancellingContributions, SemiringTraversal.weightSum, eraseCoefficients]

/-- A nonzero aggregate is insufficient to recover physical reachability in
an algebra that permits cancellation. -/
theorem occurrence_existence_not_factors_complex_total :
    ¬ Factors (total (Answer := Unit) (V := Amplitude)) (fun answers => answers ≠ []) :=
  (NonTrivialFiber.ofProp cancellation_retains_occurrences.1
    (by simp [cancellingContributions]) (by simp)).not_factors

def interferenceAfter (amplitude : Amplitude) : ℚ := born (amplitude + 1)

theorem same_intensity_different_future_interference :
    born (1 : Amplitude) = born (-1) ∧ interferenceAfter 1 ≠ interferenceAfter (-1) := by
  constructor
  · norm_num [born, QuadraticAlgebra.norm_def, Amplitude]
  · norm_num [interferenceAfter, born, QuadraticAlgebra.norm_def, Amplitude]

theorem future_interference_not_factors_born : ¬ Factors born interferenceAfter :=
  NonTrivialFiber.not_factors
    ⟨1, -1, same_intensity_different_future_interference.1,
      same_intensity_different_future_interference.2⟩

section Coupling

variable {I : Type u} {R : Type v} [Semiring R]

/-- Difference between charging a choice once and drawing independently
at two uses. Indices name occurrences, not necessarily distinct values.
The order of multiplication matters; addition is commutative. -/
theorem reuse_iff (s : Finset I) (w : I → R) :
    (∀ pay : I → I → R, (∑ i ∈ s, w i * pay i i) =
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * pay i j) ↔
      (∀ i ∈ s, w i * w i = w i) ∧
        ∀ i ∈ s, ∀ j ∈ s, i ≠ j → w i * w j = 0 := by
  classical
  constructor
  · intro same
    have single (i j : I) (hi : i ∈ s) (hj : j ∈ s) :
        (if i = j then w i else 0) = w i * w j := by
      have h := same (fun a b => if i = a then if j = b then 1 else 0 else 0)
      simpa [mul_ite, hi, hj, Finset.sum_ite_of_true, eq_comm] using h
    exact ⟨fun i hi => by simpa using (single i i hi hi).symm,
      fun i hi j hj ne => by simpa [ne] using (single i j hi hj).symm⟩
  · rintro ⟨diag, cross⟩ pay
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single_of_mem i hi, diag i hi]
    intro j hj ne
    rw [cross i hi j hj ne.symm, zero_mul]

/-- At unit mass the mixed entries alone decide the diagonal law. -/
theorem diagonal_of_no_cross (s : Finset I) (w : I → R)
    (normalized : ∑ i ∈ s, w i = 1)
    (cross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → w i * w j = 0) :
    ∀ i ∈ s, w i * w i = w i := by
  intro i hi
  have eq := congrArg (w i * ·) normalized
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi, mul_one] at eq
  · exact eq
  · exact fun j hj ne => cross i hi j hj ne.symm

/-- Over a nontrivial semiring without zero divisors, normalized
independent draws pass every shared-draw test exactly for a point mass. -/
theorem reuse_iff_point [Nontrivial R] [NoZeroDivisors R] (s : Finset I) (w : I → R)
    (normalized : ∑ i ∈ s, w i = 1) :
    (∀ pay : I → I → R, (∑ i ∈ s, w i * pay i i) =
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * pay i j) ↔
      ∃ i ∈ s, w i = 1 ∧ ∀ j ∈ s, j ≠ i → w j = 0 := by
  rw [reuse_iff]
  constructor
  · intro test
    obtain ⟨i, hi, nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (normalized ▸
      (one_ne_zero : (1 : R) ≠ 0) : ∑ x ∈ s, w x ≠ 0)
    have rest (j) (hj : j ∈ s) (ne : j ≠ i) : w j = 0 :=
      (mul_eq_zero.mp (test.2 i hi j hj ne.symm)).resolve_left nz
    rw [Finset.sum_eq_single_of_mem i hi rest] at normalized
    exact ⟨i, hi, normalized, rest⟩
  · rintro ⟨i, _, _, rest⟩
    have cross (a) (ha : a ∈ s) (b) (hb : b ∈ s) (ne : a ≠ b) : w a * w b = 0 := by
      by_cases h : a = i
      · rw [rest b hb (h ▸ ne.symm), mul_zero]
      · rw [rest a ha h, zero_mul]
    exact ⟨diagonal_of_no_cross s w normalized cross, cross⟩

/-- Two bookkeeping coordinates can each see a different deterministic
answer. Both weights are nonzero and the point-mass conclusion fails. -/
theorem coordinate_reuse :
    let w : Bool → ℕ × ℕ := fun b => if b then (1, 0) else (0, 1)
    let s : Finset Bool := {false, true}
    (∑ i ∈ s, w i) = 1 ∧ (∀ i, w i ≠ 0) ∧ (∀ i, w i ≠ 1) ∧
      ∀ pay : Bool → Bool → ℕ × ℕ, (∑ i ∈ s, w i * pay i i) =
        ∑ i ∈ s, ∑ j ∈ s, w i * w j * pay i j := by
  intro w s
  refine ⟨?_, ?_, ?_, (reuse_iff s w).mpr ?_⟩
  all_goals decide +kernel +revert

end Coupling

end Mettapedia.GSLT.Scope.WeightedReadout
