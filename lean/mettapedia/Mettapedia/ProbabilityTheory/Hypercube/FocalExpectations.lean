module

public import Mettapedia.ProbabilityTheory.Hypercube.FiniteBelief

/-! # The full expectation interval of a finite belief assignment

A focal mass can be distributed arbitrarily among the elements of its
focal set. For any real-valued payoff the least expectation assigns each
mass to a minimizer on that set, and the greatest assigns it to a
maximizer. Interpolating the two allocations realizes every value between.
-/

@[expose] public section

namespace Mettapedia.ProbabilityTheory.Hypercube.FocalExpectations

open Mettapedia.ProbabilityTheory.BeliefFunctions Mettapedia.InformationTheory
open FiniteCredal (expectation)
variable {X : Type*} [Fintype X] [DecidableEq X]

abbrev Choice (X : Type*) := (A : Finset X) → A.Nonempty → {x // x ∈ A}

noncomputable def leastPoint (f : X → ℝ) : Choice X := fun A h =>
  let witness := Finset.exists_min_image A f h
  ⟨witness.choose,witness.choose_spec.1⟩

omit [Fintype X] [DecidableEq X] in
theorem least_point_le (f : X → ℝ) (A : Finset X) (h : A.Nonempty) {x : X} (mem : x ∈ A) :
    f (leastPoint f A h) ≤ f x := (Finset.exists_min_image A f h).choose_spec.2 x mem

noncomputable def cost (m : MassFunction X) (f : X → ℝ) (choose : Choice X) : ℝ :=
  ∑ A, if h : A.Nonempty then m.m A * f (choose A h) else 0

noncomputable def lower (m : MassFunction X) (f : X → ℝ) := cost m f (leastPoint f)
noncomputable def upper (m : MassFunction X) (f : X → ℝ) := -lower m (fun x => -f x)

private theorem by_focal {m : MassFunction X} (a : Allocation m) (f : X → ℝ) :
    expectation a.distribution f = ∑ A, ∑ x, a.weight A x * f x := by
  simp only [expectation,Allocation.distribution,Finset.sum_mul]
  exact Finset.sum_comm

theorem chosen_cost (m : MassFunction X) (f : X → ℝ) (choose : Choice X) :
    expectation (Allocation.concentrate m choose).distribution f = cost m f choose := by
  classical
  rw [by_focal,cost]
  apply Finset.sum_congr rfl
  intro A _
  by_cases nonempty : A.Nonempty
  · simp [Allocation.concentrate,nonempty,ite_mul]
  · simp [Allocation.concentrate,nonempty]

theorem lower_bound {m : MassFunction X} (a : Allocation m) (f : X → ℝ) :
    lower m f ≤ expectation a.distribution f := by
  rw [by_focal,lower,cost]
  apply Finset.sum_le_sum
  intro A _
  by_cases nonempty : A.Nonempty
  · rw [dite_eq_left nonempty, ← a.total A,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    by_cases inside : x ∈ A
    · exact mul_le_mul_of_nonneg_left (least_point_le f A nonempty inside) (a.nonneg A x)
    · simp [a.supported A x inside]
  · have empty := Finset.not_nonempty_iff_eq_empty.mp nonempty
    subst A
    simp [a.supported]

omit [DecidableEq X] in
private theorem neg_expectation (p : Prob X) (f : X → ℝ) :
    expectation p (fun x => -f x) = -expectation p f := by simp [expectation,Finset.sum_neg_distrib]

theorem upper_bound {m : MassFunction X} (a : Allocation m) (f : X → ℝ) :
    expectation a.distribution f ≤ upper m f := by
  have lowerNeg := lower_bound a (fun x => -f x)
  rw [neg_expectation] at lowerNeg
  unfold upper
  linarith

theorem attained (m : MassFunction X) (f : X → ℝ) :
    ∃ a b : Allocation m, expectation a.distribution f = lower m f ∧ expectation b.distribution f = upper m f := by
  let b := Allocation.concentrate m (leastPoint (fun x => -f x))
  refine ⟨Allocation.concentrate m (leastPoint f), b, chosen_cost m f (leastPoint f),?_⟩
  have upperEq := chosen_cost m (fun x => -f x) (leastPoint (fun x => -f x))
  rw [neg_expectation] at upperEq
  change expectation b.distribution f = -cost m (fun x => -f x) (leastPoint (fun x => -f x))
  change -expectation b.distribution f = _ at upperEq
  linarith

def mix {m : MassFunction X} (a b : Allocation m) (w : ℝ) (zero : 0 ≤ w) (one : w ≤ 1) : Allocation m where
  weight A x := (1-w) * a.weight A x + w * b.weight A x
  nonneg A x := add_nonneg (mul_nonneg (sub_nonneg.mpr one) (a.nonneg A x)) (mul_nonneg zero (b.nonneg A x))
  supported A x miss := by simp [a.supported A x miss,b.supported A x miss]
  total A := by simp [Finset.sum_add_distrib, ← Finset.mul_sum,a.total,b.total]; ring

theorem mix_expectation {m : MassFunction X} (a b : Allocation m) (w : ℝ) (zero : 0 ≤ w) (one : w ≤ 1) (f : X → ℝ) :
    expectation (mix a b w zero one).distribution f =
      (1-w) * expectation a.distribution f + w * expectation b.distribution f := by
  simp only [by_focal,mix,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]

theorem range_eq_interval (m : MassFunction X) (f : X → ℝ) :
    (fun p => expectation p f) '' credalSet m = Set.Icc (lower m f) (upper m f) := by
  ext v
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨lower_bound a f,upper_bound a f⟩
  · rintro ⟨lo,hi⟩
    obtain ⟨a,b,minimal,maximal⟩ := attained m f
    by_cases equal : lower m f = upper m f
    · exact ⟨_,⟨a,rfl⟩,minimal.trans (le_antisymm lo (hi.trans equal.ge))⟩
    · have gap : 0 < upper m f - lower m f := sub_pos.mpr (lt_of_le_of_ne (lo.trans hi) equal)
      let w := (v - lower m f) / (upper m f - lower m f)
      have nonnegative : 0 ≤ w := div_nonneg (sub_nonneg.mpr lo) gap.le
      have unit : w ≤ 1 := (div_le_one gap).mpr (sub_le_sub_right hi _)
      refine ⟨_,⟨mix a b w nonnegative unit,rfl⟩,?_⟩
      change expectation (mix a b w nonnegative unit).distribution f = v
      rw [mix_expectation,minimal,maximal]
      dsimp [w]
      field_simp [gap.ne']
      ring

end Mettapedia.ProbabilityTheory.Hypercube.FocalExpectations
