module

public import Mettapedia.ProbabilityTheory.Hypercube.QualitativeFirstPassage
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # A nonsingular linear system for eventual hitting probabilities

Targets have value one. States from which a target is impossible have
value zero. At the remaining states the value is the average of the next
values under the stochastic row. The zero boundary on impossible states
removes otherwise undetermined harmonic constants on closed classes.
-/

@[expose] public section

namespace Mettapedia.ProbabilityTheory.Hypercube.FirstPassageEquations

open Mettapedia.InformationTheory QualitativeFirstPassage
open scoped Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]
variable (K : X → Prob X) (goal active : X → Bool)

def CoherentSelection := ∀ x, active x = true ↔ goal x = false ∧
  ∃ t, Reach K goal x t ∧ goal t = true

theorem reachable_selection (rows : X → Finset X) (support : ∀ x y, y ∈ rows x ↔ 0 < (K x).1 y) :
    CoherentSelection K goal (fun x => !goal x && possible rows goal x) := by
  intro x
  rw [Bool.and_eq_true,possible_iff K goal rows support,positive_iff]
  simp

def coefficient {R : Type*} [Ring R] (weights : Matrix X X R) (active : X → Bool) : Matrix X X R :=
  1 - Matrix.of (fun x y => if active x then weights x y else 0)

def boundary {R : Type*} [Zero R] [One R] (goal : X → Bool) (x : X) : R := if goal x then 1 else 0

theorem coefficient_row {R : Type*} [CommRing R] (weights : Matrix X X R) (active : X → Bool) (v : X → R) (x : X) :
    (coefficient weights active *ᵥ v) x = if active x then v x - ∑ y, weights x y * v y else v x := by
  rw [coefficient, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  cases h : active x <;> simp [Matrix.mulVec,dotProduct,h]

abbrev weightsOf := Matrix.of (fun x y => (K x).1 y)

theorem solves (selected : CoherentSelection K goal active) :
    coefficient (weightsOf K) active *ᵥ limit K goal = boundary goal := by
  funext x
  rw [coefficient_row]
  cases h : active x with
  | true =>
    obtain ⟨outside,_⟩ := (selected x).mp h
    simp [weightsOf,boundary,outside,harmonic K goal outside]
  | false =>
    cases hit : goal x with
    | true => simp [boundary,hit,at_goal K goal hit]
    | false =>
      have impossible : ¬ 0 < limit K goal x := fun yes =>
        (Bool.false_ne_true (h.symm.trans ((selected x).mpr ⟨hit,(positive_iff K goal x).mp yes⟩)))
      simp [boundary,hit,le_antisymm (le_of_not_gt impossible) (limit_range K goal x).1]

omit [DecidableEq X] in
private theorem nonpositive (selected : CoherentSelection K goal active) (v : X → ℝ)
    (pinned : ∀ x, active x = false → v x = 0)
    (average : ∀ x, active x = true → v x = ∑ y, (K x).1 y * v y) (s : X) : v s ≤ 0 := by
  classical
  by_contra! positive
  obtain ⟨u,_,maximum⟩ := Finset.exists_max_image Finset.univ v ⟨s,Finset.mem_univ _⟩
  have above (x : X) : v x ≤ v u := maximum x (Finset.mem_univ _)
  have uPos := positive.trans_le (above s)
  have isActive (x : X) (pos : 0 < v x) : active x = true := by
    cases state : active x
    · exact (pos.ne' (pinned x state)).elim
    · rfl
  obtain ⟨_,t,path,target⟩ := (selected u).mp (isActive u uPos)
  have same : v t = v u := by
    clear target
    induction path with
    | refl => rfl
    | @tail y z _ edge eq =>
      have avg : (∑ x, (K y).1 x * (-v x)) = -v u := by
        simp only [mul_neg,Finset.sum_neg_distrib, ← average y (isActive y (eq.symm ▸ uPos)),eq]
      exact neg_inj.mp (support_minimum (K y) (fun x => -v x) (-v u)
        (fun x _ => neg_le_neg (above x)) avg edge.2)
  have outside := ((selected t).mp (isActive t (same.symm ▸ uPos))).1
  simp [target] at outside

theorem homogeneous_zero (selected : CoherentSelection K goal active) (v : X → ℝ)
    (zero : coefficient (weightsOf K) active *ᵥ v = 0) : v = 0 := by
  have pinned (x : X) (outside : active x = false) : v x = 0 := by
    simpa [coefficient_row,outside] using congrFun zero x
  have average (x : X) (inside : active x = true) : v x = ∑ y, (K x).1 y * v y := by
    have row := congrFun zero x
    simpa [coefficient_row,inside,weightsOf,sub_eq_zero] using row
  funext x
  apply le_antisymm (nonpositive K goal active selected v pinned average x)
  have neg := nonpositive K goal active selected (fun y => -v y)
    (fun y h => by simp [pinned y h])
    (fun y h => by simp only [mul_neg,Finset.sum_neg_distrib, ← average y h]) x
  exact neg_nonpos.mp neg

theorem nonsingular (selected : CoherentSelection K goal active) :
    (coefficient (weightsOf K) active).det ≠ 0 := by
  intro singular
  obtain ⟨v,nontrivial,zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr singular
  exact nontrivial (homogeneous_zero K goal active selected v zero)

theorem cramer_value (selected : CoherentSelection K goal active) (x : X) :
    let A := coefficient (weightsOf K) active
    (A.updateCol x (boundary goal)).det / A.det = limit K goal x := by
  let A := coefficient (weightsOf K) active
  have sol : A *ᵥ limit K goal = boundary goal := solves K goal active selected
  have scaled : A.cramer (boundary goal) = A.det • limit K goal := by
    rw [← sol,Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
      Matrix.smul_mulVec,Matrix.one_mulVec]
  change (A.updateCol x (boundary goal)).det / A.det = _
  rw [← Matrix.cramer_apply,scaled, Pi.smul_apply, smul_eq_mul]
  exact mul_div_cancel_left₀ _ (nonsingular K goal active selected)

end Mettapedia.ProbabilityTheory.Hypercube.FirstPassageEquations
