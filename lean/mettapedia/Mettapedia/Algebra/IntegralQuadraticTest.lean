module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# An integral test for nonnegativity on every real vector

The test eliminates the first coordinate of a symmetric matrix at each
step. At a positive pivot it uses a scaled Schur complement to keep
every coefficient integral. Zero pivots must have a vanishing border.
No division or eigenvalue approximation is needed by the test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Algebra.IntegralQuadraticTest

abbrev Form (n : ℕ) := Fin n → Fin n → ℤ

variable {n : ℕ}

def Symm (A : Form n) : Prop := ∀ i j, A i j = A j i
def eval (A : Form n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j : ℝ) * x i * x j
def Nonnegative (A : Form n) : Prop := ∀ x, 0 ≤ eval A x

def tail (A : Form (n+1)) : Form n := fun i j => A i.succ j.succ

def lower (A : Form (n+1)) : Form n := fun i j =>
  A 0 0 * A i.succ j.succ - A 0 i.succ * A 0 j.succ

def border (A : Form (n+1)) (x : Fin n → ℝ) : ℝ :=
  ∑ j, (A 0 j.succ : ℝ) * x j

def check : {m : ℕ} → Form m → Bool
  | 0, _ => true
  | _ + 1, A =>
    if A 0 0 < 0 then false
    else if A 0 0 = 0 then decide (∀ j : Fin _, A 0 j.succ = 0) && check (tail A)
    else check (lower A)

theorem split_first (A : Form (n+1)) (h : Symm A) (z : ℝ) (x : Fin n → ℝ) :
    eval A (Fin.cons z x) =
      (A 0 0 : ℝ) * z ^ 2 + 2 * z * border A x + eval (tail A) x := by
  simp only [eval, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib,
    tail, border]
  simp_rw [h _ 0]
  have factor : ∀ i : Fin n, (A 0 i.succ : ℝ) * z * x i =
      (A 0 i.succ : ℝ) * x i * z := fun i => by ring
  simp only [factor, ← Finset.sum_mul]
  ring

theorem reduced (A : Form (n+1)) (x : Fin n → ℝ) :
    eval (lower A) x = (A 0 0 : ℝ) * eval (tail A) x - border A x ^ 2 := by
  simp only [eval, lower, tail, border, pow_two, Int.cast_sub, Int.cast_mul,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem pivot_nonneg (A : Form (n+1)) (h : Symm A) (pos : Nonnegative A) :
    0 ≤ A 0 0 := by
  have x := pos (Fin.cons (1 : ℝ) (fun _ => 0))
  rw [split_first _ h] at x
  simpa [border, eval] using x

theorem zero_pivot (A : Form (n+1)) (h : Symm A) (zero : A 0 0 = 0) :
    Nonnegative A ↔ (∀ j : Fin n, A 0 j.succ = 0) ∧ Nonnegative (tail A) := by
  constructor
  · intro nonneg
    constructor
    · intro j
      by_contra bad
      let x : Fin n → ℝ := fun i => if i = j then 1 else 0
      have off : border A x ≠ 0 := by simpa [border,x] using bad
      let z := -(eval (tail A) x + 1) / (2 * border A x)
      have small : 2 * z * border A x = -(eval (tail A) x + 1) := by
        dsimp only [z]
        field_simp
      have test := nonneg (Fin.cons z x)
      rw [split_first _ h, zero, Int.cast_zero, small] at test
      linarith
    · intro x
      have test := nonneg (Fin.cons (0 : ℝ) x)
      simpa only [split_first _ h, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul,
        zero_add] using test
  · rintro ⟨off, t⟩ v
    rw [← Fin.cons_self_tail v, split_first _ h]
    simpa [zero, border, off] using t (Fin.tail v)

theorem square (A : Form (n+1)) (h : Symm A) (z : ℝ) (x : Fin n → ℝ) :
    (A 0 0 : ℝ) * eval A (Fin.cons z x) =
      ((A 0 0 : ℝ) * z + border A x)^2 + eval (lower A) x := by
  rw [split_first _ h, reduced]
  ring

theorem positive_pivot (A : Form (n+1)) (h : Symm A) (pos : 0 < A 0 0) :
    Nonnegative A ↔ Nonnegative (lower A) := by
  have p : 0 < (A 0 0 : ℝ) := by exact_mod_cast pos
  constructor
  · intro nonneg x
    let z := -border A x / (A 0 0 : ℝ)
    have cancel : (A 0 0 : ℝ) * z + border A x = 0 := by
      dsimp only [z]
      field_simp
      ring
    have test := mul_nonneg p.le (nonneg (Fin.cons z x))
    rw [square _ h, cancel] at test
    simpa using test
  · intro reduced_nonnegative v
    rw [← Fin.cons_self_tail v]
    apply nonneg_of_mul_nonneg_right _ p
    rw [square _ h]
    exact add_nonneg (sq_nonneg _) (reduced_nonnegative _)

theorem check_iff (A : Form n) (h : Symm A) : check A = true ↔ Nonnegative A := by
  induction n with
  | zero =>
    simp [check, Nonnegative, eval]
  | succ n ih =>
    rw [check]
    split
    · rename_i neg
      have impossible : ¬Nonnegative A :=
        fun hA => not_lt_of_ge (pivot_nonneg A h hA) neg
      simp [impossible]
    split
    · rename_i zero
      have ht : Symm (tail A) := fun i j => h i.succ j.succ
      rw [zero_pivot A h zero, Bool.and_eq_true, decide_eq_true_eq, ih _ ht]
    · have hp : 0 < A 0 0 := by omega
      have hl : Symm (lower A) := by
        intro i j
        simp only [lower]
        rw [h i.succ j.succ, mul_comm (A 0 i.succ)]
      rw [positive_pivot A h hp, ih _ hl]

/-- A rank one projector up to scale, and a matrix whose two
one-coordinate checks both pass despite a negative direction. -/
theorem boundary :
    check (m := 2) (fun _ _ => 1) = true ∧
    check (m := 2) (fun i j => if i = j then 0 else 1) = false := by decide

variable {K : Type*} [Fintype K]

def gram (V : K → Fin n → ℤ) : Form n := fun i j => ∑ k, V k i * V k j
def margin (d : ℤ) (V : K → Fin n → ℤ) : Form n := fun i j =>
  (if i = j then d*d else 0) - gram V i j

theorem symmetric (d : ℤ) (V : K → Fin n → ℤ) : Symm (margin d V) := by
  intro i j
  dsimp only [margin, gram]
  have same : (if i = j then d*d else 0) = (if j = i then d*d else 0) := by
    by_cases h : i = j
    · subst j; rfl
    · simp [h, Ne.symm h]
  rw [same]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

def energy (V : K → Fin n → ℤ) (x : Fin n → ℝ) : ℝ :=
  ∑ k, (∑ i, (V k i : ℝ) * x i)^2

theorem gram_eval (V : K → Fin n → ℤ) (x : Fin n → ℝ) :
    eval (gram V) x = energy V x := by
  simp only [eval, gram, energy, Int.cast_sum, Int.cast_mul, Finset.sum_mul, pow_two]
  rw [Finset.sum_comm
    (f := fun (k : K) (i : Fin n) =>
      (V k i : ℝ) * x i * ∑ j, (V k j : ℝ) * x j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem margin_eval (d : ℤ) (V : K → Fin n → ℤ) (x : Fin n → ℝ) :
    eval (margin d V) x = (d : ℝ)^2 * (∑ i, x i ^ 2) - energy V x := by
  rw [← gram_eval]
  simp only [eval, margin, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul, pow_two]
  ring

theorem contraction_iff (d : ℤ) (V : K → Fin n → ℤ) :
    check (margin d V) = true ↔ ∀ x, energy V x ≤ (d : ℝ)^2 * (∑ i, x i ^ 2) := by
  rw [check_iff _ (symmetric d V)]
  simp only [Nonnegative, margin_eval, sub_nonneg]

end Mettapedia.Algebra.IntegralQuadraticTest
