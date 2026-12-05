module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Exact rational elimination on stored rows

Each stage chooses the first nonzero entry in the first remaining column.
The pivot row is removed and every remaining augmented row is materialized
in a smaller array before the recursive call. Back-substitution returns the
entire vector, including the empty solution in dimension zero.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Algebra.RationalGaussianElimination
open scoped BigOperators Matrix

structure Row (n : Nat) where
  coeff : Vector ℚ n
  rhs : ℚ

abbrev Tableau (n : Nat) := Vector (Row n) n

private theorem tabulated {α : Type*} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  simp [Vector.get]
  rfl

def pack {n : Nat} (a : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ) : Tableau n :=
  Vector.ofFn fun i => ⟨Vector.ofFn (a i), b i⟩

def Solves {n : Nat} (a : Tableau n) (x : Fin n → ℚ) : Prop :=
  ∀ i, (∑ j, (a.get i).coeff.get j * x j) = (a.get i).rhs

theorem solves_pack {n : Nat} (a : Matrix (Fin n) (Fin n) ℚ) (b x : Fin n → ℚ) :
    Solves (pack a b) x ↔ a *ᵥ x = b := by
  simp only [Solves,pack,tabulated,funext_iff,Matrix.mulVec,dotProduct]

variable {n : Nat}

def pivot (a : Tableau (n+1)) : Option (Fin (n+1)) :=
  (List.finRange (n+1)).find? fun i => decide ((a.get i).coeff.get 0 ≠ 0)

/-- Eliminating one component shares the multiplier across the entire row and RHS. -/
def eliminate (r p : Row (n+1)) : Row n :=
  let multiplier := r.coeff.get 0 / p.coeff.get 0
  ⟨Vector.ofFn (fun j => r.coeff.get j.succ - multiplier * p.coeff.get j.succ), r.rhs - multiplier * p.rhs⟩

def remainder (a : Tableau (n+1)) (p : Fin (n+1)) : Tableau n :=
  let first := a.get p
  Vector.ofFn fun i => eliminate (a.get (p.succAbove i)) first

def tailDot (r : Row (n+1)) (xs : Fin n → ℚ) := ∑ i, r.coeff.get i.succ * xs i

def headValue (p : Row (n+1)) (xs : Fin n → ℚ) := (p.rhs - tailDot p xs) / p.coeff.get 0

def solve : (n : Nat) → Tableau n → Option (Vector ℚ n)
  | 0, _ => some #v[]
  | n+1, a => do
    let p ← pivot a
    let xs ← solve n (remainder a p)
    let first := headValue (a.get p) xs.get
    return Vector.ofFn (Fin.cons first xs.get)

private theorem eval_cons (r : Row (n+1)) (x : ℚ) (xs : Fin n → ℚ) :
    (∑ j, r.coeff.get j * Fin.cons (α := fun _ => ℚ) x xs j) = r.coeff.get 0 * x + tailDot r xs := by
  rw [Fin.sum_univ_succ]
  rfl

private theorem eval_eliminate (r p : Row (n+1)) (xs : Fin n → ℚ) :
    (∑ j, (eliminate r p).coeff.get j * xs j) =
      tailDot r xs - r.coeff.get 0 / p.coeff.get 0 * tailDot p xs := by
  simp only [eliminate,tabulated,tailDot,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _; ring

private theorem pivot_value (p : Row (n+1)) (hp : p.coeff.get 0 ≠ 0) (x : ℚ) (xs : Fin n → ℚ) :
    p.coeff.get 0 * x + tailDot p xs = p.rhs ↔ x = headValue p xs := by
  rw [headValue,eq_div_iff hp]
  constructor <;> intro h <;> linarith only [h, mul_comm (p.coeff.get 0) x]

private theorem row_at_head (r p : Row (n+1)) (xs : Fin n → ℚ) :
    r.coeff.get 0 * headValue p xs + tailDot r xs = r.rhs ↔
      (∑ j, (eliminate r p).coeff.get j * xs j) = (eliminate r p).rhs := by
  rw [eval_eliminate]
  change r.coeff.get 0 * ((p.rhs - tailDot p xs) / p.coeff.get 0) + tailDot r xs = r.rhs ↔
    tailDot r xs - r.coeff.get 0 / p.coeff.get 0 * tailDot p xs = r.rhs - r.coeff.get 0 / p.coeff.get 0 * p.rhs
  simp only [div_eq_mul_inv]
  constructor <;> intro h <;> linear_combination h

/-- The pivot equation determines the leading coordinate and each remaining
equation is equivalent to its stored Schur row. -/
theorem split_system (a : Tableau (n+1)) (p : Fin (n+1)) (hp : (a.get p).coeff.get 0 ≠ 0)
    (x : ℚ) (xs : Fin n → ℚ) : Solves a (Fin.cons x xs) ↔
      x = headValue (a.get p) xs ∧ Solves (remainder a p) xs := by
  constructor
  · intro ok
    have h := ok p
    rw [eval_cons,pivot_value _ hp] at h
    refine ⟨h,?_⟩
    subst x
    intro i
    simp only [remainder,tabulated]
    apply (row_at_head ..).mp
    simpa only [eval_cons] using ok (p.succAbove i)
  · rintro ⟨rfl,rest⟩ i
    rw [eval_cons]
    by_cases isP : i = p
    · subst i; exact (pivot_value _ hp _ _).mpr rfl
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq isP
      apply (row_at_head ..).mpr
      simpa only [remainder,tabulated] using rest k


private theorem split_vector (a : Tableau (n+1)) (p : Fin (n+1)) (hp : (a.get p).coeff.get 0 ≠ 0)
    (v : Fin (n+1) → ℚ) : Solves a v ↔
      v 0 = headValue (a.get p) (Fin.tail v) ∧ Solves (remainder a p) (Fin.tail v) := by
  simpa only [Fin.cons_self_tail] using split_system a p hp (v 0) (Fin.tail v)

private theorem unique_remainder (a : Tableau (n+1)) (p : Fin (n+1)) (hp : (a.get p).coeff.get 0 ≠ 0)
    (unique : ∃! v, Solves a v) : ∃! y, Solves (remainder a p) y := by
  obtain ⟨v,ok,only⟩ := unique
  refine ⟨Fin.tail v,((split_vector a p hp v).mp ok).2,?_⟩
  intro y good
  have eq := only (Fin.cons (headValue (a.get p) y) y) ((split_system a p hp _ _).mpr ⟨rfl,good⟩)
  simpa only [Fin.tail_cons] using congrArg Fin.tail eq

private theorem no_pivot (a : Tableau (n+1)) (none : pivot a = Option.none) : ¬ ∃! v, Solves a v := by
  have zero (i : Fin (n+1)) : (a.get i).coeff.get 0 = 0 := by
    have miss := List.find?_eq_none.mp none i (List.mem_finRange i)
    simpa using miss
  rintro ⟨v,ok,exclusive⟩
  let w : Fin (n+1) → ℚ := Fin.cons (v 0 + 1) (Fin.tail v)
  have alternate : Solves a w := by
    intro i
    have same := ok i
    rw [Fin.sum_univ_succ,zero,zero_mul,zero_add] at same
    simp only [w,eval_cons,zero,zero_mul,zero_add,tailDot]
    exact same
  have impossible := congrFun (exclusive w alternate) 0
  change v 0 + 1 = v 0 at impossible
  linarith

/-- A returned vector is the unique solution. Failure excludes unique
solvability, including both inconsistent and underdetermined systems. -/
theorem specification (n : Nat) (a : Tableau n) :
    match solve n a with
    | none => ¬ ∃! v, Solves a v
    | some result => ∀ v, Solves a v ↔ v = result.get := by
  induction n with
  | zero =>
    change ∀ v : Fin 0 → ℚ, Solves a v ↔ v = _
    intro v
    exact ⟨fun _ => funext (fun i => Fin.elim0 i),fun _ i => Fin.elim0 i⟩
  | succ n ih =>
    cases found : pivot a with
    | none => simpa only [solve,found,Option.bind_eq_bind,Option.bind_none] using no_pivot a found
    | some p =>
      have hp : (a.get p).coeff.get 0 ≠ 0 := of_decide_eq_true (List.find?_some (p := fun i : Fin (n+1) => decide ((a.get i).coeff.get 0 ≠ 0)) found)
      have smaller := ih (remainder a p)
      cases rec : solve n (remainder a p) with
      | none =>
        rw [rec] at smaller
        simp only [solve,found,Option.bind_eq_bind,Option.bind_some,rec,Option.bind_none]
        exact fun unique => smaller (unique_remainder a p hp unique)
      | some xs =>
        rw [rec] at smaller
        simp only [solve,found,rec,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
        have get : (Vector.ofFn (Fin.cons (headValue (a.get p) xs.get) xs.get)).get =
            Fin.cons (headValue (a.get p) xs.get) xs.get := funext (tabulated _)
        rw [get]
        intro v
        constructor
        · intro hv
          obtain ⟨head,sol⟩ := (split_vector a p hp v).mp hv
          have tail := (smaller _).mp sol
          calc v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
               _ = Fin.cons (headValue (a.get p) xs.get) xs.get := by rw [head,tail]
        · rintro rfl
          exact (split_system a p hp _ _).mpr ⟨rfl,(smaller _).mpr rfl⟩

theorem nonsingular (a : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ) (det : a.det ≠ 0) :
    ∃ v, solve n (pack a b) = some v ∧ a *ᵥ v.get = b := by
  have unit := (Matrix.isUnit_iff_isUnit_det a).mpr (isUnit_iff_ne_zero.mpr det)
  obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr unit b
  have unique : ∃! z, Solves (pack a b) z :=
    ⟨x,(solves_pack a b x).mpr hx,fun y hy => Matrix.mulVec_injective_iff_isUnit.mpr unit
      (((solves_pack a b y).mp hy).trans hx.symm)⟩
  have result := specification n (pack a b)
  cases h : solve n (pack a b) with
  | none => rw [h] at result; exact (result unique).elim
  | some v =>
    rw [h] at result
    exact ⟨v,rfl,(solves_pack a b _).mp ((result _).mpr rfl)⟩

/-- Each coordinate of a solved nonsingular system agrees with the exact
Cramer quotient, although execution computes neither determinant. -/
theorem coordinate (a : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ) (det : a.det ≠ 0)
    (v : Vector ℚ n) (ok : solve n (pack a b) = some v) (j : Fin n) :
    v.get j = (a.updateCol j b).det / a.det := by
  have result := specification n (pack a b)
  rw [ok] at result
  have satisfies := (solves_pack a b _).mp ((result _).mpr rfl)
  have scaled : a.cramer b = a.det • v.get := by
    rw [← satisfies,Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
      Matrix.smul_mulVec,Matrix.one_mulVec]
  rw [← Matrix.cramer_apply,scaled,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ det]


theorem failure_iff (a : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ) :
    solve n (pack a b) = none ↔ a.det = 0 := by
  constructor
  · intro fail
    by_contra invertible
    obtain ⟨v,ok,_⟩ := nonsingular a b invertible
    rw [fail] at ok
    contradiction
  · intro singular
    obtain ⟨nullVector,nonzero,zeroImage⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr singular
    cases h : solve n (pack a b) with
    | none => rfl
    | some v =>
      have result := specification n (pack a b)
      rw [h] at result
      have sol := (solves_pack a b _).mp ((result _).mpr rfl)
      have second : a *ᵥ (v.get + nullVector) = b := by rw [Matrix.mulVec_add,sol,zeroImage,add_zero]
      have equal := (result _).mp ((solves_pack a b _).mpr second)
      exact (nonzero (add_eq_left.mp equal)).elim

/-- Dimension budget for rational field operations, excluding pivot tests,
allocation, and bit costs. With k remaining rows each stored elimination row
uses one division and k+1 multiply/subtract pairs (including the RHS).
Reconstructing the leading coordinate uses at most k multiply/add pairs,
one subtraction, and one division. -/
def arithmeticBudget : Nat → Nat
  | 0 => 0
  | k+1 => arithmeticBudget k + k*(1+2*(k+1)) + 2*k+2

theorem arithmeticBudget_formula (n : Nat) :
    6 * arithmeticBudget n + n = 4*n^3 + 9*n^2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [arithmeticBudget]
    nlinarith only [ih]

theorem arithmeticBudget_le (n : Nat) : arithmeticBudget n ≤ 2 * n^3 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [arithmeticBudget]; nlinarith only [ih, Nat.zero_le (n*n),Nat.zero_le n]

end Mettapedia.Algebra.RationalGaussianElimination
