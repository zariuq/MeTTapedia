module

public import Mettapedia.SetTheory.Hyperuniverse.RefinementChoices
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Bitwise

/-! # Exact rank questions without unbounded intermediate counts

A nonempty subset of a fibre with c members contributes radix 2^c-1.
To determine this radix up to L, the child's count need only be known
up to the bit length of L. This reduction iterates down the entire
observation. It does not bound the number of unrequested continuations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.RefinementChoices

theorem cap_radix (limit c : ℕ) :
    min limit (2 ^ min (Nat.size limit) c - 1) = min limit (2 ^ c - 1) := by
  rcases le_total c (Nat.size limit) with h | h
  · rw [min_eq_right h]
  · have u := Nat.lt_size_self limit
    have v := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [min_eq_left h]; omega

private theorem cap_left (l a b : ℕ) :
    min l (min l a * b) = min l (a * b) := by
  by_cases h : a ≤ l
  · rw [min_eq_right h]
  rw [min_eq_left (le_of_not_ge h)]
  rcases b with _ | b
  · simp
  rw [Nat.mul_succ,Nat.mul_succ]; omega

theorem cap_prod {I : Type*} (s : Finset I) (l : ℕ) (f : I → ℕ) :
    min l (∏ i ∈ s, min l (f i)) = min l (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, cap_left, Nat.mul_comm,
      ← cap_left, ih, cap_left, Nat.mul_comm]

open scoped Classical in
noncomputable def bounded : (n : ℕ) → Stage n → ℕ → ℕ
  | 0, _, l => min l 2
  | n+1, s, l =>
    min l (∏ a : ↥(s : Set (Stage n)), min l (2 ^ bounded n a.val (Nat.size l) - 1))

theorem bounded_count (n : ℕ) (s : Stage n) (l : ℕ) :
    bounded n s l = min l (count n s) := by
  classical
  induction n generalizing l with
  | zero => rw [bounded,count_zero]
  | succ n ih =>
    rw [bounded,count_succ]
    simp_rw [ih,cap_radix]
    exact cap_prod _ _ (fun a : ↥(s : Set (Stage n)) => 2 ^ count n a.val - 1)

theorem index_exists (n : ℕ) (s : Stage n) (i : ℕ) :
    i < bounded n s (i+1) ↔ i < count n s := by rw [bounded_count]; omega

theorem count_pos (n : ℕ) (s : Stage n) : 0 < count n s := by
  obtain ⟨t,h⟩ := bond_surjective n s
  exact Nat.card_pos_iff.mpr ⟨⟨⟨t,h⟩⟩,inferInstance⟩

/-- After reading earlier digits the residual rank may be smaller
than the original bound. The same child table still suffices. -/
theorem digits_exact (n : ℕ) (s : Stage n) {i l : ℕ} (hi : i < l) :
    let full := 2 ^ count n s - 1
    let small := min (i+1) (2 ^ bounded n s (Nat.size l) - 1)
    i % small = i % full ∧ i / small = i / full := by
  dsimp only
  have narrow (x : ℕ) : min (i+1) x = min (i+1) (min l x) := by omega
  rw [bounded_count, narrow, cap_radix, ← narrow]
  by_cases h : 2 ^ count n s - 1 ≤ i
  · rw [min_eq_right (Nat.le_succ_of_le h)]; exact ⟨rfl,rfl⟩
  have lt : i < 2 ^ count n s - 1 := Nat.lt_of_not_ge h
  rw [min_eq_left lt, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt (Nat.lt_succ_self i),
    Nat.div_eq_of_lt lt, Nat.div_eq_of_lt (Nat.lt_succ_self i)]
  exact ⟨rfl,rfl⟩

/-- Every selected child rank is present in the bounded table. -/
theorem bit_fits (n : ℕ) (s : Stage n) {i l j : ℕ} (hi : i < l)
    (used : (i % (2 ^ count n s - 1) + 1).testBit j = true) :
    j < bounded n s (Nat.size l) := by
  have gt := Nat.one_lt_pow (count_pos n s).ne' (by decide : 1 < 2)
  have rem := Nat.mod_lt i (show 0 < 2 ^ count n s - 1 by omega)
  have small := Nat.mod_le i (2 ^ count n s - 1)
  have upper := Nat.lt_size_self l
  have valid : 2 ^ j ≤ i % (2 ^ count n s - 1) + 1 := by
    by_contra! h
    rw [Nat.testBit_eq_false_of_lt h] at used
    contradiction
  rw [bounded_count, lt_min_iff]
  exact ⟨Nat.lt_size.mpr (by omega), lt_of_not_ge fun h =>
    (by have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega)⟩

end Mettapedia.SetTheory.Hyperuniverse.RefinementChoices
