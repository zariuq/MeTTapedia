module

public import Mettapedia.Machines.TIsa.SignedDivision.Choose

/-!
# Signed high products and rounding towards zero

A multiplier whose high bit is set is read by signed multiplication
as M minus a whole word. Adding the dividend to the high product
restores the unsigned multiplier. After the remaining arithmetic shifts
a negative dividend needs a final increment, even for an exact division.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.SignedDivision

variable {l m s a : ℕ}

def scaled (x : ℤ) (m s : ℕ) :=
  x * (factor s m : ℤ) / s + if x < 0 then 1 else 0

theorem positive (hm : 0 < m) (fits : m ≤ l) (ok : Enough l m s)
    (lt : a < l) : scaled a m s = (a : ℤ).tdiv m := by
  have good := (sharp hm fits (by unfold Enough at ok; omega)).mp ok a lt
  rw [scaled,ite_eq_right (by omega),Int.add_zero,← Int.natCast_mul,← Int.natCast_ediv,
    good,Int.ofNat_tdiv]

theorem negative (hm : 0 < m) (fits : m ≤ l) (ok : Enough l m s)
    (multiple : l ∣ s) (pos : 0 < a) (le : a ≤ l) :
    scaled (-(a : ℤ)) m s = (-(a : ℤ)).tdiv m := by
  have hi : a * factor s m ≤ (a/m+1)*s := by
    rcases Nat.eq_or_lt_of_le le with eq|lt
    · subst a
      exact upper hm fits ok multiple
    · exact (below hm fits ok lt).le
  have lo := (lower hm a s).2 pos
  have large : 0 < (s : ℤ) := by unfold Enough at ok; omega
  have high := Int.ofNat_le.mpr hi
  have low := Int.ofNat_lt.mpr lo
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_one] at high low
  have eq : -(a : ℤ) * factor s m / s = -((a/m : ℕ) : ℤ) - 1 := by
    apply (Int.ediv_eq_iff_of_pos large).mpr
    rw [Int.neg_mul, Int.sub_mul, Int.neg_mul, Int.one_mul]
    rw [Int.add_mul,Int.one_mul] at high
    omega
  rw [scaled,eq,ite_eq_left (by omega),Int.neg_tdiv,← Int.ofNat_tdiv]
  omega

theorem scaled_exact (hm : 0 < m) (fits : m ≤ l) (ok : Enough l m s)
    (multiple : l ∣ s) {x : ℤ} (lo : -(l : ℤ) ≤ x) (hi : x < l) :
    scaled x m s = x.tdiv m := by
  by_cases neg : x < 0
  · rw [show x = -(x.natAbs : ℤ) by omega]
    exact negative hm fits ok multiple (by omega) (by omega)
  · rw [show x = (x.natAbs : ℤ) by omega]
    exact positive hm fits ok (by omega)

/-- Read M as a signed word. The nonnegative threshold is half the
word range. The two branches use the same signed high product. -/
def signedMultiplier (l k : ℕ) : ℤ :=
  if k < l then k else (k : ℤ) - (2*l : ℕ)

def high (x : ℤ) (l k : ℕ) : ℤ :=
  x * signedMultiplier l k / ((2*l : ℕ) : ℤ) + if k < l then 0 else x

theorem high_exact (x : ℤ) (hl : 0 < l) (k : ℕ) :
    high x l k = x * k / ((2*l : ℕ) : ℤ) := by
  have nz : ((2*l : ℕ) : ℤ) ≠ 0 := by omega
  rw [high,signedMultiplier]
  by_cases small : k < l
  · rw [ite_eq_left small,ite_eq_left small,Int.add_zero]
  · rw [ite_eq_right small,ite_eq_right small,Int.mul_sub,Int.sub_mul_ediv_right _ _ nz]
    omega

/-- The corrected high half is a signed word. There is no hidden
widening requirement on the add that follows multiplication. -/
theorem high_fits {x : ℤ} (lo : -(l : ℤ) ≤ x) (hi : x < l)
    {k : ℕ} (size : k < 2*l) :
    -(l : ℤ) ≤ high x l k ∧ high x l k < l := by
  have hl : 0 < l := by omega
  have hp : (0 : ℤ) < (2*l : ℕ) := by omega
  have less := Int.ofNat_lt.mpr size
  rw [high_exact x hl,Int.le_ediv_iff_mul_le hp,Int.ediv_lt_iff_lt_mul hp]
  constructor
  · exact le_trans (Int.mul_le_mul_of_nonpos_left (by omega) less.le)
      (Int.mul_le_mul_of_nonneg_right lo (by omega))
  · exact lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right hi.le (by omega))
      (Int.mul_lt_mul_of_pos_left less (by omega))

def quotient (x : ℤ) (l m i : ℕ) : ℤ :=
  high x l (factor (scale l i) m) / ((2^i : ℕ) : ℤ) + if x < 0 then 1 else 0

theorem quotient_exact {b : ℕ} (hm : 2 ≤ m) (fits : m ≤ half b)
    {x : ℤ} (lo : -(half b : ℤ) ≤ x) (hi : x < half b) :
    quotient x (half b) m (choose b m) = x.tdiv m := by
  rw [quotient,high_exact x (half_pos b),Int.ediv_ediv_of_nonneg (by omega),
    ← Int.natCast_mul]
  exact scaled_exact (by omega) fits (chosen hm fits).2.1 (aligned _ _) lo hi

theorem lower_endpoint :
    let l := half 2
    let m := 3
    let s := scale l (choose 2 m)
    l * factor s m = (l/m+1)*s ∧
      quotient (-8) l m (choose 2 m) = -2 := by decide +kernel

end Mettapedia.Machines.TIsa.SignedDivision
