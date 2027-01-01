module

public import Mathlib.Tactic.Ring

/-!
# A sharp multiplier test for signed division by a constant

Let the signed range be [−L,L), with positive divisor m ≤ L.
We multiply by M = floor(S/m)+1, then take the high part at scale S.
For negative dividends we add one after rounding down. The selection
test only inspects the last nonnegative input just below a multiple of
m. That test is necessary as well as sufficient for this scheme.

See Granlund and Montgomery, *Division by Invariant Integers Using
Multiplication* (PLDI 1994), and Warren, *Hacker's Delight*, chapter 10.
The proof below includes the asymmetric endpoint −L. Excluding that
input would miss a case where the upper bound is attained.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.SignedDivision

/-- Distance to the next strictly larger multiple. -/
def gap (x m : ℕ) := m - x % m

def factor (s m : ℕ) := s / m + 1

def last (l m : ℕ) := l - 1 - l % m

def Enough (l m s : ℕ) := last l m * gap s m < s

variable {l m s x : ℕ}

theorem gap_pos (x : ℕ) (hm : 0 < m) : 0 < gap x m :=
  Nat.sub_pos_of_lt (Nat.mod_lt x hm)

theorem gap_le (x m : ℕ) : gap x m ≤ m := Nat.sub_le _ _

theorem next_multiple (x : ℕ) (hm : 0 < m) :
    factor x m * m = x + gap x m := by
  have := Nat.div_add_mod' x m
  have := Nat.mod_lt x hm
  rw [factor,Nat.add_mul,Nat.one_mul,gap]
  omega

theorem gap_min {k : ℕ} (hm : 0 < m) (hk : 0 < k) (multiple : m ∣ x+k) :
    gap x m ≤ k := by
  obtain ⟨q,hq⟩ := multiple
  have lt : x / m < q := (Nat.div_lt_iff_lt_mul hm).mpr (by rw [Nat.mul_comm,← hq]; omega)
  have bound := Nat.mul_le_mul_right m (show factor x m ≤ q from lt)
  rw [next_multiple _ hm, Nat.mul_comm q,← hq] at bound
  omega

theorem last_spec (hm : 0 < m) (fits : m ≤ l) :
    last l m < l ∧ m ≤ last l m + 1 ∧ last l m + 1 = l / m * m ∧
    last l m + 1 + l % m = l := by
  have h := (Nat.le_div_iff_mul_le hm).mpr
    (show 1 * m ≤ l by simpa using fits)
  have low := Nat.mul_le_mul_right m h
  have := Nat.div_add_mod' l m
  rw [Nat.one_mul] at low
  unfold last
  omega

theorem last_gap (hm : 0 < m) (fits : m ≤ l) : gap (last l m) m = 1 := by
  have spec := last_spec hm fits
  have divides : m ∣ last l m + 1 := ⟨l/m,by rw [spec.2.2.1, Nat.mul_comm]⟩
  exact Nat.le_antisymm (gap_min hm (by decide) divides) (gap_pos _ hm)

/-- In the short final block, the distance to the next multiple
decreases by exactly the distance travelled. -/
theorem tail (hm : 0 < m) (fits : m ≤ l) (start : last l m < x) (le : x ≤ l) :
    gap x m = gap l m + (l-x) := by
  have spec := last_spec hm fits
  have lt : l < (l/m+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  have eq : x/m = l/m :=
    Nat.div_eq_of_lt_le (by rw [← spec.2.2.1]; omega) (by omega)
  have hx := Nat.div_add_mod' x m
  rw [eq] at hx
  have := Nat.mod_lt l hm
  unfold gap
  omega

/-- Away from the negative endpoint, even the last short block
cannot use up a whole rounding interval. -/
theorem strict_error (hm : 0 < m) (fits : m ≤ l) (ok : Enough l m s) (lt : x < l) :
    x * gap s m < gap x m * s := by
  have spec := last_spec hm fits
  by_cases before : x ≤ last l m
  · have one := Nat.mul_le_mul_right s (show 1 ≤ gap x m from gap_pos _ hm)
    rw [Nat.one_mul] at one
    exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_right _ before) ok) one
  · have distance := tail hm fits (Nat.lt_of_not_ge before) lt.le
    have pos := gap_pos l hm
    have residue := Nat.mod_lt l hm
    have twice := Nat.mul_le_mul_right (gap s m) (show x ≤ 2*last l m by omega)
    rw [Nat.mul_assoc] at twice
    exact lt_of_le_of_lt twice (lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left ok (by decide : 0 < 2)) (Nat.mul_le_mul_right s (by omega)))

/-- For x = L the error can use the whole interval only when the
next multiple is L+1. The high-product scale is a multiple of L. -/
theorem endpoint_error (hm : 0 < m) (fits : m ≤ l) (ok : Enough l m s)
    (aligned : l ∣ s) :
    l * gap s m ≤ gap l m * s := by
  have spec := last_spec hm fits
  by_cases one : gap l m = 1
  · obtain ⟨k,rfl⟩ := aligned
    have hk : 0 < k := by
      by_contra! h
      have zero : k = 0 := by omega
      simp [zero,Enough] at ok
    have multiple : m ∣ l+1 := by
      refine ⟨factor l m,?_⟩
      rw [Nat.mul_comm,next_multiple _ hm,one]
    have h : m ∣ l*k+k := by
      rw [← Nat.succ_mul]
      exact dvd_mul_of_dvd_left multiple k
    rw [one,Nat.one_mul]
    exact Nat.mul_le_mul_left l (gap_min hm hk h)
  · have pos := gap_pos l hm
    have r : l % m + 2 ≤ m := by unfold gap at one pos; omega
    have twice := Nat.mul_le_mul_right (gap s m) (show l ≤ 2*last l m by omega)
    rw [Nat.mul_assoc] at twice
    exact le_trans twice (le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_lt ok))
      (Nat.mul_le_mul_right s (by omega)))

theorem products (hm : 0 < m) (x s : ℕ) :
    x * factor s m * m = x*s + x*gap s m ∧
    (x/m + 1)*s*m = x*s + gap x m*s := by
  constructor
  · rw [Nat.mul_assoc,next_multiple _ hm,Nat.mul_add]
  · change factor x m * s * m = _
    rw [Nat.mul_right_comm, next_multiple _ hm, Nat.add_mul]

theorem lower (hm : 0 < m) (x s : ℕ) :
    (x/m)*s ≤ x*factor s m ∧ (0 < x → (x/m)*s < x*factor s m) := by
  have low := Nat.mul_le_mul_right s (Nat.div_mul_le_self x m)
  rw [Nat.mul_right_comm] at low
  have high := (products hm x s).1
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hm
    omega
  · intro hx
    have pos := Nat.mul_pos hx (gap_pos s hm)
    by_contra! h
    have := Nat.mul_le_mul_right m h
    omega

theorem upper (hm : 0 < m) (fits : m ≤ l) (ok : Enough l m s)
    (aligned : l ∣ s) : l * factor s m ≤ (l/m + 1)*s := by
  apply Nat.le_of_mul_le_mul_right _ hm
  rw [(products hm l s).1,(products hm l s).2]
  exact Nat.add_le_add_left (endpoint_error hm fits ok aligned) _

theorem below (hm : 0 < m) (fits : m ≤ l) (ok : Enough l m s) (lt : x < l) :
    x * factor s m < (x/m + 1)*s := by
  by_contra! h
  have rev := Nat.mul_le_mul_right m h
  rw [(products hm x s).1,(products hm x s).2] at rev
  have := strict_error hm fits ok lt
  omega

/-- Failing the selection test always gives a genuine counterexample
at the computable input `last l m`. -/
theorem sharp (hm : 0 < m) (fits : m ≤ l) (hs : 0 < s) :
    Enough l m s ↔ ∀ a < l, a * factor s m / s = a / m := by
  constructor
  · intro ok a lt
    exact Nat.div_eq_of_lt_le (lower hm a s).1 (below hm fits ok lt)
  · intro exactAt
    have eq := exactAt _ (last_spec hm fits).1
    have strict := (Nat.div_lt_iff_lt_mul hs).mp
      (show last l m * factor s m / s < last l m / m + 1 by omega)
    have test := Nat.mul_lt_mul_of_pos_right strict hm
    rw [(products hm _ _).1,(products hm _ _).2,last_gap hm fits,Nat.one_mul] at test
    exact Nat.lt_of_add_lt_add_left test

end Mettapedia.Machines.TIsa.SignedDivision
