module

public import Mettapedia.Machines.TIsa.SignedDivision.Scale

/-!
# Choosing the multiplier in a bounded number of trials

For a (b+2)-bit signed word the scale starts at one whole word and
doubles until the sharp test passes. At most b doublings suffice.
Minimality is among multipliers obtained by rounding strictly upward
at these scales. Other division schemes can have different prices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.SignedDivision

variable {l m i b : ℕ}

def scale (l i : ℕ) := 2*l * 2^i

def half (b : ℕ) := 2 * 2^b

theorem half_pos (b : ℕ) : 0 < half b := Nat.mul_pos (by decide) (Nat.two_pow_pos _)

theorem scale_pos (i : ℕ) (hl : 0 < l) : 0 < scale l i :=
  Nat.mul_pos (Nat.mul_pos (by decide) hl) (Nat.two_pow_pos _)

theorem aligned (l i : ℕ) : l ∣ scale l i :=
  ⟨2 * 2^i,by unfold scale; ring⟩

theorem twice (l i : ℕ) : scale l (i+1) = scale l i * 2 := by
  simp only [scale,pow_succ,Nat.mul_assoc]

theorem limit (b : ℕ) : scale (half b) b = half b * half b := by
  unfold half scale
  ring

theorem at_limit (hm : 0 < m) (fits : m ≤ half b) :
    Enough (half b) m (scale (half b) b) := by
  unfold Enough
  have up := Nat.mul_le_mul_left (last (half b) m) ((gap_le (scale (half b) b) m).trans fits)
  exact lt_of_le_of_lt up (by
    rw [limit]
    exact Nat.mul_lt_mul_of_pos_right (last_spec hm fits).1 (half_pos b))

/-- The selected multiplier fits even if the least usable scale is the
last one. The preceding, rejected scale bounds the new product. -/
theorem fits_word (hm : 2 ≤ m) (fits : m ≤ l)
    (earlier : ∀ j < i, ¬ Enough l m (scale l j)) :
    factor (scale l i) m < 2*l := by
  have pos : 0 < m := by omega
  have spec := last_spec pos fits
  have bound : scale l i ≤ 2*(l-1)*m := by
    cases i with
    | zero =>
      have h := Nat.mul_le_mul_left (2*(l-1)) hm
      simp only [scale,pow_zero,Nat.mul_one]
      omega
    | succ k =>
      have rejected := earlier k (by omega)
      unfold Enough at rejected
      rw [twice]
      have h := le_trans (Nat.le_of_not_gt rejected)
        (Nat.mul_le_mul (show last l m ≤ l-1 by omega) (gap_le _ _))
      rw [Nat.mul_assoc]
      exact (Nat.mul_comm _ 2).le.trans (Nat.mul_le_mul_left 2 h)
  have cut : scale l i / m ≤ 2*(l-1) := by
    by_contra! h
    have := (Nat.le_div_iff_mul_le pos).mp h
    rw [Nat.succ_mul] at this
    omega
  unfold factor
  omega

/-- At the final allowed scale success is guaranteed by `at_limit`.
A search only builds one more power when the current test fails. -/
def seek (l m i : ℕ) : ℕ → ℕ
  | 0 => i
  | n+1 => if last l m * gap (scale l i) m < scale l i then i else seek l m (i+1) n

theorem seek_spec (l m i n : ℕ) (done : Enough l m (scale l (i+n))) :
    let k := seek l m i n
    i ≤ k ∧ k ≤ i+n ∧ Enough l m (scale l k) ∧
    ∀ j, i ≤ j → j < k → ¬ Enough l m (scale l j) := by
  induction n generalizing i with
  | zero =>
    exact ⟨le_rfl,le_rfl,done,fun _ lo hi => False.elim (Nat.not_lt_of_le lo hi)⟩
  | succ n ih =>
    simp only [seek]
    split
    · rename_i ok
      exact ⟨le_rfl,by omega,ok,fun _ lo hi => False.elim (Nat.not_lt_of_le lo hi)⟩
    · rename_i no
      have later := ih (i+1) (by rwa [show i+1+n = i+n.succ by omega])
      obtain ⟨lo,hi,ok,least⟩ := later
      refine ⟨by omega,by omega,ok,?_⟩
      intro j start small
      by_cases h : j = i
      · subst j
        exact no
      · exact least _ (by omega) small

def choose (b m : ℕ) := seek (half b) m 0 b

theorem chosen (hm : 2 ≤ m) (fits : m ≤ half b) :
    let k := choose b m
    k ≤ b ∧ Enough (half b) m (scale (half b) k) ∧
      factor (scale (half b) k) m < 2*half b ∧
      ∀ j < k, ¬ Enough (half b) m (scale (half b) j) := by
  have hi := at_limit (by omega : 0 < m) fits
  obtain ⟨_,bound,ok,before⟩ := seek_spec (half b) m 0 b (by simpa using hi)
  have least : ∀ j < choose b m, ¬ Enough (half b) m (scale (half b) j) :=
    fun j => before j (Nat.zero_le _)
  exact ⟨by simpa [choose] using bound,ok,fits_word hm fits least,least⟩

/-- A shorter shift in this search fails even on a nonnegative input. -/
theorem shorter (hm : 2 ≤ m) (fits : m ≤ half b) (small : i < choose b m) :
    ∃ a < half b, a * factor (scale (half b) i) m / scale (half b) i ≠ a/m := by
  have fail := (chosen hm fits).2.2.2 _ small
  rw [sharp (by omega) fits (scale_pos i (half_pos b))] at fail
  exact not_forall.mp fail |>.imp fun _ h => not_imp.mp h

end Mettapedia.Machines.TIsa.SignedDivision
