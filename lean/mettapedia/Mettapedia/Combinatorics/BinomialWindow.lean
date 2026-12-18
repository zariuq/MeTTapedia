module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.NormNum

/-!
# A moving window in a binomial row

The sum over n-r through n peaks at the middle of the *extended*
row of length k+r+1, not necessarily at the middle of row k.
The terms before zero and after k contribute nothing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Combinatorics.BinomialWindow

def window (k r n : ℕ) :=
  ∑ j ∈ Finset.Icc (n-r) n, k.choose j

private theorem left {k i j : ℕ} (a : i ≤ j) (b : j ≤ k / 2) :
    k.choose i ≤ k.choose j := by
  induction j, a using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem nearer {k i j : ℕ} (le : i ≤ j) (sum : i+j ≤ k) :
    k.choose i ≤ k.choose j := by
  by_cases mid : j ≤ k/2
  · exact left le mid
  rw [← Nat.choose_symm (show j ≤ k by omega)]
  exact left (by omega) (by omega)

def initial (k n : ℕ) := ∑ j ∈ Finset.range n, k.choose j

theorem initial_next (k n : ℕ) : initial k (n+1) = initial k n + k.choose n :=
  Finset.sum_range_succ ..

theorem split (k r n : ℕ) :
    initial k (n-r) + window k r n = initial k (n+1) := by
  have eq : Finset.Icc (n-r) n = Finset.Ico (n-r) (n+1) := by
    ext x; simp only [Finset.mem_Icc,Finset.mem_Ico,Nat.lt_succ_iff]
  rw [window,eq]
  exact Finset.sum_range_add_sum_Ico _ (by omega)

theorem shift (k r n : ℕ) :
    window k r (n+1) + (if r ≤ n then k.choose (n-r) else 0) =
      window k r n + k.choose (n+1) := by
  have first := split k r n
  have next := split k r (n+1)
  rw [initial_next k (n+1)] at next
  split
  · rw [show n+1-r = n-r+1 by omega,initial_next] at next
    omega
  rw [show n+1-r = n-r by omega] at next
  omega

theorem up {k r n : ℕ} (h : n < (k+r)/2) :
    window k r n ≤ window k r (n+1) := by
  have eq := shift k r n
  split at eq
  · have le : k.choose (n-r) ≤ k.choose (n+1) := nearer (by omega) (by omega)
    omega
  omega

theorem down {k r n : ℕ} (h : (k+r)/2 ≤ n) :
    window k r (n+1) ≤ window k r n := by
  have eq := shift k r n
  by_cases out : k < n+1
  · rw [Nat.choose_eq_zero_of_lt out] at eq
    omega
  have enough : r ≤ n := by omega
  rw [ite_eq_left enough] at eq
  have le : k.choose (n+1) ≤ k.choose (n-r) := by
    rw [← Nat.choose_symm (show n+1 ≤ k by omega)]
    exact nearer (by omega) (by omega)
  omega

theorem peak (k r n : ℕ) :
    window k r n ≤ window k r ((k+r)/2) := by
  by_cases le : n ≤ (k+r)/2
  · induction le using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih => exact (up hi).trans ih
  have above : (k+r)/2 ≤ n := by omega
  clear le
  induction n, above using Nat.le_induction with
  | base => exact le_rfl
  | succ i ge ih => exact (down ge).trans ih

theorem displaced : window 4 2 3 = 14 ∧ window 4 2 2 = 11 ∧ window 4 2 0 = 1 := by
  decide

end Mettapedia.Combinatorics.BinomialWindow
