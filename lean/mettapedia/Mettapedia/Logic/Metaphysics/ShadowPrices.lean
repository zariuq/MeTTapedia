module

public import Mettapedia.Logic.Metaphysics.CommitmentDepth

/-!
# Duality between experiments and rewards at a finite cut

At a fixed horizon the matrix from agreement-class payoffs to hidden
world predictions has a bidiagonal inverse. In the other direction,
mixing the worlds is the transpose operation.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.Metaphysics.ShadowPrices
open CommitmentDepth

theorem peel (p : ℕ → ℚ) (k d : ℕ) (h : d < k) :
    2 * scan k d p - scan k (d+1) p = p d := by
  induction k generalizing d p with
  | zero => omega
  | succ k ih =>
    cases d with
    | zero => simp [scan]; ring
    | succ d => exact ih (fun n => p (n+1)) d (by omega)

theorem last (p : ℕ → ℚ) (k : ℕ) : scan k k p = p k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => exact ih (fun n => p (n+1))

def recoverPay (k : ℕ) (q : ℕ → ℚ) (d : ℕ) :=
  if d < k then 2*q d - q (d+1) else q k

theorem decode (p : ℕ → ℚ) (k d : ℕ) (h : d ≤ k) :
    recoverPay k (fun j => scan k j p) d = p d := by
  unfold recoverPay
  split
  · exact peel _ _ _ ‹_›
  · obtain rfl : d = k := by omega
    exact last _ _

theorem encode (q : ℕ → ℚ) (k d : ℕ) (h : d ≤ k) :
    scan k d (recoverPay k q) = q d := by
  induction h using Nat.decreasingInduction with
  | self => simp [last, recoverPay]
  | of_succ j hj ih =>
    have e := peel (recoverPay k q) k j hj
    rw [show recoverPay k q j = 2 * q j - q (j+1) from ite_eq_left hj] at e
    linarith

/-- A signed score of a single observed prefix is an unbiased
estimator for a specific bin. Its mean is the prior mass of the bin. -/
theorem estimate (k : ℕ) (μ : Fin (k+1) → ℚ) (i : Fin (k+1)) :
    let pay := recoverPay k (fun j => if i.val = j then 1 else 0)
    (∑ d : Fin (k+1), μ d * scan k d pay) = μ i := by
  intro pay
  have price (d : Fin (k+1)) : scan k d pay = if i = d then 1 else 0 := by
    unfold pay
    rw [encode _ _ _ (by omega)]
    simp [Fin.ext_iff]
  simp [price, mul_ite]

theorem signed :
    ¬ ∃ p : ℕ → ℚ, (∀ i, 0 ≤ p i) ∧ scan 1 0 p = 0 ∧ scan 1 1 p = 1 := by
  rintro ⟨p,h,zero,one⟩
  have e := peel p 1 0 (by decide)
  linarith [h 0]

/-- Binary payoffs before the cutoff form a bit string. The final
payoff occupies the same scale as the last bit, so retain it separately. -/
def pack (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => 2 * pack p k + (p k).toNat

theorem suffix (p : ℕ → Bool) (k d : ℕ) (h : d < k) :
    pack p k % 2^(k-d) =
      (p d).toNat * 2^(k-(d+1)) + pack p k % 2^(k-(d+1)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [pack, show k+1-d = k-d+1 by omega, Nat.succ_sub_succ_eq_sub]
    by_cases e : d = k
    · subst d
      simp only [Nat.sub_self, pow_zero, Nat.mod_one, Nat.mul_one, Nat.add_zero]
      cases p k <;> simp
    · have push (n : ℕ) :
          (2 * pack p k + (p k).toNat) % 2^(n+1) =
            2 * (pack p k % 2^n) + (p k).toNat := by
        rw [pow_succ', Nat.add_mod, Nat.mul_mod_mul_left]
        have bound : pack p k % 2^n < 2^n := Nat.mod_lt _ (by positivity)
        have bit : (p k).toNat ≤ 1 := by cases p k <;> decide
        rw [Nat.mod_eq_of_lt (by omega : (p k).toNat < 2 * 2^n), Nat.mod_eq_of_lt (by omega)]
      rw [push, ih (by omega)]
      conv_rhs => rw [show k-d = k-(d+1)+1 by omega, push, pow_succ]
      ring

theorem packed_price (p : ℕ → Bool) (k d : ℕ) (h : d ≤ k) :
    2^(k-d) * scan k d (fun i => (p i).toNat) =
      ((pack p k % 2^(k-d) + (p k).toNat : ℕ) : ℚ) := by
  induction h using Nat.decreasingInduction with
  | self => simp [last, Nat.mod_one]
  | of_succ j hj ih =>
    have step := peel (fun i => (p i).toNat) k j hj
    rw [suffix p k j hj, show k-j = k-(j+1)+1 by omega, pow_succ]
    push_cast at ih ⊢
    rw [mul_assoc, show 2 * scan k j (fun i => (p i).toNat) =
      (p j).toNat + scan k (j+1) (fun i => (p i).toNat) by linarith,
      mul_add, ih]
    ring

/-- Distinguish the all-matching terminal from a bit at the previous
depth: merging the two slots preserves the price at zero only. -/
theorem terminal_matters :
    let a := fun i : ℕ => if i = 0 then (1:ℚ) else 0
    let b := fun i : ℕ => if i = 1 then (1:ℚ) else 0
    scan 1 0 a = scan 1 0 b ∧ scan 1 1 a ≠ scan 1 1 b := by
  norm_num [scan]

end Mettapedia.Logic.Metaphysics.ShadowPrices
