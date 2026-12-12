module

public import Mathlib.Data.Nat.Basic
import all Init.Data.Nat.Power2.Basic

@[expose] public section

/-! A power of two below another power of two is at most half of it. -/

set_option autoImplicit false

namespace Nat

/-- **Doubling stays within the next power of two**: if a power of two is below another, twice it is at
most the other. -/
theorem mul_two_le_of_isPowerOfTwo_lt {current target : Nat} (first : current.isPowerOfTwo)
    (second : target.isPowerOfTwo) (smaller : current < target) : current * 2 ≤ target := by
  obtain ⟨start, rfl⟩ : ∃ k, current = 2 ^ k := first
  obtain ⟨last, rfl⟩ : ∃ k, target = 2 ^ k := second
  have below := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp smaller
  rw [← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) below

end Nat
