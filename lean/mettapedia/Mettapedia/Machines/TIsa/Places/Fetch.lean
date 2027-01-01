module

public import Mettapedia.Machines.TIsa.MemoryCost

/-!
# Placing adjacent loop bodies in the fewest fetch lines

With sizes fixed, an aligned body occupies the minimum number of
lines. Misalignment often has exactly the same cost. Move a body
only when necessary, then place the second one relative to the
new end of the first. This minimizes the final address among all
layouts that attain the minimum for both. The objective here is
line count, which does not by itself determine execution time.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Places

open MemoryCost


namespace Fetch

/-- Width is positive. Its predecessor is the offset of the last byte. -/
def minimum (size width : ℕ) := (width-1) / size + 1

theorem cost {size width : ℕ} (h : 0 < size) (w : 0 < width) (a : ℕ) :
    touched size a width = minimum size width +
      if size ≤ a % size + (width-1) % size then 1 else 0 := by
  rw [touched, show a + width - 1 = a + (width-1) by omega, Nat.add_div h, minimum]
  rw [Nat.add_assoc (a / size), Nat.add_sub_cancel_left, Nat.add_right_comm]

variable {size width : ℕ}

theorem lower (h : 0 < size) (w : 0 < width) (a : ℕ) :
    minimum size width ≤ touched size a width := by
  rw [cost h w]
  exact Nat.le_add_right ..

def place (size width a : ℕ) :=
  if size ≤ a % size + (width-1) % size then a + (size - a % size) else a

theorem later (size width a : ℕ) : a ≤ place size width a := by
  unfold place
  split <;> omega

theorem optimal (h : 0 < size) (w : 0 < width) (a : ℕ) :
    touched size (place size width a) width = minimum size width := by
  rw [cost h w, place]
  split
  · have near := Nat.mod_lt a h
    have low := Nat.mod_lt (width-1) h
    have aligned : (a + (size - a % size)) % size = 0 := by
      have eq : a + (size - a % size) = size * (a / size + 1) := by
        have := Nat.mod_add_div a size
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [eq, Nat.mul_mod_right]
    rw [aligned]
    split <;> omega
  · rfl

/-- The selected position is the first optimum at or beyond the
requested address. -/
theorem first (h : 0 < size) (w : 0 < width) {a b : ℕ} (le : a ≤ b)
    (best : touched size b width = minimum size width) :
    place size width a ≤ b := by
  rw [cost h w] at best
  unfold place
  split
  · by_contra passed
    have near : a % size + (b-a) < size := by omega
    have between : b % size = a % size + (b-a) := by
      have small := Nat.mod_lt a h
      calc
        b % size = (a + (b-a)) % size := by rw [Nat.add_sub_of_le le]
        _ = a % size + (b-a) := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show b-a < size by omega), Nat.mod_eq_of_lt near]
    split at best <;> omega
  · exact le

theorem pair (h : 0 < size) (w : 0 < width) {w' : ℕ} (w₂ : 0 < w') (gap : ℕ)
    {a b c : ℕ} (base : a ≤ b) (after : b + width + gap ≤ c)
    (one : touched size b width = minimum size width)
    (two : touched size c w' = minimum size w') :
    let b' := place size width a
    let c' := place size w' (b' + width + gap)
    b' ≤ b ∧ c' + w' ≤ c + w' := by
  intro b' c'
  have left : b' ≤ b := first h w base one
  exact ⟨left, Nat.add_le_add_right (first h w₂ (show b' + width + gap ≤ c by omega) two) _⟩

theorem one_shift :
    touched 64 96 35 = 2 ∧ touched 64 136 55 = 1 ∧
    touched 64 128 35 = 1 ∧ touched 64 168 55 = 2 ∧
    place 64 35 73 = 73 ∧ place 64 55 (73+35+5) = 128 := by decide

end Fetch

end Mettapedia.Machines.TIsa.Places
