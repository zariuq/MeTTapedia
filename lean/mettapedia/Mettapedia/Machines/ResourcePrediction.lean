module

public import Mettapedia.Machines.RankedResources
public import Mathlib.Algebra.Order.Group.Abs

/-!
# The cost of predicting demand

Choosing once from a profile can lose when the calls or the available
savings change. For additive costs, the loss to any competing plan is
bounded by one copy of the absolute prediction errors. The estimate
also charges errors made in predicting the price of a location. A
uniform fee estimate is unnecessary. The bound is attained.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ResourceSelection

open Finset

variable {I S : Type*} {items : Finset I} {slots : Finset S}
  {gain predict : I → ℕ} {fee quote : S → ℕ} {p q : Plan I S}

def error (items : Finset I) (actual estimated : I → ℕ) : ℤ :=
  ∑ i ∈ items, |(actual i : ℤ) - estimated i|

private theorem over [DecidableEq I] {part : Finset I} (a : part ⊆ items) (f : I → ℕ) :
    (∑ i ∈ part, (f i : ℤ)) = ∑ i ∈ items, if i ∈ part then (f i : ℤ) else 0 := by
  rw [← sum_filter]
  exact sum_congr (by ext i; simp only [mem_filter]; exact ⟨fun h => ⟨a h, h⟩, And.right⟩)
    fun _ _ => rfl

private theorem delta {a b : Finset I} (left : a ⊆ items) (right : b ⊆ items)
    (f g : I → ℕ) :
    ((∑ i ∈ a, (f i : ℤ)) - (∑ i ∈ b, (f i : ℤ))) -
    ((∑ i ∈ a, (g i : ℤ)) - (∑ i ∈ b, (g i : ℤ))) ≤ error items f g := by
  classical
  rw [over left, over right, over left, over right, ← sum_sub_distrib,
    ← sum_sub_distrib, ← sum_sub_distrib, error]
  apply Finset.sum_le_sum
  intro i _
  have x := le_abs_self ((f i : ℤ) - g i)
  have y := neg_le_abs ((f i : ℤ) - g i)
  split_ifs <;> omega

/-- This bound uses only errors, not the scale of the profile.
The competing plan may have been chosen with perfect information. -/
theorem forecast (best : Best items slots predict quote p)
    (other : Feasible items slots q) (gain : I → ℕ) (fee : S → ℕ) :
    saving gain fee q - saving gain fee p ≤ error items gain predict + error slots fee quote := by
  have a := delta other.values best.1.values gain predict
  have b := delta best.1.positions other.positions fee quote
  have choice := best.2 q other
  unfold saving at *
  omega

/-- Underestimating a benefit at break-even can incur the full error. -/
theorem sharp (n : ℕ) :
    let choice : Plan ℕ ℕ := choose (fun _ => 1) (fun _ => 1) [0] [0]
    let other : Plan ℕ ℕ := ⟨{0}, {0}⟩
    Best {0} {0} (fun _ => 1) (fun _ => 1) choice ∧
    Feasible {0} {0} other ∧
    saving (fun _ => n + 1) (fun _ => 1) other -
      saving (fun _ => n + 1) (fun _ => 1) choice =
        error {0} (fun _ => n + 1) (fun _ => 1) + error {0} (fun _ => 1) (fun _ => 1) := by
  refine ⟨ranked (is := [0]) (js := [0]) (by simp) (by simp) (by simp) (by simp),
    ⟨Subset.rfl, Subset.rfl, rfl⟩, ?_⟩
  simp [saving, error, choose, empty]
  exact (abs_of_nonneg (Int.natCast_nonneg n)).symm

end Mettapedia.Machines.ResourceSelection
