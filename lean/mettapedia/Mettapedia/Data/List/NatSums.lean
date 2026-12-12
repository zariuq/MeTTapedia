module

public import Mathlib.Data.List.Perm.Subperm
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-! # Bounds for natural-number sums over lists -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Data.List

theorem sum_le_mul {A : Type} (cost : A → Nat) (rows : List A) (limit : Nat)
    (bounded : ∀ row ∈ rows, cost row ≤ limit) : (rows.map cost).sum ≤ rows.length * limit := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    have later := ih (fun q member => bounded q (List.mem_cons_of_mem _ member))
    simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add (bounded row List.mem_cons_self) later

theorem sum_subperm {A : Type} (weight : A → Nat) {before after : List A}
    (covered : before.Subperm after) : (before.map weight).sum ≤ (after.map weight).sum := by
  obtain ⟨rows,perm,included⟩ := covered
  rw [← (perm.map weight).sum_nat]
  exact (included.map weight).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem sum_map_le_of_mem {A : Type} (rows : List A) {before after : A → Nat}
    (more : ∀ a ∈ rows, before a ≤ after a) : (rows.map before).sum ≤ (rows.map after).sum := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    exact Nat.add_le_add (more row List.mem_cons_self)
      (ih fun value member => more value (List.mem_cons_of_mem _ member))

theorem sum_map_le_of_subset {A : Type} (weight : A → Nat) {before after : List A}
    (unique : before.Nodup) (included : before ⊆ after) : (before.map weight).sum ≤ (after.map weight).sum :=
  sum_subperm weight (unique.subperm included)

/-- A pointwise bound on a step's cost bounds the total cost of the fold. -/
theorem foldl_cost_le {Input State : Type} (steps : List Input) (pay : Input → Nat)
    (next : State → Input → State) (cost : State → Nat)
    (bound : ∀ current input, cost (next current input) ≤ cost current + pay input) (current : State) :
    cost (steps.foldl next current) ≤ cost current + (steps.map pay).sum := by
  induction steps generalizing current with
  | nil => simp
  | cons input rest ih =>
    exact (ih (next current input)).trans (by
      simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using
        Nat.add_le_add_right (bound current input) (rest.map pay).sum)

end Mettapedia.Data.List
