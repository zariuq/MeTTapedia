import Mathlib.Data.List.Basic

/-!
# Lists a map fixes

A map fixes a list exactly when it fixes each of its elements (`List.map_eq_self_iff`).
-/

set_option autoImplicit false

namespace List

/-- **A map fixes a list exactly when it fixes each of its elements.** -/
theorem map_eq_self_iff {α : Type*} {f : α → α} : ∀ {items : List α}, items.map f = items ↔ ∀ item ∈ items, f item = item
  | [] => by simp
  | item :: items => by
      rw [List.map_cons, List.cons.injEq, map_eq_self_iff]
      simp

end List
