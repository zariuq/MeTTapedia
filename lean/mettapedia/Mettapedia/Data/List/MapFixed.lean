module

public import Mathlib.Data.List.Basic

/-!
# Lists a map fixes

A map fixes a list exactly when it fixes each of its elements (`List.map_eq_self_iff`), and an operation with a second
list fixes a list when it fixes each element with the element at its place (`List.zipWith_eq_self`).
-/

@[expose] public section

set_option autoImplicit false

namespace List

/-- **A map fixes a list exactly when it fixes each of its elements.** -/
theorem map_eq_self_iff {α : Type*} {f : α → α} : ∀ {items : List α}, items.map f = items ↔ ∀ item ∈ items, f item = item
  | [] => by simp
  | item :: items => by
      rw [List.map_cons, List.cons.injEq, map_eq_self_iff]
      simp

/-- **An operation with a second list fixes a list when it fixes each element with the element at its place.** -/
theorem zipWith_eq_self {α β : Type*} {f : α → β → α} :
    ∀ {items : List α} {others : List β}, Forall₂ (fun item other => f item other = item) items others →
      zipWith f items others = items
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons fixed rest => by rw [zipWith_cons_cons, fixed, zipWith_eq_self rest]

end List
