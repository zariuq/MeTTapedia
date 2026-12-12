module

public import Mathlib.Data.List.Forall2

@[expose] public section

set_option autoImplicit false

namespace List

/-- Flattening lists related at each input occurrence retains the ordered
alignment, including repeated occurrences of the same input. -/
theorem forall₂_flatMap_of_mem {α β γ : Type*} {rel : β → γ → Prop}
    {groups : List α} {left : α → List β} {right : α → List γ}
    (aligned : ∀ group ∈ groups, List.Forall₂ rel (left group) (right group)) :
    List.Forall₂ rel (groups.flatMap left) (groups.flatMap right) := by
  induction groups with
  | nil => exact .nil
  | cons head tail ih =>
      exact List.rel_append (aligned head (.head _))
        (ih fun group member => aligned group (.tail _ member))

/-- Align each input row with its output while keeping both traversal orders. -/
theorem forall₂_flatMap_map_of_mem {α β γ : Type*} {rel : β → γ → Prop}
    {groups : List α} {inputs : α → List β} {outputs : α → β → γ}
    (aligned : ∀ group ∈ groups, ∀ row ∈ inputs group, rel row (outputs group row)) :
    List.Forall₂ rel (groups.flatMap inputs)
      (groups.flatMap fun group => (inputs group).map (outputs group)) :=
  forall₂_flatMap_of_mem fun group member =>
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr (aligned group member))

theorem forall₂_of_map_eq {A B : Type} (f : A → B) {left right : List A}
    (same : left.map f = right.map f) : List.Forall₂ (fun a b => f a = f b) left right := by
  have mapped : List.Forall₂ (· = ·) (left.map f) (right.map f) := by
    rwa [List.forall₂_eq_eq_eq]
  simpa only [List.forall₂_map_left_iff,List.forall₂_map_right_iff] using mapped

end List
