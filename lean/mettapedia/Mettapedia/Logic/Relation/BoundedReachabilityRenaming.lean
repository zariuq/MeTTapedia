module

public import Mettapedia.Logic.Relation.BoundedReachability
public import Mathlib.Data.List.Dedup

/-!
# Ordered list saturation under injective changes of names

The visits and the early length stop both commute with the same
injective map. This preserves the order of the actual list
realization, not just the reachable set.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Relation

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

theorem stepNames_map {rename : A → B} (injective : Function.Injective rename)
    {first : A → List A} {second : B → List B}
    (neighbors : ∀ name, second (rename name) = (first name).map rename) (items : List A) :
    stepNames second (items.map rename) = (stepNames first items).map rename := by
  have edges : (items.map rename).flatMap second = (items.flatMap first).map rename := by
    simp only [List.flatMap_map, List.map_flatMap, neighbors]
  rw [stepNames, stepNames, edges, ← List.map_append, List.dedup_map_of_injective injective]

theorem saturateNames_map {rename : A → B} (injective : Function.Injective rename)
    {first : A → List A} {second : B → List B}
    (neighbors : ∀ name, second (rename name) = (first name).map rename)
    (rounds : Nat) (items : List A) :
    saturateNames second rounds (items.map rename) = (saturateNames first rounds items).map rename := by
  induction rounds generalizing items with
  | zero => rfl
  | succ rounds ih =>
    simp only [saturateNames, stepNames_map injective neighbors, List.length_map]
    split
    · rfl
    · exact ih _

#print axioms saturateNames_map

end Mettapedia.Logic.Relation
