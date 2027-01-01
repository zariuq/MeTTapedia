module

public import Mettapedia.GSLT.Dynamics.CollapsePublication

/-!
# An outer bag does not commute an inner collection

A collection produces **one** answer. Taking that answer in a bag forgets
the order between complete answers. It cannot change the contents of the
answer. A caller may treat two schedules with the same inner bag alike
exactly when its observation of the materialized list factors through
multisets. The criterion includes counted rows and arbitrary receipts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.Collapse.Publication

variable {X Y R S : Type}

/-- An ordered materialization, followed by one publication to a bag. -/
def publish (observe : List X → Y) (xs : List (Obs X R)) : Multiset Y :=
  collapseWith (BagAlg Y Unit)
    [⟨observe (collapseWith (Collect X R) xs), 1, ()⟩]

theorem publish_one (observe : List X → Y) (xs : List (Obs X R)) :
    publish observe xs = {observe (collapseWith (Collect X R) xs)} := by
  simp [publish, collapseWith, foldStream, BagAlg]

theorem publish_iff (observe : List X → Y) (xs : List (Obs X R)) (ys : List (Obs X S)) :
    publish observe xs = publish observe ys ↔
      observe (collapseWith (Collect X R) xs) = observe (collapseWith (Collect X S) ys) := by
  rw [publish_one, publish_one, Multiset.singleton_inj]

theorem publish_receipts (observe : List X → Y) (f : R → S) (xs : List (Obs X R)) :
    publish observe (mapReceipts f xs) = publish observe xs := by
  rw [publish_iff, collect_mapReceipts]

theorem forget_order (xs : List (Obs X R)) :
    ((collapseWith (Collect X R) xs : List X) : Multiset X) = collapseWith (BagAlg X R) xs := by
  change ((foldStream (Collect X R) xs : List X) : Multiset X) = foldStream (BagAlg X R) xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [foldStream_cons,foldStream_cons]
    change ((List.replicate x.multiplicity x.answer ++ foldStream (Collect X R) xs : List X)
      : Multiset X) = Multiset.replicate x.multiplicity x.answer + foldStream (BagAlg X R) xs
    rw [← Multiset.coe_add, Multiset.coe_replicate, ih]

/-- An exact criterion for reordering inside a value delivered once.
Unit receipts suffice for necessity. Arbitrary receipts and counted
emissions are supported in the converse. -/
theorem reorder_iff (observe : List X → Y) :
    (∀ (R S : Type) (xs : List (Obs X R)) (ys : List (Obs X S)),
      collapseWith (BagAlg X R) xs = collapseWith (BagAlg X S) ys →
        publish observe xs = publish observe ys) ↔
    ∃ read : Multiset X → Y, ∀ xs : List X, observe xs = read xs := by
  constructor
  · intro same
    have respects (xs ys : List X) (p : xs.Perm ys) : observe xs = observe ys := by
      let emit := fun a => (⟨a, 1, ()⟩ : Obs X Unit)
      have bags : collapseWith (BagAlg X Unit) (xs.map emit) =
          collapseWith (BagAlg X Unit) (ys.map emit) :=
        fold_perm _ bag_monoid bag_comm (p.map emit)
      have eq := (publish_iff _ _ _).mp (same _ _ _ _ bags)
      dsimp only [emit] at eq
      rwa [collect_is_legacy_collapse, collect_is_legacy_collapse] at eq
    exact ⟨Quot.lift observe respects,fun _ => rfl⟩
  · rintro ⟨read,through⟩ R S xs ys same
    rw [publish_iff, through, through, forget_order, forget_order, same]

theorem count_reorders (xs : List (Obs X R)) (ys : List (Obs X S))
    (same : collapseWith (BagAlg X R) xs = collapseWith (BagAlg X S) ys) :
    publish List.length xs = publish List.length ys :=
  (reorder_iff List.length).mpr ⟨Multiset.card, fun _ => rfl⟩ _ _ xs ys same

/-- Two equal bags of occurrences can yield two different singleton
bags of lists, even without any weight or receipt differences. -/
theorem inside_order :
    let a : List (Obs Nat Unit) := [⟨3,1,()⟩, ⟨8,1,()⟩]
    let b : List (Obs Nat Unit) := [⟨8,1,()⟩, ⟨3,1,()⟩]
    collapseWith (BagAlg Nat Unit) a = collapseWith (BagAlg Nat Unit) b ∧
    publish id a ≠ publish id b ∧ publish List.head? a ≠ publish List.head? b := by
  refine ⟨fold_perm _ bag_monoid bag_comm (List.Perm.swap _ _ []), ?_, ?_⟩ <;>
    rw [Ne, publish_iff] <;> decide

end Mettapedia.GSLT.Dynamics.Collapse.Publication
