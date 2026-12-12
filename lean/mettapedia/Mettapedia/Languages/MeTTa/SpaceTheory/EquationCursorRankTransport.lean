module

public import Mettapedia.Languages.MeTTa.SpaceTheory.EquationCursorVisibility

/-!
# Transporting raw equation coordinates past an unselected deletion

An unselected atom does not change the ordered selected equations. It may
change their raw local indices, because those indices are assigned before
selection. A surviving coordinate and each slice endpoint both move by one
exactly when the deleted coordinate was before them. The old certificate
remains evidence for its old snapshot; these equations describe the new
readback only when the actual deletion and itinerary are known.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.EquationCursorRankTransport

open EquationCursorVisibility EquationMemberVisits

def rebase (deleted index : Nat) : Nat :=
  if deleted < index then index - 1 else index

def restore (deleted index : Nat) : Nat :=
  if deleted ≤ index then index + 1 else index

theorem rebase_restore (deleted index : Nat) :
    rebase deleted (restore deleted index) = index := by
  unfold restore rebase
  split <;> split <;> omega

theorem restore_rebase_of_survivor {deleted index : Nat} (kept : index ≠ deleted) :
    restore deleted (rebase deleted index) = index := by
  unfold restore rebase
  split <;> split <;> omega

private theorem lower_iff {deleted index : Nat} (kept : index ≠ deleted) (lower : Nat) :
    rebase deleted lower ≤ rebase deleted index ↔ lower ≤ index := by
  unfold rebase
  split <;> split <;> omega

private theorem upper_iff {deleted index : Nat} (kept : index ≠ deleted) (upper : Nat) :
    rebase deleted index < rebase deleted upper ↔ index < upper := by
  unfold rebase
  split <;> split <;> omega

variable {Entry Member : Type}

private def choose (select : Entry → Bool) (lower upper : Nat) (entry : Entry × Nat) :
    Option (Nat × Entry) :=
  if lower ≤ entry.2 ∧ entry.2 < upper ∧ select entry.1 = true
  then some (entry.2, entry.1) else none

def rebaseLocalReceipt (deleted : Nat) (pair : Nat × Entry) : Nat × Entry :=
  (rebase deleted pair.1, pair.2)

private theorem choose_after (select : Entry → Bool) (lower upper deleted index : Nat)
    (entry : Entry) (kept : index ≠ deleted) :
    choose select (rebase deleted lower) (rebase deleted upper)
        (entry, rebase deleted index) =
      (choose select lower upper (entry, index)).map (rebaseLocalReceipt deleted) := by
  simp [choose, lower_iff kept, upper_iff kept]
  split <;> simp [rebaseLocalReceipt]

/-- No selected occurrence is removed, even with repeated equal entries
and arbitrary slice endpoints. Both endpoints and surviving raw ranks
are translated by the same coordinate map. -/
theorem visit_delete_unselected (select : Entry → Bool)
    (pre post : List Entry) (erased : Entry) (ignored : select erased = false)
    (lower upper : Nat) :
    visit (fun _ : Unit => pre ++ post) select
        ⟨(), rebase pre.length lower, rebase pre.length upper⟩ =
      (visit (fun _ : Unit => pre ++ erased :: post) select
        ⟨(), lower, upper⟩).map (rebaseLocalReceipt pre.length) := by
  change ((pre ++ post).zipIdx).filterMap
      (choose select (rebase pre.length lower) (rebase pre.length upper)) =
    (((pre ++ erased :: post).zipIdx).filterMap (choose select lower upper)).map _
  simp only [List.zipIdx_append, Nat.zero_add, List.zipIdx_cons', List.filterMap_append,
    List.filterMap_cons]
  have skip : choose select lower upper (erased, pre.length) = none := by
    simp [choose, ignored]
  simp only [skip, List.map_append, List.map_filterMap, List.filterMap_map]
  congr 1
  · apply List.filterMap_congr
    intro ⟨entry, index⟩ found
    have before : index < pre.length := (List.mem_zipIdx' found).1
    have stays : rebase pre.length index = index := by
      simp [rebase, show ¬ pre.length < index by omega]
    have result := choose_after select lower upper pre.length index entry (by omega)
    simpa [stays, Function.comp_def] using result
  · apply List.filterMap_congr
    intro ⟨entry, index⟩ found
    have after : pre.length ≤ index := List.le_snd_of_mem_zipIdx found
    have moves : rebase pre.length (index + 1) = index := by
      simp [rebase, show pre.length < index + 1 by omega]
    have result := choose_after select lower upper pre.length (index + 1) entry (by omega)
    simpa [moves, Function.comp_def, Prod.map] using result

def rebaseSlice [DecidableEq Member] (edited : Member) (deleted : Nat)
    (slice : Slice Member) : Slice Member :=
  if slice.member = edited then
    ⟨slice.member, rebase deleted slice.lower, rebase deleted slice.upper⟩
  else slice

def rebaseReceipt [DecidableEq Member] (edited : Member) (deleted : Nat)
    (receipt : Member × Nat × Entry) : Member × Nat × Entry :=
  (receipt.1, if receipt.1 = edited then rebase deleted receipt.2.1 else receipt.2.1,
    receipt.2.2)

theorem word_delete_unselected [DecidableEq Member]
    (store : Member → List Entry) (select : Entry → Bool) (plan : List (Slice Member))
    (edited : Member) (pre post : List Entry) (erased : Entry)
    (location : store edited = pre ++ erased :: post) (ignored : select erased = false) :
    word (Function.update store edited (pre ++ post)) select
        (plan.map (rebaseSlice edited pre.length)) =
      (word store select plan).map (rebaseReceipt edited pre.length) := by
  simp only [word, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro ⟨member, lower, upper⟩ _
  by_cases same : member = edited
  · subst member
    have atEdited := visit_delete_unselected select pre post erased ignored lower upper
    simp only [rebaseSlice, ↓reduceIte, tag, visit, Function.update_self, location, List.map_map,
      rebaseReceipt, Function.comp_def] at *
    rw [atEdited]
    simp [List.map_map, Function.comp_def, rebaseLocalReceipt]
  · simp [rebaseSlice, rebaseReceipt, tag, visit, same, List.map_map, Function.comp_def]

/-- The updated member length and imported-prefix boundary induce exactly
the transported itinerary. Member order and repetitions are unchanged. -/
theorem rebase_itinerary [DecidableEq Member]
    (store : Member → List Entry) (imported : Member → Nat) (root : Member) (members : List Member)
    (edited : Member) (pre post : List Entry) (erased : Entry)
    (location : store edited = pre ++ erased :: post) :
    itinerary (Function.update store edited (pre ++ post))
      (Function.update imported edited (rebase pre.length (imported edited))) root members =
      (itinerary store imported root members).map (rebaseSlice edited pre.length) := by
  have length_eq : rebase pre.length (store edited).length = (pre ++ post).length := by
    simp only [location, List.length_append, List.length_cons, rebase]
    split <;> omega
  simp only [itinerary_eq, List.map_cons, List.map_map]
  congr 1
  · by_cases eq : root = edited
    · subst root
      simp [rebaseSlice, length_eq]
    · simp [rebaseSlice, eq]
  · congr 1
    · by_cases eq : root = edited
      · subst root
        simp [rebaseSlice, rebase]
      · simp [rebaseSlice, eq]
    · apply List.map_congr_left
      intro member _
      by_cases eq : member = edited
      · subst member
        simp [rebaseSlice, length_eq]
      · simp [rebaseSlice, eq]

/-- Rebuilding the visible cursor after this concrete edit agrees with
transporting every receipt in the old ordered word. Read revisions are
not transported: they must identify the new snapshot separately. -/
theorem visible_word_delete_unselected [DecidableEq Member]
    (store : Member → List Entry) (imported : Member → Nat) (root : Member) (members : List Member)
    (select : Entry → Bool) (edited : Member) (pre post : List Entry) (erased : Entry)
    (location : store edited = pre ++ erased :: post) (ignored : select erased = false) :
    let updated := Function.update store edited (pre ++ post)
    let boundary := Function.update imported edited (rebase pre.length (imported edited))
    word updated select (itinerary updated boundary root members) =
      (word store select (itinerary store imported root members)).map
        (rebaseReceipt edited pre.length) := by
  dsimp only
  rw [rebase_itinerary store imported root members edited pre post erased location]
  exact word_delete_unselected store select _ edited pre post erased location ignored

def restoreReceipt [DecidableEq Member] (edited : Member) (deleted : Nat)
    (receipt : Member × Nat × Entry) : Member × Nat × Entry :=
  (receipt.1, if receipt.1 = edited then restore deleted receipt.2.1 else receipt.2.1,
    receipt.2.2)

/-- Every chosen occurrence survives the edit, so the exact old coordinates
can also be recovered from the new raw word and known insertion point. This
does not recover where an imported-prefix boundary lay without its witness. -/
theorem restoring_changed_word [DecidableEq Member]
    (store : Member → List Entry) (imported : Member → Nat) (root : Member) (members : List Member)
    (select : Entry → Bool) (edited : Member) (pre post : List Entry) (erased : Entry)
    (location : store edited = pre ++ erased :: post) (ignored : select erased = false) :
    let updated := Function.update store edited (pre ++ post)
    let boundary := Function.update imported edited (rebase pre.length (imported edited))
    (word updated select (itinerary updated boundary root members)).map
      (restoreReceipt edited pre.length) = word store select (itinerary store imported root members) := by
  dsimp only
  rw [visible_word_delete_unselected store imported root members select edited pre post erased
    location ignored, List.map_map]
  have recover :
      (word store select (itinerary store imported root members)).map
        (restoreReceipt edited pre.length ∘ rebaseReceipt edited pre.length) =
      (word store select (itinerary store imported root members)).map id := by
    apply List.map_congr_left
    intro ⟨member, index, entry⟩ found
    by_cases same : member = edited
    · subst member
      have kept : index ≠ pre.length := by
        intro atDeleted
        subst index
        obtain ⟨_, _, _, _, _, chosen, atIndex⟩ :=
          (word_exact store select (itinerary store imported root members) edited pre.length entry).mp found
        have erasedHere : (store edited)[pre.length]? = some erased := by
          rw [location, List.getElem?_append_right (Nat.le_refl _)]
          simp
        rw [atIndex] at erasedHere
        cases Option.some.inj erasedHere
        simp [ignored] at chosen
      simp [restoreReceipt, rebaseReceipt, restore_rebase_of_survivor kept]
    · simp [restoreReceipt, rebaseReceipt, same]
  simpa only [List.map_id] using recover

namespace Controls

def original : Bool → List Nat
  | false => [42, 77, 42, 42]
  | true => [98, 42]

def changed : Bool → List Nat := Function.update original false [42, 42, 42]
def imported : Bool → Nat := fun _ => 1

/-- A cache on selected bodies alone does not determine the new raw
coordinates. Neither duplicate is collapsed by transport. -/
theorem same_bodies_different_ranks :
    let before := word original (· == 42) (itinerary original imported false [true])
    let after := word changed (· == 42) (itinerary changed imported false [true])
    before.map (fun x => (x.1, x.2.2)) = after.map (fun x => (x.1, x.2.2)) ∧
      before ≠ after ∧ after = before.map (rebaseReceipt false 1) := by
  decide_cbv

/-- Deleting a linked member's excluded atom lowers that member's import
boundary as well as both raw ranks. The root's visits retain their ranks. -/
theorem linked_prefix_deletion_keeps_member_order :
    let updated := Function.update original true [42]
    let boundary := Function.update imported true 0
    word updated (· == 42) (itinerary updated boundary false [true]) =
      [(false, 2, 42), (false, 3, 42), (false, 0, 42), (true, 0, 42)] := by
  decide_cbv

end Controls
end Mettapedia.Languages.MeTTa.SpaceTheory.EquationCursorRankTransport
