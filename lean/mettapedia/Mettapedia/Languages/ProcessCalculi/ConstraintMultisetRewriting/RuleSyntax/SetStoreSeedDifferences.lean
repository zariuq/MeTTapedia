module

public import Mathlib.Data.Finset.SymmDiff
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStorePresenceDelta

/-!
# Exact branch identity with a shared seed

In the ground set interpretation, a fixed entry set is common to all
branches. A branch records only deviations from that entry set. Equality
of these deviations is exact within the run; comparing the same deviations
across different entry sets is not exact.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStore.SeedDifferences

open scoped symmDiff

variable {Atom : Type*} [DecidableEq Atom]

def key (seed state : Finset Atom) : Finset Atom := seed ∆ state

def realize (seed difference : Finset Atom) : Finset Atom := seed ∆ difference

theorem realize_key (seed state : Finset Atom) : realize seed (key seed state) = state := by
  ext atom
  simp only [realize, key, Finset.mem_symmDiff]
  by_cases belongs : atom ∈ seed <;> simp [belongs]

theorem key_realize (seed difference : Finset Atom) :
    key seed (realize seed difference) = difference :=
  realize_key seed difference

theorem key_eq_iff (seed left right : Finset Atom) :
    key seed left = key seed right ↔ left = right := by
  constructor
  · intro same
    simpa only [realize_key] using congrArg (realize seed) same
  · exact congrArg (key seed)

theorem advance_key (seed state next : Finset Atom) :
    key seed state ∆ (state ∆ next) = key seed next := by
  ext atom
  simp only [key, Finset.mem_symmDiff]
  by_cases initial : atom ∈ seed <;> by_cases previous : atom ∈ state <;> simp [initial, previous]

/-- Compose the checked operation with the branch key without building a
fresh copy of the complete set. The take check is still on the entry state. -/
theorem publish_checked (seed difference : Finset Atom) (edits : List (Atom × PresenceDelta.Edit))
    (checked : ∀ atom ∈ PresenceDelta.touched edits,
      PresenceDelta.scan (decide (atom ∈ realize seed difference)) false
        (PresenceDelta.select edits atom) ≠ none) :
    difference ∆ PresenceDelta.flips (realize seed difference) edits =
      key seed (PresenceDelta.after (realize seed difference) edits) := by
  rw [PresenceDelta.flips_eq _ _ checked]
  change difference ∆ (realize seed difference ∆
    PresenceDelta.after (realize seed difference) edits) = _
  simpa only [key_realize] using
    advance_key seed (realize seed difference) (PresenceDelta.after (realize seed difference) edits)

/-- A deviation that disappears reverts to the entry presence. A new
deviation has the opposite presence. Common deviations need no write. -/
def additions (seed prior next : Finset Atom) : Finset Atom :=
  ((prior \ next) ∩ seed) ∪ ((next \ prior) \ seed)

def removals (seed prior next : Finset Atom) : Finset Atom :=
  ((prior \ next) \ seed) ∪ ((next \ prior) ∩ seed)

theorem additions_exact (seed prior next : Finset Atom) :
    additions seed prior next = realize seed next \ realize seed prior := by
  ext atom
  simp only [additions, realize, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_symmDiff]
  by_cases initial : atom ∈ seed <;> simp [initial, and_comm]

theorem removals_exact (seed prior next : Finset Atom) :
    removals seed prior next = realize seed prior \ realize seed next := by
  ext atom
  simp only [removals, realize, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_symmDiff]
  by_cases initial : atom ∈ seed <;> simp [initial, and_comm]

theorem checkout_exact (seed prior next : Finset Atom) :
    update id (realize seed prior) (removals seed prior next) (additions seed prior next) =
      realize seed next := by
  rw [removals_exact, additions_exact]
  ext atom
  simp only [update, Finset.image_id, Finset.mem_union, Finset.mem_sdiff]
  by_cases before : atom ∈ realize seed prior <;> simp [before]

/-- Dense deviations need not be paid for forever. The choice of basis is
itself a function of the state, not of its path through the explorer. -/
inductive Form (Atom : Type*) where
  | relative (difference : Finset Atom)
  | material (members : Finset Atom)
  deriving DecidableEq

def encode (seed state : Finset Atom) : Form Atom :=
  if state.card < (key seed state).card then .material state else .relative (key seed state)

def decode (seed : Finset Atom) : Form Atom → Finset Atom
  | .relative difference => realize seed difference
  | .material members => members

def entries : Form Atom → Nat
  | .relative difference => difference.card
  | .material members => members.card

theorem decode_encode (seed state : Finset Atom) : decode seed (encode seed state) = state := by
  by_cases dense : state.card < (key seed state).card <;>
    simp [encode, decode, dense, realize_key]

theorem encode_eq_iff (seed left right : Finset Atom) :
    encode seed left = encode seed right ↔ left = right := by
  constructor
  · intro equality
    simpa only [decode_encode] using congrArg (decode seed) equality
  · exact congrArg (encode seed)

theorem encoded_entries (seed state : Finset Atom) :
    entries (encode seed state) = min state.card (key seed state).card := by
  by_cases dense : state.card < (key seed state).card
  · simp [encode, entries, dense, min_eq_left (Nat.le_of_lt dense)]
  · simp [encode, entries, dense, min_eq_right (Nat.le_of_not_gt dense)]

theorem checkout_encoded (seed prior next : Finset Atom) :
    update id (decode seed (encode seed prior))
      (removals seed (key seed prior) (key seed next))
      (additions seed (key seed prior) (key seed next)) =
    decode seed (encode seed next) := by
  rw [decode_encode, decode_encode, removals_exact, additions_exact, realize_key, realize_key]
  simpa only [realize_key, removals_exact, additions_exact] using
    checkout_exact seed (key seed prior) (key seed next)

/-- Re-encoding does not reorder first occurrences, even when a branch
changes basis. This is stronger than preserving the set of successors. -/
theorem ordered_dedup (seed : Finset Atom) (states : List (Finset Atom)) :
    (states.map (encode seed)).eraseDups = states.eraseDups.map (encode seed) := by
  cases states with
  | nil => rfl
  | cons first rest =>
    simp only [List.map_cons, List.eraseDups_cons, List.filter_map]
    have same : ((fun next => !(next == encode seed first)) ∘ encode seed) =
        (fun next => !(next == first)) := by
      funext next
      apply Bool.eq_iff_iff.mpr
      simp [encode_eq_iff]
    rw [same, ordered_dedup seed]
termination_by states.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

def newDiscoveries {α : Type*} [DecidableEq α] (seen candidates : List α) : List α :=
  candidates.eraseDups.filter fun a => decide (a ∉ seen)

/-- The new part of a FIFO frontier can use the compact keys with no change
to the observed order. Already-reached targets may still be graph edges. -/
theorem ordered_discovery (seed : Finset Atom) (seen candidates : List (Finset Atom)) :
    newDiscoveries (seen.map (encode seed)) (candidates.map (encode seed)) =
      (newDiscoveries seen candidates).map (encode seed) := by
  simp only [newDiscoveries, ordered_dedup, List.filter_map]
  have seenExactly : ((fun k => decide (k ∉ seen.map (encode seed))) ∘ encode seed) =
      (fun state => decide (state ∉ seen)) := by
    funext state
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, decide_eq_true_eq]
    exact not_congr (List.mem_map_of_injective (fun _ _ => (encode_eq_iff seed _ _).mp))
  rw [seenExactly]

theorem card_le_after_plus_changes (before after : Finset Atom) :
    before.card ≤ after.card + (before ∆ after).card := by
  have kept : before ⊆ after ∪ (before ∆ after) := by
    intro atom present
    by_cases stillHere : atom ∈ after
    · exact Finset.mem_union_left _ stillHere
    · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (.inl ⟨present, stillHere⟩))
  exact (Finset.card_le_card kept).trans (Finset.card_union_le _ _)

theorem key_growth_le_changes (seed before after : Finset Atom) :
    (key seed after).card ≤ (key seed before).card + (before ∆ after).card := by
  rw [← advance_key seed before after]
  exact (Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le _ _)

/-- At a change of basis, neither side of the recoding needs an unbounded
scan relative to the retained target key and the actual change. This bounds
the number of entries presented to a sorted merge, not machine instructions. -/
theorem recode_entry_bound (seed before after : Finset Atom)
    (switch :
      (before.card < (key seed before).card ∧ (key seed after).card ≤ after.card) ∨
      ((key seed before).card ≤ before.card ∧ after.card < (key seed after).card)) :
    seed.card + max after.card (key seed after).card ≤
      3 * entries (encode seed after) + 4 * (before ∆ after).card := by
  have seedCovered : seed.card ≤ after.card + (key seed after).card :=
    card_le_after_plus_changes seed after
  have grows := card_le_after_plus_changes after before
  rw [symmDiff_comm after before] at grows
  have keyGrows := key_growth_le_changes seed before after
  rw [encoded_entries]
  rcases switch with ⟨oldMaterial, newRelative⟩ | ⟨oldRelative, newMaterial⟩
  · rw [min_eq_right newRelative, max_eq_left newRelative]
    have keyShrinks := key_growth_le_changes seed after before
    rw [symmDiff_comm after before] at keyShrinks
    omega
  · rw [min_eq_left (Nat.le_of_lt newMaterial), max_eq_right (Nat.le_of_lt newMaterial)]
    have shrinks := card_le_after_plus_changes before after
    omega

example : additions ({1, 2} : Finset Nat) {1, 3} {2, 3} = {1} := by decide

example : removals ({1, 2} : Finset Nat) {1, 3} {2, 3} = {2} := by decide

example : realize ({1} : Finset Nat) ∅ ≠ realize {2} ∅ := by decide

example : encode ({1, 2, 3} : Finset Nat) {1} = .material {1} := by decide

example : encode ({1, 2, 3} : Finset Nat) {1, 2} = .relative {3} := by decide

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStore.SeedDifferences
