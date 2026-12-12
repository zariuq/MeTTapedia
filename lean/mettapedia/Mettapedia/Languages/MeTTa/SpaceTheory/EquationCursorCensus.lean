module

public import Mettapedia.Languages.MeTTa.SpaceTheory.EquationCursorRankTransport

/-!
# Reading a head from one independent equation census

An ordered occurrence census can be grouped once, then reused for every
head whose reader sees the same slices. The groups preserve the original
order and multiplicity. A checked single deletion can transport a
surviving word, but the edit has to be witnessed against the actual raw
sequences. An old coordinate or reused payload alone is not that witness.

The storage authority of any implementation's read tokens is separate
from these word laws. This module does not claim that numerical atom IDs
are meaningful across a term-store generation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.EquationCursorCensus

open EquationCursorVisibility EquationCursorRankTransport

universe u v
variable {Entry : Type u} {Head : Type v}

/-- Insertion into a head bucket is independent of every other bucket.
Fold from the right so that equal occurrences enter their bucket in the
order in which the source observer reads them. -/
def groups [DecidableEq Head] (classify : Entry → Option Head) (source : List Entry) :
    Head → List Entry :=
  source.foldr (fun entry rest =>
    match classify entry with
    | none => rest
    | some head => Function.update rest head (entry :: rest head)) fun _ => []

theorem group_reads_original_order [DecidableEq Head] (classify : Entry → Option Head)
    (source : List Entry) (head : Head) :
    groups classify source head = source.filter (fun entry => decide (classify entry = some head)) := by
  induction source with
  | nil => rfl
  | cons entry rest ih =>
    cases shape : classify entry with
    | none => simpa [groups, shape] using ih
    | some key =>
      by_cases named : key = head
      · subst key
        simpa [groups, shape] using congrArg (List.cons entry) ih
      · simpa [groups, shape, named, Ne.symm named, Function.update_of_ne] using ih

variable {Item : Type u}

/-- The first mismatching rank is the candidate deletion. A suffix check
makes it evidence. Equal adjacent entries can make the physical choice
ambiguous; this returns one exact splice, not an identity for the erased atom. -/
def witnessDeletion [DecidableEq Item] : List Item → List Item → Option Nat
  | [], _ => none
  | _ :: xs, [] => if xs = [] then some 0 else none
  | x :: xs, y :: ys =>
      if x = y then
        (witnessDeletion xs ys).map Nat.succ
      else if xs = y :: ys then some 0 else none

theorem deletion_witness_exact [DecidableEq Item] (previous live : List Item) (whereAt : Nat)
    (witness : witnessDeletion previous live = some whereAt) :
    ∃ pre erased post, previous = pre ++ erased :: post ∧ live = pre ++ post ∧
      pre.length = whereAt := by
  induction previous generalizing live whereAt with
  | nil => simp [witnessDeletion] at witness
  | cons x xs ih =>
    cases live with
    | nil =>
      cases xs <;> simp [witnessDeletion] at witness
      exact ⟨[], x, [], rfl, rfl, witness⟩
    | cons y ys =>
      by_cases equal : x = y
      · subst y
        cases later : witnessDeletion xs ys with
        | none => simp [witnessDeletion, later] at witness
        | some point =>
          simp [witnessDeletion, later] at witness
          obtain ⟨pre, erased, post, old, new, position⟩ := ih ys point later
          exact ⟨x :: pre, erased, post, by simp [old], by simp [new], by simp [position, witness]⟩
      · by_cases suffix : xs = y :: ys
        · simp [witnessDeletion, equal, suffix] at witness
          exact ⟨[], x, y :: ys, by simp [suffix], rfl, witness⟩
        · simp [witnessDeletion, equal, suffix] at witness

/-- The independent witness and a successful exclusion test at its actual
old rank suffice to transport any bounded slice; no hypothesis says that
the new selected word is already equal to the old one. -/
theorem witnessed_unselected_slice {Raw : Type} [DecidableEq Raw]
    (previous live : List Raw) (select : Raw → Bool) (whereAt lower upper : Nat)
    (witness : witnessDeletion previous live = some whereAt)
    (exclusion : (previous[whereAt]?).any select = false) :
    visit (fun _ : Unit => live) select ⟨(), rebase whereAt lower, rebase whereAt upper⟩ =
      (visit (fun _ : Unit => previous) select ⟨(), lower, upper⟩).map
        (rebaseLocalReceipt whereAt) := by
  obtain ⟨pre, erased, post, old, new, position⟩ :=
    deletion_witness_exact previous live whereAt witness
  subst whereAt
  subst previous
  subst live
  have ignored : select erased = false := by
    rw [List.getElem?_append_right (Nat.le_refl _)] at exclusion
    simpa using exclusion
  exact visit_delete_unselected select pre post erased ignored lower upper

namespace Controls

theorem repeated_payloads_stay_repeated :
    groups (fun n : Nat => if n = 6 then none else some (n % 2)) [0, 6, 0, 1, 0] 0 =
      [0, 0, 0] := by decide_cbv

theorem a_size_change_alone_is_not_an_edit_witness :
    witnessDeletion [1, 2, 3] [1, 4] = none ∧ witnessDeletion [1, 1, 2] [1, 2] = some 1 := by
  decide_cbv

end Controls
end Mettapedia.Languages.MeTTa.SpaceTheory.EquationCursorCensus
