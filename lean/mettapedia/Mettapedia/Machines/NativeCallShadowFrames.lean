module

public import Mettapedia.Machines.NativeCallAncestry

/-!
# Side storage for native branch marks

The semantic frame positions are independent of their storage addresses.
The observer can keep a partial stack of branch keys beside the native
stack. It saves the selected key at push and reads the relevant ordinal
at a restore. Cutting a suffix does not restore a mark. A copied mark
works as long as it names the same live ordinal.

An answering key must be read before settlement changes the active
branch. This module does not choose which frame to restore, or treat a
failed capacity check as an answer.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.NativeCallShadowFrames

abbrev Key := Nat
abbrev Marks := List Key
abbrev Shadow := List (Option Key)

def Kept (shadow : Shadow) (marks : Marks) : Prop :=
  shadow.length = marks.length ∧
    ∀ (index : Nat) (found : Key), shadow[index]? = some (some found) → marks[index]? = some found

def save (shadow : Shadow) (current : Key) (keep : Bool) : Shadow :=
  shadow ++ [if keep then some current else none]

def lookup (shadow : Shadow) (index : Nat) : Option Key :=
  shadow[index]?.join

theorem save_keeps {shadow : Shadow} {marks : Marks}
    (prior : Kept shadow marks) (current : Key) (keep : Bool) :
    Kept (save shadow current keep) (marks ++ [current]) := by
  obtain ⟨len,source⟩ := prior
  constructor
  · simp [save,len]
  · intro i key found
    by_cases earlier : i < shadow.length
    · have also : i < marks.length := len ▸ earlier
      rw [save,List.getElem?_append_left earlier] at found
      rw [List.getElem?_append_left also]
      exact source i key found
    · have later : shadow.length ≤ i := by omega
      have also : marks.length ≤ i := len ▸ later
      rw [save,List.getElem?_append_right later] at found
      rw [List.getElem?_append_right also]
      generalize eqk : i - shadow.length = k at found
      have diff : i - marks.length = k := by rw [← len,eqk]
      rw [diff]
      cases k with
      | zero => simp_all
      | succ _ => simp at found

theorem cut_keeps {shadow : Shadow} {marks : Marks} (prior : Kept shadow marks) (height : Nat) :
    Kept (shadow.take height) (marks.take height) := by
  obtain ⟨len,source⟩ := prior
  constructor
  · simp [List.length_take,len]
  · intro i key found
    by_cases before : i < height
    · rw [List.getElem?_take,ite_eq_left before] at found
      rw [List.getElem?_take,ite_eq_left before]
      exact source i key found
    · simp [before] at found

theorem restore_exact {shadow : Shadow} {marks : Marks}
    (prior : Kept shadow marks) (index : Nat) {key : Key}
    (observed : lookup shadow index = some key) :
    marks[index]? = some key := by
  cases at_ : shadow[index]? with
  | none => simp [lookup,at_] at observed
  | some value =>
    have v : value = some key := by simpa [lookup,at_,Option.join] using observed
    exact prior.2 index key (v ▸ at_)

open NativeCallAncestry

/-- Settlement may shorten the native and shadow stacks and restore a
different key. Appending later evidence does not mutate the answering
key's ancestry. This concerns an already returned answer, not exhaustion
or permission to run the next branch. -/
theorem saved_answer_keeps_ancestry {Origin : Type*} (log later : List (Link Origin))
    (answer : Key) {shadow : Shadow} {marks : Marks} (inspected : Kept shadow marks)
    {retry : Key} (index height : Nat) (saved : answer ≤ log.length)
    (restored : lookup (shadow.take height) index = some retry) :
    ancestry (log ++ later) answer = ancestry log answer ∧
      (marks.take height)[index]? = some retry :=
  ⟨old_append log later answer saved,restore_exact (cut_keeps inspected height) index restored⟩

namespace Controls

def answers : List (Link Nat) := [⟨0,20⟩,⟨0,21⟩]

theorem settlement_is_not_the_answering_branch :
    lookup [some 1] 0 = some 1 ∧ ancestry answers 2 = some [21] ∧
      ancestry answers 1 = some [20] := by
  decide_cbv

theorem a_missing_mark_cannot_use_its_neighbor :
    lookup (save [some 7] 9 false) 1 = none ∧
      lookup (save [some 7] 9 true) 1 = some 9 := by
  decide_cbv

end Controls
end Mettapedia.Machines.NativeCallShadowFrames
