module

public import Mettapedia.Languages.MeTTa.HE.IndexedSpaceEdits

/-!
# Choosing the occurrence for an ordinary space removal

Removal follows a complete written atom, not a unification query. It
first tries a spelling already registered under that exact writing;
only a completed miss proceeds to the other equal spellings. A local
comparison without an answer does not justify removing a later atom.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.IndexedSpaceEdits

open Spec.Eval.Entry (Value)
open IndexedQueryTrie (Trie Below openingChildren literalChildren unifyingChildren spellingChildren)
open IndexedQueryEdits (HasOccurrence)

/-- `none` is open; `some none` is an exhausted miss. -/
abbrev Selection := Option (Option Nat)

def localRemoval {trie : Trie} (edges : List (Value × Below trie)) (same : Value → Option Bool)
    (read : Below trie → Selection) : Selection :=
  edges.findSomeM? fun (entry,child) => (same entry).bind fun equal =>
    if equal then read child else some none

def literalRemoval (capabilities : Capabilities) (trie : Trie) (target : Value) (read : Below trie → Selection) : Selection :=
  localRemoval ((literalChildren trie).map fun ((_,value),child) => (value,child))
    (capabilities.equal target) read

def registeredFallback (capabilities : Capabilities) (directory : Directory) (trie : Trie) (target : Value)
    (omitted : Option Nat) (read : Below trie → Selection) : Selection :=
  (IndexedSpaceQuery.registered (capabilities.alphabet directory) target).bind fun spellings =>
    match omitted with
    | some first => (spellingChildren trie (spellings.filter (· != first))).findSomeM? read
    | none => if spellings.isEmpty then literalRemoval capabilities trie target read
      else (spellingChildren trie spellings).findSomeM? read

def keyedRemoval (capabilities : Capabilities) (directory : Directory) (trie : Trie) (target : Value)
    (read : Below trie → Selection) : Selection :=
  match directory.entered.find? (fun (_,stored) => capabilities.sameSpelling stored target) with
  | none => registeredFallback capabilities directory trie target none read
  | some (first,_) =>
    match (spellingChildren trie [first]).findSomeM? read with
    | some none => registeredFallback capabilities directory trie target (some first) read
    | outcome => outcome

def scalarRemoval (capabilities : Capabilities) (directory : Directory) (trie : Trie) (target : Value)
    (read : Below trie → Selection) : Selection :=
  match IndexedSpaceQuery.classify (capabilities.alphabet directory) target with
  | .keyed => keyedRemoval capabilities directory trie target read
  | .localEquality => literalRemoval capabilities trie target read
  | .unifying => localRemoval (unifyingChildren trie) (fun stored =>
    match target,stored with
    | .var a,.var b => some (a == b)
    | .var _,_ => some false
    | _,_ => capabilities.equal target stored) read

def selectRemoval (capabilities : Capabilities) (directory : Directory) (trie : Trie) (pending : List Value) : Selection :=
  match pending with
  | [] => match trie with
    | .leaf ids => some ids.head?
    | .fork _ => none
  | target :: tail =>
    if IndexedSpaceQuery.terminal trie then some none else
    match target with
    | .expression _ children => (openingChildren trie children.length).findSomeM? fun child =>
      selectRemoval capabilities directory child.1 (children ++ tail)
    | scalar => scalarRemoval capabilities directory trie scalar fun child => selectRemoval capabilities directory child.1 tail
termination_by sizeOf trie
decreasing_by all_goals exact child.2

def Snapshot.removeWritten (snapshot : Snapshot) (capabilities : Capabilities) (atom : Value) : Option (Snapshot × Option Nat) :=
  (selectRemoval capabilities snapshot.directory snapshot.trie [atom]).map fun chosen =>
    (chosen.elim snapshot snapshot.erase,chosen)

theorem Snapshot.removeWritten_exact (before : Snapshot) (capabilities : Capabilities) (atom : Value)
    (after : Snapshot) (selected : Option Nat) : before.removeWritten capabilities atom = some (after,selected) ↔
      selectRemoval capabilities before.directory before.trie [atom] = some selected ∧
        after = selected.elim before before.erase := by
  constructor
  · intro completed
    obtain ⟨chosen,read,same⟩ := Option.map_eq_some_iff.mp completed
    obtain ⟨state,rfl⟩ := Prod.mk.inj same
    exact ⟨read,state.symm⟩
  · rintro ⟨read,rfl⟩
    simp [Snapshot.removeWritten,read]

theorem Snapshot.removeWritten_observation {before after : Snapshot} {capabilities : Capabilities} {atom : Value} {chosen : Nat}
    (done : before.removeWritten capabilities atom = some (after,some chosen)) (asked : Nat) :
    HasOccurrence asked after.trie ↔ HasOccurrence asked before.trie ∧ asked ≠ chosen := by
  have same := (Snapshot.removeWritten_exact ..).mp done
  rw [same.2]
  exact before.erase_occurrences_exact chosen asked

theorem Snapshot.removeWritten_valid {before after : Snapshot} {capabilities : Capabilities} {atom : Value} {selected : Option Nat}
    (valid : before.Valid) (done : before.removeWritten capabilities atom = some (after,selected)) : after.Valid := by
  rw [((Snapshot.removeWritten_exact ..).mp done).2]
  cases selected with
  | none => exact valid
  | some label => exact before.erase_valid label valid

def Snapshot.replaceWritten (before : Snapshot) (capabilities : Capabilities) (old replacement : Value) : Option (Snapshot × Bool) :=
  (before.removeWritten capabilities old).bind fun (after,selected) =>
    match selected with
    | none => some (before,false)
    | some _ => (after.add capabilities replacement).map (·,true)

theorem Snapshot.replaceWritten_miss (before : Snapshot) (capabilities : Capabilities) (old replacement : Value)
    (missed : selectRemoval capabilities before.directory before.trie [old] = some none) :
    before.replaceWritten capabilities old replacement = some (before,false) := by
  simp [Snapshot.replaceWritten,Snapshot.removeWritten,missed]

theorem Snapshot.replaceWritten_occurrences {before after : Snapshot} {capabilities : Capabilities} {old replacement : Value}
    (done : before.replaceWritten capabilities old replacement = some (after,true)) :
    ∃ retired, selectRemoval capabilities before.directory before.trie [old] = some (some retired) ∧
      ∀ asked, HasOccurrence asked after.trie ↔
        (HasOccurrence asked before.trie ∧ asked ≠ retired) ∨ asked = before.nextOccurrence := by
  obtain ⟨⟨erased,selected⟩,removed,installed⟩ := Option.bind_eq_some_iff.mp done
  cases selected with
  | none => cases installed
  | some retired =>
    have chosen := (Snapshot.removeWritten_exact ..).mp removed
    obtain ⟨next,added,same⟩ := Option.map_eq_some_iff.mp installed
    obtain ⟨rfl,_⟩ := Prod.mk.inj same
    rw [chosen.2] at added
    refine ⟨retired,chosen.1,?_⟩
    intro asked
    exact (Snapshot.add_occurrences_exact capabilities added asked).trans
      (or_congr (before.erase_occurrences_exact retired asked) Iff.rfl)

#print axioms Snapshot.removeWritten_exact
#print axioms Snapshot.removeWritten_observation
#print axioms Snapshot.removeWritten_valid
#print axioms Snapshot.replaceWritten_miss
#print axioms Snapshot.replaceWritten_occurrences

end Mettapedia.Languages.MeTTa.HE.IndexedSpaceEdits
