module

public import Mettapedia.Languages.MeTTa.HE.IndexedQueryEdits
public import Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery

/-!
# Installing atoms in a reached grounding space

The directory remembers the first registration of each spelling, even
when its last occurrence is removed. Equal native atoms can have
different spellings. Unkeyed literal atoms retain distinct local edges,
and matching-native atoms do not join another atom's unifying edge.

Installing an atom uses the existing ordered token trie. It does not
reconstruct that trie from an unordered inventory of surviving atoms.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.IndexedSpaceEdits

open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply)
open Spec.Eval.Entry (Value)
open IndexedQueryTrie (Trie Key)
open IndexedQueryEdits (Path Balanced HasOccurrence arity insert eraseOccurrence)
open IndexedSpaceQuery (Alphabet ScalarMode classify Candidate)

structure Capabilities where
  mode : GroundedValue → ScalarMode
  equal : Value → Value → Option Bool
  sameSpelling : Value → Value → Bool

structure Directory where
  entered : List (Nat × Value) := []
  next : Nat := 0

def Capabilities.alphabet (capabilities : Capabilities) (directory : Directory) : Alphabet :=
  ⟨capabilities.mode,directory.entered,capabilities.equal⟩

def Directory.Extensions (before after : Directory) : Prop :=
  ∃ later, after.entered = before.entered ++ later

theorem Directory.Extensions.refl (directory : Directory) : directory.Extensions directory := ⟨[],by simp⟩

theorem Directory.Extensions.trans {first middle last : Directory} (head : first.Extensions middle)
    (tail : middle.Extensions last) : first.Extensions last := by
  obtain ⟨a,earlier⟩ := head
  obtain ⟨b,later⟩ := tail
  exact ⟨a ++ b,by rw [later,earlier,List.append_assoc]⟩

def assign (capabilities : Capabilities) (directory : Directory) (value : Value) : Key × Directory :=
  match classify (capabilities.alphabet directory) value with
  | .unifying => (.flexible value,directory)
  | .localEquality => (.literal directory.next value,{directory with next := directory.next + 1})
  | .keyed =>
    match directory.entered.find? (fun (_,stored) => capabilities.sameSpelling stored value) with
    | some (spelling,stored) => (.literal spelling stored,directory)
    | none => (.literal directory.next value,
      ⟨directory.entered ++ [(directory.next,value)],directory.next + 1⟩)

theorem assign_arity (capabilities : Capabilities) (directory : Directory) (value : Value) :
    arity (assign capabilities directory value).1 = 0 := by
  rw [assign]
  split
  · rfl
  · rfl
  · split <;> rfl

theorem assign_preserves_directory (capabilities : Capabilities) (directory : Directory) (value : Value) :
    directory.Extensions (assign capabilities directory value).2 := by
  rw [assign]
  split
  · exact .refl _
  · exact ⟨[],by simp⟩
  · split
    · exact .refl _
    · exact ⟨[(directory.next,value)],rfl⟩

mutual
def encodeAtom (capabilities : Capabilities) : Value → Directory → List Key × Directory
  | .expression _ children, before =>
    let (inOrder,after) := encodeList capabilities children before
    (.opening children.length :: inOrder,after)
  | .symbol name,before => let (key,after) := assign capabilities before (.symbol name); ([key],after)
  | .var name,before => let (key,after) := assign capabilities before (.var name); ([key],after)
  | .grounded value,before => let (key,after) := assign capabilities before (.grounded value); ([key],after)

def encodeList (capabilities : Capabilities) : List Value → Directory → List Key × Directory
  | [], before => ([],before)
  | atom :: rest, before =>
    let (first,reached) := encodeAtom capabilities atom before
    let (later,after) := encodeList capabilities rest reached
    (first ++ later,after)
end

private theorem scalar_path (capabilities : Capabilities) (directory : Directory) (value : Value) :
    Path 1 [(assign capabilities directory value).1] := by
  apply Path.advance (remaining := 0)
  simpa only [assign_arity,Nat.add_zero] using Path.endHere

mutual
theorem encodeAtom_balanced (capabilities : Capabilities) : ∀ (value : Value) (before : Directory),
    Path 1 (encodeAtom capabilities value before).1
  | .symbol name,before => scalar_path capabilities before (.symbol name)
  | .var name,before => scalar_path capabilities before (.var name)
  | .grounded value,before => scalar_path capabilities before (.grounded value)
  | .expression _ children,before => by
    apply Path.advance (remaining := 0)
    simpa only [arity,Nat.zero_add] using encodeList_balanced capabilities children before

theorem encodeList_balanced (capabilities : Capabilities) : ∀ (values : List Value) (before : Directory),
    Path values.length (encodeList capabilities values before).1
  | [],_ => .endHere
  | atom :: rest,before => by
    simpa only [List.length_cons,Nat.add_comm 1 rest.length,encodeList] using
      (encodeAtom_balanced capabilities atom before).append
        (encodeList_balanced capabilities rest (encodeAtom capabilities atom before).2)
end

mutual
theorem encodeAtom_preserves_directory (capabilities : Capabilities) : ∀ (value : Value) (before : Directory),
    before.Extensions (encodeAtom capabilities value before).2
  | .symbol name,before => assign_preserves_directory capabilities before (.symbol name)
  | .var name,before => assign_preserves_directory capabilities before (.var name)
  | .grounded value,before => assign_preserves_directory capabilities before (.grounded value)
  | .expression _ children,before => encodeList_preserves_directory capabilities children before

theorem encodeList_preserves_directory (capabilities : Capabilities) : ∀ (values : List Value) (before : Directory),
    before.Extensions (encodeList capabilities values before).2
  | [],before => .refl before
  | atom :: rest,before =>
    (encodeAtom_preserves_directory capabilities atom before).trans
      (encodeList_preserves_directory capabilities rest (encodeAtom capabilities atom before).2)
end

structure Snapshot where
  trie : Trie := IndexedQueryEdits.empty
  directory : Directory := {}
  nextOccurrence : Nat := 0

def Snapshot.empty : Snapshot := {}

def Snapshot.Valid (snapshot : Snapshot) : Prop :=
  Balanced 1 snapshot.trie ∧ ∀ occurrence, HasOccurrence occurrence snapshot.trie → occurrence < snapshot.nextOccurrence

theorem Snapshot.empty_valid : Snapshot.empty.Valid := by
  refine ⟨IndexedQueryEdits.empty_balanced,?_⟩
  intro occurrence present
  simp [Snapshot.empty,IndexedQueryEdits.empty] at present

def Snapshot.add (capabilities : Capabilities) (before : Snapshot) (atom : Value) : Option Snapshot :=
  let encoded := encodeAtom capabilities atom before.directory
  (insert before.nextOccurrence encoded.1 before.trie).map fun next =>
    ⟨next,encoded.2,before.nextOccurrence + 1⟩

theorem Snapshot.add_total (capabilities : Capabilities) (before : Snapshot) (atom : Value)
    (valid : before.Valid) : ∃ after, before.add capabilities atom = some after ∧ after.Valid := by
  obtain ⟨trie,inserted,balanced⟩ := IndexedQueryEdits.insert_total before.nextOccurrence
    (encodeAtom_balanced capabilities atom before.directory) valid.1
  refine ⟨⟨trie,(encodeAtom capabilities atom before.directory).2,before.nextOccurrence + 1⟩,
    by simp [Snapshot.add,inserted],balanced,?_⟩
  intro id appears
  rcases (IndexedQueryEdits.insert_occurrences_exact before.nextOccurrence id _ inserted).mp appears with prior | minted
  · exact Nat.lt_succ_of_lt (valid.2 id prior)
  · exact minted ▸ Nat.lt_succ_self _

theorem Snapshot.add_occurrences_exact (capabilities : Capabilities) {before after : Snapshot} {atom : Value}
    (done : before.add capabilities atom = some after) (asked : Nat) :
    HasOccurrence asked after.trie ↔ HasOccurrence asked before.trie ∨ asked = before.nextOccurrence := by
  obtain ⟨_,inserted,rfl⟩ := Option.map_eq_some_iff.mp done
  exact IndexedQueryEdits.insert_occurrences_exact before.nextOccurrence asked _ inserted

theorem Snapshot.add_preserves_directory (capabilities : Capabilities) {before after : Snapshot} {atom : Value}
    (done : before.add capabilities atom = some after) : before.directory.Extensions after.directory := by
  obtain ⟨next,_,rfl⟩ := Option.map_eq_some_iff.mp done
  exact encodeAtom_preserves_directory capabilities atom before.directory

def Snapshot.erase (before : Snapshot) (label : Nat) : Snapshot :=
  { before with trie := eraseOccurrence label before.trie }

theorem Snapshot.erase_preserves_directory (before : Snapshot) (label : Nat) :
    (before.erase label).directory = before.directory := rfl

theorem Snapshot.erase_balanced {before : Snapshot} (label : Nat) (valid : Balanced 1 before.trie) :
    Balanced 1 (before.erase label).trie := IndexedQueryEdits.erase_balanced label valid

theorem Snapshot.erase_occurrences_exact (before : Snapshot) (discard asked : Nat) :
    HasOccurrence asked (before.erase discard).trie ↔ HasOccurrence asked before.trie ∧ asked ≠ discard :=
  IndexedQueryEdits.erase_occurrences_exact discard asked before.trie

theorem Snapshot.erase_valid {before : Snapshot} (label : Nat) (valid : before.Valid) : (before.erase label).Valid :=
  ⟨before.erase_balanced label valid.1,fun id present => valid.2 id ((before.erase_occurrences_exact label id).mp present).1⟩

def Snapshot.read (snapshot : Snapshot) (capabilities : Capabilities) (profile : RawBindingReconciliation.Profile)
    (depth : Nat) (target : Value) (supply : Supply) : Option (List Candidate × Supply) :=
  IndexedSpaceQuery.query (capabilities.alphabet snapshot.directory) profile depth snapshot.trie target supply

inductive Edit where
  | add (atom : Value)
  | erase (occurrence : Nat)

def applyEdit (capabilities : Capabilities) (before : Snapshot) : Edit → Option Snapshot
  | .add atom => before.add capabilities atom
  | .erase occurrence => some (before.erase occurrence)

def replay (capabilities : Capabilities) : List Edit → Snapshot → Option Snapshot
  | [], before => some before
  | edit :: remaining, before =>
    (applyEdit capabilities before edit).bind (replay capabilities remaining)

theorem replay_total (capabilities : Capabilities) (edits : List Edit) (before : Snapshot)
    (initial : before.Valid) : ∃ after, replay capabilities edits before = some after ∧ after.Valid := by
  induction edits generalizing before with
  | nil => exact ⟨before,rfl,initial⟩
  | cons head tail ih =>
    have progress : ∃ middle, applyEdit capabilities before head = some middle ∧ middle.Valid := by
      cases head with
      | add atom => exact before.add_total capabilities atom initial
      | erase id => exact ⟨before.erase id,rfl,before.erase_valid id initial⟩
    obtain ⟨middle,changed,well⟩ := progress
    obtain ⟨after,continued,valid⟩ := ih middle well
    exact ⟨after,by simp [replay,changed,continued],valid⟩

#print axioms encodeAtom_balanced
#print axioms encodeAtom_preserves_directory
#print axioms Snapshot.add_total
#print axioms Snapshot.add_preserves_directory
#print axioms Snapshot.add_occurrences_exact
#print axioms Snapshot.erase_balanced
#print axioms Snapshot.erase_occurrences_exact
#print axioms replay_total

end Mettapedia.Languages.MeTTa.HE.IndexedSpaceEdits
