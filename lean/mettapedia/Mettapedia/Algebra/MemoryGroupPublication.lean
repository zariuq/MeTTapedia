module

public import Mettapedia.Algebra.MemoryCollection

/-! # Atomic replacement of a group in a revision-bound store

A head and its owned rows are one logical value. The concrete implementation
must publish the row edits, head, and receipt in one durable batch, reject ID
collisions, and bind its fingerprint to the complete command. Row IDs in
different logical groups are disjoint. A captured view can run any selector.
-/

@[expose] public section

namespace Mettapedia.Algebra.MemoryGroupPublication

open MemoryCollection (Record)

structure Group where
  generation : Nat
  metadata : Nat
  rows : Nat → Option Record

structure Store where
  groups : Nat → Group
  personal : Nat → Option Record
  receipts : Nat → Option (Nat × Nat)

structure Command where
  key : Nat
  fingerprint : Nat
  group : Nat
  expected : Nat
  metadata : Nat
  rows : Nat → Option Record

def replacement (c : Command) : Group := ⟨c.expected + 1, c.metadata, c.rows⟩

def install (s : Store) (c : Command) : Store :=
  { s with groups := fun i => if i = c.group then replacement c else s.groups i
           receipts := fun k => if k = c.key then some (c.fingerprint, c.expected + 1) else s.receipts k }

/-- A retry consults its receipt before testing the current generation. -/
def publish (s : Store) (c : Command) : Option (Store × Nat) :=
  match s.receipts c.key with
  | some (digest, answer) => if digest = c.fingerprint then some (s, answer) else none
  | none => if (s.groups c.group).generation = c.expected then some (install s c, c.expected + 1) else none

theorem fresh_publish (s : Store) (c : Command) (fresh : s.receipts c.key = none)
    (current : (s.groups c.group).generation = c.expected) :
    publish s c = some (install s c, c.expected + 1) := by simp [publish, fresh, current]

theorem stale_refused (s : Store) (c : Command) (fresh : s.receipts c.key = none)
    (stale : (s.groups c.group).generation ≠ c.expected) : publish s c = none := by
  simp [publish, fresh, stale]

theorem replay_after_lost_reply (s : Store) (c : Command) :
    publish (install s c) c = some (install s c, c.expected + 1) := by simp [publish, install]

theorem conflicting_replay (s : Store) (c : Command) (digest answer : Nat)
    (prior : s.receipts c.key = some (digest, answer)) (diff : digest ≠ c.fingerprint) :
    publish s c = none := by simp [publish, prior, diff]

theorem complete_group (s : Store) (c : Command) :
    (install s c).groups c.group = replacement c := by simp [install]

theorem other_group_preserved (s : Store) (c : Command) (i : Nat) (other : i ≠ c.group) :
    (install s c).groups i = s.groups i := by simp [install, other]

theorem personal_preserved (s : Store) (c : Command) :
    (install s c).personal = s.personal := rfl

/-- The data supplied to any selector is exactly the newly prepared version. -/
theorem selection_after_publish {α : Type} (select : Group → α) (s : Store) (c : Command) :
    select ((install s c).groups c.group) = select (replacement c) := by rw [complete_group]

/-- Crash cuts of the durable batch. A replayable journal exposes its committed prefix.
This boundary assumes that the storage layer recovers whole transactions. -/
inductive CrashCut | preparing | beforeCommit | afterCommit | afterReply

def recover (cut : CrashCut) (s : Store) (c : Command) : Store :=
  match cut with
  | .preparing | .beforeCommit => s
  | .afterCommit | .afterReply => ((publish s c).map Prod.fst).getD s

/-- The recovered store contains the old group and receipt together, or the
complete replacement and its receipt together, while retaining unrelated writes. -/
theorem crash_old_or_new (cut : CrashCut) (s : Store) (c : Command) :
    recover cut s c = s ∨ recover cut s c = install s c := by
  cases cut <;> simp [recover, publish] <;> split <;> split <;> simp_all

/-- Once another refresh publishes from the same base, a delayed preparer
cannot overwrite it with an older capture under a fresh operation key. -/
theorem late_preparer_refused (s : Store) (first delayed : Command)
    (same : delayed.group = first.group) (base : delayed.expected = first.expected)
    (diff : delayed.key ≠ first.key) (fresh : s.receipts delayed.key = none) :
    publish (install s first) delayed = none := by
  apply stale_refused
  · simp [install, diff, fresh]
  · simp [install, same, replacement, base]

/-- At every byte cut preceding the end marker the reader sees the intact
old version. At the end marker it sees every part of the replacement together.
This describes a reader of whole journal records with an incomplete tail. -/
theorem recovered_group_at_cut (s : Store) (c : Command) (bytes endOfRecord : Nat)
    (fresh : s.receipts c.key = none) (current : (s.groups c.group).generation = c.expected) :
    let r := recover (if bytes < endOfRecord then .beforeCommit else .afterCommit) s c
    (r.groups c.group, r.receipts c.key) =
      if bytes < endOfRecord then (s.groups c.group, none)
      else (replacement c, some (c.fingerprint, c.expected + 1)) := by
  by_cases cut : bytes < endOfRecord
  · simp [cut, recover, fresh]
  · simp [cut, recover, fresh_publish s c fresh current, install]

/-- Preparation may fail. Its failure leaves the captured group observable. -/
def refresh (s : Store) (prepared : Option Command) : Store :=
  match prepared with
  | none => s
  | some c => ((publish s c).map Prod.fst).getD s

theorem failed_prepare_preserves (s : Store) : refresh s none = s := rfl

/-- Deleting the previous rows before preparation has a different observation
on failure as soon as the old group contains one record. -/
theorem deletion_before_failure_loses_row (s : Store) (g i : Nat) (r : Record)
    (present : (s.groups g).rows i = some r) :
    (fun _ : Nat => (none : Option Record)) i ≠ ((refresh s none).groups g).rows i := by
  rw [failed_prepare_preserves, present]
  simp

/-- Physical occurrence edits of a revision-bound projection. Nonmatching
rows retain their source positions without an embedding. -/
inductive SlotEdit (α : Type) where
  | append (row : Option α)
  | erase (position : Nat)

def SlotEdit.map (f : α → β) : SlotEdit α → SlotEdit β
  | .append row => .append (row.map f)
  | .erase i => .erase i

/-- An ordered source closes the gap. An unordered source fills it with its
last occurrence. The owner admits only existing positions. -/
def editSlots (ordered : Bool) (slots : List (Option α)) : SlotEdit α → List (Option α)
  | .append row => slots ++ [row]
  | .erase i =>
    if i < slots.length then
      if ordered then slots.take i ++ slots.drop (i+1)
      else match slots.getLast? with
        | some last => (slots.set i last).dropLast
        | none => slots
    else slots

theorem prepared_edit (f : α → β) (ordered : Bool) (slots : List (Option α)) (e : SlotEdit α) :
    (editSlots ordered slots e).map (Option.map f) =
      editSlots ordered (slots.map (Option.map f)) (e.map f) := by
  cases e with
  | append row => simp [editSlots, SlotEdit.map]
  | erase i =>
    by_cases valid : i < slots.length
    · cases ordered <;> cases h : slots.getLast? <;> simp [editSlots, SlotEdit.map, valid, h]
    · simp [editSlots, SlotEdit.map, valid]

/-- Physical slots contain the same prepared occurrences after a contiguous
series of edits. An observation separately uses the owner’s query order. -/
theorem prepared_edits (f : α → β) (ordered : Bool) (slots : List (Option α))
    (edits : List (SlotEdit α)) :
    (edits.foldl (editSlots ordered) slots).map (Option.map f) =
      (edits.map (SlotEdit.map f)).foldl (editSlots ordered) (slots.map (Option.map f)) := by
  induction edits generalizing slots with
  | nil => rfl
  | cons e rest ih => simpa only [List.foldl_cons, List.map_cons, prepared_edit] using ih (editSlots ordered slots e)

/-- The order belongs to the access path used for this observation. A slot
scan walks increasing positions. An unordered discrimination trie walks the
selected leaves, then the occurrences within each leaf. Other frontiers may
supply their positions as one run. Equal values still occupy distinct slots. -/
inductive OccurrenceOrder where
  | slots
  | runs (leaves : List (List Nat))

def OccurrenceOrder.positions (order : OccurrenceOrder) (eligible : List Nat) : List Nat :=
  match order with
  | .slots => eligible
  | .runs leaves => leaves.flatten

/-- All and only the matched physical occurrences are traversed exactly once. -/
def OccurrenceOrder.Covers (order : OccurrenceOrder) (eligible : List Nat) : Prop :=
  (order.positions eligible).Perm eligible

def observePositions (slots : List (Option α)) (positions : List Nat) : List α :=
  positions.filterMap (fun i => slots[i]?.join)

theorem covered_observation_perm (slots : List (Option α)) (order : OccurrenceOrder)
    (eligible : List Nat) (h : order.Covers eligible) :
    (observePositions slots (order.positions eligible)).Perm (observePositions slots eligible) :=
  h.filterMap _

/-- Preparing a row never changes where an owner cursor placed it in the
observation, even if the same value appears at several physical positions. -/
theorem observePositions_map (f : α → β) (slots : List (Option α)) (positions : List Nat) :
    observePositions (slots.map (Option.map f)) positions =
      (observePositions slots positions).map f := by
  unfold observePositions
  rw [List.map_filterMap]
  apply congrArg (fun g : Nat → Option β => positions.filterMap g)
  funext i
  simp only [List.getElem?_map]
  cases slots[i]? with
  | none => rfl
  | some value => rfl

/-- At the final revision a caller observing the owner's cursor sees the
freshly prepared sequence, including the ordinal used as the last tie key.
The owner supplies its access path for this read, even when warming an index
changes the enumeration without a write. -/
theorem prepared_owner_edits (f : α → β) (ordered : Bool) (slots : List (Option α))
    (edits : List (SlotEdit α)) (eligible : List Nat) (order : OccurrenceOrder) :
    observePositions
        ((edits.map (SlotEdit.map f)).foldl (editSlots ordered) (slots.map (Option.map f)))
        (order.positions eligible) =
      (observePositions (edits.foldl (editSlots ordered) slots) (order.positions eligible)).map f := by
  rw [← prepared_edits, observePositions_map]

/-- At a tied cutoff the physical prefix can disagree with a complete owner
traversal. The repeated value at positions zero and two shares a trie leaf. -/
theorem grouped_tie_cutoff :
    let slots : List (Option Nat) := [some 4, some 7, some 4]
    let order := OccurrenceOrder.runs [[0, 2], [1]]
    order.Covers [0, 1, 2] ∧
      (observePositions slots (order.positions [0, 1, 2])).take 2 = [4, 4] ∧
      (observePositions slots [0, 1, 2]).take 2 = [4, 7] := by
  refine ⟨List.Perm.cons _ (List.Perm.swap _ _ []), rfl, rfl⟩

end Mettapedia.Algebra.MemoryGroupPublication
