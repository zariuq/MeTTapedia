module

public import Mettapedia.Machines.Cursor.ScopedPublication

/-!
# Directional notices for suspended readers

Readers have two clocks. A retry asks whether a relevant change
occurred after the preceding trial. The trial itself can inspect
all changes after entry. Two stamps per key suffice for arbitrary
ordered lists of watches, including repeated subscriptions.

A private edit has no event until publication. Explicit requests
to wake a single waiter use a different counter. An old request
cannot be claimed by a new arrival.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.DirectionalNotices

open Cursor.StampedSnapshots Cursor.ScopedPublication

variable {K V : Type}

inductive Direction where
  | added | removed
  deriving DecidableEq

structure Watch (K : Type) where
  key : K
  direction : Option Direction

structure Change (K : Type) where
  key : K
  direction : Direction
  time : Nat

/-- Classify an actual transition of a public slot. -/
def transition : Option (Nat × V) → Option (Nat × V) → Option Direction
  | none, some _ => some .added
  | some _, none => some .removed
  | _, _ => none

theorem published_direction (s : Store V) (c : Changes V) (settled : Settled s)
    (i : Nat) :
    transition (atTime s s.clock i) (atTime (publish s c) (s.clock + 1) i) =
      transition (atTime s s.clock i) ((c i).read i (atTime s s.clock i)) := by
  rw [reads_published s c settled]

theorem publishes_addition (s : Store V) (c : Changes V) (settled : Settled s)
    (fresh : Fresh s c) (i : Nat) :
    transition (atTime s s.clock i) (atTime (publish s c) (s.clock + 1) i) =
      some .added ↔ ∃ v, c i = .place v := by
  rw [published_direction s c settled]
  cases h : c i with
  | keep => cases atTime s s.clock i <;> simp [Edit.read, transition]
  | retire => cases atTime s s.clock i <;> simp [Edit.read, transition]
  | place v => simp [atTime, (fresh i v h).2, Edit.read, transition]

theorem publishes_removal (s : Store V) (c : Changes V) (settled : Settled s)
    (i : Nat) :
    transition (atTime s s.clock i) (atTime (publish s c) (s.clock + 1) i) =
      some .removed ↔ c i = .retire ∧ (atTime s s.clock i).isSome := by
  rw [published_direction s c settled]
  cases c i <;> cases atTime s s.clock i <;> simp [Edit.read, transition]

theorem frozen_reader (s : Store V) (c : Changes V) (fresh : Fresh s c)
    (t i : Nat) (past : t ≤ s.clock) :
    transition (atTime s t i) (atTime (publish s c) t i) = none := by
  rw [keeps_past s c fresh t i past]
  cases atTime s t i <;> rfl

/-- A batch is either published in full or abandoned. -/
structure Batch (K : Type) where
  commit : Bool
  edits : List (Change K)

def publicEvents (bs : List (Batch K)) : List (Change K) :=
  bs.flatMap fun b => if b.commit then b.edits else []

abbrev Stamps (K : Type) := K → Direction → Nat

variable [DecidableEq K]

def record (m : Stamps K) (e : Change K) : Stamps K :=
  fun k d => if k = e.key ∧ d = e.direction then max (m k d) e.time else m k d

def acceptBatch (m : Stamps K) (b : Batch K) : Stamps K :=
  if b.commit then b.edits.foldl record m else m

theorem batches_exact (bs : List (Batch K)) (m : Stamps K) :
    bs.foldl acceptBatch m = (publicEvents bs).foldl record m := by
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldl_cons, ih]
    cases h : b.commit <;> simp [acceptBatch, publicEvents, h, List.foldl_append]

theorem abort_invisible (before after : List (Batch K)) (edits : List (Change K))
    (m : Stamps K) :
    (before ++ ⟨false, edits⟩ :: after).foldl acceptBatch m =
      (before ++ after).foldl acceptBatch m := by
  simp [List.foldl_append, acceptBatch]

theorem latest_exact (es : List (Change K)) (m : Stamps K)
    (k : K) (d : Direction) (t : Nat) :
    t < es.foldl record m k d ↔
      t < m k d ∨ ∃ e ∈ es, k = e.key ∧ d = e.direction ∧ t < e.time := by
  induction es generalizing m with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, ih]
    by_cases h : k = e.key ∧ d = e.direction
    · simp [record, h.1, h.2, lt_max_iff, or_assoc]
    · simp [record, h]
      tauto

def touched (m : Stamps K) (t : Nat) (q : Watch K) : Bool :=
  match q.direction with
  | some d => decide (t < m q.key d)
  | none => decide (t < max (m q.key .added) (m q.key .removed))

def notifies (t : Nat) (q : Watch K) (e : Change K) : Bool :=
  decide (q.key = e.key ∧ (q.direction = none ∨ q.direction = some e.direction) ∧ t < e.time)

def directory (bs : List (Batch K)) : Stamps K := bs.foldl acceptBatch fun _ _ => 0

theorem touched_iff (bs : List (Batch K)) (t : Nat) (q : Watch K) :
    touched (directory bs) t q = (publicEvents bs).any (notifies t q) := by
  unfold directory
  rw [batches_exact]
  apply Bool.eq_iff_iff.mpr
  cases h : q.direction with
  | some d =>
    simp [touched, h, latest_exact, notifies]
  | none =>
    simp only [touched, h, decide_eq_true_eq, lt_max_iff, latest_exact, List.any_eq_true,
      notifies, true_or, true_and, Nat.not_lt_zero, false_or]
    constructor
    · rintro (⟨e, he, same, _, late⟩ | ⟨e, he, same, _, late⟩) <;>
        exact ⟨e, he, same, late⟩
    · rintro ⟨e, he, same, late⟩
      cases hd : e.direction
      · exact .inl ⟨e, he, same, hd.symm, late⟩
      · exact .inr ⟨e, he, same, hd.symm, late⟩

/-- The order and multiplicity belong to the watchers. The order of
publication has no effect on a trial's list of changed keys. -/
theorem modified_exact (bs : List (Batch K)) (queries : List (Watch K)) (t : Nat) :
    (queries.filter (touched (directory bs) t)).map Watch.key =
      (queries.filter fun q => (publicEvents bs).any (notifies t q)).map Watch.key := by
  rw [show touched (directory bs) t =
    (fun q => (publicEvents bs).any (notifies t q)) from funext (touched_iff bs t)]

omit [DecidableEq K] in
theorem recent_implies_since_entry (m : Stamps K) (q : Watch K)
    (entry trial : Nat) (earlier : entry ≤ trial) (recent : touched m trial q = true) :
    touched m entry q = true := by
  cases h : q.direction <;> simp [touched, h] at * <;> omega

theorem trial_is_not_entry :
    let m : Stamps Nat := fun _ _ => 4
    touched m 2 ⟨0, none⟩ = true ∧ touched m 4 ⟨0, none⟩ = false := by decide

theorem direction_matters :
    let m : Stamps Nat := fun _ d => if d = .added then 3 else 5
    touched m 4 ⟨0, some .added⟩ = false ∧ touched m 4 ⟨0, none⟩ = true := by decide

/-- Signals are consumable. A waiter may skip requests that preceded
its own subscription. A broadcast has no such consumption step. -/
def claim (issued seen used : Nat) : Option Nat :=
  if max seen used < issued then some (max seen used + 1) else none

theorem claim_iff (issued seen used i : Nat) :
    claim issued seen used = some i ↔
    seen < i ∧ used < i ∧ i ≤ issued ∧ (i = seen + 1 ∨ i = used + 1) := by
  unfold claim
  split <;> simp <;> omega

theorem distinct_claims {issued seen used i next seen' j : Nat}
    (first : claim issued seen used = some i) (second : claim next seen' i = some j) :
    used < i ∧ i < j ∧ j ≤ next := by
  rw [claim_iff] at first second
  exact ⟨first.2.1, second.2.1, second.2.2.1⟩

theorem single_signal (base used other : Nat) (before : used ≤ base) :
    claim (base + 1) base used = some (base + 1) ∧
    claim (base + 1) other (base + 1) = none := by
  simp [claim, max_eq_left before]

end Mettapedia.Machines.DirectionalNotices
