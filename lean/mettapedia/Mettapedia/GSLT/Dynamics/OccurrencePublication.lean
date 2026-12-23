module

public import Mettapedia.GSLT.Dynamics.StableOccurrenceIdentityIndex

/-!
# Publication of marked occurrences

A serialized transaction can replace one plain bag by another with its
erasure marks still attached. Both handles may have readers. A captured
reader keeps the image at the time of capture, whereas subsequent reads
use the image currently installed at the handle.

The reference semantics edits lists of visible occurrences directly.
The physical semantics assigns one mark per physical occurrence and
contracts only on request. The comparison includes readers, order and
multiplicity. It applies after the caller has validated the transaction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.OccurrencePublication

open StableOccurrenceContraction
open StableOccurrenceIdentityIndex

universe u v
variable {α : Type u} {β : Type v}

structure Image (α : Type u) where
  rows : List α
  keep : List Bool
  aligned : keep.length = rows.length

def Image.read (s : Image α) : List α := contract s.keep s.rows

def Image.dense (xs : List α) : Image α :=
  ⟨xs, List.replicate xs.length true, List.length_replicate⟩

def Image.settle (s : Image α) : Image α := .dense (compile s.keep s.rows).rows

def Image.push (s : Image α) (x : α) : Image α :=
  ⟨s.rows ++ [x], s.keep ++ [true], by simp [s.aligned]⟩

private theorem refine_length (outer inner : List Bool) :
    (refine outer inner).length = outer.length := by
  induction outer generalizing inner with
  | nil => rfl
  | cons b tail ih => cases b <;> cases inner <;> simp [refine, ih]

def Image.erase (s : Image α) (i : Nat) : Image α :=
  ⟨s.rows, markVisible s.keep i, by rw [markVisible, refine_length, s.aligned]⟩

@[simp] theorem Image.read_dense (xs : List α) : (Image.dense xs).read = xs := by
  change contract (List.replicate xs.length true) xs = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.replicate_succ, contract, ih]

@[simp] theorem Image.read_settle (s : Image α) : s.settle.read = s.read := by
  rw [settle, read_dense, compile_rows_exact, read]

@[simp] theorem Image.read_erase (s : Image α) (i : Nat) :
    (s.erase i).read = s.read.eraseIdx i :=
  contract_markVisible s.keep s.rows i s.aligned

private theorem append_one (xs : List α) (mask : List Bool) (x : α)
    (len : mask.length = xs.length) :
    contract (mask ++ [true]) (xs ++ [x]) = contract mask xs ++ [x] := by
  induction xs generalizing mask with
  | nil => simp at len; subst mask; rfl
  | cons a xs ih =>
    cases mask with
    | nil => simp at len
    | cons b bs =>
      have h : bs.length = xs.length := by simpa using len
      cases b <;> simp [contract, ih bs h]

@[simp] theorem Image.read_push (s : Image α) (x : α) :
    (s.push x).read = s.read ++ [x] := append_one _ _ _ s.aligned

/-- Two storage handles and a collection of captured readers. -/
structure Pair (X : Type u) where
  live : X
  prepared : X
  readers : List X := []

def Pair.map (f : α → β) (s : Pair α) : Pair β :=
  ⟨f s.live, f s.prepared, s.readers.map f⟩

inductive Side where
  | live | prepared

inductive Action (α : Type u) where
  | push (side : Side) (value : α)
  | erase (side : Side) (index : Nat)
  | capture (side : Side)
  | settle (side : Side)
  | move
  | swap
  | discard

def Pair.edit (side : Side) (f : α → α) (state : Pair α) : Pair α :=
  match side with
  | .live => {state with live := f state.live}
  | .prepared => {state with prepared := f state.prepared}

def Pair.atSide (s : Pair α) : Side → α
  | .live => s.live
  | .prepared => s.prepared

/-- The caller may dispose of the old contents in place, exchange the
two images or discard a plan. The last case retains both handles. -/
def execute (s : Pair (Image α)) : Action α → Pair (Image α)
  | .push side x => s.edit side (·.push x)
  | .erase side i => s.edit side (·.erase i)
  | .capture side => {s with readers := (s.atSide side).settle :: s.readers}
  | .settle side => s.edit side Image.settle
  | .move => ⟨s.prepared, Image.dense [], s.readers⟩
  | .swap => ⟨s.prepared, s.live, s.readers⟩
  | .discard => s

def observe (s : Pair (List α)) : Action α → Pair (List α)
  | .push side x => s.edit side (· ++ [x])
  | .erase side i => s.edit side (·.eraseIdx i)
  | .capture side => {s with readers := s.atSide side :: s.readers}
  | .settle _ => s
  | .move => ⟨s.prepared, [], s.readers⟩
  | .swap => ⟨s.prepared, s.live, s.readers⟩
  | .discard => s

theorem step (s : Pair (Image α)) (a : Action α) :
    (execute s a).map Image.read = observe (s.map Image.read) a := by
  cases a <;> simp [execute, observe, Pair.edit, Pair.atSide, Pair.map] <;>
    split <;> simp_all

/-- Every interleaving, including a capture before publication and a later
use of the emptied handle, agrees with immediate erasure on lists. -/
theorem history (s : Pair (Image α)) (actions : List (Action α)) :
    (actions.foldl execute s).map Image.read =
      actions.foldl observe (s.map Image.read) := by
  induction actions generalizing s with
  | nil => rfl
  | cons a _ ih => rw [List.foldl_cons, List.foldl_cons, ih, step]

theorem read_iff (s : Pair (Image α)) (actions : List (Action α))
    (view : Pair (List α) → β) (answer : β) :
    view ((actions.foldl execute s).map Image.read) = answer ↔
      view (actions.foldl observe (s.map Image.read)) = answer := by
  rw [history]

/-- A posting based on stable identities can be read from the incoming
image before contraction, even after arbitrary earlier publications. -/
theorem posting_after_move {ι : Type v} [DecidableEq ι]
    (s : Pair (Image (Occurrence ι α))) (actions : List (Action (Occurrence ι α)))
    (test : α → Bool)
    (unique : (identities (actions.foldl execute s).prepared.rows).Nodup) :
    let incoming := (actions.foldl execute s).prepared
    project (liveIdentities incoming.keep incoming.rows) (index test incoming.rows) =
      index test ((actions ++ [Action.move]).foldl observe (s.map Image.read)).live := by
  dsimp only
  rw [← history, List.foldl_append]
  exact unchanged_index_realizes_contraction test _ _ unique


/-! ## Work of automatic contraction

The counter below measures slots scanned by automatic compaction after
erasure. A reader copy, an explicit request to materialize a sequence,
and preparation of a private image have their own costs. Publishing or
exchanging the images performs no automatic compaction.
-/

def Image.holes (s : Image α) := s.rows.length - s.read.length

def Image.pressure (s : Image α) : Prop := s.read.length ≤ s.holes

instance (s : Image α) : Decidable s.pressure :=
  inferInstanceAs (Decidable (s.read.length ≤ s.holes))

def Image.reclaim (s : Image α) : Image α :=
  if s.pressure then s.settle else s

def Image.scans (s : Image α) := if s.pressure then s.rows.length else 0

@[simp] theorem Image.read_reclaim (s : Image α) : s.reclaim.read = s.read := by
  unfold reclaim
  split <;> simp

@[simp] theorem Image.holes_dense (xs : List α) : (Image.dense xs).holes = 0 := by
  rw [holes, read_dense]
  exact Nat.sub_self _

@[simp] theorem Image.holes_push (s : Image α) (x : α) : (s.push x).holes = s.holes := by
  have rows : (s.push x).rows = s.rows ++ [x] := rfl
  simp [holes, read_push, rows]

theorem Image.reclaim_cost (s : Image α) :
    s.scans + 2 * s.reclaim.holes ≤ 2 * s.holes := by
  unfold scans reclaim
  by_cases h : s.pressure
  · simp only [h, ↓reduceIte, settle, holes_dense]
    unfold pressure holes at *
    omega
  · simp [h]

theorem Image.erase_cost (s : Image α) (i : Nat) :
    (s.erase i).scans + 2 * (s.erase i).reclaim.holes ≤ 2 * s.holes + 2 := by
  refine (s.erase i).reclaim_cost.trans ?_
  have h : (s.erase i).rows = s.rows := rfl
  rw [holes, holes, read_erase, h, List.length_eraseIdx]
  split <;> omega

def pending (s : Pair (Image α)) := s.live.holes + s.prepared.holes

def schedule (s : Pair (Image α)) : Action α → Pair (Image α)
  | .erase side i => s.edit side (fun xs => (xs.erase i).reclaim)
  | action => execute s action

def automatic (s : Pair (Image α)) : Action α → Nat
  | .erase side i => ((s.atSide side).erase i).scans
  | _ => 0

def erasures : List (Action α) → Nat
  | [] => 0
  | .erase _ _ :: rest => erasures rest + 1
  | _ :: rest => erasures rest

def work : Pair (Image α) → List (Action α) → Nat
  | _, [] => 0
  | s, a :: rest => automatic s a + work (schedule s a) rest

theorem schedule_step (s : Pair (Image α)) (a : Action α) :
    (schedule s a).map Image.read = observe (s.map Image.read) a := by
  rw [← step]
  cases a <;> try rfl
  rename_i side i
  cases side <;> simp [schedule, execute, Pair.map, Pair.edit]

theorem scheduled_history (s : Pair (Image α)) (actions : List (Action α)) :
    (actions.foldl schedule s).map Image.read = actions.foldl observe (s.map Image.read) := by
  induction actions generalizing s with
  | nil => rfl
  | cons a _ ih => rw [List.foldl_cons, List.foldl_cons, ih, schedule_step]

theorem automatic_step (s : Pair (Image α)) (a : Action α) :
    automatic s a + 2 * pending (schedule s a) ≤ 2 * (pending s + erasures [a]) := by
  cases a with
  | erase side i =>
    have h := (s.atSide side).erase_cost i
    cases side <;> simp only [Pair.atSide, automatic, schedule, Pair.edit, pending, erasures] at * <;>
      omega
  | push side x | settle side =>
    cases side <;> simp [schedule, execute, automatic, pending, Pair.edit, Image.settle, erasures]
  | capture | move | swap | discard =>
    simp [schedule, execute, automatic, pending, erasures, Nat.add_comm]

/-- Neither alternating publication directions nor swapping a marked source
into a new role multiplies the scanning allowance. The potential counts
holes in both images, excluding captured readers. -/
theorem automatic_bound (s : Pair (Image α)) (actions : List (Action α)) :
    work s actions + 2 * pending (actions.foldl schedule s) ≤
      2 * (pending s + erasures actions) := by
  induction actions generalizing s with
  | nil => simp [work, erasures]
  | cons a actions ih =>
    have cost := automatic_step s a
    have tail := ih (schedule s a)
    have count : erasures (a :: actions) = erasures actions + erasures [a] := by
      cases a <;> simp [erasures]
    rw [work, List.foldl_cons, count]
    omega

/-- Equal payloads may be erased independently. A reader opened before
an erase retains both occurrences after the move. -/
example :
    let start : Pair (Image Nat) := ⟨.dense [8], .dense [3, 5, 3], []⟩
    let events : List (Action Nat) :=
      [.capture .prepared, .erase .prepared 0, .push .prepared 2, .move,
       .push .prepared 7, .settle .live]
    (events.foldl execute start).map Image.read = ⟨[5, 3, 2], [7], [[3, 5, 3]]⟩ := by
  dsimp only
  rw [history]
  rfl

/-- Retaining a reference to the source handle instead would read the
wrong occurrence after a swap. -/
example :
    let start : Pair (Image Nat) := ⟨.dense [8], .dense [5], []⟩
    let endState := execute (execute start (.capture .prepared)) .swap
    endState.readers.map Image.read ≠ [endState.prepared.read] := by
  decide

end Mettapedia.GSLT.Dynamics.OccurrencePublication
