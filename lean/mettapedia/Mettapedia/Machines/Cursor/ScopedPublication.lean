module

public import Mettapedia.Machines.Cursor.StampedSnapshots

/-!
# Publication at a later revision than reservation

Positions in an ordered occurrence store may be reserved before a writer
publishes. A private read uses a fixed public revision and the writer's
edits up to the call. Publication applies just those edits to the then
current store. It cannot change a reader already open, even one whose
ceiling includes a reserved position.

The result for concurrent writers concerns snapshot isolation. It gives
an exact test for when a private read is also the published read. It does
not assume serializability or prescribe an order of running the writers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.ScopedPublication

open StampedSnapshots

variable {V : Type}

/-- Reserving a position advances the ceiling without making a row visible. -/
def reserve (s : Store V) : Store V := {s with next := s.next + 1}

inductive Edit (V : Type) where
  | keep
  | place (value : V)
  | retire

abbrev Changes (V : Type) := Nat → Edit V

/-- The answer a writer reads if the underlying slot answered `before`. -/
def Edit.read (id : Nat) (before : Option (Nat × V)) : Edit V → Option (Nat × V)
  | .keep => before
  | .place v => some (id, v)
  | .retire => none

/-- The later of two writes shadows the earlier one at that position. -/
def Edit.thenEdit (first : Edit V) : Edit V → Edit V
  | .keep => first
  | other => other

theorem nested_read (id : Nat) (old : Option (Nat × V)) (first second : Edit V) :
    (first.thenEdit second).read id old = second.read id (first.read id old) := by
  cases second <;> rfl

/-- A repeated retirement preserves the first death stamp. -/
def stamp (time : Nat) (prior : Option (Row V)) : Edit V → Option (Row V)
  | .keep => prior
  | .place v => some ⟨v, time, none⟩
  | .retire => prior.map fun r => {r with death := some (min time (r.death.getD time))}

def publish (s : Store V) (changes : Changes V) : Store V :=
  ⟨s.clock + 1, s.next, fun i => stamp (s.clock + 1) (s.row i) (changes i)⟩

/-- An erased slot is occupied forever. Even the same value needs a fresh identity. -/
def Fresh (s : Store V) (changes : Changes V) : Prop :=
  ∀ i v, changes i = .place v → i < s.next ∧ s.row i = none

/-- A committed store has no events from its future. -/
def Settled (s : Store V) : Prop :=
  ∀ i r, s.row i = some r →
    r.born ≤ s.clock ∧ ∀ t, r.death = some t → t ≤ s.clock

theorem settled_publish (s : Store V) (c : Changes V) (h : Settled s) :
    Settled (publish s c) := by
  intro i r hr
  change stamp (s.clock + 1) (s.row i) (c i) = some r at hr
  change r.born ≤ s.clock + 1 ∧ ∀ t, r.death = some t → t ≤ s.clock + 1
  cases e : c i <;> rw [e] at hr
  · obtain ⟨b, d⟩ := h i r hr
    exact ⟨Nat.le.step b, fun t ht => Nat.le.step (d t ht)⟩
  · simp only [stamp, Option.some.injEq] at hr
    subst r
    simp
  · cases f : s.row i with
    | none => simp [f, stamp] at hr
    | some a =>
      simp only [f, stamp, Option.map_some, Option.some.injEq] at hr
      subst r
      exact ⟨Nat.le.step (h i a f).1, fun _ ht => (Option.some.inj ht) ▸ min_le_left _ _⟩

theorem keeps_past (s : Store V) (c : Changes V) (h : Fresh s c)
    (time i : Nat) (past : time ≤ s.clock) :
    atTime (publish s c) time i = atTime s time i := by
  have early : time < s.clock + 1 := Nat.lt_succ_of_le past
  cases e : c i with
  | keep => simp [atTime, publish, e, stamp]
  | place v => simp [atTime, publish, e, stamp, (h i v e).2, visible, Nat.not_le.mpr early]
  | retire =>
    cases f : s.row i with
    | none => simp [atTime, publish, e, stamp, f]
    | some r =>
      cases d : r.death <;> simp [atTime, publish, e, stamp, f, visible, d, lt_min_iff, early]

theorem reads_published (s : Store V) (c : Changes V) (h : Settled s) (i : Nat) :
    atTime (publish s c) (s.clock + 1) i = (c i).read i (atTime s s.clock i) := by
  cases e : c i with
  | place => simp [atTime, publish, e, stamp, Edit.read, visible]
  | retire =>
    cases f : s.row i with
    | none => simp [atTime, publish, e, stamp, f, Edit.read]
    | some r => simp [atTime, publish, e, stamp, f, visible, Edit.read, lt_min_iff]
  | keep =>
    cases f : s.row i with
    | none => simp [atTime, publish, e, stamp, f, Edit.read]
    | some r =>
      obtain ⟨b, d⟩ := h i r f
      cases z : r.death with
      | none =>
        simp [atTime, publish, e, stamp, f, visible, Edit.read, z, b]
        omega
      | some t =>
        have expired := d t z
        simp [atTime, publish, e, stamp, f, visible, Edit.read, z, Nat.not_lt.mpr expired,
              Nat.not_lt.mpr (Nat.le.step expired)]

inductive Advances (s : Store V) : Store V → Prop where
  | same : Advances s s
  | allocate {u} : Advances s u → Advances s (reserve u)
  | commit {u} (c : Changes V) : Advances s u → Fresh u c → Advances s (publish u c)

theorem Advances.preserves {s u : Store V} (steps : Advances s u)
    (time : Nat) (past : time ≤ s.clock) :
    time ≤ u.clock ∧ atTime u time = atTime s time := by
  induction steps with
  | same => exact ⟨past, rfl⟩
  | allocate _ ih => exact ih
  | commit c _ fresh ih =>
    exact ⟨Nat.le.step ih.1, (funext fun i => keeps_past _ c fresh time i ih.1).trans ih.2⟩

theorem Advances.settled {s u : Store V} (steps : Advances s u) (initial : Settled s) :
    Settled u := by
  induction steps with
  | same => exact initial
  | allocate _ ih => exact ih
  | commit c _ _ ih => exact settled_publish _ c ih

theorem snapshot_preserved {s u : Store V} (steps : Advances s u) (r : Reader)
    (h : Admissible s r) : snapshot u r = snapshot s r := by
  simp only [snapshot, (steps.preserves r.time h.1).2]

/-- Every order, repeated positions and omissions included. -/
def view (s : Store V) (time : Nat) (c : Changes V) (ids : List Nat) : List (Nat × V) :=
  ids.filterMap fun i => (c i).read i (atTime s time i)

theorem own_view_preserved {s u : Store V} (steps : Advances s u)
    (c : Changes V) (ids : List Nat) :
    view u s.clock c ids = view s s.clock c ids := by
  simp only [view, (steps.preserves s.clock le_rfl).2]

theorem published_order (s : Store V) (c : Changes V) (h : Settled s) (ids : List Nat) :
    ids.filterMap (atTime (publish s c) (s.clock + 1)) = view s s.clock c ids := by
  rw [funext (reads_published s c h)]
  rfl

/-- Reusing the writer's earlier view at publication is sound exactly
when every unedited position it can read is unchanged. -/
theorem reuse_iff (before current : Store V) (c : Changes V) (h : Settled current) :
    (∀ ids, ids.filterMap (atTime (publish current c) (current.clock + 1)) =
      view before before.clock c ids) ↔
    ∀ i, c i = .keep → atTime current current.clock i = atTime before before.clock i := by
  simp only [published_order current c h, view]
  constructor
  · intro same i keep
    have single := same [i]
    cases a : atTime current current.clock i <;> cases b : atTime before before.clock i <;>
      simp [keep, Edit.read, a, b] at single ⊢
    exact single
  · intro ok ids
    apply List.filterMap_congr
    intro i _
    cases e : c i <;> simp [Edit.read, *]

/-- Private additions and removals are themselves sampled at call entry.
An occurrence can be placed once and retired once on the current branch.
Returning to an earlier branch restores that branch's window. -/
structure Window (V : Type) where
  placement : Option (Nat × V)
  retirement : Option Nat

def Window.read (w : Window V) (time : Nat) : Edit V :=
  match w.retirement with
  | some stop => if stop ≤ time then .retire else placed w.placement time
  | none => placed w.placement time
where
  placed p time := match p with
    | some (t, v) => if t ≤ time then .place v else .keep
    | none => .keep

theorem private_retirement_keeps_past (w : Window V) (time stop : Nat)
    (openSlot : w.retirement = none) (earlier : time < stop) :
    ({ w with retirement := some stop } : Window V).read time = w.read time := by
  simp [Window.read, openSlot, Nat.not_le.mpr earlier]

theorem private_placement_keeps_past (v : V) (time start : Nat) (earlier : time < start) :
    (Window.mk (some (start, v)) none).read time = .keep := by
  simp [Window.read, Window.read.placed, Nat.not_le.mpr earlier]

theorem private_retirement_hides (w : Window V) (time stop : Nat) (later : stop ≤ time) :
    ({ w with retirement := some stop } : Window V).read time = .retire := by
  simp [Window.read, later]

namespace Controls

def place (i v : Nat) : Changes Nat := fun j => if i = j then .place v else .keep

/-- Slot zero was reserved first but published last. A reader opened between
commits can see slot one, even though its ceiling already includes both. -/
def midway := publish (reserve (reserve empty)) (place 1 7)
def doneStore := publish midway (place 0 7)

theorem reserved_is_not_published :
    snapshot doneStore (start midway) = [none, some (1, 7)] ∧
    snapshot doneStore (start doneStore) = [some (0, 7), some (1, 7)] := by
  decide

/-- Replacing the whole store with a writer's stale answer would lose the
other writer's occurrence, even though the payload is the same. -/
theorem replacing_base_loses_an_occurrence :
    view midway 0 (place 0 7) [0, 1] = [(0, 7)] ∧
    view midway midway.clock (place 0 7) [0, 1] = [(0, 7), (1, 7)] := by
  decide

/-- Overwriting an old identity would change what an already open reader sees. -/
theorem reusing_position_changes_past :
    atTime (publish midway (place 1 9)) midway.clock 1 ≠ atTime midway midway.clock 1 := by
  decide

end Controls

end Mettapedia.Machines.Cursor.ScopedPublication
