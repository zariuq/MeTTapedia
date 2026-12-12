module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Replay

/-! # Resuming a tabled evaluation schedule

Budgeted evaluation can pause while retaining the scheduler state and the
work already spent. Concatenating the event traces of resumed slices
agrees with one continuous schedule under the combined budget.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Schedule

structure Slice where
  allowance : Nat
  events : List Event

def Slice.Valid (slice : Slice) : Prop :=
  Event.work slice.events ≤ slice.allowance ∧
    (slice.allowance = 0 → slice.events = []) ∧
    .tick false ∉ slice.events

def replaySlices : Nat → Nat → State → List Slice → Except String State
  | _, _, state, [] => .ok state
  | paid, index, state, slice :: rest => do
    unless Event.work slice.events ≤ slice.allowance do throw "slice spends more than its allowance"
    if slice.allowance == 0 && !slice.events.isEmpty then throw "zero allowance changes the schedule"
    let next ← replayFrom (paid + slice.allowance) paid index state slice.events
    replaySlices (paid + Event.work slice.events) (index + slice.events.length) next rest

private theorem replayFrom_same_allowance {a b work index : Nat} {state : State} {events : List Event}
    (paid : .tick false ∉ events) (fitsA : work + Event.work events ≤ a) (fitsB : work + Event.work events ≤ b) :
    replayFrom a work index state events = replayFrom b work index state events := by
  induction events generalizing work index state with
  | nil => rfl
  | cons event rest ih =>
    have head : event ≠ .tick false := fun eq => paid (by simp [eq])
    have nextA : work + event.cost ≤ a := by
      simp only [Event.work_cons] at fitsA
      omega
    have nextB : work + event.cost ≤ b := by
      simp only [Event.work_cons] at fitsB
      omega
    have same : advance a work index state event = advance b work index state event := by
      cases event with
      | tick allowed =>
        cases allowed with
        | false => contradiction
        | true =>
          simp only [Event.cost] at nextA nextB
          have roomA : work < a := by omega
          have roomB : work < b := by omega
          simp [advance, roomA, roomB, Nat.zero_lt_of_lt roomA, Nat.zero_lt_of_lt roomB]
      | _ => rfl
    simp only [replayFrom, ← same]
    cases step : advance a work index state event with
    | error reason => rfl
    | ok next =>
      apply ih (fun inTail => paid (List.mem_cons_of_mem _ inTail))
      · simpa only [Event.work_cons, Nat.add_assoc] using fitsA
      · simpa only [Event.work_cons, Nat.add_assoc] using fitsB

/-- Replaying each paid slice from its saved state is equivalent to replaying
its complete journal continuously. Finished tables keep the same event ordinals
and the same running work, including when a slice ends inside a subsidiary. -/
theorem replaySlices_eq {allowance paid index : Nat} {state : State} {slices : List Slice}
    (valid : ∀ slice ∈ slices, slice.Valid)
    (fits : paid + Event.work (slices.flatMap Slice.events) ≤ allowance) :
    replaySlices paid index state slices = replayFrom allowance paid index state (slices.flatMap Slice.events) := by
  induction slices generalizing paid index state with
  | nil => rfl
  | cons slice rest ih =>
    have ⟨within, zero, clear⟩ := valid slice List.mem_cons_self
    have noWork : ¬ (slice.allowance == 0 && !slice.events.isEmpty) = true := by
      intro checked
      have empty := zero (by simpa using (Bool.and_eq_true_iff.mp checked).1)
      simp [empty] at checked
    have fitsHead : paid + Event.work slice.events ≤ allowance := by
      simp only [List.flatMap_cons, Event.work_append] at fits
      omega
    have fitsRest : paid + Event.work slice.events + Event.work (rest.flatMap Slice.events) ≤ allowance := by
      simpa only [List.flatMap_cons, Event.work_append, Nat.add_assoc] using fits
    have same := replayFrom_same_allowance clear (Nat.add_le_add_left within paid) fitsHead
      (state := state) (index := index)
    simp only [replaySlices, ite_eq_left within, ite_eq_right noWork,
      List.flatMap_cons, replayFrom_append, same, bind, Except.bind]
    cases before : replayFrom allowance paid index state slice.events with
    | error reason => rfl
    | ok after => exact ih (fun part present => valid part (List.mem_cons_of_mem _ present)) fitsRest

/-- The retained caller and work alone cannot distinguish the two probes.
Only the probe with no returned answer admits the empty completion. -/
theorem outer_projection_loses_probe_answer :
    let parent : Table := { phase := .active 0, entries := #[{key := ⟨0,3,[4]⟩, scans := 1}] }
    let probe : Request := {key := ⟨1,3,[5]⟩, scans := 1}
    let child : Table := {phase := .drained, entries := #[probe], caller := some (3,0)}
    let noReply : State := { tables := [child,parent] }
    let withReply : State := {tables := [{child with entries := #[{probe with answers := [42]}]},parent] }
    noReply.tables.tail = withReply.tables.tail ∧
    (noReply.seal 2 9 0 []).isOk = true ∧ (withReply.seal 2 9 0 []).isOk = false := by
  simp [State.seal, Table.Stable, Except.isOk, Except.toBool, bind, Except.bind,
    pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

end Mettapedia.GSLT.Compilation.PrivateCalls.Schedule
