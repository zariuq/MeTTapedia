module

public import Mettapedia.Machines.ResumableRegion

/-!
# Observations of an executed prefix

An observation is recorded only when the underlying machine performs a
transition. The current state is not yet in the prefix. A recorder uses
the machine's own step; it does not choose again or replay the prefix
when a later policy asks what has been observed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MachineCore.ObservedPrefix

variable {Term Event : Type} (machine : MachineCore Term)
  (observe : machine.State → Option Event) (entry : machine.State)

inductive Recorded : machine.State → List Event → Prop
  | entry : Recorded entry []
  | advanced {before after : machine.State} {events : List Event} :
      Recorded before events → machine.step before = some after →
      Recorded after ((observe before).toList ++ events)

structure Cursor where
  state : machine.State
  events : List Event
  reached : Recorded machine observe entry state events

variable {machine observe entry}

def initial : Cursor machine observe entry := ⟨entry, [], .entry⟩

def Cursor.advance (cursor : Cursor machine observe entry) : Option (Cursor machine observe entry) :=
  match h : machine.step cursor.state with
  | none => none
  | some after => some ⟨after, (observe cursor.state).toList ++ cursor.events, .advanced cursor.reached h⟩

def Cursor.run : Nat → Cursor machine observe entry → Cursor machine observe entry
  | 0, cursor => cursor
  | fuel + 1, cursor =>
    match cursor.advance with
    | none => cursor
    | some after => after.run fuel

theorem Recorded.steps {after : machine.State} {events : List Event}
    (record : Recorded machine observe entry after events) : machine.Steps entry after := by
  induction record with
  | entry => exact .refl
  | advanced _ step ih => exact ih.tail step

theorem Recorded.event_of_edge {after : machine.State} {events : List Event}
    (record : Recorded machine observe entry after events) {event : Event} (seen : event ∈ events) :
    ∃ before next, machine.Steps entry before ∧ machine.step before = some next ∧
      observe before = some event ∧ machine.Steps next after := by
  induction record with
  | entry => cases seen
  | @advanced before after events past step ih =>
    rcases List.mem_append.mp seen with this | earlier
    · exact ⟨before, after, past.steps, step, by simpa using this, .refl⟩
    · obtain ⟨source, next, reached, fired, observed, continues⟩ := ih earlier
      exact ⟨source, next, reached, fired, observed, continues.tail step⟩

private theorem Cursor.run_exact (cursor : Cursor machine observe entry) (fuel : Nat) :
    (cursor.run fuel).state = (machine.runSlice fuel cursor.state).1 ∧
      (cursor.run fuel).events.length ≤ cursor.events.length + (machine.runSlice fuel cursor.state).2 := by
  induction fuel generalizing cursor with
  | zero => exact ⟨rfl, Nat.le_refl _⟩
  | succ fuel ih =>
    cases fired : machine.step cursor.state with
    | none =>
      have stopped : cursor.advance = none := by
        unfold Cursor.advance
        split
        · rfl
        · rename_i _ moved
          rw [fired] at moved
          cases moved
      simp [Cursor.run, stopped, fired, runSlice]
    | some after =>
      let witnessed : Cursor machine observe entry :=
        ⟨after, (observe cursor.state).toList ++ cursor.events, .advanced cursor.reached fired⟩
      have advances : cursor.advance = some witnessed := by
        unfold Cursor.advance
        split
        · rename_i stopped
          rw [fired] at stopped
          cases stopped
        · rename_i _ moved
          rw [fired] at moved
          cases moved
          rfl
      simp only [Cursor.run, advances, fired, runSlice]
      have result := ih witnessed
      refine ⟨result.1, result.2.trans ?_⟩
      have one : (observe cursor.state).toList.length ≤ 1 := by
        cases observe cursor.state with
        | none => exact Nat.zero_le _
        | some _ => exact Nat.le_refl _
      change ((observe cursor.state).toList ++ cursor.events).length +
        (runSlice machine fuel after).2 ≤ cursor.events.length + ((runSlice machine fuel after).2 + 1)
      rw [List.length_append]
      omega

theorem Cursor.run_state (cursor : Cursor machine observe entry) (fuel : Nat) :
    (cursor.run fuel).state = (machine.runSlice fuel cursor.state).1 :=
  (cursor.run_exact fuel).1

/-- At most one additional call record per actual step, not per unit of
allowance. Recording does not rescan the part of a run already executed. -/
theorem Cursor.run_log_bound (cursor : Cursor machine observe entry) (fuel : Nat) :
    (cursor.run fuel).events.length ≤ cursor.events.length + (machine.runSlice fuel cursor.state).2 :=
  (cursor.run_exact fuel).2

end Mettapedia.Machines.MachineCore.ObservedPrefix
