module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.Invariants

/-! # Renaming handles in a tabled schedule

A faithful renaming preserves key lookup and the publication sequence. It
acts on term and context identities. The scheduler retains its call slots,
subscriptions and queue order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Schedule

def Key.mapHandles (rename : Nat → Nat) (key : Key) : Key :=
  ⟨key.mode, rename key.context, key.arguments.map rename⟩

theorem Key.mapHandles_injective {rename : Nat → Nat} (faithful : Function.Injective rename) :
    Function.Injective (Key.mapHandles rename) := by
  rintro ⟨mode, context, args⟩ ⟨otherMode, otherContext, otherArgs⟩ same
  simp only [mapHandles, Key.mk.injEq, List.map_inj_right faithful] at same
  obtain ⟨rfl, contextEq, rfl⟩ := same
  rw [faithful contextEq]

def Request.mapHandles (rename : Nat → Nat) (request : Request) : Request :=
  {request with key := request.key.mapHandles rename, answers := request.answers.map rename}

def Table.mapHandles (rename : Nat → Nat) (table : Table) : Table :=
  {table with entries := table.entries.map (Request.mapHandles rename)}

def Event.mapHandles (rename : Nat → Nat) : Event → Event
  | .request slot key => .request slot (key.mapHandles rename)
  | .yield slot answer => .yield slot (rename answer)
  | .finish root answers => .finish root (answers.map rename)
  | event => event

@[simp] theorem Event.cost_mapHandles (rename : Nat → Nat) (event : Event) :
    (event.mapHandles rename).cost = event.cost := by cases event <;> rfl

theorem Event.work_mapHandles (rename : Nat → Nat) (events : List Event) :
    Event.work (events.map (Event.mapHandles rename)) = Event.work events := by
  simp [Event.work, List.map_map, Function.comp_def]

private theorem replyCount_mapHandles (rename : Nat → Nat) (table : Table) (slot : Nat) :
    (table.mapHandles rename).replyCountAt slot = table.replyCountAt slot := by
  simp [Table.replyCountAt, Table.mapHandles, Request.mapHandles, Option.map_map, Function.comp_def]

theorem Table.requestEvent_mapHandles {rename : Nat → Nat} (faithful : Function.Injective rename)
    (table : Table) (key : Key) :
    (table.mapHandles rename).requestEvent (key.mapHandles rename) =
      (table.requestEvent key).mapHandles rename := by
  have sameTest (entry : Request) :
      ((entry.key.mapHandles rename) == key.mapHandles rename) = (entry.key == key) := by
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, (Key.mapHandles_injective faithful).eq_iff])
  have slot : (table.mapHandles rename).entries.findIdx?
      (fun row => row.key == key.mapHandles rename) = table.entries.findIdx? (fun row => row.key == key) := by
    simp [Table.mapHandles, Array.findIdx?_map, Function.comp_def, Request.mapHandles, sameTest]
  simp only [requestEvent, slot]
  cases table.entries.findIdx? (fun row => row.key == key) with
  | none => simp [Event.mapHandles, mapHandles]
  | some _ => simp only [Event.mapHandles, replyCount_mapHandles]

private theorem map_modify {A B : Type} (project : A → B) (before : Array A) (slot : Nat)
    (update : A → A) (after : B → B) (same : ∀ row, project (update row) = after (project row)) :
    (before.modify slot update).map project = (before.map project).modify slot after := by
  apply Array.ext_getElem?
  intro address
  by_cases here : slot = address
  · simp [Array.getElem?_modify, here, Option.map_map, Function.comp_def, same]
  · simp [Array.getElem?_modify, here]

theorem Table.read_mapHandles (rename : Nat → Nat) (table : Table) (slot seen : Nat) :
    (table.mapHandles rename).read slot seen = (table.read slot seen).map (Table.mapHandles rename) := by
  have stored : (table.mapHandles rename).entries[slot]? =
      table.entries[slot]?.map (Request.mapHandles rename) := by simp [mapHandles]
  cases found : table.entries[slot]? with
  | none =>
    simp only [read, stored, found, Option.map_none]
    rfl
  | some entry =>
    simp only [read, stored, found, Option.map_some, Request.mapHandles, List.length_map]
    have phase : (table.mapHandles rename).phase = table.phase := rfl
    by_cases count : entry.answers.length = seen
    · simp only [beq_iff_eq, count, ite_true, phase]
      cases step : table.phase with
      | active caller =>
        let subscribe := fun r : Request => {r with callers := appendOnce r.callers caller}
        let record := fun r : Request => {r with reads := (slot, seen) :: r.reads}
        have subscribed := map_modify (Request.mapHandles rename) table.entries slot subscribe subscribe (fun _ => rfl)
        have recorded := map_modify (Request.mapHandles rename) (table.entries.modify slot subscribe)
          caller record record (fun _ => rfl)
        simp only [step, pure, Except.pure, Except.map, mapHandles, recorded, subscribed, subscribe, record]
      | ready =>
        have width : (table.mapHandles rename).entries.size = table.entries.size := by simp [mapHandles]
        simp only [width]
        split <;> rfl
      | selected _ | drained => rfl
    · simp only [beq_iff_eq, count, ite_false]
      rfl

theorem Table.poll_mapHandles (rename : Nat → Nat) (table : Table) (slot : Nat) :
    (table.mapHandles rename).poll slot = (table.poll slot).map (Table.mapHandles rename) := by
  rcases table with ⟨entries, queue, phase, index, activation, prior, cut, caller⟩
  cases phase <;> cases queue <;> try rfl
  all_goals
    rename_i first rest
    by_cases same : first = slot
    · simp [poll, mapHandles, same, pure, Except.pure, Except.map]
    · simp [poll, mapHandles, same]
      rfl

theorem Table.yield_mapHandles {rename : Nat → Nat} (faithful : Function.Injective rename)
    (zero : rename 0 = 0) (table : Table) (slot answer : Nat) :
    (table.mapHandles rename).yield slot (rename answer) =
      (table.yield slot answer).map (Table.mapHandles rename) := by
  have decision (entry : Request) : rename answer = 0 ∨ rename answer ∈ entry.answers.map rename ↔
      answer = 0 ∨ answer ∈ entry.answers := by
    have atZero : rename answer = 0 ↔ answer = 0 :=
      ⟨fun h => faithful (h.trans zero.symm), fun h => h ▸ zero⟩
    have inAnswers : rename answer ∈ entry.answers.map rename ↔ answer ∈ entry.answers := by
      simp [faithful.eq_iff]
    exact or_congr atZero inAnswers
  have stored : (table.mapHandles rename).entries[slot]? =
      table.entries[slot]?.map (Request.mapHandles rename) := by simp [mapHandles]
  by_cases owns : table.phase = .active slot
  · have active : (table.mapHandles rename).phase = .active slot := owns
    cases found : table.entries[slot]? with
    | none =>
      simp only [Table.yield, beq_iff_eq, owns, active, ite_true, stored, found, Option.map_none]
      rfl
    | some entry =>
      simp only [Table.yield, beq_iff_eq, owns, active, ite_true, stored, found, Option.map_some,
        Request.mapHandles, decision entry]
      by_cases refused : answer = 0 ∨ answer ∈ entry.answers
      · simp only [refused, ite_true]
        rfl
      · have mapped := map_modify (Request.mapHandles rename) table.entries slot
          (fun r => {r with answers := r.answers ++ [answer]})
          (fun r => {r with answers := r.answers ++ [rename answer]})
          (by intro r; simp [Request.mapHandles])
        simp only [refused, ite_false, pure, Except.pure, Except.map, mapHandles, mapped]
  · have inactive : (table.mapHandles rename).phase ≠ .active slot := owns
    simp only [Table.yield, beq_iff_eq, owns, inactive, ite_false]
    rfl

example : (Key.mk 2 0 [1]).mapHandles (fun _ => 0) = (Key.mk 2 0 [3]).mapHandles (fun _ => 0) := rfl

example : (Key.mk 2 0 [1]).mapHandles (2 * ·) ≠ (Key.mk 2 0 [3]).mapHandles (2 * ·) := by decide

end Mettapedia.GSLT.Compilation.PrivateCalls.Schedule
