module

public import Mettapedia.Machines.ReadyQueue

/-!
# An affine wake on a selection of pending answers

One controller can listen to several sources without taking any of their answers.
A sample records the ready serials of its own mailbox, in completion order. The
owner remains responsible for claim, settlement and recovery. Each registration
has a fresh continuation identity. A notification and a timeout compete for that
one registration. A sample is final even if its evidence has since been claimed.

The service bound starts once a continuation can enter the ready queue. It counts
complete service slots, assuming the host gives those slots. Neither a blocked
host call nor recursion that never returns to the scheduler supplies a slot.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SelectiveReadiness

open EventPump EventPump.FiniteBurst

structure Interest where
  owner : Key
  handles : List Nat
  task : Nat

/-- Selection keeps the order of the inbox. Listing a handle twice has no effect. -/
def selected (w : Interest) (s : Inbox) : List Nat :=
  ((pending s).filter fun e => decide (e.serial ∈ w.handles)).map Event.serial

theorem selected_iff (w : Interest) (s : Inbox) (id : Nat) :
    id ∈ selected w s ↔ id ∈ w.handles ∧ ∃ e ∈ pending s, e.serial = id := by
  simp only [selected, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨pending, wanted⟩, rfl⟩
    exact ⟨wanted, e, pending, rfl⟩
  · rintro ⟨wanted, e, pending, rfl⟩
    exact ⟨e, ⟨pending, wanted⟩, rfl⟩

theorem selected_record (w : Interest) (s : Inbox) (e : Event) (well : WellFormed s)
    (accepted : e.owner = s.owner ∧ s.phase e.serial = none) :
    selected w (record s e) = selected w s ++ if e.serial ∈ w.handles then [e.serial] else [] := by
  simp only [selected, record_pending_append s e well.1.1 accepted, List.filter_append, List.map_append]
  by_cases h : e.serial ∈ w.handles <;> simp [h]

/-- The selected serials are an ordered subsequence of source evidence.
Neither repeated interests nor equal payloads can multiply one occurrence. -/
theorem selected_unique (w : Interest) (s : Inbox) (well : WellFormed s) :
    (selected w s).Nodup := by
  refine List.Nodup.sublist ?_ well.2.1
  apply List.Sublist.map
  exact (List.filter_sublist ..).trans (List.filter_sublist ..)

/-- Arrivals between arming and inspecting readiness can only extend the
selected prefix. This does not assume that different observers sample
identical batches. Claim and cancellation remain separate operations. -/
theorem selected_burst (w : Interest) (s : Inbox) (events : List Event) (well : WellFormed s) :
    ∃ later, selected w (recordBurst s events) = selected w s ++ later ∧
             later.Sublist (events.map Event.serial) := by
  obtain ⟨accepted, _, pendingEq, included⟩ := recordBurst_extends s events well
  refine ⟨(accepted.filter fun e => decide (e.serial ∈ w.handles)).map Event.serial, ?_, ?_⟩
  · simp only [selected, pendingEq, List.filter_append, List.map_append]
  · exact ((List.filter_sublist ..).trans included).map _

inductive Wait where
  | parked (interest : Interest)
  | ready (interest : Interest) (snapshot : List Nat)
  | queued (interest : Interest) (snapshot : List Nat)

/-- Empty notification means timeout. Readiness at the same sample wins. -/
def sample (s : Inbox) (due : Bool) : Wait → Wait
  | .parked w =>
    if w.owner = s.owner ∧ (selected w s ≠ [] ∨ due = true)
    then .ready w (selected w s) else .parked w
  | other => other

theorem single_sample (w : Interest) (ids : List Nat) (s : Inbox) (due : Bool) :
    sample s due (.ready w ids) = .ready w ids := rfl

theorem foreign_mailbox (w : Interest) (s : Inbox) (due : Bool) (different : w.owner ≠ s.owner) :
    sample s due (.parked w) = .parked w := by simp [sample, different]

theorem irrelevant_arrival (w : Interest) (s : Inbox) (e : Event) (well : WellFormed s)
    (accepted : e.owner = s.owner ∧ s.phase e.serial = none) (other : e.serial ∉ w.handles)
    (due : Bool) :
    sample (record s e) due (.parked w) = sample s due (.parked w) := by
  have owner : (record s e).owner = s.owner := step_preserves_owner s (.arrival e)
  simp [sample, owner, selected_record w s e well accepted, other]

/-- At the registration boundary with no earlier selected result, a selected
arrival just before or just after the first look gives the same one notification.
A deadline already observed and a previously readable result are excluded. -/
theorem first_arrival (w : Interest) (s : Inbox) (e : Event) (well : WellFormed s)
    (owner : w.owner = s.owner) (empty : selected w s = [])
    (accepted : e.owner = s.owner ∧ s.phase e.serial = none) (wanted : e.serial ∈ w.handles)
    (due : Bool) :
    let after := record s e
    sample after due (sample s false (.parked w)) = .ready w [e.serial] ∧
    sample after due (.parked w) = .ready w [e.serial] ∧
    e ∈ pending after ∧ after.receipts = s.receipts := by
  have same : (record s e).owner = s.owner := step_preserves_owner s (.arrival e)
  have receipt : (record s e).receipts = s.receipts := by simp [record, accepted]
  simp [sample, same, owner, selected_record w s e well accepted, empty, wanted,
    record_pending_append s e well.1.1 accepted, receipt]

/-- Once a result is visible, arbitrary later arrivals cannot starve the
observer of that result. The observed list can grow until the first sample. -/
theorem remains_observable (w : Interest) (s : Inbox) (well : WellFormed s)
    (owner : w.owner = s.owner) (id : Nat) (there : id ∈ selected w s)
    (events : List Event) (due : Bool) :
    ∃ batch, id ∈ batch ∧ sample (recordBurst s events) due (.parked w) = .ready w batch := by
  obtain ⟨extra, more, _⟩ := selected_burst w s events well
  have same (inbox : Inbox) (es : List Event) : (recordBurst inbox es).owner = inbox.owner := by
    induction es generalizing inbox with
    | nil => rfl
    | cons e rest ih =>
      rw [recordBurst, ih]
      exact step_preserves_owner inbox (.arrival e)
  have visible := List.mem_append_left extra there
  refine ⟨selected w s ++ extra, visible, ?_⟩
  have ne : selected w s ++ extra ≠ [] := List.ne_nil_of_mem visible
  simp [sample, more, same, owner, ne]

/-- A task is retired from the wait table only after it has a place to run.
A full queue retains the notification. -/
def publish (q : ReadyQueue.State) : Wait → Wait × ReadyQueue.State
  | .ready w ids =>
    if w.task ∈ q.tasks then (.ready w ids, q)
    else match admit q.capacity q.tasks w.task with
      | none => (.ready w ids, q)
      | some tasks => (.queued w ids, {q with tasks})
  | other => (other, q)

theorem no_duplicate (q : ReadyQueue.State) (w : Interest) (ids : List Nat) :
    let once := publish q (.ready w ids)
    publish once.2 once.1 = once := by
  by_cases h : w.task ∈ q.tasks
  · simp [publish, h]
  · cases h' : admit q.capacity q.tasks w.task <;> simp [publish, h, h']

theorem full_retains_wake (q : ReadyQueue.State) (w : Interest) (ids : List Nat)
    (full : q.capacity ≤ q.tasks.length) :
    publish q (.ready w ids) = (.ready w ids, q) := by
  by_cases h : w.task ∈ q.tasks
  · simp [publish, h]
  · simp [publish, admit, h, Nat.not_lt.mpr full]

/-- A costed bound for the actual queued prefix. Arbitrary future arrivals
and the retirement of other tasks are permitted. -/
theorem wake_service (w : Interest) (s : Inbox) (e : Event) (well : WellFormed s)
    (owner : w.owner = s.owner) (empty : selected w s = [])
    (accepted : e.owner = s.owner ∧ s.phase e.serial = none) (wanted : e.serial ∈ w.handles)
    (q : ReadyQueue.State) (valid : ReadyQueue.invariant q)
    (fresh : w.task ∉ q.tasks) (room : q.tasks.length < q.capacity)
    (keep : Nat → Bool) (arrivals : Nat → List Nat)
    (meter : ReadyQueue.ServiceMeter Nat) (bound : Nat)
    (priced : ReadyQueue.ServiceCostBound meter bound (q.tasks.length + 1) keep arrivals
      {q with tasks := q.tasks ++ [w.task]}) :
    let next := publish q (sample (record s e) false (sample s false (.parked w)))
    next.1 = .queued w [e.serial] ∧ ∃ slots ≤ q.tasks.length + 1,
      w.task ∈ (ReadyQueue.costedServiceRun meter slots keep arrivals next.2).1.1 ∧
      (ReadyQueue.costedServiceRun meter slots keep arrivals next.2).2 ≤ slots • bound := by
  have admission : admit q.capacity q.tasks w.task = some (q.tasks ++ [w.task]) := by
    simp [admit, fresh, room, Nat.not_lt.mpr valid.2]
  have dispatch : publish q (.ready w [e.serial]) =
      (.queued w [e.serial], {q with tasks := q.tasks ++ [w.task]}) := by simp [publish, fresh, admission]
  have good : ReadyQueue.invariant {q with tasks := q.tasks ++ [w.task]} :=
    ⟨admission_preserves_unique_tasks _ _ _ _ valid.1 admission,
     admission_preserves_capacity _ _ _ _ admission⟩
  have hit := (first_arrival w s e well owner empty accepted wanted false).1
  dsimp only
  rw [hit, dispatch]
  refine ⟨rfl, ?_⟩
  simpa using ReadyQueue.queued_task_gets_bounded_cost meter bound
    {q with tasks := q.tasks ++ [w.task]} w.task keep arrivals good (by simp) (by simpa using priced)

/-- A timeout is a real race. Later evidence still belongs to the owner. -/
theorem timeout_is_observable (w : Interest) (s : Inbox) (e : Event) (well : WellFormed s)
    (owner : w.owner = s.owner) (empty : selected w s = [])
    (accepted : e.owner = s.owner ∧ s.phase e.serial = none) (wanted : e.serial ∈ w.handles) :
    sample (record s e) true (sample s true (.parked w)) ≠ sample (record s e) true (.parked w) ∧
    e ∈ pending (record s e) := by
  obtain ⟨_, now, retained, _⟩ := first_arrival w s e well owner empty accepted wanted true
  refine ⟨?_, retained⟩
  rw [now]
  simp [sample, owner, empty]

#print axioms first_arrival
#print axioms selected_unique
#print axioms remains_observable
#print axioms no_duplicate
#print axioms wake_service
#print axioms timeout_is_observable

end Mettapedia.Machines.SelectiveReadiness
