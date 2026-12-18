module

public import Mettapedia.Machines.Specialization.ObservedPrefix
public import Mettapedia.Machines.ReadOnlyQuery
public import Mettapedia.Machines.Specialization.FreshResultReuse

/-!
# Reusing a path actually executed by a machine

A transition reads a finite, adaptive part of the world to decide whether
to compute locally or cross an observable boundary. The decision can depend
on a computed head. A successful old invocation alone says nothing about
its reusability. The recorder distinguishes even an effect whose returned
state happens to agree with the state produced by a pure transition.

A path is indexed by the same entry state (including captures and demand)
and the same transition program. Only local states belong in the saved
prefix. Live resources, external calls, publication and observation of an
individual step belong at a boundary. The receipt is a development model.
Implementations may check a sufficient summary of its reads.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.Specialization.RecordedReuse

open MachineCore.ObservedPrefix (Recorded Cursor)
open ReadOnlyQuery (Program Reads run checkReads checkReads_iff run_eq_of_agrees)

variable {Key Value State Input Effect : Type}

structure Driver (Key Value State Input Effect : Type) where
  enter : Input → State
  decideStep : State → Program Key Value (Option State ⊕ Effect)
  perform : (Key → Value) → State → Effect → Option State

variable (d : Driver Key Value State Input Effect)

abbrev machine (world : Key → Value) : MachineCore Input where
  State := State
  load := d.enter
  step s :=
    match (run world (d.decideStep s)).answer with
    | .inl next => next
    | .inr action => d.perform world s action

/-- Each observation in the existing prefix recorder represents one
transition. An absent read list marks an action which must run again. -/
def note (world : Key → Value) (s : State) : Option (Option (Reads Key Value)) :=
  let step := run world (d.decideStep s)
  some (match step.answer with
        | .inl _ => some step.reads
        | .inr _ => none)

def permits [DecidableEq Value] (world : Key → Value) : Option (Reads Key Value) → Bool
  | none => false
  | some reads => checkReads world reads

variable [DecidableEq Value] (old now : Key → Value)

theorem one_step (s : State) (ok : (note d old s).toList.all (permits now) = true) :
    (machine d now).step s = (machine d old).step s := by
  cases h : (run old (d.decideStep s)).answer with
  | inl next =>
    have valid : checkReads now (run old (d.decideStep s)).reads = true := by
      simpa [note, h, permits] using ok
    have same := run_eq_of_agrees old now (d.decideStep s) ((checkReads_iff ..).mp valid)
    simp [machine, same, h]
  | inr action => simp [note, h, permits] at ok

/-- Transfer a recorded path between machines when each logged event
licenses the corresponding edge. One entry per step fixes the debit. -/
theorem transfer {T U E : Type} (src : MachineCore T) (dst : MachineCore U)
    (log : src.State → Option E) (test : E → Bool) (image : src.State → dst.State)
    (paid : ∀ s, (log s).toList.length = 1)
    (edge : ∀ s t, (log s).toList.all test = true →
      src.step s = some t → dst.step (image s) = some (image t))
    {entry reached : src.State} {events : List E}
    (record : Recorded src log entry reached events) (ok : events.all test = true) :
    dst.runSlice events.length (image entry) = (image reached, events.length) := by
  induction record with
  | entry => rfl
  | @advanced before after events earlier fired ih =>
    rw [List.all_append, Bool.and_eq_true] at ok
    have replay := edge before after ok.1 fired
    rw [List.length_append, paid, Nat.add_comm 1, MachineCore.runSlice_add, ih ok.2]
    simp [MachineCore.runSlice, replay]

theorem path {entry reached : State} {events : List (Option (Reads Key Value))}
    (record : Recorded (machine d old) (note d old) entry reached events)
    (ok : events.all (permits now) = true) :
    (machine d now).runSlice events.length entry = (reached, events.length) := by
  apply transfer (machine d old) (machine d now) (note d old) (permits now)
    (fun s => s) _ _ record ok
  · intro s
    simp [note]
  · intro s t allowed fired
    exact (one_step d old now s allowed).trans fired

/-- A hit resumes before the next operation, which may be an effect. A
short budget or a failed check leaves the original machine in control. -/
def serve (entry reached : State) (events : List (Option (Reads Key Value))) (fuel : Nat) :
    State × Nat :=
  if events.length ≤ fuel ∧ events.all (permits now) then
    let tail := (machine d now).runSlice (fuel - events.length) reached
    (tail.1, events.length + tail.2)
  else (machine d now).runSlice fuel entry

theorem exact_debit {entry reached : State} {events : List (Option (Reads Key Value))}
    (record : Recorded (machine d old) (note d old) entry reached events) (fuel : Nat) :
    serve d now entry reached events fuel = (machine d now).runSlice fuel entry := by
  unfold serve
  split
  · rename_i h
    have eq := (machine d now).runSlice_add events.length (fuel - events.length) entry
    rw [Nat.add_sub_of_le h.1, path d old now record h.2] at eq
    exact eq.symm
  · rfl

theorem after_observation (x : Input) (observed fuel : Nat) :
    let cursor : Cursor (machine d old) (note d old) (d.enter x) :=
      MachineCore.ObservedPrefix.initial
    let saved := cursor.run observed
    serve d now (d.enter x) saved.state saved.events fuel =
      (machine d now).runSlice fuel (d.enter x) := by
  intro cursor saved
  exact exact_debit d old now saved.reached fuel

/-- If the complete ledger fits an implementation's read summary, any
stronger validation is safe. A refusal still runs the source. -/
theorem conservative {entry reached : State} {events : List (Option (Reads Key Value))}
    (record : Recorded (machine d old) (note d old) entry reached events)
    (validate : (Key → Value) → Bool)
    (adequate : ∀ world, validate world = true → ∀ e ∈ events, permits world e = true)
    (fuel : Nat) :
    (if events.length ≤ fuel ∧ validate now then
       let tail := (machine d now).runSlice (fuel - events.length) reached
       (tail.1, events.length + tail.2)
     else (machine d now).runSlice fuel entry) =
    (machine d now).runSlice fuel entry := by
  split
  · rename_i h
    have valid := List.all_eq_true.mpr (adequate now h.2)
    have eq := (machine d now).runSlice_add events.length (fuel - events.length) entry
    rw [Nat.add_sub_of_le h.1, path d old now record valid] at eq
    exact eq.symm
  · rfl

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.SubstitutionAlgebra (Subst subst)
open Mettapedia.Languages.MeTTa.PeTTa.LibTransformStep (rename)
open Mettapedia.Languages.MeTTa.PeTTa.ActivationReadsThroughFrame (readThrough)

/-- A cut exposing local templates can deliver them directly to a new
activation. The continuation also sees the residual and remaining credit.
It is responsible for any operation beyond the cut. -/
theorem deliver_fresh {Answer : Type} {entry reached : State}
    {events : List (Option (Reads Key Value))}
    (record : Recorded (machine d old) (note d old) entry reached events)
    (ok : events.all (permits now) = true) (fuel : Nat) (room : events.length ≤ fuel)
    (templates : State → List Atom) (ρ : Subst) (activation : Nat)
    (resume : State → List Atom → Nat → Answer) :
    resume reached ((templates reached).map (readThrough ρ activation)) (fuel - events.length) =
      let result := (machine d now).runSlice (min events.length fuel) entry
      resume result.1 (((templates result.1).map (rename activation)).map (subst ρ))
        (fuel - result.2) := by
  rw [min_eq_left room, path d old now record ok, FreshResultReuse.materialize]

/-! ## Compressing the log to a set of clock coordinates

The debit is stored separately from this set. Repeated reads of one
coordinate still consumed separate source steps.
-/

open Mettapedia.GSLT.Dynamics.CacheCoherence (Notifies execute)

variable [DecidableEq Key]

def coordinates (events : List (Option (Reads Key Value))) : Option (List Key) :=
  if events.all Option.isSome then
    some ((events.flatMap fun e => (e.getD []).map Prod.fst).dedup)
  else none

/-- Only the coordinates selected by the actual path need notification.
An effect prevents issuing a coordinate set, even if it reads nothing. -/
theorem after_edits {World Edit : Type}
    {publish : World → Edit → World} {inv : World → Prop}
    {clock : World → Key → Nat} {read : World → Key → Value}
    (law : Notifies publish inv clock read) {origin : World} (start : inv origin)
    (changes : List Edit) {entry reached : State} {events : List (Option (Reads Key Value))}
    (record : Recorded (machine d (read origin)) (note d (read origin)) entry reached events)
    {keys : List Key} (issued : coordinates events = some keys)
    (fresh : ∀ k ∈ keys, clock (execute publish origin changes) k = clock origin k) :
    (machine d (read (execute publish origin changes))).runSlice events.length entry =
      (reached, events.length) := by
  apply path d (read origin) _ record
  unfold coordinates at issued
  split at issued
  · rename_i allLocal
    cases issued
    apply List.all_eq_true.mpr
    intro e he
    cases e with
    | none => exact absurd (List.all_eq_true.mp allLocal _ he) (by simp)
    | some reads =>
      obtain ⟨s, _, _, _, logged, _⟩ := record.event_of_edge he
      have actual : reads = (run (read origin) (d.decideStep s)).reads := by
        unfold note at logged
        dsimp only at logged
        split at logged <;> simp_all only [Option.some.injEq, reduceCtorEq]
      subst reads
      apply (checkReads_iff ..).mpr
      intro r hr
      have belongs : r.1 ∈ (events.flatMap fun e => (e.getD []).map Prod.fst).dedup := by
        rw [List.mem_dedup]
        apply List.mem_flatMap.mpr
        refine ⟨_, he, ?_⟩
        exact List.mem_map.mpr ⟨r, hr, rfl⟩
      exact (law.observe_execute_of_counter_eq start changes r.1 (fresh r.1 belongs)).trans
        (ReadOnlyQuery.run_agrees (read origin) (d.decideStep s) r hr)
  · contradiction

theorem repeated_reads :
    coordinates [some [(1, false)], some [], some [(1, false)]] = some [1] ∧
    coordinates [some [(1, false)], none, some [(1, false)]] = none := by decide

inductive Phase where
  | lookup
  | dispatch
  | publish
  | done
  deriving DecidableEq

/-- At first the computed head is data. After registration the same
source enters an observable operation, even with the same final phase. -/
def exampleDriver : Driver Bool Bool (Phase × Nat) Nat Bool where
  enter history := (.lookup, history)
  decideStep s :=
    match s.1 with
    | .lookup => .pure (.inl (some (.dispatch, s.2)))
    | .dispatch => .read false fun callable =>
        .pure (if callable then .inr true else .inl (some (.publish, s.2)))
    | .publish => .pure (.inr false)
    | .done => .pure (.inl none)
  perform _ s action :=
    if action then some (.publish, s.2 + 1) else some (.done, s.2 + 1)

def capture (world : Bool → Bool) (n : Nat) :=
  let cursor : Cursor (machine exampleDriver world) (note exampleDriver world) (.lookup, 7) :=
    MachineCore.ObservedPrefix.initial
  cursor.run n

theorem live_future :
    let before := fun _ : Bool => false
    let saved := capture before 2
    saved.events.all (permits id) = true ∧
    serve exampleDriver id (.lookup, 7) saved.state saved.events 3 = ((.done, 8), 3) ∧
    serve exampleDriver id (.lookup, 7) saved.state saved.events 1 = ((.dispatch, 7), 1) := by
  decide

theorem new_callable :
    let saved := capture (fun _ => false) 2
    let now := fun _ : Bool => true
    saved.events.all (permits now) = false ∧
    serve exampleDriver now (.lookup, 7) saved.state saved.events 3 = ((.done, 9), 3) ∧
    (machine exampleDriver now).runSlice 1 saved.state = ((.done, 8), 1) := by
  decide

theorem publication_blocks_reuse :
    let saved := capture id 3
    saved.events.all (permits id) = false := by decide

end Mettapedia.Machines.Specialization.RecordedReuse
