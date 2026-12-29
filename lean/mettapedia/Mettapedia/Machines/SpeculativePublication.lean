module

public import Mettapedia.Machines.ReadCertifiedQueryReuse

/-!
# Ordered publication of speculative answers

A pure observer may return a candidate or a refusal with its reason.
Both are provisional until validated in source order. The observation
can read values and absences, change its next query in response to
a lookup, and depend on a separate semantic authority.

A worker can also be interrupted or run out of resources. Such
events carry no mathematical answer. The comparison with fresh
execution fixes these events, independently of worker arrival order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SpeculativePublication

open ReadOnlyQuery
open ReadCertifiedQueryReuse.Supported

inductive Halt where
  | interrupted
  | exhausted
  | internal
  deriving DecidableEq, Repr

inductive Issue (Reason : Type) where
  | refused (why : Reason)
  | unavailable (cause : Halt)
  deriving DecidableEq, Repr

structure Job (Query : Type) where
  query : Query
  barrier : Bool := false
  stopped : Option Halt := none

structure Result (State Output Reason : Type) where
  state : State
  outputs : List Output
  fault : Option (Nat × Issue Reason)

inductive Publication where
  | ordered
  | atomic
  deriving DecidableEq, Repr

variable {State Authority Query Key Value Candidate Output Reason : Type}

abbrev Accept (State Query Candidate Output Reason : Type) :=
  State → Query → Candidate → Except (Issue Reason) (State × Output)

variable (publish : Accept State Query Candidate Output Reason)

/-- A failed publication has no successor state. No further command
is observed after the first unsuccessful item. -/
def invoke (state : State) (job : Job Query) (checked : Except Reason Candidate) :
    Except (Issue Reason) (State × Output) :=
  match job.stopped with
  | some stop => .error (.unavailable stop)
  | none =>
    match checked with
    | .error reason => .error (.refused reason)
    | .ok value => publish state job.query value

def serial (check : State → Query → Except Reason Candidate) (i : Nat)
    (s : State) : List (Job Query) → Result State Output Reason
  | [] => ⟨s,[],none⟩
  | j :: jobs =>
    match invoke publish s j (check s j.query) with
    | .error issue => ⟨s,[],some (i,issue)⟩
    | .ok (s',out) =>
      let suffix := serial check (i+1) s' jobs
      { suffix with outputs := out :: suffix.outputs }

def finish (mode : Publication) (original : State) (result : Result State Output Reason) :
    Result State Output Reason :=
  match mode, result.fault with
  | .atomic, some why => ⟨original,[],some why⟩
  | _, _ => result

variable (f : Family State Authority Query Key Value (Except Reason Candidate))

/-- The coordinator may receive old, duplicate, reordered and incomplete
work. Provenance is required for every item considered for reuse. -/
abbrev Inbox := List (Nat × Captured f)

def prepare (snapshot : State) (i : Nat) : List (Job Query) → Inbox f
  | [] => []
  | j :: jobs =>
    let later := prepare snapshot (i+1) jobs
    if j.barrier || j.stopped.isSome then later
    else (i,capture f snapshot j.query) :: later

def fresh (s : State) (q : Query) : Except Reason Candidate := (f.observe s q).answer

variable [DecidableEq Authority] [DecidableEq Query] [DecidableEq Value]

/-- Search by occurrence. The stored query, authority and all recorded
reads must still agree. The validation precedes inspecting either sign
of the answer. -/
def select (inbox : Inbox f) (i : Nat) (s : State) (j : Job Query) :
    Except Reason Candidate × Nat :=
  if j.barrier then (fresh f s j.query,1)
  else
    match inbox.lookup i with
    | none => (fresh f s j.query,1)
    | some entry => reuseCaptured f s j.query entry

theorem select_exact (inbox : Inbox f) (i : Nat) (s : State) (j : Job Query) :
    (select f inbox i s j).1 = fresh f s j.query := by
  unfold select
  split
  · rfl
  · split
    · rfl
    · exact reuseCaptured_exact _ _ _ _

/-- Process the source stream, accumulating private output in
reverse order. Worker completion order is absent from this loop. -/
def coordinate (inbox : Inbox f) (i : Nat) (s : State) (rev : List Output) :
    List (Job Query) → Result State Output Reason
  | [] => ⟨s,rev.reverse,none⟩
  | j :: jobs =>
    match invoke publish s j (select f inbox i s j).1 with
    | .error issue => ⟨s,rev.reverse,some (i,issue)⟩
    | .ok (s',out) => coordinate inbox (i+1) s' (out :: rev) jobs

theorem coordinate_exact (inbox : Inbox f) (i : Nat) (s : State) (rev : List Output)
    (jobs : List (Job Query)) :
    coordinate publish f inbox i s rev jobs =
      let result := serial publish (fresh f) i s jobs
      { result with outputs := rev.reverse ++ result.outputs } := by
  induction jobs generalizing i s rev with
  | nil => simp [coordinate,serial]
  | cons j jobs ih =>
    rw [coordinate,serial,select_exact]
    cases invoke publish s j (fresh f s j.query) with
    | error => simp
    | ok pair =>
      rcases pair with ⟨s',out⟩
      simp only [ih, List.reverse_cons,List.append_assoc,List.singleton_append]

def run (mode : Publication) (inbox : Inbox f) (s : State) (jobs : List (Job Query)) :=
  finish mode s (coordinate publish f inbox 0 s [] jobs)

/-- Equality includes the precise first failing occurrence, the
reason, the committed prefix and the output sequence. -/
theorem serial_equivalence (mode : Publication) (inbox : Inbox f) (s : State) (jobs : List (Job Query)) :
    run publish f mode inbox s jobs = finish mode s (serial publish (fresh f) 0 s jobs) := by
  simp [run,coordinate_exact]

theorem arrival_independent (mode : Publication) (first second : Inbox f) (s : State)
    (jobs : List (Job Query)) :
    run publish f mode first s jobs = run publish f mode second s jobs := by
  rw [serial_equivalence,serial_equivalence]

theorem atomic_failure (inbox : Inbox f) (s : State) (jobs : List (Job Query))
    (fault : Nat × Issue Reason)
    (failure : (serial publish (fresh f) 0 s jobs).fault = some fault) :
    run publish f .atomic inbox s jobs = ⟨s,[],some fault⟩ := by
  rw [serial_equivalence]
  unfold finish
  rw [failure]

/-- A monotone extension preserves every existing positive binding.
Only absences need to be probed again in that region. -/
def Extends (first now : Key → Option Value) :=
  ∀ k v, first k = some v → now k = some v

theorem under_extension {first now : Key → Option Value} (more : Extends first now)
    {reads : Reads Key (Option Value)} (recorded : Agrees first reads) :
    checkReads now reads = true ↔ ∀ k, (k,none) ∈ reads → now k = none := by
  rw [checkReads_iff]
  constructor
  · intro h k mem
    exact h _ mem
  · rintro negatives ⟨k, _ | v⟩ mem
    · exact negatives k mem
    · exact more k v (recorded _ mem)

namespace Examples

inductive Command where
  | define (name value : Nat)
  | read (name : Nat)
  | indirect (name : Nat)
  | restrict
  | amend (name value : Nat)
  deriving DecidableEq, Repr

inductive Problem where
  | missing (name : Nat)
  | occupied (name : Nat)
  | prohibited
  deriving DecidableEq, Repr

inductive Action where
  | write (name value : Nat)
  | answer (value : Nat)
  | restrict
  deriving DecidableEq, Repr

abbrev Memory := Bool × (Nat → Option Nat)
abbrev Request := Program Nat (Option Nat) (Except Problem Action)

def read (name : Nat) : Request :=
  .read name fun
    | none => .pure (.error (.missing name))
    | some v => .pure (.ok (.answer v))

def query (allowed : Bool) : Command → Request
  | .define name v => .read name fun
    | none => .pure (.ok (.write name v))
    | some _ => .pure (.error (.occupied name))
  | .read name => if allowed then read name else .pure (.error .prohibited)
  | .indirect name => .read name fun
    | none => .pure (.error (.missing name))
    | some k => if allowed then read k else .pure (.error .prohibited)
  | .restrict => .pure (.ok .restrict)
  | .amend name v => .pure (.ok (.write name v))

def install : Accept Memory Command Action Nat Problem := fun s _ action =>
  match action with
  | .answer v => .ok (s,v)
  | .write k v => .ok ((s.1,Function.update s.2 k (some v)),v)
  | .restrict => .ok ((false,s.2),0)

def blank : Memory := (true,fun _ => none)
def initial : Memory := (true, fun k => if k = 1 then some 2 else none)

def view := ReadCertifiedQueryReuse.programObserver query

def use (s : Memory) (jobs : List (Job Command)) (mode : Publication := .ordered) :=
  run install view mode (prepare view s 0 jobs).reverse s jobs

def linked : List (Job Command) := [{query := .define 2 17}, {query := .indirect 1}]

/-- At the frozen snapshot the nested lookup refuses. Returning that
refusal before validating reads would lose the second answer. -/
theorem stale_refusal :
    fresh view initial (.indirect 1) = .error (.missing 2) ∧
    (use initial linked).fault = none ∧ (use initial linked).outputs = [17,17] := by
  exact ⟨rfl, by decide +kernel⟩

theorem refusal_reason_changes :
    fresh view blank (.indirect 1) = .error (.missing 1) ∧
    (use blank [{query := .define 1 2},{query := .indirect 1}]).fault =
      some (1,.refused (.missing 2)) := by
  exact ⟨rfl, by decide +kernel⟩

def duplicate : List (Job Command) := [{query := .define 2 17},{query := .define 2 22}]

theorem stale_success :
    fresh view initial (.define 2 22) = .ok (.write 2 22) ∧
    (use initial duplicate).fault = some (1,.refused (.occupied 2)) ∧
    (use initial duplicate).outputs = [17] ∧ (use initial duplicate).state.2 2 = some 17 ∧
    (use initial duplicate .atomic).outputs = [] ∧ (use initial duplicate .atomic).state.2 2 = none := by
  exact ⟨rfl, by decide +kernel⟩

theorem permission_change :
    (use initial [{query := .restrict,barrier := true},{query := .read 1}]).fault =
      some (1,.refused .prohibited) := by decide +kernel

theorem positive_change :
    (use initial [{query := .amend 1 13,barrier := true},{query := .read 1}]).outputs = [13,13] ∧
    ¬ Extends initial.2 (Function.update initial.2 1 (some 13)) := by
  refine ⟨by decide +kernel,fun more => ?_⟩
  have wrong := more 1 2 rfl
  simp at wrong

theorem interruption_is_not_a_refusal :
    (use blank [{query := .define 1 3},{query := .read 7,stopped := some .interrupted},
      {query := .read 8}]).fault = some (1,.unavailable .interrupted) ∧
    (use blank [{query := .read 7},{query := .read 8,stopped := some .exhausted}]).fault =
      some (0,.refused (.missing 7)) := by decide +kernel

end Examples

end Mettapedia.Machines.SpeculativePublication
