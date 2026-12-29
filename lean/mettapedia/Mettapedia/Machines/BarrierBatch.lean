module

public import Mettapedia.Machines.SpeculativePublication

/-!
# Parallel questions separated by ordered changes

A session may remember terms, indexes and other private state. A read
may change that state, but must preserve a visible projection. Both
the answer (including its order and diagnostics) and the next visible
effect must depend only on this projection. A set of valid answers
alone does not determine the sequence a user observes.

Compare a single session processing commands with a coordinator which
only applies changes. Each change is also applied to a private replica.
Between changes, partitions of the questions run on independent copies
of this replica. A partition can contain repeated questions and can
run in any order. Replies are matched by occurrence, not by question.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.BarrierBatch

open SpeculativePublication

abbrev Answer (Output Reason : Type) := Except (Issue Reason) Output

structure Session (Worker View Query Change Output Reason : Type) where
  view : Worker → View
  ask : Worker → Query → Worker × Answer Output Reason
  apply : Worker → Change → Answer (Worker × Output) Reason

variable {W V Q C O R : Type} (m : Session W V Q C O R)

/-- Congruence is only about one operation. In particular no equality
between the private states of two workers is required. -/
structure LocalLaws : Prop where
  stable : ∀ w q, m.view (m.ask w q).1 = m.view w
  observable : ∀ {w z}, m.view w = m.view z → ∀ q, (m.ask w q).2 = (m.ask z q).2
  failure : ∀ {w z}, m.view w = m.view z → ∀ c e, m.apply w c = .error e →
    m.apply z c = .error e
  transfer : ∀ {w z}, m.view w = m.view z → ∀ c v o, m.apply w c = .ok (v, o) →
    ∃ v', m.apply z c = .ok (v', o) ∧ m.view v = m.view v'

/-- The order on the left describes allocation and completion order.
The right gives the source position of every question, including duplicates. -/
structure Wave (Query : Type) where
  questions : List Query
  parts : List (List (Query × Nat))
  covers : parts.flatten.Perm questions.zipIdx

inductive Segment (Query Change : Type) where
  | reads (wave : Wave Query)
  | change (c : Change)

def stream : List (Segment Q C) → List (Q ⊕ C)
  | [] => []
  | .reads wave :: more => wave.questions.map Sum.inl ++ stream more
  | .change c :: more => .inr c :: stream more

abbrev Slots (Output Reason : Type) := List (Nat × Answer Output Reason)

/-- A single worker keeps the private updates made by earlier questions. -/
def part (worker : W) : List (Q × Nat) → Slots O R
  | [] => []
  | (q, i) :: more =>
    let (next, answer) := m.ask worker q
    (i, answer) :: part next more

def collect (worker : W) (wave : Wave Q) : Slots O R :=
  wave.parts.flatMap (part m worker)

def atPosition (slots : Slots O R) (i : Nat) : Answer O R :=
  (slots.lookup i).getD (.error (.unavailable .internal))

def ordered (worker : W) (wave : Wave Q) : List (Answer O R) :=
  let slots := collect m worker wave
  wave.questions.zipIdx.map fun entry => atPosition slots entry.2

variable {m}

theorem part_exact (valid : LocalLaws m) {worker start : W} (same : m.view worker = m.view start)
    (qs : List (Q × Nat)) :
    part m worker qs = qs.map (fun entry => (entry.2, (m.ask start entry.1).2)) := by
  induction qs generalizing worker with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨q, i⟩ := entry
    simp only [part, List.map_cons]
    rw [valid.observable same q, ih ((valid.stable worker q).trans same)]

theorem collect_perm (valid : LocalLaws m) {worker start : W} (same : m.view worker = m.view start)
    (wave : Wave Q) :
    (collect m worker wave).Perm
      (wave.questions.zipIdx.map fun entry => (entry.2, (m.ask start entry.1).2)) := by
  have eq := funext (part_exact valid same)
  rw [collect, eq, List.flatMap_def, ← List.map_flatten]
  exact wave.covers.map _

private theorem slot {qs : List Q} {q : Q} {i : Nat} {xs : Slots O R}
    (f : Q → Answer O R)
    (complete : xs.Perm (qs.zipIdx.map fun entry => (entry.2, f entry.1)))
    (member : (q, i) ∈ qs.zipIdx) : atPosition xs i = f q := by
  have present : (i, f q) ∈ xs :=
    complete.mem_iff.mpr (List.mem_map.mpr ⟨(q,i), member, rfl⟩)
  unfold atPosition
  cases h : xs.lookup i with
  | none => exact absurd (List.lookup_eq_none_iff.mp h (i,f q) present) (by simp)
  | some a =>
    obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp h
    have mem : (i, a) ∈ xs := by rw [eq]; simp
    obtain ⟨⟨q', j⟩, h', e⟩ := List.mem_map.mp (complete.mem_iff.mp mem)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have a1 : qs[j]? = some q' := List.mem_zipIdx_iff_getElem?.mp h'
    have a2 : qs[j]? = some q := List.mem_zipIdx_iff_getElem?.mp member
    have matchq := a1.symm.trans a2
    exact congrArg f (Option.some.inj matchq)

theorem ordered_exact (valid : LocalLaws m) {worker start : W} (same : m.view worker = m.view start)
    (wave : Wave Q) :
    ordered m worker wave = wave.questions.map (fun q => (m.ask start q).2) := by
  have e : wave.questions.zipIdx.map Prod.fst = wave.questions := by simp
  unfold ordered
  dsimp only
  conv => rhs; rw [← e, List.map_map]
  apply List.map_congr_left
  rintro ⟨q, i⟩ h
  exact slot (fun u => (m.ask start u).2) (collect_perm valid same wave) h

variable (m)

def prepend (o : O) (rest : Result V O R) : Result V O R :=
  { rest with outputs := o :: rest.outputs }

def serial (i : Nat) (w : W) : List (Q ⊕ C) → Result V O R
  | [] => ⟨m.view w, [], none⟩
  | .inl q :: more =>
    match m.ask w q with
    | (_, .error issue) => ⟨m.view w, [], some (i, issue)⟩
    | (next, .ok out) => prepend out (serial (i+1) next more)
  | .inr c :: more =>
    match m.apply w c with
    | .error issue => ⟨m.view w, [], some (i, issue)⟩
    | .ok (next, out) => prepend out (serial (i+1) next more)

/-- A later failure must not mask an earlier failure. No result or
output from a position strictly after the first failure is visible. -/
def drain (view : V) (resume : Nat → Result V O R) (i : Nat) :
    List (Answer O R) → Result V O R
  | [] => resume i
  | .error issue :: _ => ⟨view, [], some (i, issue)⟩
  | .ok out :: more => prepend out (drain view resume (i+1) more)

/-- Only the coordinator publishes a change. Replicas repeat successful
changes in order, and a replica failure cannot license the next batch. -/
def parallel (i : Nat) (master replica : W) : List (Segment Q C) → Result V O R
  | [] => ⟨m.view master, [], none⟩
  | .reads wave :: more =>
    drain (m.view master) (fun j => parallel j master replica more) i
      (ordered m replica wave)
  | .change c :: more =>
    match m.apply master c with
    | .error issue => ⟨m.view master, [], some (i, issue)⟩
    | .ok (next, out) =>
      match m.apply replica c with
      | .error _ => ⟨m.view master, [], some (i, .unavailable .internal)⟩
      | .ok (worker, _) => prepend out (parallel (i+1) next worker more)

variable {m}

theorem drain_exact (valid : LocalLaws m) {start : W} {resume : Nat → Result V O R}
    {rest : List (Q ⊕ C)}
    (suffix : ∀ (j : Nat) (w : W), m.view w = m.view start → resume j = serial m j w rest)
    (i : Nat) (w : W) (same : m.view w = m.view start) (queries : List Q) :
    drain (m.view start) resume i (queries.map fun q => (m.ask start q).2) =
      serial m i w (queries.map Sum.inl ++ rest) := by
  induction queries generalizing i w with
  | nil => exact suffix i w same
  | cons q qs ih =>
    rw [List.map_cons, ← valid.observable same q, List.map_cons, List.cons_append, serial]
    have unchanged := (valid.stable w q).trans same
    cases h : m.ask w q with
    | mk next answer =>
      rw [h] at unchanged
      cases answer with
      | error issue => simp [drain, same]
      | ok out => exact congrArg (prepend out) (ih (i+1) next unchanged)

theorem parallel_exact (valid : LocalLaws m) (i : Nat) {master replica direct : W}
    (copy : m.view replica = m.view master) (visible : m.view direct = m.view master)
    (plan : List (Segment Q C)) :
    parallel m i master replica plan = serial m i direct (stream plan) := by
  induction plan generalizing i master replica direct with
  | nil => simp [parallel, serial, stream, visible]
  | cons command more ih =>
    cases command with
    | reads wave =>
      rw [stream, parallel, ordered_exact valid copy]
      exact drain_exact valid (fun j _ h => ih j copy h) i direct visible wave.questions
    | change c =>
      rw [stream, parallel, serial]
      cases ha : m.apply master c with
      | error issue =>
        rw [valid.failure visible.symm c issue ha, visible]
      | ok pair =>
        obtain ⟨next, out⟩ := pair
        obtain ⟨worker, hw, same⟩ := valid.transfer copy.symm c _ _ ha
        obtain ⟨linear, hl, view⟩ := valid.transfer visible.symm c _ _ ha
        simp only [hw, hl]
        exact congrArg (prepend out) (ih (i+1) same.symm view.symm)


/-- Changing the placement of read batches or the partition of each one
can affect cost. It preserves the ordered prefix, final visible state
and first failing occurrence, even if the jobs repeat. -/
theorem regroup (valid : LocalLaws m) (mode : Publication) (initial : W)
    (a b : List (Segment Q C)) (same : stream a = stream b) :
    finish mode (m.view initial) (parallel m 0 initial initial a) =
      finish mode (m.view initial) (parallel m 0 initial initial b) := by
  have ea := parallel_exact valid 0 (master := initial) (replica := initial)
    (direct := initial) rfl rfl a
  have eb := parallel_exact valid 0 (master := initial) (replica := initial)
    (direct := initial) rfl rfl b
  rw [ea, eb, same]

namespace Examples

/-- A private counter counts questions. Two commands can return identical
answers, refuse, or exhaust their allowance independently of that counter. -/
def choices (state : Bool) (question : Nat) : Answer (List Bool) Nat :=
  match question with
  | 0 => .error (.unavailable .exhausted)
  | 1 => .error (.refused 1)
  | _ => .ok [state, !state]

def service : Session (Bool × Nat) Bool Nat Bool (List Bool) Nat where
  view := Prod.fst
  ask w q := ((w.1, w.2 + 1), choices w.1 q)
  apply w change := if change == w.1 then .error (.refused 2)
    else .ok ((change, w.2), [change])

theorem valid : LocalLaws service where
  stable _ _ := rfl
  observable h _ := by simp only [service] at h ⊢; rw [h]
  failure h _ _ e := by
    simp only [service] at h e ⊢
    rw [← h]
    split <;> split at e <;> first | exact e | contradiction
  transfer := by
    intro w z same change v o step
    simp only [service] at same step ⊢
    rw [← same]
    split at step
    · contradiction
    · rename_i h
      rw [ite_eq_right h]
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj step)
      exact ⟨_,rfl,rfl⟩

def twice : Wave Nat where
  questions := [2,2]
  parts := [[(2,1)],[(2,0)]]
  covers := List.Perm.swap _ _ []

def failing : Wave Nat where
  questions := [1,0]
  parts := [[(0,1),(1,0)]]
  covers := List.Perm.swap _ _ []

def mixed : List (Segment Nat Bool) :=
  [.reads twice, .change true, .reads twice, .reads failing, .change false]

theorem ordered_answers :
    (parallel service 0 (false,0) (false,13) mixed).outputs =
      [[false,true],[false,true],[true],[true,false],[true,false]] ∧
    (parallel service 0 (false,0) (false,13) mixed).fault = some (5, .refused 1) := by
  decide

theorem omitted_change :
    (parallel service 0 (true,0) (false,0) [.reads twice]).outputs ≠
      (serial service 0 (true,0) (stream [.reads twice])).outputs := by
  decide

/-- A private ordering can preserve the set of answers and still be
observable when two identical questions share a session. -/
def unstable : Session (Bool × Nat) Bool Nat Bool (List Bool) Nat :=
  { service with ask := fun w _ =>
      ((w.1, w.2 + 1), .ok (if w.2 = 0 then [false,true] else [true,false])) }

theorem sets_agree (p : Bool) : p ∈ [true,false] ↔ p ∈ [false,true] := by
  cases p <;> decide

theorem order_matters :
    (parallel unstable 0 (false,0) (false,0) [.reads twice]).outputs ≠
      (serial unstable 0 (false,0) (stream [.reads twice])).outputs := by
  decide

theorem order_is_observable : ¬LocalLaws unstable := by
  intro h
  have eq := parallel_exact h 0 (master := (false,0)) (replica := (false,0))
    (direct := (false,0)) rfl rfl [.reads twice]
  exact order_matters (congrArg (·.outputs) eq)

end Examples

end Mettapedia.Machines.BarrierBatch
