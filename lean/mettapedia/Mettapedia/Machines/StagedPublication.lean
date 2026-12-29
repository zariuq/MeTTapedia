module

public import Mettapedia.Machines.FrozenPublication

/-!
# Parallel checks of simultaneous declarations with staged visibility

A single job can introduce many bindings. During the check it can see some
of its own bindings first, then all of them. A later check sees the entire
block. A failing block publishes nothing, including any bindings that were
visible to its own later stages.

The serial interpreter builds a private store as the job proceeds. A worker
instead gets a frozen index of all proposed entries, a cursor and a width.
A lookup sees exactly the entries preceding the cursor. Advancing the cursor
requires the actual key, value and position. Finishing requires exhausting
the assigned width. The order and width of entries in a job are predictions.
They are independent of the program and can be wrong.

The coordinator validates each result in source order. A missed prediction
or an unavailable worker result sends the suffix back through the ordinary
interpreter. Cancellation, refusal and publication of private data remain
the coordinator's responsibility.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.StagedPublication

open SpeculativePublication
open FrozenPublication (Store Table Binding Memory Authorize At view Tracks)

variable {Key Value Answer Reason Query Private Output : Type}

/-- An adaptive block can read, reject, finish, or expose a checked entry
to the remainder of its computation. -/
inductive Block (Key Value Answer Reason : Type) where
  | done (answer : Answer)
  | refuse (why : Reason)
  | read (key : Key) (resume : Option Value → Block Key Value Answer Reason)
  | emit (key : Key) (value : Value) (more : Block Key Value Answer Reason)

abbrev Row (Key Value : Type) := Key × Value

def binding : Binding (Row Key Value) Key Value := ⟨Prod.fst, Prod.snd⟩

namespace Block

variable [DecidableEq Key]

/-- The state before a refusal is private, even if the block has
already used some definitions of its own. -/
def run (store : Store Key Value) : Block Key Value Answer Reason →
    Except Reason (Store Key Value × Answer)
  | .done a => .ok (store, a)
  | .refuse r => .error r
  | .read k next => run store (next (store k))
  | .emit k v rest => run (Function.update store k (some v)) rest

variable [DecidableEq Value]

/-- The worker never writes to the index. Only an agreed emission
advances its local boundary. A refusal requires ordinary replay. -/
def preview (old : Store Key Value) (t : Table Key Value) (i left : Nat) :
    Block Key Value Answer Reason → Option Answer
  | .done a => if left = 0 then some a else none
  | .refuse _ => none
  | .read k next => preview old t i left (next (view old t i k))
  | .emit k v rest =>
    if 0 < left ∧ t k = some (i,v) then preview old t (i+1) (left-1) rest else none

/-- The order of visible writes in an ordinary successful computation.
This relation records only the bindings made visible to later stages. -/
inductive Issues : Store Key Value → Block Key Value Answer Reason →
    List (Row Key Value) → Answer → Prop where
  | done {state a} : Issues state (.done a) [] a
  | read {state k resume rows a} :
      Issues state (resume (state k)) rows a → Issues state (.read k resume) rows a
  | emit {state k v rest rows a} :
      Issues (Function.update state k (some v)) rest rows a →
      Issues state (.emit k v rest) ((k, v) :: rows) a

/-- An accepted prediction determines the answer and the entire sequence
of actual installations, down to every key, position and value. -/
theorem preview_iff (old : Store Key Value) (t : Table Key Value)
    (program : Block Key Value Answer Reason) {a : Answer} {i : Nat}
    {rows : List (Job (Row Key Value))} (assigned : Tracks binding t i rows) :
    preview old t i rows.length program = some a ↔
      Issues (view old t i) program (rows.map Job.query) a := by
  induction program generalizing i rows with
  | done result =>
    cases rows with
    | nil =>
      simp only [preview, List.length_nil, ite_true, Option.some.injEq, List.map_nil]
      exact ⟨by rintro rfl; exact .done, by intro issu; cases issu; rfl⟩
    | cons row later =>
      constructor
      · simp [preview]
      · intro issu; cases issu
  | refuse =>
    constructor
    · simp [preview]
    · intro issu; cases issu
  | read k resume ih =>
    rw [preview, ih _ assigned]
    exact ⟨.read, fun h => by cases h; assumption⟩
  | emit key value rest ih =>
    cases assigned with
    | nil =>
      constructor
      · simp [preview]
      · intro issu; cases issu
    | @cons i row more atRow later =>
      constructor
      · intro hit
        rw [preview] at hit
        split at hit
        · rename_i good
          have same := atRow.only key value good.2
          subst key
          have val := (Prod.mk.inj (Option.some.inj (atRow.hit.symm.trans good.2))).2
          subst value
          simp only [List.length_cons, Nat.add_sub_cancel] at hit
          have issued := (ih later).mp hit
          rw [FrozenPublication.advance binding old row.query atRow] at issued
          exact .emit issued
        · contradiction
      · intro issu
        have pair : row.query = (key, value) := by
          generalize eq : (row :: more).map Job.query = seq at issu
          cases issu
          exact (List.cons.inj eq).1
        have hit : t key = some (i, value) := by
          have current := atRow.hit
          rw [pair] at current
          exact current
        simp only [preview, List.length_cons, Nat.zero_lt_succ, hit, and_self, ite_true,
          Nat.add_sub_cancel, ih later, FrozenPublication.advance binding old row.query atRow]
        simp only [List.map_cons, pair] at issu
        rw [pair]
        cases issu
        assumption

/-- Success agrees with serial checking at the end of the actual block. -/
theorem preview_sound (old : Store Key Value) (t : Table Key Value)
    (program : Block Key Value Answer Reason) {a : Answer} {i : Nat}
    {rows : List (Job (Row Key Value))} (assigned : Tracks binding t i rows)
    (hit : preview old t i rows.length program = some a) :
    run (view old t i) program = .ok (view old t (i + rows.length), a) := by
  have issued := (preview_iff old t program assigned).mp hit
  clear hit
  induction program generalizing i rows with
  | done =>
    cases rows <;> cases issued
    rfl
  | refuse => cases issued
  | read key next ih =>
    cases issued with
    | read inner => exact ih _ assigned inner
  | emit key value rest ih =>
    cases assigned with
    | nil => cases issued
    | @cons i row more atRow later =>
      obtain ⟨⟨k,v⟩, _⟩ := row
      simp only [List.map_cons] at issued
      cases issued with
      | emit inner =>
        have step := FrozenPublication.advance binding old (key, value) atRow
        rw [run, List.length_cons, show i + (more.length + 1) = i + 1 + more.length by omega]
        change view old t (i+1) = Function.update (view old t i) key (some value) at step
        rw [← step] at inner ⊢
        exact ih later inner

end Block

/-! ## Groups of unequal width -/

abbrev Predictions (Query Key Value : Type) := Query → List (Row Key Value)

abbrev Plans (Query Key Value Answer Reason : Type) :=
  Query → Block Key Value Answer Reason

variable (proposed : Predictions Query Key Value)

def entries (j : Job Query) : List (Job (Row Key Value)) :=
  (proposed j.query).map (fun r => {query := r})

def rows (jobs : List (Job Query)) := jobs.flatMap (entries proposed)

theorem split_prefix {i : Nat} {t : Table Key Value}
    {xs ys : List (Job (Row Key Value))}
    (allRows : Tracks binding t i (xs ++ ys)) :
    Tracks binding t i xs ∧ Tracks binding t (i + xs.length) ys := by
  induction xs generalizing i with
  | nil => exact ⟨.nil _, allRows⟩
  | cons j xs ih =>
    cases allRows with
    | cons slot later =>
      obtain ⟨first, last⟩ := ih later
      rw [List.length_cons, show i + (xs.length + 1) = i + 1 + xs.length by omega]
      exact ⟨.cons slot first, last⟩

section
variable [DecidableEq Key] [DecidableEq Value]
variable (program : Plans Query Key Value Answer Reason)
  (auth : Authorize Key Value Query Private Answer Output Reason)

/-- Only ordered publication may change the private component. -/
def publish : Accept (Memory Key Value Private) Query (Store Key Value × Answer) Output Reason :=
  fun state q candidate =>
    match auth state q candidate.2 with
    | .error issue => .error issue
    | .ok (priv, out) => .ok ((candidate.1, priv), out)

def localCheck (s : Memory Key Value Private) (q : Query) :=
  (program q).run s.1

abbrev sequential := serial (publish auth) (localCheck program)

/-- A worker has no access to the other workers or private coordinator
state. Work can be omitted at any job index. The job number and the
position in the binding table advance at different rates. -/
def work (enabled : Nat → Bool) (old : Store Key Value) (t : Table Key Value)
    (job cursor : Nat) : List (Job Query) → List (Option Answer)
  | [] => []
  | j :: jobs =>
    let width := (entries proposed j).length
    let answer := if enabled job then (program j.query).preview old t cursor width else none
    answer :: work enabled old t (job + 1) (cursor + width) jobs

omit [DecidableEq Key] [DecidableEq Value] in
theorem published {s s' : Memory Key Value Private} {j : Job Query}
    {out : Output} {candidate : Store Key Value × Answer}
    (ok : invoke (publish auth) s j (.ok candidate) = .ok (s', out)) :
    s'.1 = candidate.1 := by
  unfold invoke publish at ok
  simp only at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  cases ok
  rfl

/-- A missing prediction sends the current job and all later jobs through
the ordinary interpreter, from the last successfully committed block.
An issue during publication stops the batch at the offending job. -/
def commit (old : Store Key Value) (t : Table Key Value)
    (job cursor : Nat) (s : Memory Key Value Private) :
    List (Job Query) → List (Option Answer) → Result (Memory Key Value Private) Output Reason
  | [], _ => ⟨s, [], none⟩
  | j :: jobs, some a :: rest =>
    let after := cursor + (entries proposed j).length
    match invoke (publish auth) s j (.ok (view old t after, a)) with
    | .error why => ⟨s, [], some (job, why)⟩
    | .ok (state, out) =>
      let remaining := commit old t (job + 1) after state jobs rest
      { remaining with outputs := out :: remaining.outputs }
  | jobs, _ => sequential program auth job s jobs

theorem commit_exact (enabled : Nat → Bool) (old : Store Key Value) (t : Table Key Value)
    (jobs : List (Job Query)) (job cursor : Nat) (s : Memory Key Value Private)
    (assigned : Tracks binding t cursor (rows proposed jobs)) (start : s.1 = view old t cursor) :
    commit proposed program auth old t job cursor s jobs (work proposed program enabled old t job cursor jobs) =
      sequential program auth job s jobs := by
  induction jobs generalizing job cursor s with
  | nil => rfl
  | cons j jobs ih =>
    obtain ⟨first, last⟩ := split_prefix (xs := entries proposed j)
      (ys := rows proposed jobs) assigned
    rw [work]
    cases take : enabled job with
    | false => rfl
    | true =>
      simp only [ite_true]
      cases trial : (program j.query).preview old t cursor (entries proposed j).length with
      | none => rfl
      | some a =>
        have same : localCheck program s j.query =
            .ok (view old t (cursor + (entries proposed j).length), a) := by
          unfold localCheck
          rw [start]
          exact Block.preview_sound old t _ first trial
        unfold sequential at *
        rw [commit, serial, same]
        cases decision : invoke (publish auth) s j
            (.ok (view old t (cursor + (entries proposed j).length), a)) with
        | error why => rfl
        | ok pair =>
          obtain ⟨s', out⟩ := pair
          have next := ih (job+1) _ s' last (published auth decision)
          simp only [next]

def batch (enabled : Nat → Bool) (s : Memory Key Value Private) (jobs : List (Job Query)) :=
  let t := FrozenPublication.index binding FrozenPublication.blank 0 (rows proposed jobs)
  commit proposed program auth s.1 t 0 0 s jobs (work proposed program enabled s.1 t 0 0 jobs)

theorem batch_exact (enabled : Nat → Bool) (s : Memory Key Value Private) (jobs : List (Job Query))
    (distinct : (FrozenPublication.names binding (rows proposed jobs)).Nodup) :
    batch proposed program auth enabled s jobs = sequential program auth 0 s jobs := by
  have early : FrozenPublication.Earlier (FrozenPublication.blank : Table Key Value) 0 :=
    by intro _ _ _; nofun
  exact commit_exact proposed program auth enabled s.1 _ jobs 0 0 s
    (FrozenPublication.tracks binding _ early distinct) (FrozenPublication.view_zero _ _).symm

/-- Repeated positions or an explicit barrier require the ordinary path.
The block plan, store and check remain the same on that path. -/
def dispatch (enabled : Nat → Bool) (mode : Publication) (s : Memory Key Value Private)
    (jobs : List (Job Query)) :=
  finish mode s (if (FrozenPublication.names binding (rows proposed jobs)).Nodup ∧
                  jobs.any (·.barrier) = false then batch proposed program auth enabled s jobs
                 else sequential program auth 0 s jobs)

theorem dispatch_exact (enabled : Nat → Bool) (mode : Publication)
    (s : Memory Key Value Private) (jobs : List (Job Query)) :
    dispatch proposed program auth enabled mode s jobs =
      finish mode s (sequential program auth 0 s jobs) := by
  unfold dispatch
  split
  · next valid => rw [batch_exact proposed program auth enabled s jobs valid.1]
  · rfl

end

/-- Work availability can differ at every position. An independent
layout and a different set of predictions yield the same result. -/
theorem independent [DecidableEq Key] [DecidableEq Value]
    (program : Plans Query Key Value Answer Reason)
    (auth : Authorize Key Value Query Private Answer Output Reason)
    (one two : Predictions Query Key Value) (first second : Nat → Bool)
    (mode : Publication) (s : Memory Key Value Private) (jobs : List (Job Query)) :
    dispatch one program auth first mode s jobs = dispatch two program auth second mode s jobs := by
  rw [dispatch_exact, dispatch_exact]

namespace Examples

inductive Request where
  | family (fail : Bool)
  | use
  | insert
  deriving DecidableEq

/-- Two related names and a later check of their joint visibility. -/
def predicted : Predictions Request Nat Nat
  | .family _ => [(2, 20), (3, 21)]
  | .use => [(4, 22)]
  | .insert => [(1, 10)]

/-- The header cannot use its own name. The second stage must see the
first, and the final check sees both but cannot use the next job's name. -/
def program : Plans Request Nat Nat Nat Nat
  | .family fail =>
    .read 2 fun self => if self.isSome then .refuse 1 else
    .emit 2 20 (.read 2 fun a => .read 3 fun future =>
      if future.isSome then .refuse 2 else
      .emit 3 (a.getD 0 + 1) (.read 3 fun b => .read 4 fun later =>
        if later.isSome then .refuse 3 else if fail then .refuse 4 else .done (b.getD 0)))
  | .use =>
    .read 3 fun a => match a with
      | none => .refuse 5
      | some v => .emit 4 (v + 1) (.done (v + 1))
  | .insert => .emit 1 10 (.done 10)

def authorize : Authorize Nat Nat Request Nat Nat Nat Nat :=
  fun state _ a => if state.2 < 2 then .ok (state.2 + 1, a) else .error (.refused 6)

def empty : Memory Nat Nat Nat := (fun _ => none, 0)
def family (fail : Bool) : Job Request := {query := .family fail}
def use : Job Request := {query := .use}
def insert : Job Request := {query := .insert}

def planned (proposal : Predictions Request Nat Nat) (jobs : List (Job Request)) :=
  work proposal program (fun _ => true) empty.1
    (FrozenPublication.index binding FrozenPublication.blank 0 (rows proposal jobs)) 0 0 jobs

def result (proposal : Predictions Request Nat Nat) (mode : Publication) (jobs : List (Job Request)) :=
  dispatch proposal program authorize (fun _ => true) mode empty jobs

theorem three_stages :
    planned predicted [family false, use] = [some 21, some 22] ∧
    (result predicted .ordered [family false, use]).outputs = [21, 22] ∧
    (result predicted .ordered [family false, use]).state.1 3 = some 21 := by decide +kernel

/-- The later worker sees provisional data, although the original
declaration has failed its last check. Neither name may escape. -/
theorem late_failure :
    planned predicted [insert, family true, use] = [some 10, none, some 22] ∧
    (result predicted .ordered [insert, family true, use]).outputs = [10] ∧
    (result predicted .ordered [insert, family true, use]).fault = some (1, .refused 4) ∧
    (result predicted .ordered [insert, family true, use]).state.1 1 = some 10 ∧
    (result predicted .ordered [insert, family true, use]).state.1 2 = none ∧
    (result predicted .ordered [insert, family true, use]).state.1 3 = none ∧
    (result predicted .atomic [insert, family true, use]).state.1 1 = none := by decide +kernel

def reversed : Predictions Request Nat Nat := fun q => (predicted q).reverse
def partialRows : Predictions Request Nat Nat := fun q => (predicted q).take 1

theorem wrong_order_or_width :
    planned reversed [family false, use] = [none, some 22] ∧
    planned partialRows [family false, use] = [none, none] ∧
    (result reversed .ordered [family false, use]).outputs = [21, 22] ∧
    (result partialRows .ordered [family false, use]).outputs = [21, 22] := by decide +kernel

theorem permission_and_interruption :
    (result predicted .ordered [insert, family false, use]).fault = some (2, .refused 6) ∧
    (result predicted .ordered [insert, family false, use]).state.1 4 = none ∧
    (result predicted .ordered [family false, {use with stopped := some .interrupted}]).fault =
      some (1, .unavailable .interrupted) := by decide +kernel

end Examples

end Mettapedia.Machines.StagedPublication
