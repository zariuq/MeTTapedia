module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Reports
public import Mettapedia.Languages.MeTTa.PeTTa.StreamingCallerExtension
public import Mettapedia.Languages.MeTTa.PeTTa.UnifyingDecides

/-!
# First answers of PeTTa streaming computations

A finite observation takes all packets seen at the root of the PeTTa
agenda. An empty agenda gives the end marker. A remaining job, including
an interrupted call or uncaught fault, cannot give that marker.

The outer `once` and the producer use the same opening supply, reserving
one boundary before running the producer. This makes the comparison exact
even when the producer itself opens further scopes. The theorem below
compares their reports for every finite depth. It does not need completion
of the producer, termination of its other alternatives, or an external
assumption that a compiler already preserves the answer set.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.PeTTaFirst

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Machines.StoreAndDemand.FirstAnswer (Progress)
open Mettapedia.Machines
open Unifying (Answer)
open SpaceSemantics (Program)
open Streaming Streaming.CallerExtension

variable {p : Program} {s t : State} {n : Nat}

/-- A packet includes its bindings. Restricting observations to
resolved values is an additional projection. -/
def report (s : State) : Report Answer :=
  if s.agenda.isEmpty then .done s.answers else .more s.answers

def packets (p : Program) (s : State) : Search Answer :=
  fun r => ∃ n, report (advance p n s) = r

/-- An isolated evaluation at an arbitrary world, lexical environment
and next delimiter. Entering the source grammar is not part of this step. -/
def entry (w : World) (env : Subst) (e : Atom) (key : Nat) : State :=
  ⟨w, [.execute ⟨.evaluate env (.expression [.symbol "once", e]), []⟩], [], key⟩

def producer (w : World) (env : Subst) (e : Atom) (key : Nat) : State :=
  firstBody (entry w env e key) (.evaluate env e)

def enclosed (key : Nat) (s : State) : State :=
  plug [.first key] [.first key] [] s

theorem quiet_answers (taken : Transition p s t) (quiet : rootPacket s = none) :
    t.answers = s.answers := by
  cases taken with
  | answer head delivered =>
    cases delivered with
    | root => simp [rootPacket, head] at quiet
    | source _ placed => exact placed.answers
    | _ => rfl
  | phase _ _ _ placed => exact placed.answers
  | _ => rfl

private theorem quiet_step (h : pull p s = (.progress, t)) : t.answers = s.answers :=
  quiet_answers (progress_exact h).1 (progress_exact h).2

private theorem advance_progress (h : Progress (pull p) s n t) :
    advance p n s = t ∧ t.answers = s.answers := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | step h _ ih =>
    have step := (progress_transition h).computed
    exact ⟨by simpa only [advance, BoundedDeterministicRun.run.eq_2, step] using ih.1,
      ih.2.trans (quiet_step h)⟩

private theorem progress_snoc {u : State} (h : Progress (pull p) s n t)
    (last : pull p t = (.progress, u)) : Progress (pull p) s (n+1) u := by
  induction h with
  | nil => exact .step last (.nil _)
  | step h _ ih => exact .step h (ih last)

/-- Before moving to the next root packet a provider is either silent
or has no next transition. The latter case is not always an end. -/
private theorem classify (p : Program) (s : State) :
    (∃ t, pull p s = (.progress, t)) ∨
    (∃ a t, pull p s = (.answer a, t)) ∨ step p s = none := by
  cases taken : step p s with
  | none => exact Or.inr (Or.inr rfl)
  | some t =>
    have waiting : observe s = .suspended s := by
      unfold observe
      split
      · simp_all [step]
      · split
        · simp_all [step, bind]
        · rfl
      · rfl
    cases root : rootPacket s with
    | none => exact Or.inl ⟨t, by simp [pull, waiting, taken, root]⟩
    | some a => exact Or.inr (Or.inl ⟨a, t, by simp [pull, waiting, taken, root]⟩)

/-- Partition at the first event reached in at most `n` transitions.
The progress case includes stopping immediately before that event. -/
private theorem divide (p : Program) (s : State) (n : Nat) :
    (∃ t, Progress (pull p) s n t) ∨
    (∃ k < n, ∃ t, Progress (pull p) s k t ∧
      ((∃ a u, pull p t = (.answer a, u)) ∨ step p t = none)) := by
  induction n with
  | zero => exact Or.inl ⟨s, .nil _⟩
  | succ n ih =>
    rcases ih with ⟨t, paid⟩ | ⟨k, lt, done⟩
    · rcases classify p t with ⟨u, next⟩ | endCase
      · exact Or.inl ⟨u, progress_snoc paid next⟩
      · exact Or.inr ⟨n, Nat.lt_succ_self _, t, paid, endCase⟩
    · exact Or.inr ⟨k, Nat.lt_succ_of_lt lt, done⟩

/-! ## A suspended producer under a delimiter that does not catch faults -/

private theorem enqueue_none {a : Option Unifying.Configuration}
    {s : State} {frames : List Frame} {older : List Job}
    (stuck : (a.bind fun v => enqueuePhase s v frames older) = none)
    (t : State) (caller : List Frame) (extra : List Job) :
    (a.bind fun v => enqueuePhase t v caller extra) = none := by
  cases a with
  | none => rfl
  | some v =>
    cases h : v.frames with
    | nil => simp [enqueuePhase, h] at stuck
    | cons frame rest =>
      cases rest with
      | nil => cases frame <;> simp [enqueuePhase, h] at stuck ⊢
      | cons => simp [enqueuePhase, h]

private theorem handler_append (frames extra : List Frame) (clear : nearestHandler extra = none) :
    nearestHandler (frames ++ extra) = nearestHandler frames := by
  induction frames with
  | nil => exact clear
  | cons f _ ih => cases f <;> simp [nearestHandler, ih]

/-- A suspended computation stays suspended when extended by a caller
with no fault handler. Well-formed regions prevent pending scope markers
from accidentally resolving against the added jobs. -/
theorem stuck_under_delimiter (extra : List Frame) (older : List Job) (earned : List Answer)
    (clear : nearestHandler extra = none) (good : Regions.WellFormed s)
    (pending : s.agenda ≠ []) (stuck : step p s = none) :
    step p (plug extra older earned s) = none := by
  cases head : s.agenda with
  | nil => exact absurd head pending
  | cons j jobs =>
    cases j with
    | collect | handler | first => simp [step, head] at stuck
    | execute t =>
      obtain ⟨control, frames⟩ := t
      have fits : Regions.framesFit (Regions.markers jobs) frames :=
        (Regions.head_and_tail good head).1
      have placed : (plug extra older earned s).agenda =
          .execute ⟨control, frames ++ extra⟩ :: (jobs.map (job extra) ++ older) := by
        simp [plug, head, job, task]
      by_cases ordinary : phaseControl control = true
      · rw [step_phase _ _ _ _ head ordinary] at stuck
        rw [step_phase _ _ _ _ placed ordinary]
        exact enqueue_none stuck _ _ _
      · cases intercepted_of_not_phase control ordinary with
        | sequence | collection | first => simp [step, head] at stuck
        | fault reason =>
          cases handler : nearestHandler frames with
          | none => simp [step, placed, bind, handler_append frames extra clear, handler]
          | some h =>
            have handled := handles_of_computed frames h handler
            obtain ⟨_, closed⟩ := Regions.handler_resolves handled fits
            rw [(Transition.caught head handled closed).computed] at stuck
            cases stuck
        | returned answers =>
          cases answers with
          | nil => simp [step, head] at stuck
          | cons a rest =>
            have found : Regions.framesFit (Regions.markers (laterAnswers rest frames jobs)) frames := by
              rw [Regions.markers_later_answers]
              exact fits
            cases frames with
            | nil => simp [step, head, returnAnswer] at stuck
            | cons f caller =>
              cases f with
              | source f =>
                simp only [step, head, returnAnswer, bind] at stuck
                simp only [step, placed, List.cons_append, returnAnswer, bind]
                exact enqueue_none stuck _ _ _
              | handler => simp [step, head, returnAnswer] at stuck
              | first k =>
                obtain ⟨_, cut⟩ := Regions.first_resolves found
                rw [(Transition.answer head (.first cut)).computed] at stuck
                cases stuck
              | collection k =>
                obtain ⟨_, change⟩ := Regions.collection_resolves (answer := a) found
                rw [(Transition.answer head (.collection change)).computed] at stuck
                cases stuck

theorem stuck_under_first (key : Nat) (good : Regions.WellFormed s)
    (pending : s.agenda ≠ []) (stuck : step p s = none) :
    step p (enclosed key s) = none :=
  stuck_under_delimiter [.first key] [.first key] [] rfl good pending stuck

/-! ## Exact cost and continuation at the delimiter -/

variable {w : World} {env : Subst} {e : Atom} {key : Nat} {a : Answer}

/-- Silent transitions attach the real PeTTa caller to every pending job.
The first transition paid by the caller opens the delimiter. -/
theorem opening (paid : Progress (pull p) (producer w env e key) n s) :
    advance p (n+1) (entry w env e key) = enclosed key s :=
  once_progress_exact (before := entry w env e key) (caller := []) (older := [])
    (bindings := env) (expression := e) rfl paid

private theorem initial_good (w : World) (env : Subst) (e : Atom) (key : Nat) :
    Regions.WellFormed (entry w env e key) := by
  simp [entry, Regions.WellFormed, Regions.valid, Regions.markers, Regions.ordered, List.filterMap_cons,
    Regions.linked, Regions.jobFits, Regions.framesFit, Regions.boundary]

theorem producer_good (w : World) (env : Subst) (e : Atom) (key : Nat) :
    Regions.WellFormed (producer w env e key) := by
  simp [producer, firstBody, Regions.WellFormed, Regions.valid, Regions.markers, List.filterMap_cons,
    Regions.ordered, Regions.linked, Regions.jobFits, Regions.framesFit, Regions.boundary]

private theorem pending_enclosed (key : Nat) (s : State) :
    report (enclosed key s) = .more [] := by
  simp [report, enclosed, plug]

/-- At the cut the chosen packet and all its bindings are still there.
Only the root handoff remains. -/
theorem cut (paid : Progress (pull p) (producer w env e key) n s)
    (answer : pull p s = (.answer a, t)) :
    advance p (n+2) (entry w env e key) =
      {t with agenda := [.execute ⟨.returned [a], []⟩], answers := []} :=
  once_answer_exact (before := entry w env e key) (caller := []) (older := [])
    (bindings := env) (expression := e) rfl (initial_good ..) paid answer

/-- After root handoff the surviving world and allocation supply are
exactly those left by the producer at the first successful delivery. -/
theorem finish_first (paid : Progress (pull p) (producer w env e key) n s)
    (answer : pull p s = (.answer a, t)) (extra : Nat) :
    advance p (n+3+extra) (entry w env e key) =
      ⟨t.world, [], [a], t.nextBoundary⟩ := by
  rw [advance_add, show n+3 = (n+2)+1 from rfl, advance_add, cut paid answer]
  change advance p extra ⟨t.world, [], [a], t.nextBoundary⟩ = _
  exact advance_finished ..

theorem finish_empty (paid : Progress (pull p) (producer w env e key) n s)
    (done : s.agenda = []) (extra : Nat) :
    advance p (n+2+extra) (entry w env e key) =
      ⟨s.world, [], [], s.nextBoundary⟩ := by
  have empty := once_empty_exact (before := entry w env e key) (caller := []) (older := [])
    (bindings := env) (expression := e) rfl paid done
  rw [advance_add, empty]
  exact advance_finished ..

/-- An uncaught fault or interrupted phase cannot be turned into an
empty search by installing the delimiter, even with unlimited retries. -/
theorem interrupted (paid : Progress (pull p) (producer w env e key) n s)
    (pending : s.agenda ≠ []) (stuck : step p s = none) (extra : Nat) :
    advance p (n+1+extra) (entry w env e key) = enclosed key s := by
  have good := Regions.path_wellFormed (progress_path paid) (producer_good ..)
  rw [advance_add, opening paid]
  exact BoundedDeterministicRun.run_of_none _ _ (stuck_under_first key good pending stuck) _

private theorem compare_stopped (paid : Progress (pull p) (producer w env e key) n s)
    (stuck : step p s = none) (extra : Nat) :
    report (advance p (n+extra+2) (entry w env e key)) =
      Search.first (report (advance p (n+extra) (producer w env e key))) := by
  obtain ⟨seen, silent⟩ := advance_progress paid
  change s.answers = [] at silent
  rw [advance_add p n extra, seen, show advance p extra s = s from
      BoundedDeterministicRun.run_of_none _ _ stuck _]
  by_cases done : s.agenda = []
  · rw [show n+extra+2 = n+2+extra by omega, finish_empty paid done]
    simp [report, silent, done, Search.first]
  · rw [show n+extra+2 = n+1+(extra+1) by omega, interrupted paid done stuck, pending_enclosed]
    simp [report, silent, done, Search.first]

private theorem compare_waiting (paid : Progress (pull p) (producer w env e key) n s) :
    report (advance p (n+2) (entry w env e key)) =
      Search.first (report (advance p n (producer w env e key))) := by
  rcases classify p s with move | answer | stuck
  · obtain ⟨u, move⟩ := move
    have pending : s.agenda ≠ [] := by
      intro done
      simp [pull, observe, done] at move
    obtain ⟨seen, silent⟩ := advance_progress paid
    change s.answers = [] at silent
    rw [opening (progress_snoc paid move), pending_enclosed, seen]
    simp [report, pending, silent, Search.first]
  · obtain ⟨packet, u, answer⟩ := answer
    obtain ⟨_, _, head, _⟩ := answer_exact answer
    obtain ⟨seen, silent⟩ := advance_progress paid
    change s.answers = [] at silent
    rw [cut paid answer, seen]
    simp [report, head, silent, Search.first]
  · exact compare_stopped paid stuck 0

private theorem compare_answered (paid : Progress (pull p) (producer w env e key) n s)
    (answer : pull p s = (.answer a, t)) (extra : Nat) :
    report (advance p (n+1+extra+2) (entry w env e key)) =
      Search.first (report (advance p (n+1+extra) (producer w env e key))) := by
  obtain ⟨seen, silent⟩ := advance_progress paid
  change s.answers = [] at silent
  have moved : advance p 1 s = t := by
    simp [advance, BoundedDeterministicRun.run, (answer_transition answer).computed]
  have first : t.answers = [a] := by
    obtain ⟨_, _, _, rfl⟩ := answer_exact answer
    simp [silent]
  obtain ⟨tail, retained⟩ := advance_answers_prefix p extra t
  rw [first] at retained
  rw [show n+1+extra+2 = n+3+extra by omega, finish_first paid answer,
      advance_add p (n+1) extra, advance_add p n 1, seen, moved]
  simp [report, retained]
  split <;> rfl

/-- Two explicit delimiter steps suffice in both cases. When a packet
exists these account for entry and root handoff. Its delivery step inside
the producer becomes a cut. When no packet exists, entry and closing
the empty delimiter are the two steps. -/
theorem pointwise (p : Program) (w : World) (env : Subst) (e : Atom) (key n : Nat) :
    report (advance p (n+2) (entry w env e key)) =
      Search.first (report (advance p n (producer w env e key))) := by
  rcases divide p (producer w env e key) n with ⟨t, paid⟩ | ⟨k, lt, t, paid, event⟩
  · exact compare_waiting paid
  rcases event with ⟨a, u, answer⟩ | stuck
  · rw [show n = k+1+(n-(k+1)) by omega]
    exact compare_answered paid answer _
  · rw [show n = k+(n-k) by omega]
    exact compare_stopped paid stuck _

/-- Search-level equality on all prefixes, including a zero-work stop. -/
theorem packets_once (p : Program) (w : World) (env : Subst) (e : Atom) (key : Nat) :
    packets p (entry w env e key) = Search.once (packets p (producer w env e key)) := by
  funext r
  apply propext
  constructor
  · rintro ⟨n, rfl⟩
    match n with
    | 0 | 1 => exact ⟨_, ⟨0, rfl⟩, rfl⟩
    | n + 2 => exact ⟨_, ⟨n, rfl⟩, pointwise ..⟩
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n+2, pointwise ..⟩

/-! ## Observations through paths and through the streaming runner -/

theorem packets_iff_path (p : Program) (s : State) (r : Report Answer) :
    packets p s r ↔ ∃ z, Relation.ReflTransGen (Transition p) s z ∧ report z = r := by
  constructor
  · rintro ⟨i, h⟩
    exact ⟨_, advance_reachable p i s, h⟩
  · rintro ⟨z, path, h⟩
    obtain ⟨i, rfl⟩ := (path_iff_advance ..).mp path
    exact ⟨i, h⟩

@[simp] theorem visible_report (s : State) : (report s).visible = s.answers := by
  unfold report
  split <;> rfl

theorem done_iff (s : State) (xs : List Answer) :
    report s = .done xs ↔ s.agenda = [] ∧ s.answers = xs := by
  by_cases h : s.agenda = [] <;> simp [report, h]

theorem observe_complete (s z : State) :
    observe s = .complete z ↔ s.agenda = [] ∧ s = z := by
  unfold observe
  split
  · simp_all
  · split <;> simp_all
  · simp_all

theorem complete_iff (p : Program) (s : State) (xs : List Answer) :
    packets p s (.done xs) ↔
      ∃ i z, Streaming.run p i s = .complete z ∧ z.answers = xs := by
  simp [packets, done_iff, Streaming.run, observe_complete, and_assoc, eq_comm (a := advance _ _ _)]

/-- Inverting a completed `once` recovers the first event of the actual
producer, including the world and fresh supply at that precise instant.
The extra two transitions correspond to opening and closing the delimiter. -/
theorem finish_iff (budget : Nat) (z : State) :
    Streaming.run p budget (entry w env e key) = .complete z ↔
      (∃ i u, i+2 ≤ budget ∧ Progress (pull p) (producer w env e key) i u ∧
        u.agenda = [] ∧ z = ⟨u.world, [], [], u.nextBoundary⟩) ∨
      (∃ i u v a, i+3 ≤ budget ∧ Progress (pull p) (producer w env e key) i u ∧
        pull p u = (.answer a, v) ∧ z = ⟨v.world, [], [a], v.nextBoundary⟩) := by
  constructor
  · intro done
    obtain ⟨closed, rfl⟩ := (observe_complete ..).mp done
    match budget with
    | 0 | 1 => cases closed
    | n+2 =>
      rcases divide p (producer w env e key) n with ⟨u, paid⟩ | ⟨i, lt, u, paid, event⟩
      · have endOfSearch : u.agenda = [] := by
          by_contra pending
          obtain ⟨seen, quiet⟩ := advance_progress paid
          change u.answers = [] at quiet
          have obs := compare_waiting paid
          rw [seen] at obs
          simp [report, closed, quiet, pending, Search.first] at obs
        exact .inl ⟨_, _, Nat.le_refl _, paid, endOfSearch, finish_empty paid endOfSearch 0⟩
      rcases event with ⟨a, v, answer⟩ | stuck
      · refine .inr ⟨i, u, v, a, by omega, paid, answer, ?_⟩
        rw [show n+2 = i+3+(n-(i+1)) by omega, finish_first paid answer]
      by_cases last : u.agenda = []
      · refine .inl ⟨i, u, by omega, paid, last, ?_⟩
        rw [show n+2 = i+2+(n-i) by omega, finish_empty paid last]
      · rw [show n+2 = i+1+(n-i+1) by omega, interrupted paid last stuck] at closed
        simp [enclosed, plug] at closed
  · rintro (⟨i, u, bound, paid, last, rfl⟩ | ⟨i, u, v, a, bound, paid, answer, rfl⟩)
    · rw [Streaming.run, show budget = i+2+(budget-(i+2)) by omega, finish_empty paid last]
      rfl
    · rw [Streaming.run, show budget = i+3+(budget-(i+3)) by omega, finish_first paid answer]
      rfl

open Mettapedia.Machines.StoreAndDemand

/-- Relate a successful `once` at a bounded number of PeTTa transitions
to the existing provider cursor. Its paid requests measure the producer
steps through delivery. The cursor keeps the untouched alternatives in
`v`, whereas the delimiter drops them and retains the same world. -/
theorem cursor_iff (budget : Nat) (z : State) (a : Answer) :
    (Streaming.run p budget (entry w env e key) = .complete z ∧ z.answers = [a]) ↔
      ∃ paid v, paid+2 ≤ budget ∧
        Cursor.advance (FirstAnswer.provider (pull p))
          (FirstAnswer.client Answer Effects.Fault) (fun _ _ => 1) (paid+1)
          (FirstAnswer.start (pull p) (producer w env e key)) =
            (paid, .done ⟨(), FirstAnswer.Result.answer a, v⟩) ∧
        z = ⟨v.world, [], [a], v.nextBoundary⟩ := by
  rw [finish_iff]
  constructor
  · rintro ⟨(⟨_, _, _, _, _, rfl⟩ | ⟨i, u, v, b, bound, prog, event, rfl⟩), h⟩
    · cases h
    · cases h
      exact ⟨i+1, v, bound, first_after_progress prog _ event, rfl⟩
  · rintro ⟨k, v, bound, answer, rfl⟩
    obtain ⟨u, i, prog, event, rfl⟩ := FirstAnswer.progress_of_answer _ _ answer
    exact ⟨.inr ⟨i, u, v, a, bound, prog, event, rfl⟩, rfl⟩

/-- A nonempty finite prefix suffices even if the remaining producer
cannot finish. The packet includes the successful caller bindings. -/
theorem first_iff (p : Program) (w : World) (env : Subst) (e : Atom) (key : Nat) (a : Answer) :
    (∃ i z, Streaming.run p i (entry w env e key) = .complete z ∧ z.answers = [a]) ↔
      ∃ i, (advance p i (producer w env e key)).answers.head? = some a := by
  rw [← complete_iff, packets_once, Search.once_singleton]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩
    exact ⟨i, (visible_report _ ▸ h)⟩
  · rintro ⟨i, h⟩
    exact ⟨_, ⟨i, rfl⟩, by rw [visible_report]; exact h⟩

/-- Absence requires actual exhaustion of the producer. -/
theorem empty_iff (p : Program) (w : World) (env : Subst) (e : Atom) (key : Nat) :
    (∃ i z, Streaming.run p i (entry w env e key) = .complete z ∧ z.answers = []) ↔
      ∃ i z, Streaming.run p i (producer w env e key) = .complete z ∧ z.answers = [] := by
  rw [← complete_iff, ← complete_iff, packets_once, Search.once_empty]

/-- At the public source entry, both sides allocate the source scope
before the delimiter. -/
theorem entered_once (p : Program) (w : World) (e : Atom) :
    packets p (enter w (.expression [.symbol "once", e])) =
      Search.once (packets p
        (producer {w with uses := w.uses + 1} [] (Unifying.rename w.uses e) 0)) := by
  exact packets_once ..


/-- Unfinished observations arbitrarily late preclude an earlier completion,
because the machine preserves a final state under every further advance. -/
theorem no_completion (delay : Nat)
    (late : ∀ i, ∃ xs, report (advance p (delay+i) s) = .more xs)
    (ys : List Answer) : ¬ packets p s (.done ys) := by
  rintro ⟨i, h⟩
  have terminal := ((done_iff ..).mp h).1
  obtain ⟨xs, obs⟩ := late i
  rw [advance_stable terminal (delay+i) (Nat.le_add_left _ _), h] at obs
  cases obs

/-- A producer interrupted before any packet cannot yield even a completed
empty observation under `once`. -/
theorem interrupted_no_end (paid : Progress (pull p) (producer w env e key) n s)
    (stop : pull p s = (.interrupted, t)) (xs : List Answer) :
    ¬ packets p (entry w env e key) (.done xs) := by
  have pending : s.agenda ≠ [] := by
    intro done
    simp [pull, observe, done] at stop
  have stuck : step p s = none := by
    rcases classify p s with ⟨_, h⟩ | ⟨_, _, h⟩ | h
    · rw [h] at stop
      cases stop
    · rw [h] at stop
      cases stop
    · exact h
  apply no_completion (n+1) _ xs
  intro i
  rw [interrupted paid pending stuck]
  exact ⟨[], pending_enclosed ..⟩

namespace Controls

/-- A variable lookup preserves the whole lexical substitution across the
cut, including any bindings irrelevant to the resolved result. -/
theorem keeps_bindings (p : Program) (w : World) (env : Subst) (x : String) (key : Nat) :
    advance p 4 (entry w env (.var x) key) =
      ⟨w, [], [⟨Unifying.resolve env (.var x), env⟩], key+1⟩ := by
  let a : Answer := ⟨Unifying.resolve env (.var x), env⟩
  exact finish_first (n := 1) (a := a)
    (s := ⟨w, [.execute ⟨.returned [a], []⟩], [], key+1⟩)
    (t := ⟨w, [], [a], key+1⟩) (.step rfl (.nil _)) rfl 0

theorem before_handoff (p : Program) (w : World) (env : Subst) (x : String) (key : Nat) :
    report (advance p 3 (entry w env (.var x) key)) = .more [] := by
  rw [pointwise p w env (.var x) key 1]
  rfl

theorem explicit_empty (p : Program) (w : World) (env : Subst) (key : Nat) :
    advance p 4 (entry w env (.expression [.symbol "empty"]) key) =
      ⟨w, [], [], key+1⟩ := by rfl

def noRules : Program where
  equations := []
  declarations := []

def loop : Atom := .expression [.symbol "loop"]

def loopWorld (use : Nat) : World where
  state := Effects.empty
  uses := use
  privateCode := [⟨"loop", [], loop⟩]

def packet : Answer := ⟨.symbol "winner", []⟩

def tail (use : Nat) : State :=
  ⟨loopWorld use, [.execute ⟨.evaluate [] loop, []⟩], [packet], 1⟩

def offered : Atom :=
  .expression [.symbol "superpose", .expression [packet.value, loop]]

theorem starts : advance noRules 4 (producer (loopWorld 0) [] offered 0) = tail 0 := by
  rfl

theorem rotates (use : Nat) : advance noRules 3 (tail use) = tail (use+1) := by
  rfl

/-- Every depth after the first packet still has an enabled next step.
The producer has no last step and no interruption. -/
theorem live (use k : Nat) :
    report (advance noRules k (tail use)) = .more [packet] ∧
      ∃ z, step noRules (advance noRules k (tail use)) = some z := by
  induction k using Nat.strong_induction_on generalizing use with
  | ind k ih =>
    match k with
    | 0 | 1 | 2 => exact ⟨rfl, _, rfl⟩
    | k + 3 =>
      rw [Nat.add_comm k 3, advance_add, rotates]
      exact ih k (by omega) _

theorem producer_never_ends (xs : List Answer) :
    ¬ packets noRules (producer (loopWorld 0) [] offered 0) (.done xs) := by
  apply no_completion 4 _ xs
  intro i
  rw [advance_add, starts]
  exact ⟨_, (live 0 i).1⟩

theorem first_despite_divergence :
    report (advance noRules 6 (entry (loopWorld 0) [] offered 0)) = .done [packet] := by
  rw [pointwise noRules (loopWorld 0) [] offered 0 4, starts]
  rfl

def write (name : String) : Atom :=
  .expression [.symbol "add-atom", .symbol "&self", .symbol name]

def quietWrite (name : String) : Atom :=
  .expression [.symbol "let", .var "bound", write name, .expression [.symbol "empty"]]

def around : Atom :=
  .expression [.symbol "superpose",
    .expression [quietWrite "before", packet.value, quietWrite "after"]]

/-- Two producers with the same completed packets may leave different
worlds. A write before the winner remains even if that branch failed to
produce a packet. A write after the winner is skipped. -/
theorem effects_at_cut :
    let w : World := {state := Effects.empty}
    let full := advance noRules 64 (producer w [] around 0)
    let first := advance noRules 64 (entry w [] around 0)
    report full = .done [packet] ∧ report first = .done [packet] ∧
      full.world.state.core = [.symbol "before", .symbol "after"] ∧
      first.world.state.core = [.symbol "before"] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

def raised : Atom :=
  .expression [.symbol "%", .grounded (.int 1), .grounded (.int 0)]

/-- The first-answer delimiter does not catch arithmetic faults.
The packet observation alone sees no completion. -/
theorem fault_preserved :
    let final := advance noRules 30 (entry {state := Effects.empty} [] raised 0)
    observe final = .fault .zeroDivisor final ∧ report final = .more [] := by
  exact ⟨rfl, rfl⟩

/-- This control deliberately supplies a cyclic environment. It lies
outside the idempotence premise of `Unifying.unify_decides`. A bounded
unifier that cannot finish must leave the caller pending. -/
def cyclicLet : Atom :=
  .expression [.symbol "let", .expression [.symbol "quote", .var "x"],
    .var "x", .symbol "unreachable"]

theorem unification_interrupted (p : Program) (w : World) (key : Nat) :
    let s := producer w Unifying.Controls.cyclic cyclicLet key
    pull p (advance p 2 s) = (.interrupted, advance p 2 s) := by
  rfl

theorem interruption_is_no_answer (p : Program) (w : World) (key : Nat) (xs : List Answer) :
    ¬ packets p (entry w Unifying.Controls.cyclic cyclicLet key) (.done xs) := by
  let s := producer w Unifying.Controls.cyclic cyclicLet key
  have progress : Progress (pull p) s 2 (advance p 2 s) :=
    .step (middle := advance p 1 s) rfl (.step (middle := advance p 2 s) rfl (.nil _))
  exact interrupted_no_end progress (unification_interrupted p w key) xs

end Controls

end Mettapedia.GSLT.Compilation.AnswerSearch.PeTTaFirst
