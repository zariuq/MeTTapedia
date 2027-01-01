module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealizationAgenda

/-!
# A delimiter returning into a saved PeTTa caller

A finite observation of `once` either waits, encounters actual exhaustion,
or hands a single packet to the saved caller. A collection hands the caller
the aggregate only after all of its alternatives have finished. The bounds
below let the observations of the caller and the producer be proved by
induction on genuine controller steps, including through recursive calls.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Machines
open Unifying (Answer)
open SpaceSemantics (Program)
open Streaming Streaming.CallerExtension
open PeTTaFirst (report packets producer)
open Mettapedia.Machines.StoreAndDemand.FirstAnswer (Progress)

variable {p : Program} {s t : State} {n : Nat} {w : World} {key : Nat}
  {K : List Frame} {env : Subst} {e : Atom} {a : Answer}

private theorem progress_advance (h : Progress (pull p) s n t) :
    advance p n s = t ∧ t.answers = s.answers := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | step h _ ih =>
    obtain ⟨move, quiet⟩ := progress_exact h
    exact ⟨(advanced_one move.computed _).trans ih.1, ih.2.trans (PeTTaFirst.quiet_answers move quiet)⟩

private theorem next (p : Program) (s : State) :
    step p s = none ∨ (∃ t, pull p s = (.progress, t)) ∨
      ∃ a t, pull p s = (.answer a, t) := by
  cases h : step p s with
  | none => exact .inl rfl
  | some t =>
    have moving : observe s = .suspended s := by
      unfold observe
      split
      · simp_all [step]
      · split
        · simp_all [step, bind]
        · rfl
      · rfl
    cases head : rootPacket s with
    | none => exact .inr (.inl ⟨t, by simp [pull, moving, h, head]⟩)
    | some a => exact .inr (.inr ⟨a, t, by simp [pull, moving, h, head]⟩)

/-- Count silent steps only up to the first non-silent event. -/
private theorem divide (p : Program) (s : State) (n : Nat) :
    (∃ t, Progress (pull p) s n t) ∨ ∃ i < n, ∃ t, Progress (pull p) s i t ∧
      (step p t = none ∨ ∃ a v, pull p t = (.answer a, v)) := by
  induction n generalizing s with
  | zero => exact .inl ⟨_, .nil _⟩
  | succ n ih =>
    rcases next p s with stuck | ⟨u, move⟩ | hit
    · exact .inr ⟨0, by omega, s, .nil _, .inl stuck⟩
    · rcases ih u with ⟨t, paid⟩ | ⟨i, lt, t, paid, event⟩
      · exact .inl ⟨t, .step move paid⟩
      · exact .inr ⟨i+1, by omega, t, .step move paid, event⟩
    · exact .inr ⟨0, by omega, s, .nil _, .inr hit⟩

def firstTerm (e : Atom) : Atom := .expression [.symbol "once", e]
def collectTerm (e : Atom) : Atom := .expression [.symbol "collapse", e]

private theorem enter_wait (K : List Frame)
    (paid : Progress (pull p) (producer w env e key) n s) :
    advance p (n+1) (evaluate w key env (firstTerm e) K) =
      plug (.first key :: K) [.first key] [] s :=
  once_progress_exact (before := evaluate w key env (firstTerm e) K) (caller := K) (older := [])
    (bindings := env) (expression := e) rfl paid

private theorem enter_empty (K : List Frame)
    (paid : Progress (pull p) (producer w env e key) n s) (done : s.agenda = []) :
    advance p (n+2) (evaluate w key env (firstTerm e) K) =
      ⟨s.world, [], [], s.nextBoundary⟩ :=
  once_empty_exact (before := evaluate w key env (firstTerm e) K) (caller := K) (older := [])
    (bindings := env) (expression := e) rfl paid done

private theorem enter_first (ok : Caller K)
    (paid : Progress (pull p) (producer w env e key) n s)
    (answer : pull p s = (.answer a, t)) :
    advance p (n+2) (evaluate w key env (firstTerm e) K) = giveBack t.world t.nextBoundary a K :=
  once_answer_exact (before := evaluate w key env (firstTerm e) K) (caller := K) (older := [])
    (bindings := env) (expression := e) rfl (began ok ..) paid answer

private theorem after_answer (paid : Progress (pull p) (producer w env e key) n s)
    (answer : pull p s = (.answer a, t)) :
    advance p (n+1) (producer w env e key) = t ∧ t.answers = [a] := by
  obtain ⟨seen, silent⟩ := progress_advance paid
  constructor
  · rw [advance_add, seen]
    exact advanced_one (answer_transition answer).computed 0
  · obtain ⟨_, _, _, rfl⟩ := answer_exact answer
    exact congrArg (· ++ [a]) silent

inductive FirstStage (p : Program) (s : State) (K : List Frame) (n : Nat) (z : State) : Prop where
  | pending (i : Nat) (limit : i ≤ n)
      (world : z.world = (advance p i s).world) (out : report z = .more [])
  | empty (i : Nat) (limit : i ≤ n)
      (world : z.world = (advance p i s).world)
      (seen : report (advance p i s) = .done []) (out : report z = .done [])
  | win (i k : Nat) (limit : i ≤ n) (left : k ≤ n) (a : Answer)
      (seen : (advance p i s).answers = [a])
      (resume : z = advance p k (giveBack (advance p i s).world (advance p i s).nextBoundary a K))

theorem first_stage (p : Program) (w : World) (key : Nat) (env : Subst) (e : Atom)
    (ok : Caller K) (n : Nat) :
    FirstStage p (producer w env e key) K n
      (advance p (n+1) (evaluate w key env (firstTerm e) K)) := by
  rcases divide p (producer w env e key) n with ⟨s, paid⟩ | ⟨i, lt, s, paid, event⟩
  · rw [enter_wait K paid]
    refine .pending n le_rfl ?_ (by simp [report, plug])
    rw [(progress_advance paid).1]
    rfl
  obtain ⟨seen, quiet⟩ := progress_advance paid
  change s.answers = [] at quiet
  rcases event with stuck | ⟨a, t, answer⟩
  · by_cases done : s.agenda = []
    · rw [show n+1 = i+2+(n-(i+1)) by omega, advance_add, enter_empty K paid done,
        advance_finished]
      exact .empty i (by omega) (by rw [seen])
        (by simp [seen, report, done, quiet]) rfl
    · have good := Regions.path_wellFormed (progress_path paid) (PeTTaFirst.producer_good ..)
      have waiting := PeTTaFirst.stuck_under_delimiter (.first key :: K) [.first key] []
        ok.unhandled good done stuck
      rw [show n+1 = i+1+(n-i) by omega, advance_add, enter_wait K paid,
          show advance p (n-i) _ = _ from BoundedDeterministicRun.run_of_none _ _ waiting _]
      exact .pending i (by omega) (by rw [seen]; rfl) (by simp [report, plug])
  · obtain ⟨reached, got⟩ := after_answer paid answer
    refine .win (i+1) (n-(i+1)) (by omega) (by omega) a (by rwa [reached]) ?_
    rw [show n+1 = i+2+(n-(i+1)) by omega, advance_add, enter_first ok paid answer, reached]

/-- Every visible first packet has a finite handoff into the saved caller,
even when the full producer does not terminate. -/
theorem first_handoff (ok : Caller K)
    (hit : (advance p n (producer w env e key)).answers.head? = some a) :
    ∃ i j, (advance p i (producer w env e key)).answers = [a] ∧
      advance p j (evaluate w key env (firstTerm e) K) =
        giveBack (advance p i (producer w env e key)).world
          (advance p i (producer w env e key)).nextBoundary a K := by
  obtain ⟨k, z, done, earned⟩ := (PeTTaFirst.first_iff ..).mpr ⟨n, hit⟩
  rcases (PeTTaFirst.finish_iff ..).mp done with
    ⟨_, _, _, _, _, rfl⟩ | ⟨i, s, t, b, _, paid, answer, rfl⟩
  · cases earned
  · cases earned
    obtain ⟨reached, got⟩ := after_answer paid answer
    exact ⟨i+1, i+2, by rwa [reached], by rw [reached]; exact enter_first ok paid answer⟩

theorem empty_handoff (K : List Frame)
    (empty : report (advance p n (producer w env e key)) = .done []) :
    ∃ j, report (advance p j (evaluate w key env (firstTerm e) K)) = .done [] ∧
      (advance p j (evaluate w key env (firstTerm e) K)).world =
        (advance p n (producer w env e key)).world := by
  obtain ⟨k, z, done, earned⟩ := (PeTTaFirst.complete_iff p (PeTTaFirst.entry w env e key) []).mp
    (by rw [PeTTaFirst.packets_once, Search.once_empty]; exact ⟨n, empty⟩)
  rcases (PeTTaFirst.finish_iff ..).mp done with
    ⟨i, s, _, paid, closed, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
  · have seen := (progress_advance paid).1
    have endAt : (advance p i (producer w env e key)).agenda = [] := by rwa [seen]
    have same := (advance_stable endAt (i+n) (by omega)).symm.trans
      (advance_stable ((PeTTaFirst.done_iff ..).mp empty).1 (i+n) (by omega))
    exact ⟨i+2, by rw [enter_empty K paid closed]; rfl, by rw [enter_empty K paid closed, ← same, seen]⟩
  · cases earned


/-! ## Collection with a caller -/

private def bank (env : Subst) (key : Nat) (K : List Frame) (s : State) : State :=
  plug K [] [] (PeTTaCollection.collecting env key s)

private theorem add_frame (K : List Frame) (j : Job) :
    job K (job [.collection key] j) = job (.collection key :: K) j := by
  cases j <;> simp [job, task]

private theorem bank_eq (env : Subst) (key : Nat) (K : List Frame) (s : State) :
    bank env key K s = plug (.collection key :: K) [.collect key env K s.answers] [] s := by
  simp only [bank, PeTTaCollection.collecting, plug, List.map_map, List.map_append,
    Function.comp_def, add_frame, List.append_nil]
  rfl

private theorem bank_quiet (env : Subst) (key : Nat) (s : State) :
    rootPacket (PeTTaCollection.collecting env key s) = none := by
  unfold rootPacket
  split
  · rename_i a more older head
    cases pending : s.agenda with
    | nil => simp [PeTTaCollection.collecting, plug, pending] at head
    | cons j rest =>
      cases j <;> simp [PeTTaCollection.collecting, plug, pending, job, task] at head
  · rfl

private theorem bank_step (p : Program) (env : Subst) (ok : Caller K)
    (h : PeTTaCollection.Inside key s) (pending : s.agenda ≠ []) :
    advance p 1 (bank env key K s) = bank env key K (advance p 1 s) := by
  cases taken : step p s with
  | none =>
    have stuck : step p (bank env key K s) = none := by
      rw [bank_eq]
      exact PeTTaFirst.stuck_under_delimiter _ _ _ ok.unhandled h.valid pending taken
    simp [advance, BoundedDeterministicRun.run, taken, stuck]
  | some t =>
    have moved := PeTTaCollection.transition env h ((step_iff_transition ..).mp taken)
    have under := transition_plug moved (bank_quiet ..) K [] []
    simp [bank, advance, BoundedDeterministicRun.run, taken, under.computed]

private theorem bank_prefix (ok : Caller K)
    (waiting : ∀ i < n, (advance p i (producer w env e key)).agenda ≠ []) :
    advance p (n+1) (evaluate w key env (collectTerm e) K) =
      bank env key K (advance p n (producer w env e key)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [advance_add p (n+1) 1, ih (fun i lt => waiting i (by omega)),
      bank_step p env ok ((PeTTaCollection.initial ..).advance p n) (waiting n (by omega)),
      advance_add p n 1]

private theorem bank_close (p : Program) (env : Subst) (key : Nat) (K : List Frame)
    (done : s.agenda = []) :
    advance p 1 (bank env key K s) =
      giveBack (PeTTaCollection.close env s).world s.nextBoundary (PeTTaCollection.packet env s) K := by
  rw [bank_eq]
  cases s with
  | mk world agenda answers next =>
    change agenda = [] at done
    subst agenda
    rfl

theorem collect_handoff (ok : Caller K) (closed : (advance p n (producer w env e key)).agenda = []) :
    ∃ i ≤ n, advance p (i+2) (evaluate w key env (collectTerm e) K) =
      let s := advance p n (producer w env e key)
      giveBack (PeTTaCollection.close env s).world s.nextBoundary (PeTTaCollection.packet env s) K := by
  obtain ⟨i, le, same, first⟩ := first_end closed
  refine ⟨i, le, ?_⟩
  rw [advance_add p (i+1) 1, bank_prefix ok first, same, bank_close p env key K closed]

inductive CollectStage (p : Program) (s : State) (env : Subst) (K : List Frame)
    (n : Nat) (z : State) : Prop where
  | pending (world : z.world = (advance p n s).world) (out : report z = .more [])
  | sent (k : Nat) (left : k < n)
      (endOfInput : (advance p n s).agenda = [])
      (resume : z = advance p k (giveBack (PeTTaCollection.close env (advance p n s)).world
          (advance p n s).nextBoundary (PeTTaCollection.packet env (advance p n s)) K))

theorem collect_stage (p : Program) (w : World) (key : Nat) (env : Subst)
    (e : Atom) (ok : Caller K) (n : Nat) :
    CollectStage p (producer w env e key) env K n
      (advance p (n+1) (evaluate w key env (collectTerm e) K)) := by
  by_cases waiting : ∀ i < n, (advance p i (producer w env e key)).agenda ≠ []
  · rw [bank_prefix ok waiting, bank_eq]
    exact .pending rfl (by simp [report, plug])
  · push Not at waiting
    obtain ⟨j, lt, done⟩ := waiting
    have same := advance_stable done n (by omega)
    obtain ⟨i, le, handoff⟩ := collect_handoff ok done
    refine .sent (n-(i+1)) (by omega) (by rwa [same]) ?_
    rw [show n+1 = i+2+(n-(i+1)) by omega, advance_add, handoff, same]

end Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization
