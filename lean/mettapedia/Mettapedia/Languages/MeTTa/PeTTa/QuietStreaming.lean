module

public import Mettapedia.Languages.MeTTa.PeTTa.QuietLists
public import Mettapedia.GSLT.Compilation.AnswerSearch.PeTTaCollection

/-!
# The recovery policy of the PeTTa streaming handler

The source handler delimits the whole invoked goal. It drops alternatives
up to its own closing marker on a fault. A root packet takes one extra
handoff step, and an interrupted computation remains interrupted. This is
the ordered cutoff policy. Recovering a single branch instead can yield
more packets, even when the head and the entered goal coincide.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.QuietStreaming

open Mettapedia.GSLT.Compilation.AnswerSearch
open Mettapedia.Machines
open Streaming Streaming.CallerExtension
open Unifying (Answer)
open SpaceSemantics (Program)
open PeTTaCollection (Inside)

variable {p : Program} {s t z : State} {key n : Nat}

/-- The producer has already reserved the key. Its reported packets remain
public while the marker tracks the part of its agenda still to run. -/
def protect (key : Nat) (s : State) : State :=
  plug [.handler key] [.handler key] s.answers s

def close (s : State) : State := {s with agenda := []}

theorem protect_open (key : Nat) (s : State) : (protect key s).agenda ≠ [] := by
  simp [protect, plug]

/-- Search exhaustion or an uncaught fault. Interruptions are excluded. -/
inductive Exit (s : State) : Prop where
  | exhausted (done : s.agenda = [])
  | raised {reason : Effects.Fault} {frames : List Frame} {older : List Job}
      (atFront : s.agenda = .execute ⟨.fault reason, frames⟩ :: older)
      (escapes : nearestHandler frames = none)

theorem Exit.no_step (finished : Exit s) (p : Program) : step p s = none := by
  cases finished with
  | exhausted done => simp [step, done]
  | raised head clear => simp [step, head, clear, bind]

private theorem find_outer (key : Nat) (frames : List Frame)
    (escapes : nearestHandler frames = none) :
    Handles (frames ++ [.handler key]) key := by
  apply handles_of_computed
  induction frames with
  | nil => rfl
  | cons f rest ih => cases f <;> simp_all [nearestHandler]

private theorem select_outer (key : Nat) (older : List Job)
    (absent : ∀ b ∈ Regions.markers older, b.key ≠ key) :
    List.FirstSelection.After (handlerMarker key)
      (older.map (job [.handler key]) ++ [.handler key]) [] := by
  apply List.FirstSelection.After.of_append _ (by simp [handlerMarker])
  intro changed mem
  obtain ⟨prior, present, rfl⟩ := List.mem_map.mp mem
  rw [handler_marker]
  cases prior with
  | first | execute | collect => rfl
  | handler found =>
    have ne : found ≠ key := absent (.handler found) (Regions.marker_mem_of_job present rfl)
    simp [handlerMarker, ne]

/-- Closing scope on either terminal case exposes exactly the producer's
earned answers, world, use counter and remaining allocation supply. -/
theorem finish (h : Inside key s) (finished : Exit s) (p : Program) :
    Transition p (protect key s) (close s) := by
  cases finished with
  | exhausted done =>
    have head : (protect key s).agenda = [.handler key] := by simp [protect, plug, done]
    exact .handler_done head
  | @raised reason frames older front escapes =>
    have absent : ∀ b ∈ Regions.markers older, b.key ≠ key := by
      simpa [front, Regions.markers, List.filterMap_cons, Regions.boundary] using h.absent
    have head : (protect key s).agenda =
        .execute ⟨.fault reason, frames ++ [.handler key]⟩ ::
          (older.map (job [.handler key]) ++ [.handler key]) := by
      simp [protect, plug, front, job, task]
    exact .caught head (find_outer _ _ escapes) (select_outer _ _ absent)

/-- Every ordinary step is lifted once. A root packet passes through
the handler and then through its root. The intermediate stage has not
completed and cannot masquerade as an empty search. -/
theorem lift_step (taken : step p s = some t) (key : Nat) :
    advance p 1 (protect key s) = protect key t ∨
      ((advance p 1 (protect key s)).agenda ≠ [] ∧ advance p 2 (protect key s) = protect key t) := by
  have move := (step_iff_transition ..).mp taken
  cases isRoot : rootPacket s with
  | none =>
    have placed := transition_plug move isRoot [.handler key] [.handler key] s.answers
    left
    unfold protect
    rw [PeTTaFirst.quiet_answers move isRoot]
    simp only [advance, BoundedDeterministicRun.run.eq_2, placed.computed,
      BoundedDeterministicRun.run.eq_1]
  | some a =>
    right
    unfold rootPacket at isRoot
    split at isRoot
    · rename_i value more older front
      simp only [step, front, returnAnswer, Option.some.injEq] at taken
      rw [← taken]
      cases more <;>
        simp [protect, plug, advance, BoundedDeterministicRun.run, step, front, job, task,
          returnAnswer, laterAnswers]
    · cases isRoot

theorem Inside.step (h : Inside key s) (taken : step p s = some t) : Inside key t := by
  have next := h.advance p 1
  simpa only [advance, BoundedDeterministicRun.run.eq_2, taken,
    BoundedDeterministicRun.run.eq_1] using next

/-- Attaching a caller cannot supply a missing result of an ordinary
phase. Whether placement succeeds depends only on the returned frames. -/
private theorem not_placeable {x : Option Unifying.Configuration}
    {frames : List Frame} {older : List Job}
    (no : (x.bind fun v => enqueuePhase s v frames older) = none)
    (t : State) (outer : List Frame) (extra : List Job) :
    (x.bind fun v => enqueuePhase t v outer extra) = none := by
  cases x with
  | none => rfl
  | some v =>
    cases h : v.frames with
    | nil => simp [enqueuePhase, h] at no
    | cons frame rest =>
      cases rest with
      | nil => cases frame <;> simp [enqueuePhase, h] at no ⊢
      | cons => simp [enqueuePhase, h]

/-- Only a fault may wake an outer handler. A failed attempt to obtain a
phase or an interrupted unifier has no such transition. -/
theorem interrupted (h : Inside key s) (stuck : step p s = none) (waiting : ¬ Exit s) :
    step p (protect key s) = none := by
  cases front : s.agenda with
  | nil => exact (waiting (.exhausted front)).elim
  | cons j older =>
    cases j with
    | collect | first | handler => simp [step, front] at stuck
    | execute task0 =>
      obtain ⟨control, frames⟩ := task0
      have fits : Regions.framesFit (Regions.markers older) frames :=
        (Regions.head_and_tail h.valid front).1
      have placed : (protect key s).agenda =
          .execute ⟨control, frames ++ [.handler key]⟩ ::
            (older.map (job [.handler key]) ++ [.handler key]) := by
        simp [protect, plug, front, job, task]
      by_cases ordinary : phaseControl control = true
      · rw [step_phase _ _ _ _ front ordinary] at stuck
        rw [step_phase _ _ _ _ placed ordinary]
        exact not_placeable stuck _ _ _
      · cases intercepted_of_not_phase control ordinary with
        | sequence | collection | first => simp [step, front] at stuck
        | fault reason =>
          cases handler : nearestHandler frames with
          | none => exact (waiting (.raised front handler)).elim
          | some inner =>
            have handled := handles_of_computed frames inner handler
            obtain ⟨_, closed⟩ := Regions.handler_resolves handled fits
            rw [(Transition.caught front handled closed).computed] at stuck
            cases stuck
        | returned answers =>
          cases answers with
          | nil => simp [step, front] at stuck
          | cons a rest =>
            have found : Regions.framesFit (Regions.markers (laterAnswers rest frames older)) frames := by
              rw [Regions.markers_later_answers]
              exact fits
            cases frames with
            | nil => simp [step, front, returnAnswer] at stuck
            | cons f caller =>
              cases f with
              | source f =>
                simp only [step, front, returnAnswer, bind] at stuck
                simp only [step, placed, List.cons_append, returnAnswer, bind]
                exact not_placeable stuck _ _ _
              | handler => simp [step, front, returnAnswer] at stuck
              | first k =>
                obtain ⟨_, cut⟩ := Regions.first_resolves found
                rw [(Transition.answer front (.first cut)).computed] at stuck
                cases stuck
              | collection k =>
                obtain ⟨_, change⟩ := Regions.collection_resolves (answer := a) found
                rw [(Transition.answer front (.collection change)).computed] at stuck
                cases stuck


/-! ## Preservation and reflection of completion -/

private theorem closed_at (p : Program) (h : Inside key s) (done : Exit s) (n : Nat) :
    advance p (n+1) (protect key s) = close s := by
  have move := (finish h done p).computed
  rw [show n+1 = 1+n by omega, advance_add]
  have first : advance p 1 (protect key s) = close s := by
    simp only [advance, BoundedDeterministicRun.run.eq_2, move, BoundedDeterministicRun.run.eq_1]
  rw [first]
  exact advance_finished ..

private theorem following (taken : step p s = some t) (n : Nat) :
    advance p (n+1) s = advance p n t := by
  simp only [advance, BoundedDeterministicRun.run.eq_2, taken]

theorem preserve (h : Inside key s) (done : Exit (advance p n s)) :
    ∃ i, advance p i (protect key s) = close (advance p n s) := by
  induction n generalizing s with
  | zero => exact ⟨1, closed_at p h done 0⟩
  | succ n ih =>
    cases taken : step p s with
    | none =>
      have frozen : advance p (n+1) s = s := BoundedDeterministicRun.run_of_none _ _ taken _
      rw [frozen] at done ⊢
      exact ⟨1, closed_at p h done 0⟩
    | some t =>
      rw [following taken] at done ⊢
      obtain ⟨i, reached⟩ := ih (Inside.step h taken) done
      rcases lift_step taken key with move | ⟨_, move⟩
      · exact ⟨1+i, by rw [advance_add, move, reached]⟩
      · exact ⟨2+i, by rw [advance_add, move, reached]⟩

theorem reflect (h : Inside key s) (done : (advance p n (protect key s)).agenda = []) :
    ∃ i, Exit (advance p i s) ∧ advance p n (protect key s) = close (advance p i s) := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    cases n with
    | zero => exact (protect_open key s done).elim
    | succ n =>
      cases taken : step p s with
      | none =>
        by_cases exit : Exit s
        · exact ⟨0, exit, closed_at p h exit n⟩
        · have blocked := interrupted h taken exit
          have frozen : advance p (n+1) (protect key s) = protect key s :=
            BoundedDeterministicRun.run_of_none _ _ blocked _
          rw [frozen] at done
          exact (protect_open key s done).elim
      | some t =>
        have next := Inside.step h taken
        rcases lift_step taken key with move | ⟨waiting, move⟩
        · have skip : advance p (n+1) (protect key s) = advance p n (protect key t) := by
            rw [Nat.add_comm n 1, advance_add, move]
          rw [skip] at done ⊢
          obtain ⟨i, exit, last⟩ := ih n (by omega) next done
          exact ⟨i+1, by rwa [following taken], by rwa [following taken]⟩
        · cases n with
          | zero => exact (waiting done).elim
          | succ n =>
            have skip : advance p (n+1+1) (protect key s) = advance p n (protect key t) := by
              rw [show n+1+1 = 2+n by omega, advance_add, move]
            rw [skip] at done ⊢
            obtain ⟨i, exit, last⟩ := ih n (by omega) next done
            exact ⟨i+1, by rwa [following taken], by rwa [following taken]⟩

/-- The guarded run ends precisely when the original producer ends or
raises. `close` removes only the abandoned jobs, without resetting
answers, world, bindings or fresh supply. -/
theorem recover_iff (h : Inside key s) :
    (∃ i, Streaming.run p i (protect key s) = .complete z) ↔
      ∃ n, Exit (advance p n s) ∧ z = close (advance p n s) := by
  constructor
  · rintro ⟨i, done⟩
    obtain ⟨last, rfl⟩ := (PeTTaFirst.observe_complete ..).mp done
    exact reflect h last
  · rintro ⟨n, done, rfl⟩
    obtain ⟨i, hit⟩ := preserve h done
    exact ⟨i, by rw [Streaming.run, hit]; rfl⟩

def body (w : World) (key : Nat) (ctrl : Unifying.Control) : State :=
  ⟨w, [.execute ⟨ctrl, []⟩], [], key+1⟩

theorem reserved (w : World) (key : Nat) (ctrl : Unifying.Control) :
    Inside key (body w key ctrl) := by
  refine ⟨?_, Nat.lt_succ_self _, ?_⟩ <;>
    simp [body, Regions.WellFormed, Regions.valid, Regions.markers, List.filterMap_cons,
      Regions.ordered, Regions.linked, Regions.jobFits, Regions.framesFit, Regions.boundary]

theorem open_handler (p : Program) (w : World) (key : Nat) (ctrl : Unifying.Control)
    (z : State) :
    (∃ i, Streaming.run p i (openHandler ⟨w, [], [], key⟩ ctrl [] []) = .complete z) ↔
      ∃ n, Exit (advance p n (body w key ctrl)) ∧ z = close (advance p n (body w key ctrl)) :=
  recover_iff (reserved ..)

/-! ## Trace readback -/

open Mettapedia.Logic.ConstraintTypes (Trace)

/-- The endpoint observation records all packets and one final world.
It does not attempt to reconstruct the intermediate sequence of effects. -/
def endpoint (s : State) : Quiet.Run Answer Effects.Fault World :=
  (Trace.ofAnswers s.answers).append (.effect s.world
    (match observe s with
     | .complete _ => .done
     | .suspended _ => .fault .pending
     | .fault e _ => .fault (.raised e)))

theorem exit_iff (s : State) :
    Exit s ↔ (Quiet.quiet (endpoint s)).terminalFault = none := by
  constructor
  · intro h
    rw [Quiet.quiet_terminal, Quiet.pending?, endpoint, Trace.fault_append_ofAnswers]
    cases h with
    | exhausted done => simp [observe, done, Trace.terminalFault]
    | raised front escapes => simp [observe, front, escapes, Trace.terminalFault]
  · rw [Quiet.quiet_terminal, Quiet.pending?, endpoint, Trace.fault_append_ofAnswers]
    cases tag : observe s with
    | complete t => exact fun _ => .exhausted ((PeTTaFirst.observe_complete ..).mp tag).1
    | suspended => simp [Trace.terminalFault]
    | fault reason t =>
      intro _
      unfold observe at tag
      split at tag
      · cases tag
      · rename_i cause frames older front
        cases found : nearestHandler frames with
        | none => exact .raised front found
        | some k => simp [found] at tag
      · cases tag

theorem endpoint_readback (s : State) (done : Exit s) :
    endpoint (close s) = Quiet.quiet (endpoint s) := by
  have clean : (Trace.ofAnswers s.answers : Quiet.Run Answer Effects.Fault World).terminalFault = none := by
    have eq := Trace.fault_append_ofAnswers s.answers
      (.done : Quiet.Run Answer Effects.Fault World)
    rw [Trace.append_done] at eq
    exact eq
  rw [endpoint, endpoint, Quiet.quiet, Quiet.handle_append _ _ clean]
  cases done with
  | exhausted finished => simp [observe, close, finished]; rfl
  | raised front escapes => simp [observe, close, front, escapes]; rfl

theorem observation_iff (h : Inside key s) :
    (∃ i, Streaming.run p i (protect key s) = .complete z) ↔
      ∃ n, (Quiet.quiet (endpoint (advance p n s))).terminalFault = none ∧
        z = close (advance p n s) ∧
        endpoint z = Quiet.quiet (endpoint (advance p n s)) := by
  rw [recover_iff h]
  constructor
  · rintro ⟨n, done, rfl⟩
    exact ⟨n, (exit_iff _).mp done, rfl, endpoint_readback _ done⟩
  · rintro ⟨n, done, same, _⟩
    exact ⟨n, (exit_iff _).mpr done, same⟩

/-- The actual source handler drops the job after the error, even though
per-branch recovery could deliver it. -/
theorem cutoff_control (p : Program) (w : World) (key : Nat)
    (a b : Answer) (reason : Effects.Fault) :
    let ctrl := Unifying.Control.sequence [.returned [a], .fault reason, .returned [b]] []
    (∃ i, Streaming.run p i (openHandler ⟨w, [], [], key⟩ ctrl [] []) =
      .complete ⟨w, [], [a], key+1⟩) ∧
    (Quiet.perBranch [Quiet.yields a, .fault (.raised reason),
      Quiet.yields b] : Quiet.Run Answer Effects.Fault World).answers = [a,b] := by
  refine ⟨?_, rfl⟩
  rw [open_handler]
  exact ⟨2, .raised rfl rfl, rfl⟩

end Mettapedia.Languages.MeTTa.PeTTa.QuietStreaming
