module

public import Mettapedia.GSLT.Compilation.AnswerSearch.PeTTaCollection
public import Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealizationLaws

/-!
# Consecutive branches of a streaming agenda

A completed left branch hands the actual reached world to the right
branch. An unfinished left branch keeps the right branch dormant. The
transition count splits at the first empty agenda, so that replaying a
bound that exceeds the left cost does not consume any work twice.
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

def beginWith (w : World) (key : Nat) (control : Unifying.Control) (K : List Frame) : State :=
  ⟨w, [.execute ⟨control, K⟩], [], key⟩

def evaluate (w : World) (key : Nat) (env : Subst) (e : Atom) (K : List Frame) : State :=
  beginWith w key (.evaluate env e) K

def giveBack (w : World) (key : Nat) (a : Answer) (K : List Frame) : State :=
  beginWith w key (.returned [a]) K

def resume (later : List Job) (s : State) : State :=
  ⟨s.world, later, [], s.nextBoundary⟩

def appendJobs (later : List Job) (earned : List Answer) (s : State) : State :=
  {s with agenda := s.agenda ++ later, answers := earned ++ s.answers}

private theorem map_empty (js : List Job) : js.map (job []) = js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    cases j <;> simp [job, task, ih]

theorem append_as_plug (later : List Job) (earned : List Answer) (s : State) :
    appendJobs later earned s = plug [] later (earned ++ s.answers) s := by
  simp [appendJobs, plug, map_empty]

theorem append_step (move : Transition p s t) (later : List Job) (earned : List Answer) :
    Transition p (appendJobs later earned s) (appendJobs later earned t) := by
  cases head : rootPacket s with
  | none =>
    rw [append_as_plug, append_as_plug, PeTTaFirst.quiet_answers move head]
    exact transition_plug move head ..
  | some a =>
    unfold rootPacket at head
    split at head
    · rename_i value more older opening
      have stepTaken := move.computed
      simp only [step, opening, returnAnswer, Option.some.injEq] at stepTaken
      rw [← stepTaken]
      apply (step_iff_transition ..).mp
      cases more <;> simp [step, appendJobs, opening, returnAnswer, laterAnswers, List.append_assoc]
    · cases head

theorem append_advance_one (p : Program) (wf : Regions.WellFormed s)
    (openJobs : s.agenda ≠ []) (later : List Job) (earned : List Answer) :
    advance p 1 (appendJobs later earned s) = appendJobs later earned (advance p 1 s) := by
  cases taken : step p s with
  | none =>
    have stuck : step p (appendJobs later earned s) = none := by
      rw [append_as_plug]
      exact PeTTaFirst.stuck_under_delimiter [] _ _ rfl wf openJobs taken
    simp [advance, BoundedDeterministicRun.run, stuck, taken]
  | some t =>
    have moved := append_step ((step_iff_transition ..).mp taken) later earned
    simp [advance, BoundedDeterministicRun.run, taken, moved.computed]

theorem append_up_to (wf : Regions.WellFormed s) (waiting : ∀ i < n, (advance p i s).agenda ≠ [])
    (later : List Job) (earned : List Answer) :
    advance p n (appendJobs later earned s) = appendJobs later earned (advance p n s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [advance_add p n 1, ih (fun i lt => waiting i (by omega)),
        append_advance_one p (Regions.advance_wellFormed p n s wf) (waiting n (by omega)),
        advance_add p n 1]

theorem never_later (pending : (advance p n s).agenda ≠ []) :
    ∀ i < n, (advance p i s).agenda ≠ [] := by
  intro i lt done
  exact pending (by rw [advance_stable done n (by omega), done])

theorem first_end (done : (advance p n s).agenda = []) :
    ∃ i ≤ n, advance p i s = advance p n s ∧ ∀ j < i, (advance p j s).agenda ≠ [] := by
  induction n with
  | zero => exact ⟨0, le_rfl, rfl, by simp⟩
  | succ n ih =>
    by_cases earlier : (advance p n s).agenda = []
    · obtain ⟨i, le, same, first⟩ := ih earlier
      exact ⟨i, by omega, same.trans (advance_stable earlier _ (by omega)).symm, first⟩
    · refine ⟨n+1, le_rfl, rfl, ?_⟩
      intro i lt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with lt | rfl
      · exact never_later earlier _ lt
      · exact earlier

theorem skip_earlier (p : Program) (wf : Regions.WellFormed s) (earned : List Answer) (n : Nat) :
    advance p n (appendJobs [] earned s) = appendJobs [] earned (advance p n s) := by
  by_cases done : (advance p n s).agenda = []
  · obtain ⟨i, le, same, first⟩ := first_end done
    have reached := append_up_to wf first [] earned
    rw [same] at reached
    have closed : (advance p i (appendJobs [] earned s)).agenda = [] := by
      rw [reached]
      simp [appendJobs, done]
    rw [advance_stable closed n le, reached]
  · exact append_up_to wf (never_later done) [] earned

theorem append_pending (wf : Regions.WellFormed s)
    (pending : (advance p n s).agenda ≠ []) (later : List Job) :
    advance p n (appendJobs later [] s) = appendJobs later [] (advance p n s) :=
  append_up_to wf (never_later pending) _ _

theorem report_pending {s : State} (pending : s.agenda ≠ []) (later : List Job) :
    report (appendJobs later [] s) = report s := by
  simp [appendJobs, report, pending]

theorem report_prior (earned : List Answer) (s : State) :
    report (appendJobs [] earned s) = (report s).prepend earned := by
  unfold report
  simp only [appendJobs, List.append_nil]
  split <;> rfl

theorem append_finished (wf : Regions.WellFormed s) (later : List Job)
    (done : (advance p n s).agenda = [])
    (first : ∀ j < n, (advance p j s).agenda ≠ [])
    (wfRight : Regions.WellFormed (resume later (advance p n s))) (k : Nat) :
    advance p (n+k) (appendJobs later [] s) =
      appendJobs [] (advance p n s).answers (advance p k (resume later (advance p n s))) := by
  rw [advance_add, append_up_to wf first, ← skip_earlier _ wfRight]
  have eq : appendJobs later [] (advance p n s) =
      appendJobs [] (advance p n s).answers (resume later (advance p n s)) := by
    simp [appendJobs, resume, done]
  rw [eq]

theorem append_after (wf : Regions.WellFormed s) (later : List Job)
    (done : (advance p n s).agenda = [])
    (wfRight : Regions.WellFormed (resume later (advance p n s))) (k : Nat) :
    ∃ i, advance p i (appendJobs later [] s) =
      appendJobs [] (advance p n s).answers (advance p k (resume later (advance p n s))) := by
  obtain ⟨i, _, same, first⟩ := first_end done
  rw [← same] at done wfRight ⊢
  exact ⟨_, append_finished wf _ done first wfRight k⟩


/-- Only plain source frames can occur in an isolated caller.
Internal kernels can still allocate their own delimiters. -/
structure Caller (K : List Frame) : Prop where
  fits : Regions.framesFit [] K
  unhandled : nearestHandler K = none

theorem Caller.nil : Caller [] := ⟨by trivial, rfl⟩

theorem Caller.push {K : List Frame} (ok : Caller K) (f : Unifying.Frame) :
    Caller (.source f :: K) := ⟨ok.fits, ok.unhandled⟩

theorem began {K : List Frame} (ok : Caller K) (w : World) (key : Nat) (c : Unifying.Control) :
    Regions.WellFormed (beginWith w key c K) := by
  simp [beginWith, Regions.WellFormed, Regions.valid, Regions.markers, List.filterMap_cons,
    Regions.boundary, Regions.ordered, Regions.linked, Regions.jobFits, ok.fits]

theorem advanced_one {s t : State} (h : step p s = some t) (n : Nat) :
    advance p (n+1) s = advance p n t := by
  simp only [advance, BoundedDeterministicRun.run.eq_2, h]

theorem initial_report (w : World) (key : Nat) (c : Unifying.Control) (K : List Frame) :
    report (beginWith w key c K) = .more [] := rfl

end Mettapedia.GSLT.Compilation.AnswerSearch.StreamingRealization
