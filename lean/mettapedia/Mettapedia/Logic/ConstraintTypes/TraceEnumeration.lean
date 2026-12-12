module

public import Mettapedia.Logic.ConstraintTypes.TraceAnswers
public import Mettapedia.Logic.ConstraintTypes.TraceProgress

/-!
# Resuming ordered enumeration

One branch is explored to its own observation boundary before advancing to
the next index. A branch which raises ends the enumeration. An administrative
window ends instead with the next index and the state needed to continue;
resuming it does not repeat any earlier answers or effects.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.ConstraintTypes.Trace.Enumeration

variable {State Answer Fault Effect : Type}

inductive Stop (State Fault : Type) where
  | branch (fault : Fault)
  | pending (state : State) (next : Nat)

structure Round (State Answer Fault Effect : Type) where
  observed : Trace Answer Fault Effect
  after : State

abbrev Visit (State Answer Fault Effect : Type) := State → Nat → Round State Answer Fault Effect
abbrev Search (State Answer Fault Effect : Type) := Trace Answer (Stop State Fault) Effect

/-- A pending marker is not a completed run, even when no branch has yet
produced an answer. The reached state threads non-backtrackable observations
between branches. The visited action owns the implementation of that state. -/
def run (visit : Visit State Answer Fault Effect) : Nat → State → Nat → Search State Answer Fault Effect
  | 0, state, index => .fault (.pending state index)
  | budget + 1, state, index =>
    let round := visit state index
    (round.observed.mapFault Stop.branch).append (run visit budget round.after (index + 1))

def resume (visit : Visit State Answer Fault Effect) (budget : Nat) :
    Search State Answer Fault Effect → Search State Answer Fault Effect :=
  Trace.continueFault fun
  | .branch reason => .fault (.branch reason)
  | .pending state next => run visit budget state next

private theorem resume_append (visit : Visit State Answer Fault Effect) (budget : Nat)
    (branch : Trace Answer Fault Effect) (rest : Search State Answer Fault Effect) :
    resume visit budget ((branch.mapFault Stop.branch).append rest) =
      (branch.mapFault Stop.branch).append (resume visit budget rest) :=
  Trace.continueFault_append_mapFault _ _ _ _ (fun _ => rfl)

theorem resume_exact (visit : Visit State Answer Fault Effect) (state : State) (next budget more : Nat) :
    resume visit more (run visit budget state next) = run visit (budget + more) state next := by
  induction budget generalizing state next with
  | zero => simp only [run, resume, Trace.continueFault, Nat.zero_add]
  | succ depth ih =>
    rw [Nat.succ_add, run, run, resume_append, ih]

def CanResume : Stop State Fault → Prop
  | .branch _ => False
  | .pending _ _ => True

theorem resume_progress (visit : Visit State Answer Fault Effect) (budget : Nat)
    (before : Search State Answer Fault Effect) : Progress CanResume before (resume visit budget before) := by
  induction before with
  | done => exact .done
  | fault error =>
    cases error with
    | branch reason => exact .fault (Stop.branch (State := State) reason)
    | pending state next => exact .reopen trivial (run visit budget state next)
  | answer value _ ih => exact .answer value ih
  | effect event _ ih => exact .effect event ih

theorem run_extends (visit : Visit State Answer Fault Effect) (state : State) (next budget more : Nat) :
    Progress CanResume (run visit budget state next) (run visit (budget + more) state next) := by
  rw [← resume_exact]
  exact resume_progress visit more _

theorem effect_prefix_after_resume (visit : Visit State Answer Fault Effect) (budget : Nat)
    (before : Search State Answer Fault Effect) :
    ∃ suffix, (resume visit budget before).effects = before.effects ++ suffix := by
  induction before with
  | done => exact ⟨[], rfl⟩
  | fault error => exact ⟨(resume visit budget (.fault error)).effects, rfl⟩
  | answer _ _ ih => exact ih
  | effect event _ ih =>
    obtain ⟨suffix, retains⟩ := ih
    exact ⟨suffix, congrArg (List.cons event) retains⟩

theorem run_never_completes_as_failure (visit : Visit State Answer Fault Effect) (state : State) (budget next : Nat) :
    (run visit budget state next).terminalFault.isSome = true := by
  induction budget generalizing state next with
  | zero => rfl
  | succ depth ih =>
    unfold run
    have terminal : ∀ (branch : Trace Answer Fault Effect) (rest : Search State Answer Fault Effect),
        rest.terminalFault.isSome = true → ((branch.mapFault Stop.branch).append rest).terminalFault.isSome = true := by
      intro branch rest stopped
      induction branch with
      | done => exact stopped
      | fault _ => rfl
      | answer _ _ preserves | effect _ _ preserves => exact preserves
    exact terminal _ _ (ih _ _)

end Mettapedia.Logic.ConstraintTypes.Trace.Enumeration
