module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeObserverInstruction
public import Mettapedia.Machines.TIsa.StoreInstructions.SymbolicFiringCode

/-!
# Derive the observation tape from a selected firing

The decoded tests are the opened checks and collections of
the calculus, not a second collection policy. The actual
observation verdict agrees with the firing decision when
the preceding resolution provides the principal answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.FiringObserverProgram

open Mettapedia.Logic.LP
open Derivation.SymbolicFiring (Rules LiveWorld Attempt problem evaluateInferred)
open SymbolicExecution (storeOf Goal)
open SymbolicFiringCode (collectPatterns checked accepts seen)
open ObserverTape (Tape Claim)
open NativeObserverInstruction (Instruction count allocate)

universe u p
variable {σ : LPSignature.{u,u,p,u}} {rules : Rules σ} {before : LiveWorld σ}

def compile (trial : Attempt rules before) : Tape (Term σ) :=
  ObserverTape.compile (ObserverTape.tasks (SymbolicPrepared.body trial).checks (collectPatterns trial))

theorem goals (trial : Attempt rules before) :
    (compile trial).operations.map (fun op => Goal.perform (op.goal (patterns := (compile trial).roots))) =
      SymbolicTestCode.checks (SymbolicPrepared.body trial).checks ++ SymbolicTestCode.collects (collectPatterns trial) := by
  have lowered : (compile trial).goals.map Goal.perform =
      SymbolicTestCode.checks (SymbolicPrepared.body trial).checks ++ SymbolicTestCode.collects (collectPatterns trial) := by
    rw [compile, ObserverTape.compile_exact]
    simp only [ObserverTape.tasks, List.map_append, List.map_map, Function.comp_def, ObserverTape.Task.goal,
      SymbolicTestCode.checks, SymbolicTestCode.collects]
  simpa only [Tape.goals, List.map_map, Function.comp_def] using lowered

def native (trial : Attempt rules before) :
    List (Instruction (compile trial).roots.length (count (compile trial).operations)) :=
  allocate (compile trial).operations 0 (by simp)

theorem native_goals (trial : Attempt rules before) :
    ((native trial).map Instruction.op) = (compile trial).operations :=
  NativeObserverInstruction.allocate_exact _ _ _

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

theorem report (trial : Attempt rules before) (answer : Subst σ) :
    ObserverTape.observe (patterns := (compile trial).roots) answer (storeOf before).occurrences
      ((native trial).map Instruction.op) = if accepts trial answer then some (seen trial answer) else none := by
  rw [native_goals]
  have evidence := ObserverTape.observe_exact (patterns := (compile trial).roots) (compile trial).operations answer
    before.state.knowledge (storeOf before) (checked trial answer) rfl
  rw [goals, SymbolicFiringCode.observer_phase, SymbolicFiringCode.checked_seen_empty] at evidence
  simp only [List.nil_append] at evidence
  cases allowed : accepts trial answer with
  | false =>
    simp only [allowed, Bool.false_eq_true, ite_false] at evidence
    simp only [Bool.false_eq_true, ite_false]
    exact Option.map_eq_none_iff.mp evidence.symm
  | true =>
    simp only [allowed, ite_true] at evidence
    simp only [ite_true]
    obtain ⟨claims, answer, exact⟩ := Option.map_eq_some_iff.mp evidence.symm
    have equal := congrArg (fun m : Derivation.Match (Term σ) (SymbolicExecution.Work σ) => m.seen) exact
    exact answer.trans (congrArg some equal)

theorem verdict (trial : Attempt rules before) (answer : Subst σ)
    (principal : unifyTotal (problem trial.seed) = some answer) :
    (ObserverTape.observe (patterns := (compile trial).roots) answer (storeOf before).occurrences
      ((native trial).map Instruction.op)).isSome = (evaluateInferred trial.seed).isSome := by
  rw [report, SymbolicFiringCode.source_decision, principal]
  cases decision : accepts trial answer <;> simp [decision]

end Mettapedia.Machines.TIsa.StoreInstructions.FiringObserverProgram
