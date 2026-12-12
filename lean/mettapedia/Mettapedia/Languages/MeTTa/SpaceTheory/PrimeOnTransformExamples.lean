module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PrimeOnTransform
public import Mettapedia.Machines.BranchLocalNeed.CallTimeChoiceInstructionControls

/-!
# Observing Prime's selected Transform rounds

These examples distinguish sharing from resampling, preserve duplicate
answers, and distinguish a silent source tick from a published result.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PrimeOnTransform.Examples

open Mettapedia.GSLT
open Contracts.OccurrenceExecution
open Contracts.OccurrenceObservers (Demand Result)
open IndexedOperational (ExecutionPath)
open Mettapedia.Machines.BranchLocalNeed
open CallTimeChoice (Comp Outcome Program Store)
open CallTimeChoiceInstructions (Control Instruction)
open CallTimeChoiceInstructions.Controls

def withTrace (result : CallTimeChoice.Result) : Outcome × List Nat :=
  (result.1, result.2.trace)

def reportsWithTrace (program : Program) (code : Comp)
    (demand : Demand) (answer : Result (Outcome × List Nat) demand) : Prop :=
  reports (readCompleted (sys := theory program) (ofTerm Shows (view withTrace))
    (fun out => out.isSome) settlingBatch (initial program Store.empty [] code)) demand answer

theorem ordered_of_execution {program : Program} {fuel : Nat} {code : Comp}
    {values : List (Outcome × List Nat)} (ran : execute program fuel code = some values)
    (answer : List (Outcome × List Nat)) :
    reportsWithTrace program code .ordered answer ↔ answer = values := by
  obtain ⟨results, derived, read⟩ :=
    every_executed_observation_has_a_source_derivation program fuel code values ran
  change results.map withTrace = values at read
  refine (prime_reports_iff program Store.empty [] code withTrace .ordered answer).symm.trans
    ((ordered_source_iff program Store.empty [] code withTrace answer).trans ?_)
  constructor
  · rintro ⟨actual, source, rfl⟩
    rw [source.deterministic derived, read]
  · rintro rfl
    exact ⟨results, derived, read⟩

theorem duplicate_answers :
    reportsWithTrace [] (.choose (.ret (.sym 1)) (.ret (.sym 1))) .ordered
      [(.ok (.sym 1), []), (.ok (.sym 1), [])] :=
  (ordered_of_execution equal_alternatives_keep_two_occurrences _).mpr rfl

theorem no_deduplicating_answers :
    ¬ reportsWithTrace [] (.choose (.ret (.sym 1)) (.ret (.sym 1))) .ordered [(.ok (.sym 1), [])] := by
  rw [ordered_of_execution equal_alternatives_keep_two_occurrences]
  simp

theorem reused_need_emits_once :
    reportsWithTrace [] (.need effectful twice) .ordered [(.ok (pair (.sym 1) (.sym 1)), [9])] :=
  (ordered_of_execution shared_effect_occurs_once _).mpr rfl

theorem need_cannot_replay_the_effect :
    ¬ reportsWithTrace [] (.need effectful twice) .ordered [(.ok (pair (.sym 1) (.sym 1)), [9, 9])] := by
  rw [ordered_of_execution shared_effect_occurs_once]
  simp

def emitAndReturn : Comp := .emit 7 (.ret (.sym 8))

private def emitted : Control := .task (.eval (Store.empty.emit 7) [] (.ret (.sym 8))) []

private def emitStart : Control := .task (.eval Store.empty [] emitAndReturn) []

private theorem emitStep : Instruction [] emitStart emitted :=
  .emit Store.empty [] 7 (.ret (.sym 8)) []

theorem emit_and_return_timed :
    reportsWithTrace [] emitAndReturn .timed [[], [(.ok (.sym 8), [7])]] := by
  apply (prime_reports_iff [] Store.empty [] emitAndReturn withTrace _ _).mp
  let finish : Control := .returned [(.ok (.sym 8), Store.empty.emit 7)] []
  let run : ExecutionPath (source []) emitStart finish :=
    .cons ⟨emitStep⟩ (.cons ⟨Instruction.ret (Store.empty.emit 7) [] (.sym 8) []⟩ (.refl finish))
  exact ⟨_, ⟨finish, run, rfl, rfl⟩, rfl⟩

theorem emit_and_return_cannot_complete_one_tick_early :
    ¬ reportsWithTrace [] emitAndReturn .timed [[(.ok (.sym 8), [7])]] := by
  intro reported
  obtain ⟨trace, ⟨after, run, done, traceEq⟩, seen⟩ :=
    (prime_reports_iff [] Store.empty [] emitAndReturn withTrace _ _).mpr reported
  have count := exact_ticks (view withTrace) settlingBatch run
  rw [traceEq] at count
  change trace = [[(.ok (.sym 8), [7])]] at seen
  rw [seen] at count
  change 1 = run.length at count
  cases run with
  | refl => cases count
  | @cons _ next _ edge rest =>
    have step : Instruction [] emitStart next := edge.down
    have same := Option.some.inj ((CallTimeChoiceInstructions.next_complete step).symm.trans
      (CallTimeChoiceInstructions.next_complete emitStep))
    subst next
    cases rest with
    | refl => cases done
    | cons second rest =>
      change 1 = (rest.length + 1) + 1 at count
      omega

end Mettapedia.Languages.MeTTa.SpaceTheory.PrimeOnTransform.Examples
