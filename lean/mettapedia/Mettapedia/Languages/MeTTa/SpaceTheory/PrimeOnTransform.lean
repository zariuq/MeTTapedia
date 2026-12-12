module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NeedMachineRounds
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NeedMachineEntry
public import Mettapedia.GSLT.Contracts.OccurrenceExecution
public import Mettapedia.OSLF.Framework.GSLTTypeSynthesis

/-!
# Prime's fixed-program Need evaluation on Transform

A settled Transform round is one instruction of the independent source
theory. The round can contain several actual firings, but its terminal
answer is not available before publication. This preserves the source
clock, not a count of the implementation's internal copy steps.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PrimeOnTransform

open Mettapedia.GSLT
open Mettapedia.GSLT.Contracts.OccurrenceExecution
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand)
open Mettapedia.GSLT.IndexedOperational (ExecutionPath)
open Mettapedia.Machines.BranchLocalNeed
open CallTimeChoice (Program Store Comp Val)
open CallTimeChoiceInstructions (Control Instruction)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NeedMachine
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)

def source (program : Program) : GSLT := equalityGSLT Control (Instruction program)

def theory (program : Program) : GSLT := equalityGSLT (ReadyState program) Round

def initial (program : Program) (store : Store) (env : List (Val Nat)) (code : Comp) :
    ReadyState program :=
  ⟨entry store env code, .running 1 (fun _ => store) _ (entry_running store env code), rfl⟩

def Shows {program : Program} (c : Control) (s : ReadyState program) : Prop :=
  s.decode = c

theorem matchingSteps (program : Program) :
    MatchingSteps (source := source program) (target := theory program) Shows := by
  constructor
  · intro c c' ready same step
    have instruction : Instruction program ready.decode c' := by
      rw [show ready.decode = c from same]
      exact step
    obtain ⟨after, round, decoded⟩ := ready.realize instruction
    exact ⟨after, round, decoded⟩
  · intro c ready after same round
    have instruction := Round.reflect round
    rw [show ready.decode = c from same] at instruction
    exact ⟨after.decode, instruction, rfl⟩

/-- A completion reports all occurrences, in order and with their own
branch stores unless the caller chooses a coarser readout. -/
def view {Answer : Type} (inspect : CallTimeChoice.Result → Answer) : Control → Option (List Answer)
  | .returned results [] => some (results.map inspect)
  | _ => none

theorem prime_reports_iff {Answer : Type} (program : Program) (store : Store)
    (env : List (Val Nat)) (code : Comp) (inspect : CallTimeChoice.Result → Answer)
    (demand : Demand) (answer : Contracts.OccurrenceObservers.Result Answer demand) :
    reports (completed (sys := source program) (view inspect) (fun out => out.isSome)
      settlingBatch (.task (.eval store env code) [])) demand answer ↔
    reports (readCompleted (sys := theory program) (ofTerm Shows (view inspect))
      (fun out => out.isSome) settlingBatch (initial program store env code)) demand answer := by
  exact reports_shown_iff (view inspect) (matchingSteps program)
    (fun first second => congrArg (view inspect) (first.symm.trans second))
    (show Shows (.task (.eval store env code) []) (initial program store env code) from rfl)
    (fun out => out.isSome) settlingBatch demand answer

private theorem fromPath {program : Program} {before after : Control}
    (path : CallTimeChoiceInstructions.Path program before after) :
    Nonempty (ExecutionPath (source program) before after) := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨.refl _⟩
  | head edge path ih => obtain ⟨run⟩ := ih; exact ⟨.cons ⟨edge⟩ run⟩

private theorem toPath {program : Program} {before after : Control}
    (run : ExecutionPath (source program) before after) :
    CallTimeChoiceInstructions.Path program before after := by
  induction run with
  | refl => exact .refl
  | cons edge _ ih => exact ih.head edge.down

private theorem finalShape {Answer : Type} {inspect : CallTimeChoice.Result → Answer}
    {c : Control} (finished : (view inspect c).isSome) :
    ∃ results, c = .returned results [] := by
  cases c with
  | task => simp [view] at finished
  | returned results stack =>
    cases stack with
    | nil => exact ⟨results, rfl⟩
    | cons => simp [view] at finished

private theorem pendingOfStep {Answer : Type} (inspect : CallTimeChoice.Result → Answer)
    {program : Program} {before after : Control} (step : (source program).Step before after) :
    view inspect before = none := by
  cases before with
  | task => rfl
  | returned results stack =>
    cases stack with
    | nil => cases (show Instruction program (.returned results []) after from step)
    | cons => rfl

/-- Ordered completion agrees with the source's big-step judgment, even when
the chosen readout forgets some of the result store. This theorem does not
count a stuck computation as a successful empty answer. -/
theorem ordered_source_iff {Answer : Type} (program : Program) (store : Store)
    (env : List (Val Nat)) (code : Comp) (inspect : CallTimeChoice.Result → Answer)
    (answer : List Answer) :
    reports (completed (sys := source program) (view inspect) (fun out => out.isSome)
      settlingBatch (.task (.eval store env code) [])) .ordered answer ↔
    ∃ results, CallTimeChoice.Derives program (.eval store env code) results ∧ results.map inspect = answer := by
  constructor
  · rintro ⟨_, ⟨finish, run, ended, rfl⟩, seen⟩
    obtain ⟨results, rfl⟩ := finalShape ended
    have flat := flattened_settling_batch (view inspect) (pendingOfStep inspect) run rfl
      (show view inspect (.returned results []) = some (results.map inspect) from rfl)
    exact ⟨results, (CallTimeChoiceInstructions.source_iff_instruction_path _ _ _).mpr (toPath run),
      flat.symm.trans seen⟩
  · rintro ⟨results, derived, rfl⟩
    obtain ⟨run⟩ := fromPath
      ((CallTimeChoiceInstructions.source_iff_instruction_path _ _ _).mp derived)
    refine ⟨_, ⟨.returned results [], run, rfl, rfl⟩, ?_⟩
    exact flattened_settling_batch (view inspect) (pendingOfStep inspect) run rfl rfl

end Mettapedia.Languages.MeTTa.SpaceTheory.PrimeOnTransform
