module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedMachine
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedFixtures
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCheckpointControls
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeEquationScalarReduction
public import Mettapedia.Logic.LP.TotalUnificationStructural
public import Mettapedia.Languages.MeTTa.HE.Spec.Type.RenameTypeVarsStructural
public import Mettapedia.Tools.KernelReducibleCopies

/-!
# Composed controller controls over independent source execution proofs

The source fixtures already have kernel-checked full named-call results. These
controls transport those independent results through the actual region machine,
including retained guard resumption. The larger collapse/commit reduction suite
is separate; no result from its diagnostic evaluation is assumed here.
-/


@[expose] public section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedResumptionControls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open PettaOccurrenceOverlay
open PettaCheckpointFixtures (num text services initial suspended)

def observation (operations : Services Unit) (bad : Bool) (source : State Unit) :
    Option (List Atom × List Atom) :=
  let result := (PettaInheritedMachine.machine operations (PettaCheckpointFixtures.program bad)).run
    100 (.inl (PettaInheritedContext.nest source))
  PettaInheritedFixtures.observe (result.1, PettaInheritedMachine.outcome result.2)

local macro "check_host_observation" : tactic => `(tactic|
  shared_kernel_reflexivity using [Mettapedia.Logic.LP.unifyTotalStructural_eq,
    Mettapedia.Languages.MeTTa.HE.Spec.Type.RuntimeRefinement.renameTypeVarsStructural_eq])

theorem observation_eq_source (operations : Services Unit) (bad : Bool) (source : State Unit) :
    observation operations bad source = PettaCheckpointFixtures.observation operations bad source := by
  exact congrArg PettaInheritedFixtures.observe
    (PettaInheritedMachine.run_in_host operations (PettaCheckpointFixtures.program bad) 100 source)

theorem full_named_controller_returns_the_checked_result :
    observation services false (initial false) = some ([num 4], [text "before", text "body"]) := by
  rw [observation_eq_source]
  exact PettaCheckpointControls.full_named_entry_returns_one_guarded_answer

theorem controller_refuses_the_wrong_range_after_the_effect :
    observation services true (initial true) = some ([], [text "before", text "body"]) := by
  rw [observation_eq_source]
  exact PettaCheckpointControls.bad_result_is_refused_after_its_effect

theorem lying_about_the_range_changes_the_controller_answer :
    observation PettaCheckpointFixtures.erasedRange true (initial true) =
      some ([text "wrong"], [text "before", text "body"]) := by
  rw [observation_eq_source]
  exact PettaCheckpointControls.erasing_the_declared_range_changes_the_full_named_call

def resumed : Option (List Atom × List Atom) := do
  let reached ← suspended
  observation services false reached

theorem controller_resumes_the_actual_guard_without_replay :
    resumed = some ([num 4], [text "before", text "body"]) := by
  have same : resumed = PettaCheckpointFixtures.resumed := by
    simp only [resumed, observation_eq_source, PettaCheckpointFixtures.resumed]
  rw [same]
  exact PettaCheckpointControls.resuming_the_actual_guard_does_not_replay_the_body

def replayed : Option (List Atom × List Atom) := do
  let reached ← suspended
  let start := initial false
  observation services false (start.1, {start.2 with world := reached.2.world})

theorem restarting_the_controller_repeats_the_body_effect :
    replayed = some ([num 4], [text "before", text "body", text "body"]) := by
  have same : replayed = PettaCheckpointFixtures.replayed := by
    simp only [replayed, observation_eq_source, PettaCheckpointFixtures.replayed]
  rw [same]
  exact PettaCheckpointControls.restarting_the_call_replays_the_completed_effect

theorem retained_guard_is_an_inherited_boundary :
    suspended.map (fun reached => PettaInheritedContext.boundary (PettaInheritedContext.nest reached)) = some true := by check_host_observation

theorem real_collection_entry_retains_its_actual_depth :
    PettaInheritedFixtures.readyView true false = some (2, 2, true, true) := by check_host_observation

def missing_guard_packets : Option (List Atom) := do
  let reached ← suspended
  let result := (PettaInheritedMachine.machine PettaCheckpointFixtures.missingResult
    (PettaCheckpointFixtures.program false)).run 1 (.inl (PettaInheritedContext.nest reached))
  pure (result.1.map (·.value))

def omitted_handoff_packets : Option (List Atom) := do
  let reached ← suspended
  let result := (PettaOccurrenceOverlay.machine
    (PettaInheritedContext.services PettaCheckpointFixtures.missingResult) .eagerValue
    (PettaCheckpointFixtures.program false)).run 1 (PettaInheritedContext.nest reached)
  pure (result.1.map (·.value))

theorem unavailable_inherited_guard_publishes_nothing : missing_guard_packets = some [] := by check_host_observation

theorem omitting_the_inherited_guard_publishes_without_authority :
    omitted_handoff_packets = some [num 4] := by check_host_observation

theorem reflexive_open_type_equation_is_satisfiable :
    TypeEquationSolver.check
      [((Ty.app [.sym "List", .var 0], Ty.app [.sym "List", .var 0]) : Eqn Nat)] = true := by check_host_observation

theorem different_scalar_names_remain_inconsistent :
    TypeEquationSolver.check [((Ty.sym "Number", Ty.sym "String") : Eqn Nat)] = false := by check_host_observation

theorem dropping_a_reflexive_equation_does_not_erase_the_conflict :
    TypeEquationSolver.check
      [((Ty.var 0, Ty.var 0) : Eqn Nat), (.sym "Number", .sym "String")] = false := by check_host_observation

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedResumptionControls

/-! The namespace audits observe these source equations as well as the
authored result theorems. Their realization is independent of proof sharing. -/
open Lean Elab Command in
run_cmd do
  for name in [
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedContext.flatten.eq_def,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedContext.inherit.eq_1,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedContext.inherit.eq_def,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedFixtures.entryFuel.eq_1,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedFixtures.initial.eq_1,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedFixtures.ready._sparseCasesOn_1.else_eq,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedFixtures.ready.eq_1,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedFixtures.readyView.eq_1,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedMachine.hostAction.eq_1,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedMachine.hostAction.eq_2,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedMachine.hostAction.eq_3,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedMachine.hostAction.eq_4,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedMachine.hostAction.eq_5] do
    let realized ← liftCoreM (realizeGlobalConstNoOverloadCore name)
    unless realized == name do throwError "Different equation realized for {name}"
