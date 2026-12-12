module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCheckpointFixtures
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCheckpointReturn
public import Mettapedia.Logic.LP.TotalUnificationStructural
public import Mettapedia.Languages.MeTTa.HE.Spec.Type.RenameTypeVarsStructural
public import Mettapedia.Tools.KernelReducibleCopies

/-! # Full named-call controls for result checking and retained resumption -/


@[expose] public section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCheckpointControls

open PettaCheckpointFixtures

local macro "check_host_observation" : tactic => `(tactic|
  shared_kernel_reflexivity using [Mettapedia.Logic.LP.unifyTotalStructural_eq,
    Mettapedia.Languages.MeTTa.HE.Spec.Type.RuntimeRefinement.renameTypeVarsStructural_eq])

theorem full_named_entry_returns_one_guarded_answer :
    observation services false (initial false) = some ([num 4], [text "before", text "body"]) := by check_host_observation

theorem bad_result_is_refused_after_its_effect :
    observation services true (initial true) = some ([], [text "before", text "body"]) := by check_host_observation

theorem erasing_the_declared_range_changes_the_full_named_call :
    observation erasedRange true (initial true) = some ([text "wrong"], [text "before", text "body"]) := by check_host_observation

theorem missing_result_guard_is_a_real_suspension : suspended.isSome = true := by check_host_observation

theorem suspension_retains_the_completed_effect_prefix :
    suspended.map (fun saved => saved.2.world.output) = some [text "before", text "body"] := by check_host_observation

theorem resuming_the_actual_guard_does_not_replay_the_body :
    resumed = some ([num 4], [text "before", text "body"]) := by check_host_observation

theorem restarting_the_call_replays_the_completed_effect :
    replayed = some ([num 4], [text "before", text "body", text "body"]) := by check_host_observation

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCheckpointControls

/-! The namespace audits observe these source equations as well as the
authored result theorems. Their realization is independent of proof sharing. -/
open Lean Elab Command in
run_cmd do
  for name in [
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCheckpointFixtures.call.eq_1,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCheckpointFixtures.erasedRange._sparseCasesOn_1.else_eq,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCheckpointFixtures.initial.eq_1,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCheckpointFixtures.num.eq_1,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCheckpointFixtures.observation._sparseCasesOn_1.else_eq,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCheckpointFixtures.observation.eq_1,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCheckpointFixtures.program.eq_1,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCheckpointFixtures.suspended._sparseCasesOn_1.else_eq,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCheckpointFixtures.suspended._sparseCasesOn_2.else_eq,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCheckpointFixtures.text.eq_1] do
    let realized ← liftCoreM (realizeGlobalConstNoOverloadCore name)
    unless realized == name do throwError "Different equation realized for {name}"
