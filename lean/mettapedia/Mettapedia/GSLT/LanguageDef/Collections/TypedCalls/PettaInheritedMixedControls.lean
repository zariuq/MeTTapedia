module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedFixtures
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeEquationScalarReduction
public import Mettapedia.Logic.LP.TotalUnificationStructural
public import Mettapedia.Languages.MeTTa.HE.Spec.Type.RenameTypeVarsStructural
public import Mettapedia.Tools.KernelReducibleCopies

/-! # Kernel controls for nested handoff, refusal and delimiter preservation -/


@[expose] public section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 16000

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedControls

open PettaInheritedFixtures
open PettaCheckpointFixtures (num text)

local macro "check_host_observation" : tactic => `(tactic|
  shared_kernel_reflexivity using [Mettapedia.Logic.LP.unifyTotalStructural_eq,
    Mettapedia.Languages.MeTTa.HE.Spec.Type.RuntimeRefinement.renameTypeVarsStructural_eq])

theorem source_entry_reaches_a_root_body :
    readyView false false = some (1, 1, true, true) := by check_host_observation

theorem source_collapse_reaches_its_own_body_depth :
    readyView true false = some (2, 2, true, true) := by check_host_observation

theorem refused_result_keeps_the_older_typed_call :
    observed false true = some ([text "outside"], [text "before", text "body"]) := by
  unfold observed
  simp only [PettaInheritedContext.execute_in_host]
  check_host_observation

theorem collection_parent_and_older_typed_call_both_resume :
    observed true false = some ([.expression [num 4], text "outside"], [text "before", text "body"]) := by
  unfold observed
  simp only [PettaInheritedContext.execute_in_host]
  check_host_observation

theorem refused_nested_result_collects_an_empty_answer_list :
    observed true true = some ([.expression [], text "outside"], [text "before", text "body"]) := by
  unfold observed
  simp only [PettaInheritedContext.execute_in_host]
  check_host_observation

theorem omitting_nested_handoff_collects_the_wrong_type :
    withoutHandoff true true = some ([.expression [text "wrong"], text "outside"], [text "before", text "body"]) := by check_host_observation

theorem corrupting_the_cut_delimiter_deletes_the_older_call :
    wrongDelimiter = some ([num 4], [text "before", text "body"]) := by
  unfold wrongDelimiter
  simp only [PettaInheritedContext.execute_in_host]
  check_host_observation

theorem resetting_the_inherited_depth_loses_the_nested_guard :
    unrebasedNested = some ([.expression [text "wrong"], text "outside"], [text "before", text "body"]) := by
  unfold unrebasedNested
  simp only [PettaInheritedContext.execute_in_host]
  check_host_observation

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedControls

/-! The namespace audits observe these source equations as well as the
authored result theorems. Their realization is independent of proof sharing. -/
open Lean Elab Command in
run_cmd do
  for name in [
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCheckpointFixtures.call.eq_1,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCheckpointFixtures.num.eq_1,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCheckpointFixtures.text.eq_1,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedContext.flatten.eq_def,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedContext.inherit.eq_1,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedContext.inherit.eq_def,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedContext.outcome.eq_1,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedContext.outcome.eq_2,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedContext.outcome.eq_3,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedContext.outcome.eq_4,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedContext.outcome.eq_5,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedFixtures.entryFuel.eq_1,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedFixtures.initial.eq_1,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedFixtures.observe._sparseCasesOn_1.else_eq,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedFixtures.observe.eq_1,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedFixtures.ready.eq_1,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedFixtures.readyView.eq_1,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedFixtures.withoutHandoff.eq_1,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedFixtures.wrongDepth.eq_1,
    `Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaInheritedFixtures.zeroDelimiter.eq_1] do
    let realized ← liftCoreM (realizeGlobalConstNoOverloadCore name)
    unless realized == name do throwError "Different equation realized for {name}"
