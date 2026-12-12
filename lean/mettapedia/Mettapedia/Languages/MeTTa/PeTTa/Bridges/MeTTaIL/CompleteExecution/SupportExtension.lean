module

public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.CompleteExecution.Source
public import Mettapedia.Languages.MeTTa.PeTTa.RetainedRows

/-! Agreement on calls after loading the same suffix onto two program presentations. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.CompleteExecution.PhysicalSourceAgreement

open SpaceSemantics (Program)
open Eval BridgeKit

private theorem same_after_append (keep : String → Bool) (left right : Program)
    (same : retainedRows keep left = retainedRows keep right) (suffix : List Program) :
    retainedRows keep (suffix.foldl Program.append left) = retainedRows keep (suffix.foldl Program.append right) := by
  induction suffix generalizing left right with
  | nil => exact same
  | cons s rest ih => exact ih _ _ (retainedRows_append_congr same s)

private abbrev physicalSupport : Program :=
  RuleExecutionProgram.interpretedPremiseSupportSources.foldl
    (fun p s => p.append s.program) RuleExecutionProgram.scopedProgram

private theorem named_rows (head : String) :
    retainedRows (· == head) physicalSupport =
      retainedRows (· == head) RuleExecutionProgram.interpretedPremiseProgram :=
  congrArg₂ Prod.mk (named_equations head) (named_declarations head)

/-- An observer can check the compact scoped presentation if the additional
support files introduce no rows for its calls. The same suffix may introduce
new calls, shadow earlier equations, or repeat earlier declarations. -/
theorem agreement_after_support (allowed : String → Bool) (reference : Program) (suffix : List Program)
    (compact : ProgramAgreementOn allowed reference (suffix.foldl Program.append RuleExecutionProgram.scopedProgram))
    (inactive : ∀ i : Fin RuleExecutionProgram.interpretedPremiseSupportSources.length,
      retainedRows allowed RuleExecutionProgram.interpretedPremiseSupportSources[i].program = ([], [])) :
    ProgramAgreementOn allowed reference (suffix.foldl Program.append RuleExecutionProgram.interpretedPremiseProgram) := by
  have empty (s) (member : s ∈ RuleExecutionProgram.interpretedPremiseSupportSources) :
      retainedRows allowed s.program = ([], []) := by
    obtain ⟨index, inside, rfl⟩ := List.getElem_of_mem member
    exact inactive ⟨index, inside⟩
  have unchanged : retainedRows allowed physicalSupport = retainedRows allowed RuleExecutionProgram.scopedProgram :=
    retainedRows_load_empty allowed _ (fun s : ProgramQuotation.QuotedProgram => s.program) _ empty
  have first : ProgramAgreementOn allowed (suffix.foldl Program.append RuleExecutionProgram.scopedProgram)
      (suffix.foldl Program.append physicalSupport) :=
    agreement_of_retainedRows (same_after_append allowed _ physicalSupport unchanged.symm suffix)
  have last : ProgramAgreementOn allowed (suffix.foldl Program.append physicalSupport)
      (suffix.foldl Program.append RuleExecutionProgram.interpretedPremiseProgram) := by
    apply agreement_of_namedRows
    intro head _
    exact same_after_append _ physicalSupport _ (named_rows head) suffix
  exact agreement_trans compact (agreement_trans first last)

end Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.CompleteExecution.PhysicalSourceAgreement
