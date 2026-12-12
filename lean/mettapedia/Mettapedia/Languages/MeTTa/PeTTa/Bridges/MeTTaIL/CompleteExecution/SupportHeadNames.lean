module

public import Mettapedia.Languages.MeTTa.PeTTa.RetainedHeadSupport
public meta import Mettapedia.Languages.MeTTa.PeTTa.RetainedHeadSupport
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.RuleExecutionProgram
public meta import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.RuleExecutionProgram
public import Mettapedia.Tools.KernelReflexivity
public import Mathlib.Tactic.Eval

/-! # Call heads of the interpreted premise support files

A table keeps the names of callable rows in each quoted source. Its equation
ties the compact table to the evaluator's actual row projection. Callers with
different head predicates reuse the same checked table.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.RuleExecutionProgram

open Eval

def sourceHeadTables : List (List String) := eval%
  interpretedPremiseSupportSources.map fun q => (callHeadNames q.program).eraseDups

private theorem sourceHeadTables_selected :
    sourceHeadTables = interpretedPremiseSupportSources.map (fun q => (callHeadNames q.program).eraseDups) := by
  kernel_reflexivity

/-- An equation or arrow declaration in a support source can name exactly these heads. -/
def supportHeadNames : List String := sourceHeadTables.flatten

theorem mem_supportHeadNames {head : String} : head ∈ supportHeadNames ↔
    ∃ q ∈ interpretedPremiseSupportSources, head ∈ callHeadNames q.program := by
  simp [supportHeadNames, sourceHeadTables_selected, List.mem_flatten, List.mem_map, List.mem_eraseDups]

theorem inactive_iff_supportHeadNames (keep : String → Bool) :
    (∀ i : Fin interpretedPremiseSupportSources.length,
      retainedRows keep interpretedPremiseSupportSources[i].program = ([], [])) ↔
      supportHeadNames.all (fun head => !keep head) = true := by
  simp only [retainedRows_empty_iff_all_callHeadNames, List.all_eq_true]
  constructor
  · intro inactive head member
    obtain ⟨q, present, retained⟩ := mem_supportHeadNames.mp member
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem present
    exact inactive ⟨i, hi⟩ head retained
  · intro inactive i head retained
    exact inactive head (mem_supportHeadNames.mpr ⟨_, List.getElem_mem .., retained⟩)

#print axioms inactive_iff_supportHeadNames

end Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.RuleExecutionProgram
