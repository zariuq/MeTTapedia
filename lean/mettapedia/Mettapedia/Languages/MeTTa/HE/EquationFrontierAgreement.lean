module

public import Mettapedia.Languages.MeTTa.HE.EquationScope
public import Mettapedia.Languages.MeTTa.HE.Spec.Eval

/-!
# Equation selection after a binding presentation change

The scope of a query depends on the support of its incoming bindings. The viability of a
match depends on their constraint theory. When both agree, every completed frontier is
still legal, including its failed positions and the exact output records it carries.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.EquationFrontierAgreement

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Steps
open Spec.Match.Merge (AtomOccurs semanticLoopFree_empty)
open Spec.Bindings.ScopeObservation (LogicalMergeRel)

variable {live : List Atom} {query : Atom} {first second : Bindings}

theorem row (same : BindingSourceAgreement first second) {position : Nat} {stored : Atom}
    {work : List EquationWork} (before : EquationRowResultsRel live query first position stored work) :
    EquationRowResultsRel live query second position stored work := by
  have variant (left right pattern body : Atom) :
      AlphaVariantRel live query first left right pattern body ↔ AlphaVariantRel live query second left right pattern body := by
    simp only [AlphaVariantRel, EquationScope.queryVisible_support_iff, same.support]
  cases before with
  | irrelevant _ irrelevant => exact .irrelevant _ _ irrelevant
  | miss left right pattern body fresh absent =>
    refine .miss _ left right pattern body ((variant ..).mp fresh) ?_
    rintro otherPattern otherBody renamed matched output ⟨matching, merged⟩
    exact absent otherPattern otherBody ((variant ..).mpr renamed) matched output
      ⟨matching, (HEMergeRel.congr_inputs (.refl _) same).mpr merged⟩
  | hit left right pattern body matched output fresh matching merged =>
    exact .hit _ left right pattern body matched output ((variant ..).mp fresh) matching
      ((HEMergeRel.congr_inputs (.refl _) same).mp merged)

theorem frontier (same : BindingSourceAgreement first second) {space : Space}
    {work : List EquationWork} (before : EquationFrontierRel space live query first work) :
    EquationFrontierRel space live query second work := by
  cases before with
  | completed partition => exact .completed (partition.imp fun _ _ covered => row same covered)

theorem frontier_iff (same : BindingSourceAgreement first second) (space : Space) (live : List Atom)
    (query : Atom) (work : List EquationWork) :
    EquationFrontierRel space live query first work ↔ EquationFrontierRel space live query second work :=
  ⟨frontier same, frontier same.symm⟩

namespace Examples

open Spec.Type.RuntimeRefinement (TypeBindingSatisfied applyTypeValuation)
open Spec.Eval.Completed.Controls (argumentAliasFrame representedAliasBindings alias_representation_agreement)
open Spec.Bindings.ScopeObservation.Controls (redundantEdge same_solutions_different_support)

def duplicate : Space := Space.ofList [FrontierControls.rule, FrontierControls.rule]
/-- The work of a copy, with HE's record of the alias frame: `x = y` where the frame writes
`x := $y`. -/
def namedWork (position : Nat) : EquationWork :=
  { FrontierControls.work position with
    bindings := Spec.Type.Presentation.BindingTheory.aliasConstraints argumentAliasFrame.bindings }

private theorem hit (position : Nat) :
    EquationRowResultsRel [] (.symbol "a") argumentAliasFrame.bindings position FrontierControls.rule [namedWork position] := by
  let model : String → Atom := fun _ => .symbol "A"
  have empty : TypeBindingSatisfied model Bindings.empty := by simp [TypeBindingSatisfied, Bindings.empty]
  have aliases : TypeBindingSatisfied model argumentAliasFrame.bindings := by
    simp [model, argumentAliasFrame, Spec.Eval.Entry.Value.Controls.aliasBindings, TypeBindingSatisfied, applyTypeValuation]
  have logical : LogicalMergeRel Bindings.empty argumentAliasFrame.bindings argumentAliasFrame.bindings := by
    simpa [Bindings.empty] using LogicalMergeRel.append_of_common_model ⟨model, empty, aliases⟩
  have keep : HEMergeRel Bindings.empty argumentAliasFrame.bindings
      (Spec.Type.Presentation.BindingTheory.aliasConstraints argumentAliasFrame.bindings) :=
    ⟨⟨(HEMergeRel.alias_agreement _).trans logical.1, model,
      (Spec.Type.Presentation.BindingTheory.aliasConstraints_models _ model).mpr aliases⟩,
      HEMergeRel.alias_nonVariable _⟩
  exact .hit _ _ _ _ _ _ _ (AlphaVariantRel.symbols _ _ _ _ _) (.symSym "a" semanticLoopFree_empty) keep

theorem reversing_alias_presentation_preserves_both_occurrences :
    EquationFrontierRel duplicate [] (.symbol "a") argumentAliasFrame.bindings [namedWork 0, namedWork 1] ∧
      EquationFrontierRel duplicate [] (.symbol "a") representedAliasBindings [namedWork 0, namedWork 1] := by
  have firstCopy : EquationFrontierRel duplicate [] (.symbol "a") argumentAliasFrame.bindings [namedWork 0, namedWork 1] :=
    .completed (blocks := [[namedWork 0], [namedWork 1]]) (.cons (hit 0) (.cons (hit 1) .nil))
  exact ⟨firstCopy, frontier alias_representation_agreement firstCopy⟩

/-- Adding a tautological equality preserves every model but can take away a fresh
instance. Agreement of model sets alone is too weak at this port. -/
theorem model_agreement_does_not_preserve_fresh_instances :
    (∀ valuation, TypeBindingSatisfied valuation Bindings.empty ↔ TypeBindingSatisfied valuation redundantEdge) ∧
      AlphaVariantRel [] (.symbol "a") Bindings.empty (.symbol "a") (.var "private") (.symbol "a") (.var "private") ∧
      ¬AlphaVariantRel [] (.symbol "a") redundantEdge (.symbol "a") (.var "private") (.symbol "a") (.var "private") := by
  refine ⟨same_solutions_different_support.1, ?_, ?_⟩
  · refine ⟨id, Function.injective_id, .symbol _, .variable _, ?_⟩
    intro name _ inScope
    have symbol : ¬ AtomOccurs (.symbol "a") name := by intro impossible; cases impossible
    simp [QueryVisibleName, Bindings.empty, symbol] at inScope
  · rintro ⟨rename, _, _, body, fresh⟩
    have kept : "private" = rename "private" := by
      simpa only [Spec.Type.RuntimeRefinement.renameTypeVars, Atom.var.injEq] using EquationFreshening.alphaRename_eq body
    have already : QueryVisibleName [] (.symbol "a") redundantEdge (rename "private") := by
      rw [← kept]
      exact EquationScope.binding_var_visible same_solutions_different_support.2.2
    exact fresh "private" (.inr (.var _)) already

#print axioms frontier_iff
#print axioms reversing_alias_presentation_preserves_both_occurrences
#print axioms model_agreement_does_not_preserve_fresh_instances

end Examples

end Mettapedia.Languages.MeTTa.HE.EquationFrontierAgreement
