module

public import Mettapedia.GSLT.LanguageDef.MeTTaILFirstOrderContextualExecution
public import Mettapedia.GSLT.LanguageDef.RewritingUniversality
public import Mettapedia.OSLF.MeTTaIL.ScopedReduction

/-!
# Scope agreement for the admitted first-order dispatch profile

The subterm automata's proof target is syntactic contextual execution.
On the admitted source fragment, all premise outputs are captured at the
root, supplied inputs are used there, and no declaration changes the
occurrence reading. This gives exact agreement with scoped lists at every
fuel and at arbitrary base evaluators.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ScopedDispatchAgreement

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open MeTTaILFirstOrderRuleCompilation MeTTaILFirstOrderContextualExecution
open RewritingUniversality (extraNotDeeper_of_binderFree sourceAligned_of_binderFree)

theorem adds_root {premise : Premise} (admitted : premiseAdmitted premise = true) :
    addsRootSites premise = true := by
  cases premise with
  | freshness => rfl
  | relationQuery _ arguments =>
    rw [premiseAdmitted, compilePatterns?_isSome_eq_isMatchCorrectListAux] at admitted
    exact binderFreeList_of_isMatchCorrectListAux arguments admitted
  | forAll => cases admitted
  | congruence _ target =>
    exact binderFree_of_isMatchCorrectAux target (Bool.and_eq_true_iff.mp admitted).2
  | scopedStep step =>
    obtain ⟨empty,rest⟩ := Bool.and_eq_true_iff.mp admitted
    exact Bool.and_eq_true_iff.mpr ⟨empty,binderFree_of_isMatchCorrectAux step.target
      (Bool.and_eq_true_iff.mp rest).2⟩

theorem rule_aligned {rule : RewriteRule} (admitted : ruleAdmitted rule = true) :
    ruleAligned rule = true := by
  obtain ⟨undeclared,left,right,conditions⟩ := (rule_admitted_iff rule).mp admitted
  have free := binderFree_of_isMatchCorrectAux rule.left left
  have calls := List.all_eq_true.mp conditions
  have rooted : ∀ name depth, captureDepth name 0 (captureSites rule) = some depth → depth = 0 :=
    captureSitesOf_root free (List.all_eq_true.mpr fun p h => adds_root (calls p h))
  have reads : readsByCapture rule = true := by
    rw [readsByCapture,undeclared]
    exact keepsCaptures_of_captureDepth_zero rooted _
  simp only [ruleAligned, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨reads,?_⟩,extraNotDeeper_of_binderFree _ _ _ (binderFree_of_isMatchCorrectAux _ right)⟩,
    leftByCapture_of_binderFree undeclared free⟩
  intro premise member
  have good := calls premise member
  cases premise with
  | freshness | relationQuery => rfl
  | forAll => cases good
  | congruence source _ =>
    exact sourceAligned_of_binderFree _ source
      (binderFree_of_isMatchCorrectAux _ (Bool.and_eq_true_iff.mp good).1) rooted
  | scopedStep step =>
    obtain ⟨empty,rest⟩ := Bool.and_eq_true_iff.mp good
    exact Bool.and_eq_true_iff.mpr ⟨empty,sourceAligned_of_binderFree _ step.source
      (binderFree_of_isMatchCorrectAux _ (Bool.and_eq_true_iff.mp rest).1) rooted⟩

theorem aligned {language : LanguageDef.Source} (admitted : languageAdmitted language = true) :
    ReferenceProfile language :=
  fun rule member => rule_aligned (language_admitted_rule language admitted rule member)

/-- Both schedules keep the order and multiplicity of the scoped rule actions. -/
theorem dispatch_eq (strategy : MeTTaILMatchAutomataExecution.Strategy)
    (base : ContextualStep.BasePremiseEvaluator) (language : LanguageDef.Source)
    (admitted : languageAdmitted language = true) (fuel : ℕ) (subject : PatternPlan) :
    MeTTaILMatchAutomataExecution.runAt strategy base language fuel subject =
      ScopedReduction.rewriteAt base language fuel subject.erase := by
  rw [MeTTaILMatchAutomataExecution.runAt_exact, InterpretedContextualStep.rewriteAt_syntactic_eq_contextual,
    ScopedReduction.rewriteAt_eq_of_aligned _ _ (aligned admitted)]

end Mettapedia.GSLT.LanguageDef.ScopedDispatchAgreement
