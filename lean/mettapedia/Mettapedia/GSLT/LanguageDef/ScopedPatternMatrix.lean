module

public import Mettapedia.GSLT.LanguageDef.MeTTaILPatternMatrixCompilation
public import Mettapedia.OSLF.MeTTaIL.ScopedReduction

/-!
# Scoped rule dispatch through the structural matrix

A match can read a variable at a different depth, transport it, or
reject it. Only the matching of variables depends on that reading.
Consequently a failed structural comparison rules out a match for any
occurrence reading. The residual program can use the full scope-aware
rule action at every recursive layer, including the premise sites.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.MeTTaILPatternMatrixCompilation.Matrix

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ContextualStep (BasePremiseEvaluator engineBasePremises)

variable (compare : Pattern → Pattern → Bool) (read : OccurrenceReading)

mutual
  theorem structural_of_reading (path : List ℕ) (depth : ℕ) (pattern subject : Pattern)
      {bindings : Bindings}
      (matched : bindings ∈ matchPatternReading compare read path depth pattern subject) :
      OPM.structuralMatch (lowerPattern pattern) (lowerSubject subject) = true := by
    cases pattern with
    | fvar => simp [lowerPattern, OPM.structuralMatch]
    | bvar =>
      cases subject <;> simp only [matchPatternReading] at matched <;> try contradiction
      split at matched
      · rename_i same
        simp [lowerPattern,lowerSubject,OPM.structuralMatch,OPM.structuralMatchList,beq_iff_eq.mp same]
      · contradiction
    | apply head args =>
      cases subject <;> simp only [matchPatternReading] at matched <;> try contradiction
      split at matched
      · rename_i same
        obtain ⟨echo,size⟩ := Bool.and_eq_true_iff.mp same
        simp [lowerPattern,lowerSubject,OPM.structuralMatch,beq_iff_eq.mp echo,beq_iff_eq.mp size,
          structural_args_of_reading _ _ _ _ _ matched]
      · contradiction
    | lambda =>
      cases subject <;> simp only [matchPatternReading] at matched <;> try contradiction
      simp [lowerPattern,lowerSubject,OPM.structuralMatch,OPM.structuralMatchList,
        structural_of_reading _ _ _ _ matched]
    | multiLambda =>
      cases subject <;> simp only [matchPatternReading] at matched <;> try contradiction
      split at matched
      · rename_i same
        simp [lowerPattern,lowerSubject,OPM.structuralMatch,OPM.structuralMatchList,beq_iff_eq.mp same,
          structural_of_reading _ _ _ _ matched]
      · contradiction
    | subst =>
      cases subject <;> simp only [matchPatternReading] at matched <;> try contradiction
      obtain ⟨_,body,rest⟩ := List.mem_flatMap.mp matched
      obtain ⟨_,argument,_⟩ := List.mem_filterMap.mp rest
      simp [lowerPattern,lowerSubject,OPM.structuralMatch,OPM.structuralMatchList,
        structural_of_reading _ _ _ _ body, structural_of_reading _ _ _ _ argument]
    | collection =>
      cases subject <;> simp only [matchPatternReading] at matched <;> try contradiction
      split at matched
      · rename_i same
        simp [lowerPattern,lowerSubject,OPM.structuralMatch,OPM.structuralMatchList,beq_iff_eq.mp same]
      · contradiction
  termination_by structural pattern

  theorem structural_args_of_reading (path : List ℕ) (depth index : ℕ)
      (patterns subjects : List Pattern) {bindings : Bindings}
      (matched : bindings ∈ matchArgsReading compare read path depth index patterns subjects) :
      OPM.structuralMatchList (patterns.map lowerPattern) (subjects.map lowerSubject) = true := by
    cases patterns <;> cases subjects <;> simp only [matchArgsReading] at matched <;> try contradiction
    · rfl
    · obtain ⟨_,head,rest⟩ := List.mem_flatMap.mp matched
      obtain ⟨_,tail,_⟩ := List.mem_filterMap.mp rest
      simp [OPM.structuralMatchList, structural_of_reading _ _ _ _ head,
        structural_args_of_reading _ _ _ _ _ tail]
  termination_by structural patterns
end

def scopedAttempt (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (recursive : Pattern → List Pattern) (subject : Pattern) (occurrence : RuleOccurrence language) : List Pattern :=
  ScopedReduction.applyRuleUsing base language recursive (ruleAt language occurrence) subject

theorem scopedAttempt_rejected (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (recursive : Pattern → List Pattern) (subject : Pattern) (occurrence : RuleOccurrence language)
    (rejected : OPM.structuralMatch (lowerPattern (ruleAt language occurrence).left)
      (lowerSubject subject) = false) : scopedAttempt base language recursive subject occurrence = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro b matched
  have yes := structural_of_reading (· == ·) (ruleReading (ruleAt language occurrence))
    [] 0 (ruleAt language occurrence).left subject matched
  rw [rejected] at yes
  contradiction

/-- The same compiled matrix is used by recursive congruence and scoped calls. -/
def scopedRun (base : BasePremiseEvaluator) (language : LanguageDef.Source) : ℕ → Pattern → List Pattern
  | 0, _ => []
  | fuel + 1, subject =>
    (compileLanguage language).evalAll (scopedAttempt base language (scopedRun base language fuel) subject)
      [lowerSubject subject]

/-- Every scoped alternative is retained, in order, at the same premise depth. -/
theorem scopedRun_eq (base : BasePremiseEvaluator) (language : LanguageDef.Source) (fuel : ℕ) (subject : Pattern) :
    scopedRun base language fuel subject = ScopedReduction.rewriteAt base language fuel subject := by
  induction fuel generalizing subject with
  | zero => rfl
  | succ fuel ih =>
    rw [scopedRun, funext ih, ScopedReduction.rewriteAt]
    have compiled : OPM.compile? (OPM.matrixWork (ofLanguage language) + 1) (ofLanguage language) =
        some (compileLanguage language) := OPM.compile?_bounded_eq_some _
    rw [OPM.compile?_all_correct _ _ _ compiled, runMatrixAll_ofLanguage_eq_occurrenceFold
      _ _ _ (scopedAttempt_rejected base language _ subject)]
    unfold scopedAttempt ruleAt
    have same := congrArg (List.flatMap (fun rule => ScopedReduction.applyRuleUsing base language
      (ScopedReduction.rewriteAt base language fuel) rule subject)) (List.map_getElem_finRange language.rewrites)
    rw [List.flatMap_map] at same
    exact same

theorem scopedRun_iff (env : Engine.RelationEnv) (language : LanguageDef.Source) (fuel : ℕ) (source target : Pattern) :
    target ∈ scopedRun (engineBasePremises env) language fuel source ↔
      ScopedReduction.StepAt env language fuel source target := by
  rw [scopedRun_eq]
  exact ScopedReduction.mem_reducts_iff_stepAt _ _

end Mettapedia.GSLT.LanguageDef.MeTTaILPatternMatrixCompilation.Matrix
