module

public import Mettapedia.OSLF.MeTTaIL.ContextualStep

/-!
# Monotonic contextual-depth bounds

Increasing the contextual-depth bound preserves every previously generated
reduct.  This concerns the finite derivation bound, not an evaluator search
strategy or a promise to execute effects from only one branch.
-/


@[expose] public section

namespace Mettapedia.OSLF.MeTTaIL.ContextualStep

open Syntax Match

theorem premiseStepUsing_mono_reduction
    {base : BasePremiseEvaluator} {lang : LanguageDef.Source}
    {first second : Pattern → List Pattern}
    (inclusion : ∀ source, first source ⊆ second source)
    (bindings : Bindings) (premise : Premise) :
    premiseStepUsing base lang first bindings premise ⊆
      premiseStepUsing base lang second bindings premise := by
  induction premise generalizing bindings with
  | congruence source target =>
    intro output member
    simp only [premiseStepUsing, List.mem_flatMap, List.mem_filterMap] at member ⊢
    obtain ⟨candidate, step, matched, matchMember, merged⟩ := member
    exact ⟨candidate, inclusion _ step, matched, matchMember, merged⟩
  | scopedStep premise =>
    intro output member
    by_cases empty : premise.binders.isEmpty = true
    · simp only [premiseStepUsing, empty, ↓reduceIte,
        List.mem_flatMap, List.mem_filterMap] at member ⊢
      obtain ⟨candidate, step, matched, matchMember, merged⟩ := member
      exact ⟨candidate, inclusion _ step, matched, matchMember, merged⟩
    · simp [premiseStepUsing, empty] at member
  | freshness _ => exact fun _ member => member
  | relationQuery _ _ => exact fun _ member => member
  | forAll _ _ _ bodyMono =>
    simp only [premiseStepUsing]
    exact Engine.forAllStep_mono (fun inner => bodyMono inner) bindings _ _

theorem premisesUsing_mono_reduction
    {base : BasePremiseEvaluator} {lang : LanguageDef.Source}
    {first second : Pattern → List Pattern}
    (inclusion : ∀ source, first source ⊆ second source)
    (premises : List Premise) (bindings : Bindings) :
    premisesUsing base lang first premises bindings ⊆
      premisesUsing base lang second premises bindings := by
  induction premises generalizing bindings with
  | nil => intro output member; exact member
  | cons premise rest ih =>
    intro output member
    simp only [premisesUsing, List.mem_flatMap] at member ⊢
    obtain ⟨middle, head, tail⟩ := member
    exact ⟨middle, premiseStepUsing_mono_reduction inclusion _ _ head, ih _ tail⟩

theorem applyRuleUsing_mono_reduction
    {base : BasePremiseEvaluator} {lang : LanguageDef.Source}
    {first second : Pattern → List Pattern}
    (inclusion : ∀ source, first source ⊆ second source)
    (rule : RewriteRule) (source : Pattern) :
    applyRuleUsing base lang first rule source ⊆
      applyRuleUsing base lang second rule source := by
  intro output member
  simp only [applyRuleUsing, List.mem_flatMap, List.mem_map] at member ⊢
  obtain ⟨initial, matched, final, premises, outputEq⟩ := member
  exact ⟨initial, matched, final,
    premisesUsing_mono_reduction inclusion _ _ premises, outputEq⟩

theorem rewriteAt_subset_succ (base : BasePremiseEvaluator)
    (lang : LanguageDef.Source) (fuel : Nat) (source : Pattern) :
    rewriteAt base lang fuel source ⊆ rewriteAt base lang (fuel + 1) source := by
  induction fuel generalizing source with
  | zero => simp [rewriteAt]
  | succ fuel ih =>
    intro output member
    simp only [rewriteAt, List.mem_flatMap] at member ⊢
    obtain ⟨rule, available, step⟩ := member
    exact ⟨rule, available, applyRuleUsing_mono_reduction ih _ _ step⟩

theorem rewriteAt_mono_fuel (base : BasePremiseEvaluator)
    (lang : LanguageDef.Source) {first second : Nat} (le : first ≤ second)
    (source : Pattern) :
    rewriteAt base lang first source ⊆ rewriteAt base lang second source := by
  induction le with
  | refl => intro output member; exact member
  | @step fuel _ ih =>
    intro output member
    exact rewriteAt_subset_succ base lang fuel source (ih member)

theorem StepAt.mono_fuel {base : BasePremiseEvaluator} {lang : LanguageDef.Source}
    {first second : Nat} {source target : Pattern}
    (step : StepAt base lang first source target) (le : first ≤ second) :
    StepAt base lang second source target := by
  apply mem_rewriteAt_iff_stepAt.mp
  exact rewriteAt_mono_fuel base lang le source (mem_rewriteAt_iff_stepAt.mpr step)

theorem PremiseAt.mono_fuel {base : BasePremiseEvaluator} {lang : LanguageDef.Source}
    {first second : Nat} {initial final : Bindings} {premise : Premise}
    (evidence : PremiseAt base lang first initial premise final) (le : first ≤ second) :
    PremiseAt base lang second initial premise final :=
  evidence.imp (fun member => member) (fun member => member) fun step => step.mono_fuel le

theorem PremisesAt.mono_fuel {base : BasePremiseEvaluator} {lang : LanguageDef.Source}
    {first second : Nat} {initial final : Bindings} {premises : List Premise}
    (evidence : PremisesAt base lang first initial premises final) (le : first ≤ second) :
    PremisesAt base lang second initial premises final :=
  evidence.imp (fun member => member) (fun member => member) fun step => step.mono_fuel le

end Mettapedia.OSLF.MeTTaIL.ContextualStep
