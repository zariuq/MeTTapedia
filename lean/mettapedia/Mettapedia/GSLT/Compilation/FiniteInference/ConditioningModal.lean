module

public import Mettapedia.GSLT.Compilation.FiniteInference.Probability
public import Mettapedia.OSLF.Framework.GeneratedModality

/-!
# A displayed conditioning site

For rational probabilities, numerator and evidence mass can be given in the
same integer units. Only a positive evidence mass admits the normalization
rule. Its numerator position generates a contextual modality whose rely
parameter is the evidence mass and whose result is a division expression.
-/


@[expose] public section

namespace Mettapedia.GSLT.Compilation.FiniteInference.ConditioningModal

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.Framework.RedexPosition
open Mettapedia.OSLF.Framework.GeneratedModality

def integerUnits : Nat → Pattern
  | 0 => .apply "WeightZero" []
  | n + 1 => .apply "WeightSucc" [integerUnits n]

def positiveUnits : Pattern → Bool
  | .apply "WeightSucc" [_] => true
  | _ => false

theorem positiveUnits_iff (n : Nat) : positiveUnits (integerUnits n) = true ↔ 0 < n := by
  cases n <;> simp [integerUnits, positiveUnits]

def conditionTerm (numerator evidence : Pattern) : Pattern :=
  .apply "NormalizeWeight" [numerator, evidence]

def division (numerator evidence : Pattern) : Pattern :=
  .apply "DivideWeight" [numerator, evidence]

def rule : RewriteRule where
  name := "Normalize"
  typeContext := [("numerator", .base "Weight"), ("evidence", .base "Weight")]
  premises := [.relationQuery "PositiveWeight" [.fvar "evidence"]]
  left := conditionTerm (.fvar "numerator") (.fvar "evidence")
  right := division (.fvar "numerator") (.fvar "evidence")

def constructorDecl (label category : String) (args : List TermParam) : GrammarRule :=
  { label := label, category := category, params := args, syntaxPattern := [] }

def inferenceLanguage : LanguageDef.Source where
  name := "FiniteWeightConditioning"
  types := [TypeDecl.plain "Weight", TypeDecl.plain "Request"]
  terms := [
    constructorDecl "WeightZero" "Weight" [],
    constructorDecl "WeightSucc" "Weight" [.simple "previous" (.base "Weight")],
    constructorDecl "NormalizeWeight" "Request" [.simple "numerator" (.base "Weight"),
      .simple "evidence" (.base "Weight")],
    constructorDecl "DivideWeight" "Request" [.simple "numerator" (.base "Weight"),
      .simple "evidence" (.base "Weight")]]
  equations := []
  rewrites := [rule]

#guard inferenceLanguage.validate.isEmpty

def premiseEvaluator : BasePremiseEvaluator
  | _, bindings, .relationQuery "PositiveWeight" [mass] =>
    if positiveUnits (applyBindings bindings mass) then [bindings] else []
  | _, _, _ => []

def site : Position := [0]

def numeratorFocus : Pattern := .fvar "numerator"

def rely (name : String) (value : Pattern) : Prop :=
  name = "evidence" ∧ positiveUnits value = true

def DivisionResult (term : Pattern) : Prop :=
  ∃ numerator evidence, term = division numerator evidence

private theorem scope_no_change (bindings : Bindings) :
    applyRuleBindings rule bindings = applyBindings bindings rule.right :=
  applyRuleBindings_eq_applyBindings rule bindings (by decide +kernel)

theorem generated_modality :
    RelyPossibly premiseEvaluator inferenceLanguage rule site rely DivisionResult numeratorFocus := by
  apply relyPossibly_intro
  · rfl
  · rfl
  · intro bindings _ _
    rw [scope_no_change]
    exact ⟨applyBindings bindings (.fvar "numerator"),
      applyBindings bindings (.fvar "evidence"), by
        simp only [rule, division]
        rw [applyBindings.eq_def]
        rfl⟩

def bindingsOf (numerator evidence : Nat) : Bindings :=
  [("evidence", integerUnits evidence), ("numerator", integerUnits numerator)]

def sampleSource (numerator evidence : Nat) : Pattern :=
  conditionTerm (integerUnits numerator) (integerUnits evidence)

def sampleTarget (numerator evidence : Nat) : Pattern :=
  division (integerUnits numerator) (integerUnits evidence)

private theorem instantiated_source (n d : Nat) :
    applyBindings (bindingsOf n d) rule.left = sampleSource n d := by
  simp [rule, conditionTerm, sampleSource, bindingsOf, applyBindings]

private theorem instantiated_target (n d : Nat) :
    applyBindings (bindingsOf n d) rule.right = sampleTarget n d := by
  simp [rule, division, sampleTarget, bindingsOf, applyBindings]

private theorem matching (n d : Nat) :
    Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical.matchPatternForRule
      inferenceLanguage rule (sampleSource n d) = [bindingsOf n d] := by
  rw [Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical.matchPatternForRule_eq_syntactic]
  simp [rule, conditionTerm, sampleSource, matchPattern, matchArgs, mergeBindings, bindingsOf]

theorem reducts (n d depth : Nat) :
    rewriteAt premiseEvaluator inferenceLanguage (depth + 1) (sampleSource n d) =
      if 0 < d then [sampleTarget n d] else [] := by
  have result := (scope_no_change (bindingsOf n d)).trans (instantiated_target n d)
  have guard : premiseEvaluator inferenceLanguage (bindingsOf n d)
      (.relationQuery "PositiveWeight" [.fvar "evidence"]) =
      if 0 < d then [bindingsOf n d] else [] := by
    simp [premiseEvaluator, applyBindings, bindingsOf, positiveUnits_iff]
  simp only [rewriteAt, show inferenceLanguage.rewrites = [rule] from rfl, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, applyRuleUsing, matching n d]
  rw [show rule.premises = [.relationQuery "PositiveWeight" [.fvar "evidence"]] from rfl,
    premisesUsing, premiseStepUsing, guard]
  split_ifs <;> simp [premisesUsing, result]

/-- The displayed site has exactly one target on positive mass. In
particular zero mass admits no step at any contextual depth. -/
theorem step_iff (n d : Nat) (target : Pattern) :
    Step premiseEvaluator inferenceLanguage (sampleSource n d) target ↔
      0 < d ∧ target = sampleTarget n d := by
  constructor
  · rintro ⟨depth, step⟩
    cases depth with
    | zero => cases step
    | succ k =>
      have member := mem_rewriteAt_iff_stepAt.mpr step
      rw [reducts] at member
      by_cases positive : 0 < d <;> simp_all
  · rintro ⟨positive, rfl⟩
    exact ⟨1, mem_rewriteAt_iff_stepAt.mp (by simpa only [reducts, ite_eq_left positive]
      using (List.mem_singleton_self (sampleTarget n d)))⟩

theorem positive_control :
    RuleFires premiseEvaluator inferenceLanguage rule (bindingsOf 1 2) := by
  rw [RuleFires, scope_no_change, instantiated_source, instantiated_target]
  exact (step_iff _ _ _).2 ⟨by decide, rfl⟩

theorem positive_rely : RelySatisfied rule site rely (bindingsOf 1 2) := by
  intro name member value binding
  have relyNames : relyVars rule.left site = ["evidence"] := by decide +kernel
  rw [relyNames, List.mem_singleton] at member
  subst name
  have known : Bindings.lookup (bindingsOf 1 2) "evidence" = some (integerUnits 2) := by
    decide +kernel
  rw [known] at binding
  cases binding
  exact ⟨rfl, rfl⟩

theorem generated_positive_witness :
    ∃ target, Step premiseEvaluator inferenceLanguage (sampleSource 1 2) target ∧
      DivisionResult target := by
  obtain ⟨source, target, filled, step, result⟩ :=
    generated_modality (bindingsOf 1 2) positive_rely positive_control
  rw [plug_applyBindings (bindingsOf 1 2) (by rfl : StablePath rule.left site = true)
    (by rfl : subtermAt rule.left site = some numeratorFocus), instantiated_source] at filled
  have equal : source = sampleSource 1 2 := (Option.some.inj filled).symm
  exact ⟨target, equal ▸ step, result⟩

theorem zero_mass_control :
    rewriteAt premiseEvaluator inferenceLanguage 1 (sampleSource 1 0) = [] := by
  decide +kernel

theorem exact_division_control :
    (Scalar.apply .div (.literal (1 : ℚ)) (.literal 2)).value = some (1 / 2) := by
  decide +kernel

end Mettapedia.GSLT.Compilation.FiniteInference.ConditioningModal
