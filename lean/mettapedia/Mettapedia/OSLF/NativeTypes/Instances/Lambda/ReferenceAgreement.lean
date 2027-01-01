module

public import Mettapedia.OSLF.NativeTypes.Instances.Lambda.Frontier
public import Mettapedia.OSLF.MeTTaIL.ScopedCongruence
public import Mettapedia.OSLF.Syntax.LambdaAuthoredFullRuleProfile
public import Mettapedia.OSLF.Syntax.LambdaPatternRendering

/-!
# The λ-calculus's selected steps are its reference steps

The intrinsically scoped λ semantics (`Frontier.SelectedStep`) steps by β, under a binder, and on either side of an
application, as a selection allows. The authored four-rule λ language, restricted to the selected rules
(`selectedLanguage`), steps by the reference relation. On the encodings of terms in every context the two agree:

- **sound** (`sound`): every reference step of an encoding is the encoding of a selected step;
- **complete** (`complete`): every selected step is a reference step of the encodings.

Under a binder the reference relation steps the body in place, as an open term one binder deeper, and the selected
semantics steps it in the extended context; β's contractum is the binder elimination of the encoded body by the
encoded argument (`LambdaPatternRendering.encode_inst`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.Instances.Lambda.ReferenceAgreement

open Mettapedia.OSLF.Binding LambdaContextualRung LambdaScopedAuthoringComparison LambdaPatternRendering
open LambdaAuthoredFullRuleProfile
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep ReflectiveCanonical
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Examples.ScopedLamCongExecution (betaRule lamCongRule)
open Mettapedia.OSLF.NativeTypes.Instances.Lambda.Frontier (Selection SelectedStep)

/-! ## The selected language -/

/-- The authored rules a selection keeps. -/
def selectedRules (selection : Selection) : List RewriteRule :=
  [(selection.beta, betaRule), (selection.lamCong, lamCongRule), (selection.appCongL, appCongLRule),
    (selection.appCongR, appCongRRule)].filterMap fun entry => if entry.1 then some entry.2 else none

/-- **The authored λ language, restricted to the selected rules.** -/
def selectedLanguage (selection : Selection) : LanguageDef.Source := {language with rewrites := selectedRules selection}

theorem mem_selectedRules {selection : Selection} {rule : RewriteRule} :
    rule ∈ (selectedLanguage selection).rewrites ↔
      (selection.beta = true ∧ rule = betaRule) ∨ (selection.lamCong = true ∧ rule = lamCongRule) ∨
        (selection.appCongL = true ∧ rule = appCongLRule) ∨ (selection.appCongR = true ∧ rule = appCongRRule) := by
  simp only [selectedLanguage, selectedRules, List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨entry, member, kept⟩
    rcases member with rfl | rfl | rfl | rfl <;> split_ifs at kept with enabled <;> cases kept <;>
      first
      | exact Or.inl ⟨enabled, rfl⟩
      | exact Or.inr (Or.inl ⟨enabled, rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨enabled, rfl⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨enabled, rfl⟩))
  · rintro (⟨enabled, rfl⟩ | ⟨enabled, rfl⟩ | ⟨enabled, rfl⟩ | ⟨enabled, rfl⟩)
    · exact ⟨_, Or.inl rfl, by simp [enabled]⟩
    · exact ⟨_, Or.inr (Or.inl rfl), by simp [enabled]⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by simp [enabled]⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), by simp [enabled]⟩

/-! ## Matching the rules at encodings -/

theorem beta_match {Γ : Ctx sig} (body : Term sig (.term :: Γ) .term) (argument : Term sig Γ .term) :
    matchRule betaRule (encodeTerm (appT (lamT body) argument)) =
      [[("A", encodeTerm argument), ("B", encodeTerm body)]] := by
  rw [matchRule_eq_matchPattern (by decide +kernel)]
  simp [betaRule, matchPattern, matchArgs, mergeBindings,
    appT, lamT, encodeTerm, encodeArgs, wrapBinders]

theorem lamCong_match {Γ : Ctx sig} (body : Term sig (.term :: Γ) .term) :
    matchRule lamCongRule (encodeTerm (lamT body)) = [[("B", encodeTerm body)]] := by
  rw [matchRule_eq_matchPattern (by decide +kernel)]
  simp [lamCongRule, matchPattern, matchArgs, mergeBindings,
    lamT, encodeTerm, encodeArgs, wrapBinders]

theorem appCongL_match {Γ : Ctx sig} (function argument : Term sig Γ .term) :
    matchRule appCongLRule (encodeTerm (appT function argument)) =
      [[("A", encodeTerm argument), ("F", encodeTerm function)]] := by
  rw [matchRule_eq_matchPattern (by decide +kernel)]
  simp [appCongLRule, matchPattern, matchArgs, mergeBindings,
    appT, encodeTerm, encodeArgs, wrapBinders]

theorem appCongR_match {Γ : Ctx sig} (function argument : Term sig Γ .term) :
    matchRule appCongRRule (encodeTerm (appT function argument)) =
      [[("A", encodeTerm argument), ("F", encodeTerm function)]] := by
  rw [matchRule_eq_matchPattern (by decide +kernel)]
  simp [appCongRRule, matchPattern, matchArgs, mergeBindings,
    appT, encodeTerm, encodeArgs, wrapBinders]

/-! ## Instantiating the rules' sides -/

theorem beta_target {Γ : Ctx sig} (body : Term sig (.term :: Γ) .term) (argument : Term sig Γ .term) :
    applyBindingsScoped (captureSites betaRule) [("A", encodeTerm argument), ("B", encodeTerm body)] 0 betaRule.right =
      encodeTerm (inst body argument) := by
  rw [encode_inst]
  simp [captureSites, captureSitesOf, betaRule, applyBindingsScoped, captureDepth, captureDepthList,
    Substitution.liftBVars_zero]

theorem lamCong_source (sites : Pattern) (depth : ℕ) (value : Pattern) (found : captureDepth "B" 0 sites = some depth) :
    applyBindingsScoped sites [("B", value)] depth (.fvar "B") = value := by
  simp [applyBindingsScoped, found, Substitution.liftBVars_zero]

/-- The selected rules are read by the capture convention: `Beta` and `LamCong` declare its declaration. -/
theorem selectedRules_readsByCapture {selection : Selection} {rule : RewriteRule}
    (member : rule ∈ (selectedLanguage selection).rewrites) : readsByCapture rule = true := by
  rcases mem_selectedRules.mp member with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide

/-- Each left side uses a parameter only once. The capture matcher
therefore gives the exact input of the schematic rule. -/
theorem selected_match {selection : Selection} {rule : RewriteRule}
    (member : rule ∈ (selectedLanguage selection).rewrites) (s : Pattern) :
    Inputs.schematic.matchLeft rule s = matchRule rule s := by
  apply MatchedOccurrences.identical
  · right
    rcases mem_selectedRules.mp member with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide +kernel
  · right
    rcases mem_selectedRules.mp member with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide +kernel

open Mettapedia.GSLT.Examples.ScopedLamCongExecution (term)

theorem underLam : InPlace lamCongRule ⟨[term],term,.fvar "B",.fvar "C"⟩ "B" "C" :=
  ⟨rfl,rfl,rfl,rfl,fun _ t => Passage.at_spine [term] 0 t,fun t => Passage.at_spine [term] 0 t⟩

theorem onFunction : InPlace appCongLRule appCongLStep "F" "G" :=
  ⟨rfl,rfl,rfl,rfl,fun _ t => Passage.at_spine [] 0 t,fun t => Passage.at_spine [] 0 t⟩

theorem onArgument : InPlace appCongRRule appCongRStep "A" "B" :=
  ⟨rfl,rfl,rfl,rfl,fun _ t => Passage.at_spine [] 0 t,fun t => Passage.at_spine [] 0 t⟩

/-! ## The result after the child returns -/

private theorem beta_out {Γ : Ctx sig} (b : Term sig (.term :: Γ) .term) (a : Term sig Γ .term) :
    ruleReduct? betaRule [("A",encodeTerm a),("B",encodeTerm b)] .schematic =
      some (encodeTerm (inst b a)) := by
  rw [capturedResult (by decide +kernel) (by decide +kernel) (by rfl), beta_target]

private theorem lam_out {Γ : Ctx sig} (u v : Term sig (.term :: Γ) .term) :
    ruleReduct? lamCongRule [("C",encodeTerm v),("B",encodeTerm u)] .schematic =
      some (encodeTerm (lamT v)) := by
  rw [capturedResult (by decide +kernel) (by decide +kernel) (by rfl)]
  simp [lamCongRule,captureSites,captureSitesOf,premiseSites,stepDepth,inPlaceDepth,
    captureDepth,captureDepthList,applyBindingsScoped,Substitution.liftBVars_zero]
  rfl

private theorem left_out {Γ : Ctx sig} (f g a : Term sig Γ .term) :
    ruleReduct? appCongLRule [("G",encodeTerm g),("A",encodeTerm a),("F",encodeTerm f)] .schematic =
      some (encodeTerm (appT g a)) := by
  rw [capturedResult (by decide +kernel) (by decide +kernel) (by rfl)]
  simp [appCongLRule,appCongLStep,captureSites,captureSitesOf,premiseSites,stepDepth,inPlaceDepth,
    captureDepth,captureDepthList,applyBindingsScoped,Substitution.liftBVars_zero]
  rfl

private theorem right_out {Γ : Ctx sig} (f a b : Term sig Γ .term) :
    ruleReduct? appCongRRule [("B",encodeTerm b),("A",encodeTerm a),("F",encodeTerm f)] .schematic =
      some (encodeTerm (appT f b)) := by
  rw [capturedResult (by decide +kernel) (by decide +kernel) (by rfl)]
  simp [appCongRRule,appCongRStep,captureSites,captureSitesOf,premiseSites,stepDepth,inPlaceDepth,
    captureDepth,captureDepthList,applyBindingsScoped,Substitution.liftBVars_zero]
  rfl

/-! ## Sound -/

variable {relEnv : RelationEnv}

/-- How a rule matches an encoding. -/
syntax "rule_match" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| rule_match $[$location]?) => `(tactic|
      (rw [matchRule_eq_matchPattern (by decide +kernel)] $[$location]? <;>
      simp [betaRule, lamCongRule, appCongLRule, appCongRRule, matchPattern, matchArgs, mergeBindings, encodeTerm,
        encodeArgs, wrapBinders, appT, lamT] $[$location]?))

theorem sound (selection : Selection) : ∀ {Γ : Ctx sig} (s : Term sig Γ .term) {witness : Witness} {target : Pattern},
    StepValid relEnv (selectedLanguage selection) (encodeTerm s) witness target →
      ∃ t, target = encodeTerm t ∧ SelectedStep selection Γ s t
  | _, .var _, _, _, valid => by
    cases valid with
    | rule found matched _ =>
      rw [selected_match (List.mem_of_getElem? found)] at matched
      rcases mem_selectedRules.mp (List.mem_of_getElem? found) with
        ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rule_match at matched
  | _, .op .lam (.cons body .nil), _, _, valid => by
    cases valid with
    | rule found matched premises reduced =>
      rw [selected_match (List.mem_of_getElem? found)] at matched
      rcases mem_selectedRules.mp (List.mem_of_getElem? found) with
        ⟨_, rfl⟩ | ⟨enabled, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · rule_match at matched
      · change _ ∈ matchRule lamCongRule (encodeTerm (lamT body)) at matched
        rw [lamCong_match, List.mem_singleton] at matched
        subst matched
        obtain ⟨_,_,stepped,rfl,_⟩ :=
          (underLam.premises_iff (s := encodeTerm body) rfl rfl).mp premises
        obtain ⟨t,rfl,child⟩ := sound selection body stepped
        exact ⟨lamT t, Option.some.inj (reduced.symm.trans (lam_out body t)), .lamCong enabled child⟩
      · rule_match at matched
      · rule_match at matched
  | _, .op .app (.cons function (.cons argument .nil)), _, _, valid => by
    cases valid with
    | rule found matched premises reduced =>
      rw [selected_match (List.mem_of_getElem? found)] at matched
      rcases mem_selectedRules.mp (List.mem_of_getElem? found) with
        ⟨enabled, rfl⟩ | ⟨_, rfl⟩ | ⟨enabled, rfl⟩ | ⟨enabled, rfl⟩
      · match function with
        | .var _ => rule_match at matched
        | .op .app (.cons _ (.cons _ .nil)) => rule_match at matched
        | .op .lam (.cons body .nil) =>
          change _ ∈ matchRule betaRule (encodeTerm (appT (lamT body) argument)) at matched
          rw [beta_match, List.mem_singleton] at matched
          subst matched
          cases premises with
          | nil => exact ⟨inst body argument, Option.some.inj (reduced.symm.trans (beta_out body argument)),
              .beta enabled body argument⟩
      · rule_match at matched
      · change _ ∈ matchRule appCongLRule (encodeTerm (appT function argument)) at matched
        rw [appCongL_match, List.mem_singleton] at matched
        subst matched
        obtain ⟨_,_,stepped,rfl,_⟩ :=
          (onFunction.premises_iff (s := encodeTerm function) rfl rfl).mp premises
        obtain ⟨t,rfl,child⟩ := sound selection function stepped
        exact ⟨appT t argument, Option.some.inj (reduced.symm.trans (left_out function t argument)),
          .appCongL enabled argument child⟩
      · change _ ∈ matchRule appCongRRule (encodeTerm (appT function argument)) at matched
        rw [appCongR_match, List.mem_singleton] at matched
        subst matched
        obtain ⟨_,_,stepped,rfl,_⟩ :=
          (onArgument.premises_iff (s := encodeTerm argument) rfl rfl).mp premises
        obtain ⟨t,rfl,child⟩ := sound selection argument stepped
        exact ⟨appT function t, Option.some.inj (reduced.symm.trans (right_out function argument t)),
          .appCongR enabled function child⟩

/-! ## Complete -/

theorem complete (selection : Selection) {Γ : Ctx sig} {source target : Term sig Γ .term}
    (step : SelectedStep selection Γ source target) :
    Step relEnv (selectedLanguage selection) (encodeTerm source) (encodeTerm target) := by
  induction step with
  | beta enabled body argument =>
    obtain ⟨index, found⟩ := List.getElem?_of_mem (mem_selectedRules.mpr (Or.inl ⟨enabled, rfl⟩))
    refine ⟨_, .rule found ?_ (.nil _) (beta_out body argument)⟩
    rw [selected_match (List.mem_of_getElem? found),beta_match body argument]
    exact List.mem_singleton_self _
  | @lamCong Γ enabled source target _ stepped =>
    obtain ⟨witness, valid⟩ := stepped
    obtain ⟨index, found⟩ := List.getElem?_of_mem (mem_selectedRules.mpr (Or.inr (Or.inl ⟨enabled, rfl⟩)))
    refine underLam.step found ?_ rfl rfl valid (lam_out source target)
    rw [selected_match (List.mem_of_getElem? found),lamCong_match source]
    exact List.mem_singleton_self _
  | @appCongL Γ enabled source target argument _ stepped =>
    obtain ⟨witness, valid⟩ := stepped
    obtain ⟨index, found⟩ :=
      List.getElem?_of_mem (mem_selectedRules.mpr (Or.inr (Or.inr (Or.inl ⟨enabled, rfl⟩))))
    refine onFunction.step found ?_ rfl rfl valid (left_out source target argument)
    rw [selected_match (List.mem_of_getElem? found),appCongL_match source argument]
    exact List.mem_singleton_self _
  | @appCongR Γ enabled source target function _ stepped =>
    obtain ⟨witness, valid⟩ := stepped
    obtain ⟨index, found⟩ :=
      List.getElem?_of_mem (mem_selectedRules.mpr (Or.inr (Or.inr (Or.inr ⟨enabled, rfl⟩))))
    refine onArgument.step found ?_ rfl rfl valid (right_out function source target)
    rw [selected_match (List.mem_of_getElem? found),appCongR_match function source]
    exact List.mem_singleton_self _

/-- **The selected steps are the reference steps of the encodings**, in every context. -/
theorem step_iff (selection : Selection) {Γ : Ctx sig} (source : Term sig Γ .term) (target : Pattern) :
    Step relEnv (selectedLanguage selection) (encodeTerm source) target ↔
      ∃ result, target = encodeTerm result ∧ SelectedStep selection Γ source result := by
  constructor
  · rintro ⟨witness, valid⟩
    exact sound selection source valid
  · rintro ⟨result, rfl, step⟩
    exact complete selection step

#print axioms step_iff

end Mettapedia.OSLF.NativeTypes.Instances.Lambda.ReferenceAgreement
