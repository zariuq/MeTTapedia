module

public import Mettapedia.GSLT.Compilation.Uniform.MatchesAndInstances
public import Mettapedia.OSLF.MeTTaIL.ContextualStepFuel

/-!
# Instances of rules whose premises are congruence premises

A rule whose premises are all congruence premises, each reading only names bound before it, and whose left side and
premise targets carry no explicit substitution, is admissible. An admissible rule steps at every instance whose
premise instances step (`step_of_admissible_instance`), one level of contextual depth above the deepest premise, for
every base evaluator. Its instance is matched by the source's matcher (`MatchesAndInstances.match_complete`, vector
and bag rests included), and what the premises bind agrees with the instantiating valuation
(`MatchesAndInstances.instance_agree`). A rule read by its shape (`RuleShape`) is authored by a language when an
admissible rule of the language has that shape (`Authors`); every instance of an authored shape steps
(`step_of_authors`). A plain rule, without premises, is the case `ContextualStep.step_of_instance`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.CongruenceInstances

open Mettapedia.OSLF.MeTTaIL Syntax Match MatchSpec ContextualStep
open ReflectiveCanonical ReflectiveSubstitution
open Mettapedia.OSLF.Framework.PredFiniteSufficient (BindingsValued lookupOrFvar mergeBindings_some_of_valued)
open Mettapedia.OSLF.MeTTaIL.Substitution (noExplicitSubst)
open Mettapedia.GSLT.Compilation.Uniform.OrderedMatching (names Covers Settled covers_extends lookup_of_valued)
open Mettapedia.GSLT.Compilation.Uniform.MatchesAndInstances (vectorRests bagRests BagSettled match_complete
  match_binds instance_agree)

/-! ## Introduction rules -/

/-- **Introduction for a congruence premise**: a step of the premise's instantiated source whose result matches its
target, followed by premises that hold, gives premises that hold, at the larger of the two depths. -/
theorem premisesAt_cons_congruence {base : BasePremiseEvaluator} {lang : LanguageDef.Source}
    {bindings premiseBindings middle final : Bindings} {source target candidate : Pattern} {premises : List Premise}
    (step : Step base lang (applyBindings bindings source) candidate)
    (matched : premiseBindings ∈ matchPattern target candidate)
    (merged : mergeBindings bindings premiseBindings = some middle)
    (rest : ∃ fuel, PremisesAt base lang fuel middle premises final) :
    ∃ fuel, PremisesAt base lang fuel bindings (.congruence source target :: premises) final := by
  obtain ⟨first, step⟩ := step
  obtain ⟨second, rest⟩ := rest
  exact ⟨max first second, .cons (.congruence (step.mono_fuel (Nat.le_max_left _ _)) matched merged)
    (rest.mono_fuel (Nat.le_max_right _ _))⟩

/-- **A matched rule whose premises hold steps**, one level above its premises. -/
theorem step_of_matched_rule {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {rule : RewriteRule}
    {source target : Pattern} {initial final : Bindings}
    (member : rule ∈ lang.rewrites) (matched : initial ∈ matchPatternForRule lang rule source)
    (premises : ∃ fuel, PremisesAt base lang fuel initial rule.premises final)
    (instantiated : applyBindingsForRule lang rule final = target) :
    Step base lang source target := by
  obtain ⟨fuel, premises⟩ := premises
  exact ⟨fuel + 1, .rule member matched premises instantiated⟩

/-! ## Instances of rules whose premises are congruence premises -/

/-- `valuation` binds the rests of `pattern` to closed collections of their kinds. -/
def RestsSettled (valuation : Bindings) (pattern : Pattern) : Prop :=
  Settled valuation (vectorRests pattern) ∧ BagSettled valuation (bagRests pattern)

/-- The premises are congruence premises whose targets carry no explicit substitution; each source reads only names
bound before it, by the left side or an earlier target, and so does the right side. -/
def ScopedPremises : List String → List Premise → Pattern → Bool
  | bound, [], right => (names right).all (· ∈ bound)
  | bound, .congruence source target :: premises, right =>
      (names source).all (· ∈ bound) && noExplicitSubst target &&
        ScopedPremises (bound ++ names target) premises right
  | _, _ :: _, _ => false

/-- A rule instantiated by `step_of_admissible_instance`: a left side without explicit substitution, no
metavariable moved across a binder, and scoped congruence premises. -/
def Admissible (rule : RewriteRule) : Bool :=
  noExplicitSubst rule.left && ruleDepthAligned rule && ScopedPremises (names rule.left) rule.premises rule.right

/-- `valuation` settles the rests of a congruence premise's target (`RestsSettled`). -/
def TargetSettled (valuation : Bindings) : Premise → Prop
  | .congruence _ target => RestsSettled valuation target
  | _ => False

/-- The instance of a congruence premise under `valuation` steps. -/
def InstanceSteps (base : BasePremiseEvaluator) (lang : LanguageDef.Source) (valuation : Bindings) : Premise → Prop
  | .congruence source target => Step base lang (applyBindings valuation source) (applyBindings valuation target)
  | _ => False

/-- Bindings valued by a valuation instantiate a pattern reading only covered names as the valuation does. -/
theorem applyBindings_eq_of_scoped {bindings valuation : Bindings} {bound : List String} {pattern : Pattern}
    (valued : BindingsValued bindings (lookupOrFvar valuation)) (covers : Covers bindings bound)
    (inside : (names pattern).all (· ∈ bound) = true) :
    applyBindings bindings pattern = applyBindings valuation pattern :=
  instance_agree pattern fun name member =>
    lookup_of_valued valued covers (by simpa using List.all_eq_true.mp inside name member)

/-- **Scoped congruence premises hold** from bindings valued by a valuation and covering the names bound so far,
when each premise's instance steps; they end at bindings that instantiate the right side as the valuation does. -/
theorem exists_premisesAt {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {valuation : Bindings}
    {right : Pattern} : ∀ (premises : List Premise) (bound : List String) (bindings : Bindings),
      ScopedPremises bound premises right = true → BindingsValued bindings (lookupOrFvar valuation) →
      Covers bindings bound → (∀ premise ∈ premises, TargetSettled valuation premise) →
      (∀ premise ∈ premises, InstanceSteps base lang valuation premise) →
      ∃ final, (∃ fuel, PremisesAt base lang fuel bindings premises final) ∧
        applyBindings final right = applyBindings valuation right
  | [], _, bindings, inScope, valued, covers, _, _ =>
      ⟨bindings, ⟨0, .nil bindings⟩, applyBindings_eq_of_scoped valued covers inScope⟩
  | .congruence source target :: premises, bound, bindings, inScope, valued, covers, targets, steps => by
      simp only [ScopedPremises, Bool.and_eq_true] at inScope
      obtain ⟨⟨sourceScoped, targetPlain⟩, restScoped⟩ := inScope
      obtain ⟨settled, bags⟩ := targets _ List.mem_cons_self
      obtain ⟨found, related, foundValued⟩ := match_complete valuation target targetPlain settled bags
      obtain ⟨middle, merged, middleValued⟩ := mergeBindings_some_of_valued bindings found _ valued foundValued
      have middleCovers : Covers middle (bound ++ names target) := by
        intro name member
        rcases List.mem_append.mp member with before | here
        · exact covers_extends covers (fun _ _ held => mergeBindings_subsumed_left merged held) name before
        · exact covers_extends (match_binds target related).1
            (fun _ _ held => mergeBindings_subsumed_right merged held) name here
      obtain ⟨final, rest, instantiated⟩ := exists_premisesAt premises _ middle restScoped middleValued
        middleCovers (fun premise member => targets premise (List.mem_cons_of_mem _ member))
        (fun premise member => steps premise (List.mem_cons_of_mem _ member))
      have stepped : Step base lang (applyBindings bindings source) (applyBindings valuation target) :=
        (applyBindings_eq_of_scoped valued covers sourceScoped) ▸ steps _ List.mem_cons_self
      exact ⟨final, premisesAt_cons_congruence stepped (matchPattern_iff_matchRel.mpr related) merged rest,
        instantiated⟩
  | .freshness _ :: _, _, _, inScope, _, _, _, _ => by simp [ScopedPremises] at inScope
  | .scopedStep _ :: _, _, _, inScope, _, _, _, _ => by simp [ScopedPremises] at inScope
  | .relationQuery _ _ :: _, _, _, inScope, _, _, _, _ => by simp [ScopedPremises] at inScope
  | .forAll _ _ _ :: _, _, _, inScope, _, _, _, _ => by simp [ScopedPremises] at inScope

/-- **An admissible rule steps at every instance whose premise instances step**, for every base evaluator: a
valuation settling the rests of the left side and of the premise targets instantiates the rule, one level of depth
above its deepest premise. -/
theorem step_of_admissible_instance {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {rule : RewriteRule}
    (member : rule ∈ lang.rewrites) (admissible : Admissible rule = true) {valuation : Bindings}
    (left : RestsSettled valuation rule.left) (targets : ∀ premise ∈ rule.premises, TargetSettled valuation premise)
    (premises : ∀ premise ∈ rule.premises, InstanceSteps base lang valuation premise) :
    Step base lang (applyBindings valuation rule.left) (applyBindings valuation rule.right) := by
  simp only [Admissible, Bool.and_eq_true] at admissible
  obtain ⟨⟨leftPlain, aligned⟩, inScope⟩ := admissible
  obtain ⟨initial, matched, valued⟩ := match_complete valuation rule.left leftPlain left.1 left.2
  obtain ⟨final, holds, instantiated⟩ :=
    exists_premisesAt rule.premises _ initial inScope valued (match_binds rule.left matched).1 targets premises
  refine step_of_matched_rule member ?_ holds ?_
  · rw [matchPatternForRule_eq_syntactic]
    exact matchPattern_iff_matchRel.mpr matched
  · rw [applyBindingsForRule_eq_syntactic, applyRuleBindings_eq_applyBindings _ _ aligned, instantiated]

/-! ## Rules read by their shape -/

/-- A rule's premises, left side and right side. -/
abbrev RuleShape := List Premise × Pattern × Pattern

/-- The shape of a rule. -/
def RuleShape.of (rule : RewriteRule) : RuleShape := (rule.premises, rule.left, rule.right)

/-- `lang` authors `shape`: one of its rules has that shape and is admissible. -/
def Authors (lang : LanguageDef.Source) (shape : RuleShape) : Prop :=
  ∃ rule ∈ lang.rewrites, RuleShape.of rule = shape ∧ Admissible rule = true

/-- A language whose rules are all admissible authors the shape of each. -/
theorem authors_of_mem {lang : LanguageDef.Source} (admissible : lang.rewrites.all Admissible = true) {shape : RuleShape}
    (member : shape ∈ lang.rewrites.map RuleShape.of) : Authors lang shape := by
  obtain ⟨rule, ruleMember, shaped⟩ := List.mem_map.mp member
  exact ⟨rule, ruleMember, shaped, List.all_eq_true.mp admissible rule ruleMember⟩

/-- **An authored shape steps at every instance whose premise instances step** (`step_of_admissible_instance`). -/
theorem step_of_authors {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {shape : RuleShape}
    (authors : Authors lang shape) {valuation : Bindings} (left : RestsSettled valuation shape.2.1)
    (targets : ∀ premise ∈ shape.1, TargetSettled valuation premise)
    (premises : ∀ premise ∈ shape.1, InstanceSteps base lang valuation premise)
    {source target : Pattern} (sourceEq : applyBindings valuation shape.2.1 = source)
    (targetEq : applyBindings valuation shape.2.2 = target) :
    Step base lang source target := by
  obtain ⟨rule, member, rfl, admissible⟩ := authors
  subst sourceEq targetEq
  exact step_of_admissible_instance member admissible left targets premises

/-! ## Plain rules -/

open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars allNoExplicitSubst)
open Mettapedia.GSLT.Compilation.Uniform.OrderedMatching (namesList)
open Mettapedia.GSLT.Compilation.Uniform.MatchesAndInstances (vectorRestsList bagRestsList)

mutual
/-- A match-correct pattern (metavariables, bound indices and constructors) has no explicit substitution and no
rest, and its names are its free variables. -/
theorem matchCorrect_shape : ∀ pattern : Pattern, isMatchCorrectAux pattern = true →
    noExplicitSubst pattern = true ∧ vectorRests pattern = [] ∧ bagRests pattern = [] ∧
      names pattern = freeVars pattern
  | .fvar _, _ => by simp [noExplicitSubst, vectorRests, bagRests, names, freeVars]
  | .bvar _, _ => by simp [noExplicitSubst, vectorRests, bagRests, names, freeVars]
  | .apply _ arguments, correct => by
      obtain ⟨plain, vectors, bags, named⟩ :=
        matchCorrectList_shape arguments (by simpa [isMatchCorrectAux] using correct)
      simp [noExplicitSubst, vectorRests, bagRests, names, freeVars, plain, vectors, bags, named]
  | .lambda _ _, correct => by simp [isMatchCorrectAux] at correct
  | .multiLambda _ _ _, correct => by simp [isMatchCorrectAux] at correct
  | .subst _ _, correct => by simp [isMatchCorrectAux] at correct
  | .collection _ _ _, correct => by simp [isMatchCorrectAux] at correct

/-- The list form of `matchCorrect_shape`. -/
theorem matchCorrectList_shape : ∀ patterns : List Pattern, isMatchCorrectListAux patterns = true →
    allNoExplicitSubst patterns = true ∧ vectorRestsList patterns = [] ∧ bagRestsList patterns = [] ∧
      namesList patterns = patterns.flatMap freeVars
  | [], _ => by simp [allNoExplicitSubst, vectorRestsList, bagRestsList, namesList]
  | pattern :: patterns, correct => by
      simp only [isMatchCorrectListAux, Bool.and_eq_true] at correct
      obtain ⟨headPlain, headVectors, headBags, headNames⟩ := matchCorrect_shape pattern correct.1
      obtain ⟨tailPlain, tailVectors, tailBags, tailNames⟩ := matchCorrectList_shape patterns correct.2
      simp [allNoExplicitSubst, vectorRestsList, bagRestsList, namesList, headPlain, headVectors, headBags,
        headNames, tailPlain, tailVectors, tailBags, tailNames]
end

namespace Controls

/-- A left side that is an explicit substitution is not admissible: the matcher reads it as written, while its
instance evaluates it. -/
example : Admissible ⟨"Substitution", [], [], .subst (.fvar "x") (.fvar "y"), .fvar "x", none⟩ = false := by
  decide

/-- A premise whose source reads a name that only a later premise binds is not admissible. -/
example : Admissible ⟨"Late", [], [.congruence (.fvar "y") (.fvar "z"), .congruence (.fvar "x") (.fvar "y")],
    .fvar "x", .fvar "z", none⟩ = false := by
  decide

/-- A rule whose right side reads a metavariable bound nowhere is not admissible: at a valuation binding it, the
rule's result would keep the metavariable. -/
example : Admissible ⟨"Unbound", [], [], .fvar "x", .fvar "y", none⟩ = false := by decide

/-- A rule with a freshness premise is not admissible. -/
example : Admissible ⟨"Fresh", [], [.freshness ⟨"x", .fvar "y"⟩], .fvar "x", .fvar "x", none⟩ = false := by
  decide

/-- A rule reading only what its left side binds is admissible, a bag with a rest on its left side included. -/
example : Admissible ⟨"Copy", [], [], .fvar "x", .apply "R16WordIs" [.collection .vec [.fvar "x"] none], none⟩ =
    true := by
  decide

example : Admissible ⟨"Rest", [], [], .collection .hashBag [.fvar "x"] (some "rest"), .fvar "rest", none⟩ =
    true := by
  decide

end Controls

end Mettapedia.OSLF.Framework.CongruenceInstances
