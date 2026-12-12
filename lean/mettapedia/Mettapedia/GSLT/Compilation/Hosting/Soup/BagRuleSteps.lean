module

public import Mettapedia.GSLT.Compilation.BagRewritesOnTheStep
public import Mettapedia.GSLT.LanguageDef.BagNormalFormEquivalence

/-!
# Bag rewrites of a language definition, read on components

Facts about the step of a language definition (`ContextualStep.Step`) and about the normal form of its bag laws
(`BagNormalForm.normalForm`), for any language. They are what a comparison of the soup semantics of a derived
presentation with the language's own semantics uses.

* **Components** (`components_bag`, `components_apply`, `components_unit`): the multiset of normal components of a
  pattern (`BagNormalForm.componentMultiset`) adds over the elements of a bag, is one component at a constructor
  application other than the unit, and is empty at the unit.
* **A bag rewrite fires** (`step_of_bagRewrite`): a rule `{p₁, …, pₘ, ...rest} ~> {q₁, …, qₙ, ...rest}` with no
  premise fires at every bag that holds instances of the `pᵢ`, in any arrangement, and gives the instances of the
  `qⱼ` beside an arrangement of the others.
* **A firing of a bag rewrite, inverted** (`bag_of_match`, `bagRewrite_inverts`): the source is a bag that divides
  into the instances of the `pᵢ` and a remainder, and the target is the instances of the `qⱼ` beside that remainder.
* **The congruence rule of a bag, inverted** (`parCong_inverts`): the source is a bag, one of its elements takes a
  step, and the target is the bag with that element replaced.
* Negative example: a constructor application is no bag, so no bag rewrite fires at it (`no_match_of_apply`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.LanguageSteps

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)
open Mettapedia.OSLF.Framework.PredFiniteSufficient
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Presentation.Schematic
  (extends_refl extends_left extends_right)
open Mettapedia.GSLT.Compilation.BagRewritesOnTheStep
  (bag matchBag_sound_instance matchBag_complete_instance applyBindings_withRest)
open Mettapedia.GSLT.LanguageDef.BagNormalForm

/-! ## Components -/

section Components

variable (unit : String)

/-- **The components of a bag** are those of its elements. -/
theorem components_bag (elements : List Pattern) :
    componentMultiset unit (bag elements) = (elements.map (componentMultiset unit)).sum := by
  have plain : ∀ component ∈ sortPatterns (bagContents unit (elements.map (normalForm (some unit)))),
      component ≠ .apply unit [] ∧ ¬ IsBagNode component := by
    intro component member
    refine bagContents_spec (elements := elements.map (normalForm (some unit))) ?_ (mem_sortPatterns.mp member)
    intro element inElements
    obtain ⟨original, -, rfl⟩ := List.mem_map.mp inElements
    exact rootNormal_normalForm unit original
  have contents : bagContents unit [normalForm (some unit) (bag elements)] =
      sortPatterns (bagContents unit (elements.map (normalForm (some unit)))) := by
    rw [normalForm_bag]
    exact bagContents_collapse plain
  have sum : ∀ patterns : List Pattern,
      ((bagContents unit (patterns.map (normalForm (some unit))) : List Pattern) : Multiset Pattern) =
        (patterns.map (componentMultiset unit)).sum := by
    intro patterns
    induction patterns with
    | nil => rfl
    | cons pattern patterns recurse =>
        rw [List.map_cons, bagContents_cons, ← Multiset.coe_add, recurse, List.map_cons, List.sum_cons]
        rfl
  unfold componentMultiset
  rw [contents]
  exact (Multiset.coe_eq_coe.mpr (Mettapedia.GSLT.LanguageDef.BagNormalForm.sortPatterns_perm _)).trans
    (sum elements)

/-- **A constructor application other than the unit is one component**: itself, with normal arguments. -/
theorem components_apply {label : String} {arguments : List Pattern} (notUnit : label ≠ unit ∨ arguments ≠ []) :
    componentMultiset unit (.apply label arguments) = {.apply label (arguments.map (normalForm (some unit)))} := by
  have different : Pattern.apply label (arguments.map (normalForm (some unit))) ≠ .apply unit [] := by
    intro same
    injection same with labels emptied
    rcases notUnit with notLabel | notNil
    · exact notLabel labels
    · exact notNil (List.map_eq_nil_iff.mp emptied)
  unfold componentMultiset
  rw [normalForm_apply]
  simp [bagContents, splice, different]

/-- **The unit has no component.** -/
theorem components_unit : componentMultiset unit (.apply unit []) = 0 := by
  unfold componentMultiset
  rw [normalForm_apply]
  simp [bagContents, splice]

/-- Patterns with one normal form have the same components. -/
theorem components_congr {first second : Pattern}
    (same : normalForm (some unit) first = normalForm (some unit) second) :
    componentMultiset unit first = componentMultiset unit second := by
  unfold componentMultiset
  rw [same]

end Components

/-! ## Bag rewrites -/

section Rewrites

variable {base : BasePremiseEvaluator} {language : LanguageDef}

/-- **A bag rewrite fires at a bag that holds instances of its taken members**, in any arrangement, and gives the
instances of its made members beside an arrangement of the others. -/
theorem step_of_bagRewrite {rule : RewriteRule} (member : rule ∈ language.rewrites)
    (premiseFree : rule.premises = []) (aligned : ruleDepthAligned rule = true)
    {takes makes : List Pattern} {rest : String}
    (left : rule.left = .collection .hashBag takes (some rest))
    (right : rule.right = .collection .hashBag makes (some rest))
    (takesCorrect : ∀ pattern ∈ takes, isMatchCorrectAux pattern = true)
    (makesCorrect : ∀ pattern ∈ makes, isMatchCorrectAux pattern = true)
    (restFresh : rest ∉ takes.flatMap freeVars)
    (bound : ∀ name ∈ makes.flatMap freeVars, name ∈ takes.flatMap freeVars)
    (bindings : Bindings) {members others : List Pattern}
    (perm : (takes.map (applyBindings bindings) ++ others).Perm members) :
    ∃ arranged, arranged.Perm others ∧
      Step base language (bag members) (bag (makes.map (applyBindings bindings) ++ arranged)) := by
  obtain ⟨arranged, arrangedPerm, complete⟩ :=
    matchBag_complete_instance bindings rest takes members others takesCorrect perm
  let chosen : Bindings := (rest, bag arranged) :: bindings
  have keeps : ∀ name, name ≠ rest → lookupOrFvar chosen name = lookupOrFvar bindings name := by
    intro name different
    simp [chosen, lookupOrFvar, applyBindings, Ne.symm different]
  have takesSame : takes.map (applyBindings chosen) = takes.map (applyBindings bindings) :=
    List.map_congr_left fun pattern inside =>
      applyBindings_eq_of_agree_isMatchCorrect (takesCorrect pattern inside)
        fun name occurs => keeps name fun same =>
          restFresh (same ▸ List.mem_flatMap.mpr ⟨pattern, inside, occurs⟩)
  obtain ⟨found, matched, -, covers⟩ := complete chosen takesSame (by simp [chosen, applyBindings])
  obtain ⟨foundTakes, foundRest⟩ := covers found (extends_refl _)
  have foundAgrees : ∀ name ∈ takes.flatMap freeVars, lookupOrFvar found name = lookupOrFvar bindings name := by
    intro name occurs
    obtain ⟨pattern, inside, inPattern⟩ := List.mem_flatMap.mp occurs
    exact applyBindings_injective_isMatchCorrect (takesCorrect pattern inside)
      (List.map_inj_left.mp (foundTakes.trans takesSame) pattern inside) name inPattern
  have makesSame : makes.map (applyBindings found) = makes.map (applyBindings bindings) :=
    List.map_congr_left fun pattern inside =>
      applyBindings_eq_of_agree_isMatchCorrect (makesCorrect pattern inside)
        fun name occurs => foundAgrees name (bound name (List.mem_flatMap.mpr ⟨pattern, inside, occurs⟩))
  have isMatch : found ∈ matchPatternForRule language rule (bag members) := by
    rw [matchPatternForRule_eq_syntactic, left]
    exact matchPattern_iff_matchRel.mpr (.collection (by decide) matched)
  have noPremise : PremisesAt base language 0 found rule.premises found := by
    rw [premiseFree]
    exact .nil found
  have result : applyBindingsForRule language rule found =
      bag (makes.map (applyBindings bindings) ++ arranged) := by
    rw [applyBindingsForRule_eq_applyBindings _ _ _ aligned, right, applyBindings_withRest foundRest, makesSame]
  exact ⟨arranged, arrangedPerm, 1, .rule member isMatch noPremise result⟩

/-- **A match of a bag pattern with a rest**: the source is a bag that divides into instances of the members of the
pattern and a remainder, to which the rest is bound. -/
theorem bag_of_match {takes : List Pattern} {rest : String}
    (takesCorrect : ∀ pattern ∈ takes, isMatchCorrectAux pattern = true) {source : Pattern} {found : Bindings}
    (matched : found ∈ matchPattern (.collection .hashBag takes (some rest)) source) :
    ∃ members tail remainder, source = .collection .hashBag members tail ∧
      ∀ extended, BindingsExtends found extended →
        (takes.map (applyBindings extended) ++ remainder).Perm members ∧
          applyBindings extended (.fvar rest) = bag remainder := by
  have relation := matchPattern_sound matched
  cases relation with
  | collection _ bagMatched =>
      obtain ⟨remainder, holds⟩ := matchBag_sound_instance takesCorrect bagMatched
      exact ⟨_, _, remainder, rfl, holds⟩

/-- **A firing of a bag rewrite, inverted**: the source is a bag that divides into the instances of the taken
members and a remainder, and the target is the instances of the made members beside that remainder. -/
theorem bagRewrite_inverts {rule : RewriteRule} (premiseFree : rule.premises = [])
    (aligned : ruleDepthAligned rule = true) {takes makes : List Pattern} {rest : String}
    (left : rule.left = .collection .hashBag takes (some rest))
    (right : rule.right = .collection .hashBag makes (some rest))
    (takesCorrect : ∀ pattern ∈ takes, isMatchCorrectAux pattern = true)
    {fuel : ℕ} {source target : Pattern} {initial final : Bindings}
    (matched : initial ∈ matchPatternForRule language rule source)
    (premises : PremisesAt base language fuel initial rule.premises final)
    (result : applyBindingsForRule language rule final = target) :
    ∃ members tail remainder, source = .collection .hashBag members tail ∧
      (takes.map (applyBindings initial) ++ remainder).Perm members ∧
        target = bag (makes.map (applyBindings initial) ++ remainder) := by
  rw [premiseFree] at premises
  cases premises
  rw [matchPatternForRule_eq_syntactic, left] at matched
  obtain ⟨members, tail, remainder, rfl, holds⟩ := bag_of_match takesCorrect matched
  obtain ⟨perm, restBound⟩ := holds initial (extends_refl _)
  refine ⟨members, tail, remainder, rfl, perm, ?_⟩
  rw [applyBindingsForRule_eq_applyBindings _ _ _ aligned, right, applyBindings_withRest restBound] at result
  exact result.symm

/-- **A firing of the congruence rule of a bag, inverted**: the source is a bag, one of its elements takes a step,
and the target is the bag with that element replaced. -/
theorem parCong_inverts {fuel : ℕ} {source target : Pattern} {initial final : Bindings}
    (matched : initial ∈ matchPatternForRule language rhoParCongRewrite source)
    (premises : PremisesAt base language fuel initial rhoParCongRewrite.premises final)
    (result : applyBindingsForRule language rhoParCongRewrite final = target) :
    ∃ members tail remainder element candidate, source = .collection .hashBag members tail ∧
      (element :: remainder).Perm members ∧ StepAt base language fuel element candidate ∧
        target = bag (candidate :: remainder) := by
  rw [matchPatternForRule_eq_syntactic] at matched
  obtain ⟨members, tail, remainder, rfl, holds⟩ :=
    bag_of_match (takes := [.fvar "S"]) (rest := "rest") (by decide) matched
  have premises' : PremisesAt base language fuel initial [.congruence (.fvar "S") (.fvar "T")] final := premises
  cases premises' with
  | cons first others =>
      cases others
      cases first with
      | congruence stepped premiseMatched merged =>
          obtain ⟨perm, -⟩ := holds initial (extends_refl _)
          obtain ⟨-, restBound⟩ := holds _ (extends_left merged)
          have candidateBound := matchRel_correct_of_extends (matchPattern_sound premiseMatched) (by decide)
            (extends_right merged)
          refine ⟨members, tail, remainder, _, _, rfl, perm, stepped, ?_⟩
          rw [applyBindingsForRule_eq_applyBindings _ _ _ (by decide)] at result
          have shape : rhoParCongRewrite.right = .collection .hashBag [.fvar "T"] (some "rest") := rfl
          rw [shape, applyBindings_withRest restBound] at result
          rw [← result, List.map_singleton, candidateBound]
          rfl

/-- **Control**: no bag pattern matches a constructor application. -/
theorem no_match_of_apply {takes : List Pattern} {rest : Option String} {label : String} {arguments : List Pattern}
    {found : Bindings} : found ∉ matchPattern (.collection .hashBag takes rest) (.apply label arguments) := by
  intro matched
  cases matchPattern_sound matched

end Rewrites

#print axioms components_bag
#print axioms components_apply
#print axioms step_of_bagRewrite
#print axioms bagRewrite_inverts
#print axioms parCong_inverts
#print axioms no_match_of_apply

end Mettapedia.GSLT.Compilation.Hosting.Soup.LanguageSteps
