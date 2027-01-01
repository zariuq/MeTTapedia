module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.BagCongruence
public import Mettapedia.GSLT.Compilation.BagRewritesOnTheStep
public import Mettapedia.GSLT.LanguageDef.BagNormalFormEquivalence
public import Mettapedia.GSLT.LanguageDef.RestMatching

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
* **The same for any forms** (`Takes`, `bag_fires`, `bag_inverts`): the `pᵢ` and `qⱼ` may hold binders, substitutions,
  collections and repeated unknowns; only the rest must not occur in them. What is taken and what is made then does not
  depend on the remainder. Rewrites without a rest are `one_fires`, `one_inverts`, `closed_fires`, `closed_inverts`.
* **The congruence of a bag** (`congruence_fires`, `congruence_inverts`; for the names of the ρ-calculus
  `parCong_inverts`): the source is a bag, one of its elements takes a step, and the target is the bag with that element
  replaced.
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

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source}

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

/-! ### Whatever the forms are -/

/-- **What a rewrite takes and makes in a bag**: its forms match these members, one each, under one assignment of the
unknowns, and what it makes are the instances of the other forms. -/
def Takes (takes makes taken made : List Pattern) : Prop :=
  ∃ bindings, MatchBagRel takes none .hashBag taken bindings ∧
    made = makes.map (applyBindingsScoped (.collection .hashBag takes none) bindings 0)

/-- The instances of the forms of a rewrite do not depend on its rest. -/
theorem instances_same {takes makes : List Pattern} {rest : String} {bindings : Bindings}
    (fresh : ∀ form ∈ makes, rest ∉ form.freeFvarNames) :
    makes.map (applyBindingsScoped (.collection .hashBag takes (some rest)) bindings 0) =
      makes.map (applyBindingsScoped (.collection .hashBag takes none) (LanguageDef.RestMatching.without rest bindings) 0) := by
  refine List.map_congr_left fun form inside => LanguageDef.RestMatching.instance_same form 0 fun name found => ?_
  have different : name ≠ rest := fun same => fresh form inside (same ▸ found)
  exact ⟨(LanguageDef.RestMatching.find_without different bindings).symm, LanguageDef.RestMatching.captureDepth_rest different .hashBag takes⟩

/-- **A rewrite of a bag fires where its forms match some members**; the others stay, in some order. -/
theorem bag_fires {rule : RewriteRule} (listed : rule ∈ language.rewrites) (free : rule.premises = [])
    {takes makes : List Pattern} {rest : String} (left : rule.left = .collection .hashBag takes (some rest))
    (right : rule.right = .collection .hashBag makes (some rest))
    (fresh : ∀ form ∈ takes ++ makes, rest ∉ form.freeFvarNames) {taken made others members : List Pattern}
    (fits : Takes takes makes taken made) (parts : (taken ++ others).Perm members) :
    ∃ still : List Pattern, still.Perm others ∧ Step base language (bag members) (bag (made ++ still)) := by
  obtain ⟨bindings, matched, rfl⟩ := fits
  obtain ⟨still, whole, order, found, plain, _, bound⟩ :=
    LanguageDef.RestMatching.bag_join (fun form inside => fresh form (List.mem_append_left _ inside)) matched parts
  refine ⟨still, order, 1, .rule (initialBindings := whole) (finalBindings := whole) listed ?_ ?_ ?_⟩
  · rw [matchPatternForRule_eq_syntactic, left]
    exact matchPattern_iff_matchRel.mpr (.collection (by decide) found)
  · rw [free]; exact .nil _
  · rw [applyBindingsForRule_eq_syntactic, applyRuleBindings, left, right]
    simp only [applyBindingsScoped, applyBindingsScopedList_eq_map, LanguageDef.RestMatching.restSplice_top bound]
    rw [instances_same fun form inside => fresh form (List.mem_append_right _ inside), plain]

/-- **A firing of a rewrite of a bag, inverted**: its forms match some members, and the others stay. -/
theorem bag_inverts {rule : RewriteRule} (free : rule.premises = []) {takes makes : List Pattern} {rest : String}
    (left : rule.left = .collection .hashBag takes (some rest))
    (right : rule.right = .collection .hashBag makes (some rest))
    (fresh : ∀ form ∈ takes ++ makes, rest ∉ form.freeFvarNames) {fuel : ℕ} {source target : Pattern}
    {initial final : Bindings} (matched : initial ∈ matchPatternForRule language rule source)
    (premises : PremisesAt base language fuel initial rule.premises final)
    (result : applyBindingsForRule language rule final = target) :
    ∃ members tail taken made others, source = .collection .hashBag members tail ∧
      (taken ++ others).Perm members ∧ Takes takes makes taken made ∧ target = bag (made ++ others) := by
  rw [free] at premises
  cases premises
  rw [matchPatternForRule_eq_syntactic, left] at matched
  cases matchPattern_sound matched with
  | collection _ found =>
    obtain ⟨taken, others, parts, part, bound⟩ :=
      LanguageDef.RestMatching.bag_split (fun form inside => fresh form (List.mem_append_left _ inside)) found
    refine ⟨_, _, taken, _, others, rfl, parts, ⟨_, part, rfl⟩, ?_⟩
    rw [← result, applyBindingsForRule_eq_syntactic, applyRuleBindings, left, right]
    simp only [applyBindingsScoped, applyBindingsScopedList_eq_map, LanguageDef.RestMatching.restSplice_top bound]
    rw [instances_same fun form inside => fresh form (List.mem_append_right _ inside)]

/-- A rewrite of one term, read as one that takes one member and makes one. -/
theorem one_inverts {rule : RewriteRule} (free : rule.premises = []) {fuel : ℕ} {source target : Pattern}
    {initial final : Bindings} (matched : initial ∈ matchPatternForRule language rule source)
    (premises : PremisesAt base language fuel initial rule.premises final)
    (result : applyBindingsForRule language rule final = target) :
    Takes [rule.left] [rule.right] [source] [target] := by
  rw [free] at premises
  cases premises
  rw [matchPatternForRule_eq_syntactic] at matched
  refine ⟨initial, .cons 0 (by simp) (matchPattern_sound matched) .nilNoRest rfl, ?_⟩
  rw [← result, applyBindingsForRule_eq_syntactic, applyRuleBindings, List.map_singleton]
  exact congrArg (fun term => [term]) (LanguageDef.RestMatching.instance_same rule.right 0 fun name _ =>
    ⟨rfl, (LanguageDef.RestMatching.captureDepth_one name .hashBag rule.left).symm⟩)

/-- A rewrite of one term fires where its form matches. -/
theorem one_fires {rule : RewriteRule} (listed : rule ∈ language.rewrites) (free : rule.premises = [])
    {taken made : List Pattern} (fits : Takes [rule.left] [rule.right] taken made) :
    ∃ source target, taken = [source] ∧ made = [target] ∧ Step base language source target := by
  obtain ⟨bindings, matched, rfl⟩ := fits
  cases matched with
  | @cons _ _ found _ _ _ _ _ index bound here later merged =>
    generalize remain : taken.eraseIdx index = others at later
    cases later
    have only : taken = [taken[index]] := by
      have parts := List.getElem_cons_eraseIdx_perm bound
      rw [remain] at parts
      exact List.perm_singleton.mp parts.symm
    obtain rfl : found = bindings := by simpa [LanguageDef.RestMatching.merge_nil] using merged
    refine ⟨taken[index], _, only, rfl, 1, .rule (initialBindings := found) (finalBindings := found) listed ?_
      (by rw [free]; exact .nil _) ?_⟩
    · rw [matchPatternForRule_eq_syntactic]
      exact matchPattern_iff_matchRel.mpr here
    · rw [applyBindingsForRule_eq_syntactic, applyRuleBindings]
      exact LanguageDef.RestMatching.instance_same rule.right 0 fun name _ =>
        ⟨rfl, (LanguageDef.RestMatching.captureDepth_one name .hashBag rule.left).symm⟩

/-- A rewrite of a whole bag takes all its members. -/
theorem closed_inverts {rule : RewriteRule} (free : rule.premises = []) {takes : List Pattern}
    (left : rule.left = .collection .hashBag takes none) {fuel : ℕ} {source target : Pattern} {initial final : Bindings}
    (matched : initial ∈ matchPatternForRule language rule source)
    (premises : PremisesAt base language fuel initial rule.premises final)
    (result : applyBindingsForRule language rule final = target) :
    ∃ members tail, source = .collection .hashBag members tail ∧ Takes takes [rule.right] members [target] := by
  rw [free] at premises
  cases premises
  rw [matchPatternForRule_eq_syntactic, left] at matched
  cases matchPattern_sound matched with
  | collection _ found =>
    refine ⟨_, _, rfl, _, found, ?_⟩
    rw [← result, applyBindingsForRule_eq_syntactic, applyRuleBindings, left, List.map_singleton]

/-- A rewrite of a whole bag fires where its forms match all members. -/
theorem closed_fires {rule : RewriteRule} (listed : rule ∈ language.rewrites) (free : rule.premises = [])
    {takes : List Pattern} (left : rule.left = .collection .hashBag takes none) {taken made : List Pattern}
    (fits : Takes takes [rule.right] taken made) :
    ∃ target, made = [target] ∧ Step base language (bag taken) target := by
  obtain ⟨bindings, matched, rfl⟩ := fits
  refine ⟨_, rfl, 1, .rule listed (initialBindings := bindings) ?_ (by rw [free]; exact .nil _) ?_⟩
  · rw [matchPatternForRule_eq_syntactic, left]
    exact matchPattern_iff_matchRel.mpr (.collection (by decide) matched)
  · rw [applyBindingsForRule_eq_syntactic, applyRuleBindings, left]

/-! ### The congruence -/

/-- **A firing of the congruence of a bag, inverted**: the source is a bag, one of its elements takes a step,
and the target is the bag with that element replaced. -/
theorem congruence_inverts {rule : RewriteRule} (congruence : Congruence rule) {fuel : ℕ} {source target : Pattern}
    {initial final : Bindings} (matched : initial ∈ matchPatternForRule language rule source)
    (premises : PremisesAt base language fuel initial rule.premises final)
    (result : applyBindingsForRule language rule final = target) :
    ∃ members tail remainder element candidate, source = .collection .hashBag members tail ∧
      (element :: remainder).Perm members ∧ StepAt base language fuel element candidate ∧
        target = bag (candidate :: remainder) := by
  obtain ⟨first, second, rest, different, apart, new, conditions, left, right⟩ := congruence.names
  have aligned : ruleDepthAligned rule = true := by
    simp [ruleDepthAligned, left, right, depthAligned, depthAlignedList, captureDepth, captureDepthList, different,
      apart, new.symm]
  rw [matchPatternForRule_eq_syntactic, left] at matched
  rw [conditions] at premises
  obtain ⟨members, tail, remainder, rfl, holds⟩ := bag_of_match (by simp [isMatchCorrectAux]) matched
  cases premises with
  | cons one others =>
      cases others
      cases one with
      | congruence stepped premiseMatched merged =>
          obtain ⟨perm, -⟩ := holds initial (extends_refl _)
          obtain ⟨-, restBound⟩ := holds _ (extends_left merged)
          have candidateBound := matchRel_correct_of_extends (matchPattern_sound premiseMatched) rfl
            (extends_right merged)
          refine ⟨members, tail, remainder, _, _, rfl, perm, stepped, ?_⟩
          rw [applyBindingsForRule_eq_applyBindings _ _ _ aligned, right, applyBindings_withRest restBound] at result
          rw [← result, List.map_singleton, candidateBound]
          rfl

/-- **The congruence of a bag fires** at every element that takes a step. -/
theorem congruence_fires {rule : RewriteRule} (listed : rule ∈ language.rewrites) (congruence : Congruence rule)
    {element candidate : Pattern} (step : Step base language element candidate) (others : List Pattern) :
    Step base language (bag (element :: others)) (bag (candidate :: others)) := by
  obtain ⟨first, second, rest, different, apart, new, conditions, left, right⟩ := congruence.names
  obtain ⟨fuel, step⟩ := step
  have one : (first == rest) = false := by simpa using apart
  have two : (rest == second) = false := by simpa using new.symm
  have three : (first == second) = false := by simpa using different
  have four : (second == rest) = false := by simpa using new
  have start : applyBindings [(rest, bag others), (first, element)] (.fvar first) = element := by
    simp [applyBindings, apart.symm]
  refine ⟨fuel + 1, .rule (initialBindings := [(rest, bag others), (first, element)])
    (finalBindings := [(second, candidate), (rest, bag others), (first, element)]) listed ?_ ?_ ?_⟩
  · rw [matchPatternForRule_eq_syntactic, left]
    refine matchPattern_iff_matchRel.mpr (.collection (by decide) (.cons 0 (by simp) .fvar .nilRest ?_))
    simp [mergeBindings, one]
  · rw [conditions]
    refine .cons (.congruence (premiseBindings := [(second, candidate)]) (by rw [start]; exact step) ?_ ?_) (.nil _)
    · exact matchPattern_iff_matchRel.mpr .fvar
    · simp [mergeBindings, two, three]
  · rw [applyBindingsForRule_eq_syntactic, applyRuleBindings, right]
    have bound : List.find? (fun entry : String × Pattern => entry.1 == rest)
        [(second, candidate), (rest, bag others), (first, element)] = some (rest, bag others) := by simp [four]
    simp only [applyBindingsScoped, applyBindingsScopedList_eq_map, List.map_singleton,
      LanguageDef.RestMatching.restSplice_top bound]
    cases captureDepth second 0 rule.left <;> simp [Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars_zero]

/-- The congruence with the names it has in the ρ-calculus. -/
theorem congruence_rho : Congruence rhoParCongRewrite :=
  ⟨⟨"S", "T", "rest", by decide, by decide, by decide, rfl, rfl, rfl⟩⟩

/-- **A firing of the congruence rule of the ρ-calculus, inverted.** -/
theorem parCong_inverts {fuel : ℕ} {source target : Pattern} {initial final : Bindings}
    (matched : initial ∈ matchPatternForRule language rhoParCongRewrite source)
    (premises : PremisesAt base language fuel initial rhoParCongRewrite.premises final)
    (result : applyBindingsForRule language rhoParCongRewrite final = target) :
    ∃ members tail remainder element candidate, source = .collection .hashBag members tail ∧
      (element :: remainder).Perm members ∧ StepAt base language fuel element candidate ∧
        target = bag (candidate :: remainder) :=
  congruence_inverts congruence_rho matched premises result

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
