module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.CanonicalForm
public import Mettapedia.GSLT.Compilation.Hosting.Soup.OwnTypes
public import Mettapedia.GSLT.Compilation.Hosting.Soup.Accepted

/-!
# The canonical form read from a definition

A definition whose equations each say that one constructor cancels another, `q(d(X)) = X`, and whose only collection is
its parallel composition, has the laws of `CanonicalForm`. `canonicalLaws?` reads them from the definition.

* Each equation at a sort is a use of these laws, in one direction or the other (`use_of_step`), and each use of them in
  a term of the definition is an equation at a sort (`step_of_use`). So a term is equal to its canonical form, and equal
  terms have one canonical form.
* If besides no form of a transform contains a constructor with a law (`lawless`), and no rest is open in what is made
  (`restless`), then the canonical form is one for the transforms (`canonicalForm`), and the terms of the definition are
  its canonical spaces (`canonicalSpaces`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.OwnSteps

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule_eq_syntactic)
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.BagNormalForm (isObjectPatternList_iff hasCanonicalBinderMetadataList_iff
  elementsHaveType_iff collectionFree)
open Mettapedia.GSLT.LanguageDef.LayeredDefinition (EqualAt)

/-! ## The laws of a definition -/

/-- **The equation `outer(inner(X)) = X`**, for a variable of the sort `sort`. -/
structure Cancels (language : LanguageDef.Source) (equation : Equation) (outer inner name sort : String) : Prop where
  left : equation.left = .apply outer [.apply inner [.fvar name]]
  right : equation.right = .fvar name
  free : equation.premises = []
  raw : readsRaw equation = true
  context : equation.typeContext = [(name, .base sort)]
  typed : RuleTyping language (orientedRule equation .forward) (fun _ => []) (.base sort)

/-- **The laws of a definition**: each of its equations says that one constructor cancels another, and its only
collection is the parallel composition of the sort `sort`. -/
structure HasLaws (language : LanguageDef.Source) (sort : String) (laws : Laws) : Prop where
  parallel : Parallel language sort laws.unit
  labels : (language.terms.map (·.label)).Nodup
  plain : ∀ rule ∈ language.terms, (rule.category = sort ∧ rule.collectionRepresentation = .bare ∧
      ∃ name, rule.params = [.simple name (.collection .hashBag (.base sort))]) ∨
    ∀ parameter ∈ rule.params, collectionFree parameter.typeExpr = true
  equations : ∀ equation ∈ language.equations, ∃ outer inner name own,
    (outer, inner) ∈ laws.cancels ∧ Cancels language equation outer inner name own
  cancels : ∀ pair ∈ laws.cancels, ∃ equation ∈ language.equations, ∃ name own,
    Cancels language equation pair.1 pair.2 name own
  apart : laws.Apart

section Uses

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {sort : String} {laws : Laws}

theorem Use.fill {first second : Pattern} (use : Use laws first second) : ∀ context : OneHoleContext,
    Use laws (context.fill first) (context.fill second)
  | .hole => use
  | .apply label before inner after => .argument label before after (use.fill inner)
  | .lambda binder inner => .lambda binder (use.fill inner)
  | .multiLambda arity binders inner => .multiLambda arity binders (use.fill inner)
  | .substBody inner other => .body other (use.fill inner)
  | .substReplacement other inner => .replacement other (use.fill inner)
  | .collection kind before inner after rest => .member kind rest before after (use.fill inner)

/-- An instance of an equation of the definition is a use of a law. -/
theorem law_of_instance (has : HasLaws language sort laws) {bound : List TypeExpr} {type : TypeExpr}
    {first second : Pattern} (law : SortedEquationInstance base language bound type first second) :
    Law laws first second ∨ Law laws second first := by
  obtain ⟨_, law⟩ := law
  cases law with
  | @oriented equation orientation _ initial final _ _ listed _ _ matched premises _ _ _ made =>
    obtain ⟨outer, inner, name, own, known, shape⟩ := has.equations equation listed
    rw [shape.free] at premises
    cases premises
    rw [applyBindingsForRule_eq_syntactic, applyRuleBindings] at made
    cases orientation with
    | forward =>
      left
      simp only [orientedRule, shape.left, shape.right] at matched made
      cases matchPattern_sound matched with
      | apply one _ =>
        cases one with
        | cons here rest merged =>
          cases rest
          cases here with
          | apply two _ =>
            cases two with
            | cons here rest merged' =>
              cases rest
              cases here
              obtain rfl := Option.some.inj ((LanguageDef.RestMatching.merge_nil _).symm.trans merged')
              obtain rfl := Option.some.inj ((LanguageDef.RestMatching.merge_nil _).symm.trans merged)
              rw [← made]
              simp only [applyBindingsScoped, List.find?_cons, beq_self_eq_true, captureDepth, captureDepthList,
                ite_true, Nat.sub_self, Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars_zero]
              exact .cancel known
    | reverse =>
      right
      simp only [orientedRule, shape.left, shape.right] at matched made
      cases matchPattern_sound matched
      rw [← made]
      simp only [applyBindingsScoped, applyBindingsScopedList, List.find?_cons, beq_self_eq_true, captureDepth,
        ite_true, Nat.sub_self, Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars_zero]
      exact .cancel known
  | declared listed raw _ _ _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, shape⟩ := has.equations _ listed
    rw [shape.raw] at raw
    cases raw

/-- A law of a collection of the definition is a use of a law of the composition. -/
theorem law_of_derived (has : HasLaws language sort laws) {bound : List TypeExpr} {type : TypeExpr}
    {first second : Pattern} (derived : SortedDerivedInstance language bound type first second) :
    Law laws first second := by
  have noSet : ∀ {rule : GrammarRule} {elements : List Pattern}, rule ∈ language.terms →
      ¬ CollectionTypedAt language rule .hashSet elements := by
    rintro rule elements listed ⟨parameter, inside, elementType, occurs, _⟩
    rcases has.plain rule listed with ⟨_, _, name, shape⟩ | free
    · rw [shape] at inside
      obtain rfl := List.mem_singleton.mp inside
      cases occurs with
      | element occurs => cases occurs
    · have none := free parameter inside
      generalize parameter.typeExpr = type at occurs none
      induction occurs with
      | here => cases none
      | domain _ earlier | codomain _ earlier =>
        simp only [collectionFree, Bool.and_eq_true] at none
        first | exact earlier none.1 | exact earlier none.2
      | binder _ earlier => exact earlier none
      | element _ _ => cases none
  have own : ∀ {rule : GrammarRule} {kind : CollType} {algebra : CollectionAlgebra},
      AlgebraRule language rule kind algebra → kind = .hashBag ∧ rule.collectionRepresentation = .bare ∧
        ∀ other, algebra.unit = some other → other = laws.unit := by
    intro rule kind algebra declared
    refine has.parallel.laws rule kind algebra declared ?_
    obtain ⟨name, shape⟩ := declared.selfSorted
    rcases has.plain rule declared.authored with ⟨category, _⟩ | free
    · exact category
    · have none := free _ (by rw [shape]; exact List.mem_singleton_self _)
      cases none
  cases derived with
  | bagPerm _ _ same => exact .order same
  | setPerm listed typed _ => exact absurd typed (noSet listed)
  | setDedup listed typed => exact absurd typed (noSet listed)
  | flatten declared _ _ =>
    obtain ⟨rfl, bare, _⟩ := own declared
    rw [collectionValue_bare bare, collectionValue_bare bare, collectionValue_bare bare]
    exact .opens _ _ _
  | singleton declared _ _ =>
    obtain ⟨rfl, bare, _⟩ := own declared
    rw [collectionValue_bare bare]
    exact .single _
  | unitElim declared named _ =>
    obtain ⟨rfl, bare, same⟩ := own declared
    rw [collectionValue_bare bare, collectionValue_bare bare, same _ named]
    exact .unit _ _
  | emptyUnit declared named =>
    obtain ⟨rfl, bare, same⟩ := own declared
    rw [collectionValue_bare bare, same _ named]
    exact .empty

/-- **Each equation at a sort is a use of the laws**, in one direction or the other. -/
theorem use_of_step (has : HasLaws language sort laws) {bound : List TypeExpr} {type : TypeExpr}
    {first second : Pattern}
    (step : SortedEquationContextStep base language bound type first second) :
    Use laws first second ∨ Use laws second first := by
  cases step with
  | inContext context _ _ law =>
    rcases law with authored | derived
    · exact (law_of_instance has authored).imp (fun law => (Use.here law).fill context)
        fun law => (Use.here law).fill context
    · exact .inl ((Use.here (law_of_derived has derived)).fill context)

/-- **Equal terms have one canonical form.** -/
theorem canonical_of_equal (has : HasLaws language sort laws) {type : TypeExpr} {first second : Pattern}
    (equal : EqualAt base language type first second) : laws.canonical first = laws.canonical second := by
  induction equal with
  | rel _ _ step =>
    rcases use_of_step has step with use | use
    · exact use.canonical_eq has.apart
    · exact (use.canonical_eq has.apart).symm
  | refl _ => rfl
  | symm _ _ _ earlier => exact earlier.symm
  | trans _ _ _ _ _ one two => exact one.trans two

/-! ## A use of the laws in a term of the definition -/

/-- Where a law is used. -/
theorem Use.context {first second : Pattern} (use : Use laws first second) :
    ∃ (context : OneHoleContext) (redex contractum : Pattern), first = context.fill redex ∧
      second = context.fill contractum ∧ Law laws redex contractum ∧
      (isObjectPattern first = true → isObjectPattern redex = true) ∧
      (first.hasCanonicalBinderMetadata = true → redex.hasCanonicalBinderMetadata = true) := by
  induction use with
  | @here first second law => exact ⟨.hole, first, second, rfl, rfl, law, id, id⟩
  | argument label before after _ earlier =>
    obtain ⟨context, redex, contractum, rfl, rfl, law, object, metadata⟩ := earlier
    refine ⟨.apply label before context after, redex, contractum, rfl, rfl, law, fun all => object ?_,
      fun all => metadata ?_⟩
    · simp only [isObjectPattern, isObjectPatternList_iff] at all
      exact all _ (List.mem_append_right _ List.mem_cons_self)
    · simp only [Pattern.hasCanonicalBinderMetadata, hasCanonicalBinderMetadataList_iff] at all
      exact all _ (List.mem_append_right _ List.mem_cons_self)
  | lambda binder _ earlier =>
    obtain ⟨context, redex, contractum, rfl, rfl, law, object, metadata⟩ := earlier
    refine ⟨.lambda binder context, redex, contractum, rfl, rfl, law, fun all => object ?_, fun all => metadata ?_⟩
    · simpa only [isObjectPattern] using all
    · simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at all
      exact all.2
  | multiLambda arity binders _ earlier =>
    obtain ⟨context, redex, contractum, rfl, rfl, law, object, metadata⟩ := earlier
    refine ⟨.multiLambda arity binders context, redex, contractum, rfl, rfl, law, fun all => object ?_,
      fun all => metadata ?_⟩
    · simpa only [isObjectPattern] using all
    · simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at all
      exact all.2
  | body replacement _ earlier =>
    obtain ⟨context, redex, contractum, rfl, rfl, law, _, metadata⟩ := earlier
    refine ⟨.substBody context replacement, redex, contractum, rfl, rfl, law, fun all => ?_, fun all => metadata ?_⟩
    · simp [isObjectPattern] at all
    · simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at all
      exact all.1
  | replacement body _ earlier =>
    obtain ⟨context, redex, contractum, rfl, rfl, law, _, metadata⟩ := earlier
    refine ⟨.substReplacement body context, redex, contractum, rfl, rfl, law, fun all => ?_, fun all => metadata ?_⟩
    · simp [isObjectPattern] at all
    · simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at all
      exact all.2
  | member kind rest before after _ earlier =>
    obtain ⟨context, redex, contractum, rfl, rfl, law, object, metadata⟩ := earlier
    refine ⟨.collection kind before context after rest, redex, contractum, rfl, rfl, law, fun all => object ?_,
      fun all => metadata ?_⟩
    · simp only [isObjectPattern, Bool.and_eq_true, isObjectPatternList_iff] at all
      exact all.2 _ (List.mem_append_right _ List.mem_cons_self)
    · simp only [Pattern.hasCanonicalBinderMetadata, hasCanonicalBinderMetadataList_iff] at all
      exact all _ (List.mem_append_right _ List.mem_cons_self)

/-- What a constructor asks of an argument is of no collection type, if its parameter is of none. -/
theorem plain_of_parameter {parameter : TermParam} {expected : TypeExpr}
    (asked : parameterType? parameter = some expected) (plain : collectionFree parameter.typeExpr = true) :
    collectionFree expected = true := by
  unfold parameterType? at asked
  split at asked <;> cases asked <;> simp_all [TermParam.typeExpr, collectionFree]

/-- The terms inside a term of the definition are of no collection type. -/
theorem hole_plain (has : HasLaws language sort laws) {focus : Pattern} {context : OneHoleContext}
    {bound found : List TypeExpr} {type result : TypeExpr}
    (selected : TypedAt language FreeTypeContext.empty focus context bound type found result) :
    isObjectPattern (context.fill focus) = true → collectionFree type = true → collectionFree result = true := by
  induction selected with
  | here _ => exact fun _ plain => plain
  | @application rule before after inner _ _ _ _ _ _ parameter listed ordinary _ split _ asked _ earlier =>
    intro object _
    simp only [OneHoleContext.fill, isObjectPattern, isObjectPatternList_iff] at object
    refine earlier (object _ (List.mem_append_right _ List.mem_cons_self)) ?_
    rcases has.plain rule listed with ⟨_, bare, name, shape⟩ | free
    · exact absurd ⟨name, .hashBag, .base sort, by rw [GrammarRule.bareParams_of_bare _ bare, shape]⟩ ordinary
    · exact plain_of_parameter asked
        (free parameter (by rw [split]; exact List.mem_append_right _ List.mem_cons_self))
  | lambda _ earlier | multiLambda _ earlier =>
    intro object plain
    simp only [OneHoleContext.fill, isObjectPattern] at object
    simp only [collectionFree, Bool.and_eq_true] at plain
    exact earlier object plain.2
  | substBody _ _ _ | substReplacement _ _ _ =>
    exact fun object => by simp [OneHoleContext.fill, isObjectPattern] at object
  | collection _ _ _ => exact fun _ plain => by cases plain
  | @collectionConstructor rule _ _ _ _ inner _ _ _ _ _ listed shape _ _ earlier =>
    intro object _
    simp only [OneHoleContext.fill, isObjectPattern, Bool.and_eq_true, isObjectPatternList_iff] at object
    refine earlier (object.2 _ (List.mem_append_right _ List.mem_cons_self)) ?_
    rcases has.plain rule listed with ⟨_, bare, name, params⟩ | free
    · rw [GrammarRule.bareParams_of_bare _ bare, params] at shape
      simp only [List.cons.injEq, TermParam.simple.injEq, TypeExpr.collection.injEq, and_true] at shape
      rw [← shape.2.2]
      rfl
    · unfold GrammarRule.bareParams at shape
      split at shape
      · have none := free _ (by rw [shape]; exact List.mem_singleton_self _)
        cases none
      · cases shape

/-- The members of a composition inside a term of the definition are terms of its sort. -/
theorem members_typed (has : HasLaws language sort laws) {bound : List TypeExpr} {type : TypeExpr}
    {members : List Pattern} (typed : HasType language FreeTypeContext.empty bound (bag members) type)
    (plain : collectionFree type = true) :
    type = .base sort ∧ ElementsHaveType language FreeTypeContext.empty bound members (.base sort) := by
  rcases hasType_collection_inversion typed with ⟨_, rfl, _⟩ | ⟨rule, name, elementType, listed, shape, rfl, elements⟩
  · cases plain
  · rcases has.plain rule listed with ⟨category, bare, _, params⟩ | free
    · rw [GrammarRule.bareParams_of_bare _ bare, params] at shape
      simp only [List.cons.injEq, TermParam.simple.injEq, TypeExpr.collection.injEq, true_and, and_true] at shape
      rw [← shape.2] at elements
      exact ⟨by rw [category], elements⟩
    · unfold GrammarRule.bareParams at shape
      split at shape
      · have none := free _ (by rw [shape]; exact List.mem_singleton_self _)
        cases none
      · cases shape

/-- What stands in `outer(inner(term))` is a term of the sort of the equation, and so is the whole. -/
theorem cancelled_typed (has : HasLaws language sort laws) {equation : Equation} {outer inner name own : String}
    (shape : Cancels language equation outer inner name own) {bound : List TypeExpr} {type : TypeExpr} {term : Pattern}
    (typed : HasType language FreeTypeContext.empty bound (.apply outer [.apply inner [term]]) type) :
    type = .base own ∧ HasType language FreeTypeContext.empty bound term (.base own) := by
  have same : ∀ {first second : GrammarRule}, first ∈ language.terms → second ∈ language.terms →
      first.label = second.label → first = second := fun one two labels =>
    List.inj_on_of_nodup_map has.labels one two labels
  have sides := shape.typed.left
  simp only [orientedRule, shape.left] at sides
  generalize goal : TypeExpr.base own = target at sides
  generalize pattern : Pattern.apply outer [.apply inner [.fvar name]] = whole at sides
  cases sides with
  | @constructor _ rule _ listed _ arguments =>
    simp only [Pattern.apply.injEq] at pattern
    obtain ⟨label, rfl⟩ := pattern
    obtain ⟨rule', listed', label', _, type', arguments'⟩ := hasType_apply_inversion typed
    obtain rfl := same listed listed' (label.symm.trans label')
    refine ⟨type', ?_⟩
    generalize rule.params = parameters at arguments arguments'
    cases arguments with
    | cons _ asked part rest =>
      cases rest
      cases arguments' with
      | cons _ asked' part' rest' =>
        obtain rfl := Option.some.inj (asked.symm.trans asked')
        generalize pattern : Pattern.apply inner [.fvar name] = middle at part
        cases part with
        | @constructor _ rule _ listed _ arguments =>
          simp only [Pattern.apply.injEq] at pattern
          obtain ⟨label, rfl⟩ := pattern
          obtain ⟨rule', listed', label', _, _, arguments'⟩ := hasType_apply_inversion part'
          obtain rfl := same listed listed' (label.symm.trans label')
          generalize rule.params = parameters at arguments arguments'
          cases arguments with
          | cons _ asked part rest =>
            cases rest
            cases arguments' with
            | cons _ asked' part' rest' =>
              obtain rfl := Option.some.inj (asked.symm.trans asked')
              cases part with
              | fvar looked =>
                have declared := instanceContext_sound (captureContext_eq_some looked).2
                simp only [shape.context, FreeTypeContext.ofList, ite_true, Option.some.injEq] at declared
                rw [← goal, declared]
                exact part'
        | _ => cases pattern
  | _ => cases pattern

/-- **A use of the laws in a term of the definition is an equation at a sort.** -/
theorem step_of_use (has : HasLaws language sort laws) {bound : List TypeExpr} {type : TypeExpr}
    {first second : Pattern}
    (typed : OpenPatternWellSorted language FreeTypeContext.empty bound type first) (plain : collectionFree type = true)
    (use : Use laws first second) : SortedEquationContextStep base language bound type first second := by
  obtain ⟨context, redex, contractum, rfl, rfl, law, object, metadata⟩ := use.context
  obtain ⟨holeBound, holeType, selected⟩ := hasType_typedAt context typed.1
  have plain := hole_plain has selected typed.2.2.1 plain
  have here := selected.focus_typed
  obtain ⟨rule, algebra, category, bare⟩ := has.parallel.own
  obtain ⟨parameter, params⟩ := algebra.selfSorted
  have derived : ∀ {held : TypeExpr}, SortedDerivedInstance language holeBound held redex contractum →
      held = holeType →
        SortedEquationContextStep base language bound type (context.fill redex) (context.fill contractum) := by
    rintro _ derived rfl
    exact .inContext context selected derived.representationCompatible (.inr derived)
  cases law with
  | @cancel outer inner _ known =>
    obtain ⟨equation, listed, name, own, shape⟩ := has.cancels _ known
    obtain ⟨rfl, inside⟩ := cancelled_typed has shape here
    refine .inContext context selected (representationCompatible_of_not_binder _ (by simp) (by simp)) (.inl ⟨0, ?_⟩)
    have objectIn : isObjectPattern contractum = true := by
      have := object typed.2.2.1
      simpa [isObjectPattern, isObjectPatternList] using this
    have metadataIn : contractum.hasCanonicalBinderMetadata = true := by
      have := metadata typed.2.1
      simpa [Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList] using this
    refine .oriented (equation := equation) (orientation := .forward) (scope := fun _ => [])
      (initialBindings := [(name, contractum)]) (finalBindings := [(name, contractum)]) listed shape.raw
      ⟨here, metadata typed.2.1, object typed.2.2.1, here.isWellScopedAt⟩ ?_ (by rw [shape.free]; exact .nil _)
      shape.typed ?_ ?_ ?_
    · simp only [orientedRule, shape.left]
      exact matchPattern_iff_matchRel.mpr (.apply (.cons (.apply (.cons .fvar .nil rfl) rfl) .nil rfl) rfl)
    · intro other type member
      have member : (other, type) ∈ equation.typeContext := by
        have := List.mem_filter.mp member
        exact (List.mem_filter.mp this.1).1
      rw [shape.context] at member
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp member)
      have value : applyBindings [(other, contractum)] (.fvar other) = contractum := by simp [applyBindings]
      rw [value]
      exact ⟨inside, metadataIn, objectIn, inside.isWellScopedAt⟩
    · intro other member
      simp only [orientedRule, shape.right, restNames] at member
      cases member
    · rw [applyBindingsForRule_eq_syntactic, applyRuleBindings]
      simp only [orientedRule, shape.left, shape.right, applyBindingsScoped, List.find?_cons, beq_self_eq_true,
        captureDepth, captureDepthList, ite_true, Nat.sub_self, Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars_zero]
  | @order first second same =>
    obtain ⟨rfl, members⟩ := members_typed has here plain
    refine derived (.bagPerm algebra.authored ⟨_, by rw [params]; exact List.mem_singleton_self _, _, .here,
      FreeTypeContext.empty, holeBound, .collection ?_⟩ same) rfl
    rw [category]
    exact members
  | opens before inner after =>
    obtain ⟨rfl, members⟩ := members_typed has here plain
    have members := elementsHaveType_iff.mp members
    have nested := elementsHaveType_iff.mp (members_typed has (members (bag inner) (by simp)) plain).2
    have law := SortedDerivedInstance.flatten (pre := before) (inner := inner) (post := after) algebra rfl
      (elementsHaveType_iff.mpr fun term inside => by
        rw [category]
        simp only [List.mem_append] at inside
        rcases inside with (inside | inside) | inside
        · exact members term (by simp [inside])
        · exact nested term inside
        · exact members term (by simp [inside]))
    rw [collectionValue_bare bare, collectionValue_bare bare, collectionValue_bare bare] at law
    exact derived law (by rw [category])
  | single =>
    obtain ⟨rfl, members⟩ := members_typed has here plain
    have law := SortedDerivedInstance.singleton (bound := holeBound) algebra rfl
      (by rw [category]; exact elementsHaveType_iff.mp members _ (List.mem_singleton_self _))
    rw [collectionValue_bare bare] at law
    exact derived law (by rw [category])
  | unit before after =>
    obtain ⟨rfl, members⟩ := members_typed has here plain
    have members := elementsHaveType_iff.mp members
    have law := SortedDerivedInstance.unitElim (pre := before) (post := after) (unit := laws.unit) algebra rfl
      (elementsHaveType_iff.mpr fun term inside => by
        rw [category]
        rcases List.mem_append.mp inside with inside | inside
        · exact members term (by simp [inside])
        · exact members term (by simp [inside]))
    rw [collectionValue_bare bare, collectionValue_bare bare] at law
    exact derived law (by rw [category])
  | empty =>
    obtain ⟨rfl, _⟩ := members_typed has here plain
    have law := SortedDerivedInstance.emptyUnit (bound := holeBound) algebra rfl
    rw [collectionValue_bare bare] at law
    exact derived law (by rw [category])

/-- **A closed term is equal to its canonical form.** -/
theorem equal_canonical (has : HasLaws language sort laws) {term : Pattern} (closed : Closed language sort term) :
    EqualAt base language (.base sort) term (laws.canonical term) := by
  have chain : ∀ {other : Pattern}, Uses laws term other → EqualAt base language (.base sort) term other := by
    intro other uses
    induction uses with
    | refl => exact .refl _
    | tail _ use earlier =>
      exact .trans _ _ _ earlier (.rel _ _ (step_of_use has ((sortedPath_carrier_iff earlier).mp closed) rfl use))
  exact chain (to_canonical term)

end Uses

/-! ## The canonical form for the transforms -/

/-- **No form of a transform contains a constructor that has a law**, and no rest is open in what it makes. -/
def lawlessForms (laws : Laws) (reactions : List ReactionShape) : Bool :=
  reactions.all fun reaction => reaction.take.all (lawless laws) && reaction.make.all restless

section Form

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {sort : String} {laws : Laws}
  {reactions : List ReactionShape}

/-- **The canonical form that the laws give is one for the transforms of the definition.** -/
theorem canonicalForm (has : HasLaws language sort laws) (forms : lawlessForms laws reactions = true)
    (keeps : ∀ reaction ∈ reactions, ∀ {taken made : List Pattern},
      LanguageSteps.Takes reaction.take reaction.make taken made → (∀ term ∈ taken, Closed language sort term) →
        ∀ term ∈ made, Closed language sort term) :
    CanonicalForm base language sort reactions laws.canonical where
  equal closed := ⟨(closed_iff (equal_canonical (base := base) has closed)).mp closed, equal_canonical has closed⟩
  one _ equal := canonical_of_equal has equal
  taken reaction known pattern inside _ _ _ matched := by
    have good := List.all_eq_true.mp forms reaction known
    simp only [Bool.and_eq_true, List.all_eq_true] at good
    exact matches_canonical (good.1 pattern inside) matched
  made reaction known pattern inside bindings := by
    have good := List.all_eq_true.mp forms reaction known
    simp only [Bool.and_eq_true, List.all_eq_true] at good
    exact filled_canonical has.apart reaction bindings (good.2 pattern inside)
  keeps := keeps

/-- The canonical form of an atom is an atom. -/
theorem canonical_alone (own : OwnSpace language sort laws.unit reactions) (has : HasLaws language sort laws)
    {atom : Pattern} (closed : Closed language sort atom) (alone : atoms laws.unit atom = [atom]) :
    atoms laws.unit (laws.canonical atom) = [laws.canonical atom] := by
  have same := atoms_of_equal (base := noAnswers) own.parallel own.between (equal_canonical has closed) closed.object
  have count := Multiset.card_eq_card_of_rel same
  rw [alone] at count
  obtain ⟨single, shape⟩ := List.length_eq_one_iff.mp (show (atoms laws.unit (laws.canonical atom)).length = 1 from
    count.symm)
  have sorted := (settled_canonical (laws := laws) atom).sorted
  rw [shape, List.perm_singleton.mp (sort_perm [single])] at sorted
  rw [shape]
  exact congrArg (fun term => [term]) sorted

end Form

/-! ## Reading the laws from the definition -/

/-- The constructors of an equation `outer(inner(X)) = X`. -/
def cancelling? (L : LanguageDef.Source) (e : Equation) : Option (String × String) :=
  match e.left, e.right, e.premises, e.typeContext with
  | .apply outer [.apply inner [.fvar name]], .fvar name', [], [(name'', .base own)] =>
      if name == name' && name == name'' && readsRaw e &&
          checkRuleTyping L (orientedRule e .forward) (fun _ => []) (.base own) then some (outer, inner)
      else none
  | _, _, _, _ => none

/-- Every constructor other than the composition is of no collection. -/
def onlyComposition (L : LanguageDef.Source) (sort : String) : Bool :=
  L.terms.all fun rule => (rule.category == sort && rule.collectionRepresentation == .bare && match rule.params with
      | [.simple _ (.collection .hashBag (.base own))] => own == sort
      | _ => false) ||
    rule.params.all fun parameter => collectionFree parameter.typeExpr

/-- **The laws of an accepted definition**, or nothing if some equation is of another form, if another constructor is of
a collection, if a constructor both cancels and is cancelled, or if a form of a transform contains a constructor with a
law. -/
def canonicalLaws? (L : LanguageDef.Source) (shape : Shape) : Option Laws :=
  match L.equations.mapM (cancelling? L) with
  | none => none
  | some pairs =>
      if decide (L.terms.map (·.label)).Nodup && onlyComposition L shape.soupSort &&
          decide (Laws.Apart ⟨shape.unit, pairs⟩) && lawlessForms ⟨shape.unit, pairs⟩ shape.reactions then
        some ⟨shape.unit, pairs⟩
      else none

section Read

variable {L : LanguageDef.Source} {shape : Shape} {laws : Laws}

theorem cancels_of_cancelling {e : Equation} {outer inner : String} (read : cancelling? L e = some (outer, inner)) :
    ∃ name own, Cancels L e outer inner name own := by
  unfold cancelling? at read
  split at read
  · rename_i outer' inner' name name' name'' own left right free context
    split at read
    · rename_i good
      cases read
      simp only [Bool.and_eq_true, beq_iff_eq] at good
      obtain ⟨⟨⟨rfl, rfl⟩, raw⟩, typed⟩ := good
      exact ⟨name, own, left, right, free, raw, context, ruleTyping_of_check typed⟩
    · cases read
  · cases read

/-- **What `canonicalLaws?` reads from a definition are its laws.** -/
theorem hasLaws_of_read (parallel : Parallel L shape.soupSort shape.unit) (read : canonicalLaws? L shape = some laws) :
    laws.unit = shape.unit ∧ HasLaws L shape.soupSort laws ∧ lawlessForms laws shape.reactions = true := by
  unfold canonicalLaws? at read
  split at read
  · cases read
  · rename_i pairs all
    split at read
    · rename_i good
      cases read
      simp only [Bool.and_eq_true, decide_eq_true_eq] at good
      obtain ⟨⟨⟨labels, only⟩, apart⟩, forms⟩ := good
      obtain ⟨lengths, each⟩ := List.forall₂_iff_get.mp (List.mapM_eq_some_iff_forall₂.mp all)
      simp only [List.get_eq_getElem] at each
      refine ⟨rfl, ⟨parallel, labels, fun rule listed => ?_, fun equation listed => ?_, fun pair inside => ?_, apart⟩,
        forms⟩
      · have found := List.all_eq_true.mp only rule listed
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at found
        refine found.imp (fun ⟨⟨category, bare⟩, params⟩ => ⟨category, bare, ?_⟩) id
        split at params
        · rename_i name own shape
          exact ⟨name, by rw [shape, beq_iff_eq.mp params]⟩
        · cases params
      · obtain ⟨place, bound, rfl⟩ := List.getElem_of_mem listed
        have here := each place bound (lengths ▸ bound)
        obtain ⟨name, own, shape⟩ := cancels_of_cancelling (outer := (pairs[place]'(lengths ▸ bound)).1)
          (inner := (pairs[place]'(lengths ▸ bound)).2) here
        exact ⟨_, _, name, own, List.getElem_mem _, shape⟩
      · obtain ⟨place, bound, rfl⟩ := List.getElem_of_mem inside
        have here := each place (lengths ▸ bound) bound
        obtain ⟨name, own, shape⟩ := cancels_of_cancelling (outer := (pairs[place]).1) (inner := (pairs[place]).2) here
        exact ⟨_, List.getElem_mem _, name, own, shape⟩
    · cases read

/-- **The terms of an accepted definition are its canonical spaces**, if its equations are laws of its constructors and
what its transforms make of closed atoms is closed (`keeps_of_types`): a program that keeps every atom in the canonical
form, also those that it makes, and compares atoms as they are written has exactly the steps of the definition. -/
noncomputable def canonicalSpaces (base : BasePremiseEvaluator) (accepted : verdict L = .accepted shape)
    (read : canonicalLaws? L shape = some laws)
    (keeps : ∀ reaction ∈ shape.reactions, ∀ {taken made : List Pattern},
      LanguageSteps.Takes reaction.take reaction.make taken made → (∀ term ∈ taken, Closed L shape.soupSort term) →
        ∀ term ∈ made, Closed L shape.soupSort term) :
    Mettapedia.GSLT.GSLT.StructuralIsomorphism
      (Mettapedia.GSLT.IndexedOperational.Reducts.quotientTheory (ownTheory base L shape.soupSort))
      (Mettapedia.GSLT.IndexedOperational.Reducts.quotientTheory
        (canonicalTheory L shape.soupSort shape.unit laws.canonical shape.reactions)) :=
  have own := own_of_accepted accepted
  have laws' := hasLaws_of_read own.parallel read
  canonicalClasses own (canonicalForm laws'.2.1 laws'.2.2 keeps) fun closed alone => by
    have unit := laws'.1
    rw [← unit] at alone ⊢
    exact canonical_alone (by rw [unit]; exact own) laws'.2.1 closed alone

end Read

end Mettapedia.GSLT.Compilation.Hosting.Soup.OwnSteps
