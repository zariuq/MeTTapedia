module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionRepresentation
public import Mettapedia.GSLT.LanguageDef.SortedStepCompleteness
public import Mettapedia.OSLF.MeTTaIL.MatchSpec
public import Mettapedia.OSLF.MeTTaIL.BinderReading

/-!
# The applied spelling of a bare collection

A bare collection constructor, such as `PPar . ps:HashBag(Proc)` with the bare representation, has no application
node in the terms of its language: a term of it is the bare collection (`WellSorted.HasType.collectionConstructor`),
and the constructor rule of the typing excludes the application (`WellSorted.HasType.constructor`). A pattern that
applies it, `(PPar {P, ...rest})`, therefore denotes no term (`appliesBare`).

**Such a pattern matches no term.**

* `hasType_appliesBare`, `scopedHasType_appliesBare`: in a valid grammar, a typed pattern, and so every object term,
  applies no bare constructor, nor does a schema typed in a metavariable context;
* `matchRel_appliesBare`: matching reflects applications of bare constructors, so a pattern applying one matches no
  term without one (`matchPattern_eq_nil_of_appliesBare`);
* the reference step: a rule whose left side applies a bare constructor never fires from such a term
  (`applyRuleUsing_eq_nil_of_appliesBare`), so the step from it is the step of the other rules
  (`rewriteAt_succ_of_appliesBare_eq_false`);
* the sorted step: a rule a side of which applies a bare constructor has no typing
  (`not_ruleTyping_of_appliesBare`), so it takes no sorted step from any term;
* the compiler implements the reference step on the encodings of data terms (`DemandRules.derives_step_iff`), so from
  the encoding of such a term such a rule derives nothing either
  (`BareCollectionSpellingControls.written_not_compiled`).

**Unwrapping** (`CoreReduction.unwrap`) writes each application of a bare constructor to a collection as that
collection, at the kind the constructor declares:

* `unwrap_of_appliesBare_eq_false`: it changes no pattern that applies no bare constructor;
* `unwrap_unwrap`: it is idempotent, and `unwrapLanguage_unwrapLanguage`: so is unwrapping a language;
* `scopedHasType_unwrap`: a pattern typed in the grammar read with every constructor applied (`wrappedGrammar`), which
  is how the applied spelling reads `(PPar {P, ...rest})`, unwraps, when unwrapping removes its applications of bare
  constructors, to a pattern of the same type in the grammar.

**Elaboration** writes every rule and equation of a module's language in the representation of its terms: the
elaborated language is its own unwrapping (`unwrapLanguage_flatten`, `unwrapLanguage_represent`,
`unwrapLanguage_elaborate`). The rows as the
module writes them stay available (`writtenLanguage`).

**Nothing is lost.** When every rule of a language that unwrapping changes applies a bare constructor on a side
(`SpellingSeparated`), every sorted step of the language is a sorted step of its unwrapping
(`sortedStepAt_unwrapLanguage`): the rules unwrapping changes took no sorted step. On object terms of a presentation
that types its redexes, where the reference step is the sorted step (`SortedRewriting.step_iff_sortedStep`), every
reference step is one of the unwrapping (`step_unwrapLanguage`); a rule whose left side applies a bare constructor
types its redexes vacuously (`ruleTypesRedexes_of_appliesBare`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings matchPattern)
open Mettapedia.OSLF.MeTTaIL.MatchSpec (MatchRel MatchArgsRel MatchBagRel matchPattern_sound)
open Mettapedia.OSLF.MeTTaIL.CoreReduction (bareLabels unwrap unwrapPremise unwrapRule unwrapEquation
  unwrapLanguage unwrap_apply_collection)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator applyRuleUsing rewriteAt)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType ArgumentsHaveTypes ElementsHaveType UsesBareCollection
  FreeTypeContext MatchesParameterRepresentation)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (ScopedHasType ScopedArgumentsHaveTypes ScopedElementsHaveType
  MetaContext RuleTyping SortedStepAt SortedPremiseAt SortedPremisesAt SortedForAllAt)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope EquationTyping)

/-! ## Applications of bare constructors -/

mutual
  /-- **Whether a pattern applies a bare collection constructor**: whether it has an application node whose label
  `bare` declares bare. -/
  def appliesBare (bare : List (String × CollType)) : Pattern → Bool
    | .bvar _ => false
    | .fvar _ => false
    | .apply label arguments => (bare.lookup label).isSome || appliesBareList bare arguments
    | .lambda _ body => appliesBare bare body
    | .multiLambda _ _ body => appliesBare bare body
    | .subst body replacement => appliesBare bare body || appliesBare bare replacement
    | .collection _ elements _ => appliesBareList bare elements

  /-- Whether some pattern of a list applies a bare collection constructor. -/
  def appliesBareList (bare : List (String × CollType)) : List Pattern → Bool
    | [] => false
    | pattern :: patterns => appliesBare bare pattern || appliesBareList bare patterns
end

theorem appliesBareList_eq_true_iff {bare : List (String × CollType)} :
    ∀ {patterns : List Pattern},
      appliesBareList bare patterns = true ↔ ∃ pattern ∈ patterns, appliesBare bare pattern = true
  | [] => by simp [appliesBareList]
  | pattern :: patterns => by
      simp only [appliesBareList, Bool.or_eq_true, appliesBareList_eq_true_iff, List.mem_cons,
        exists_eq_or_imp]

theorem appliesBareList_eq_false_iff {bare : List (String × CollType)} {patterns : List Pattern} :
    appliesBareList bare patterns = false ↔ ∀ pattern ∈ patterns, appliesBare bare pattern = false := by
  rw [← Bool.not_eq_true, appliesBareList_eq_true_iff]
  simp

/-- In a valid grammar, the label of a constructor that is not bare is not declared bare. -/
theorem bareLabels_lookup_eq_none {language : LanguageDef.Source} (valid : language.validate = [])
    {rule : GrammarRule} (member : rule ∈ language.terms) (notBare : ¬ UsesBareCollection rule) :
    (bareLabels language).lookup rule.label = none := by
  apply List.lookup_eq_none_iff.mpr
  intro pair pairMember
  obtain ⟨other, otherMember, produced⟩ := List.mem_filterMap.mp pairMember
  split at produced
  · rename_i name kind element shape
    cases Option.some.inj produced
    simp only [bne_iff_ne]
    intro same
    have equal := List.inj_on_of_nodup_map
      (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil language valid) otherMember member same.symm
    subst equal
    exact notBare ⟨name, kind, element, shape⟩
  · cases produced

/-- In a valid grammar, a label declared bare is the label of a bare constructor of the declared kind. -/
theorem bareLabels_lookup_eq_some {language : LanguageDef.Source} (valid : language.validate = [])
    {rule : GrammarRule} (member : rule ∈ language.terms) {name : String} {kind : CollType} {element : TypeExpr}
    (shape : rule.bareParams = [.simple name (.collection kind element)]) {declared : CollType}
    (found : (bareLabels language).lookup rule.label = some declared) : declared = kind := by
  obtain ⟨before, after, split, -⟩ := List.lookup_eq_some_iff.mp found
  have pairMember : (rule.label, declared) ∈ bareLabels language := by
    rw [split]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨other, otherMember, produced⟩ := List.mem_filterMap.mp pairMember
  split at produced
  · rename_i otherName otherKind otherElement otherShape
    obtain ⟨sameLabel, rfl⟩ := Prod.mk.inj (Option.some.inj produced)
    have equal := List.inj_on_of_nodup_map
      (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil language valid) otherMember member sameLabel
    subst equal
    rw [shape] at otherShape
    cases otherShape
    rfl
  · cases produced

/-! ## Typed patterns apply no bare constructor -/

mutual
  /-- **A typed pattern applies no bare constructor**, in a valid grammar: the constructor rule of the typing
  excludes the bare ones. -/
  theorem hasType_appliesBare {language : LanguageDef.Source} (valid : language.validate = [])
      {free : FreeTypeContext} {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr}
      (typed : HasType language free bound pattern type) : appliesBare (bareLabels language) pattern = false := by
    cases typed with
    | bvar _ => rfl
    | fvar _ => rfl
    | constructor member notBare arguments =>
        simp only [appliesBare, bareLabels_lookup_eq_none valid member notBare, Option.isSome_none,
          Bool.false_or]
        exact argumentsHaveTypes_appliesBare valid arguments
    | lambda body => simpa only [appliesBare] using hasType_appliesBare valid body
    | multiLambda body => simpa only [appliesBare] using hasType_appliesBare valid body
    | subst body replacement =>
        simp only [appliesBare, hasType_appliesBare valid body, hasType_appliesBare valid replacement,
          Bool.or_self]
    | collection elements => exact elementsHaveType_appliesBare valid elements
    | collectionConstructor _ _ elements => exact elementsHaveType_appliesBare valid elements
  termination_by sizeOf pattern

  theorem argumentsHaveTypes_appliesBare {language : LanguageDef.Source} (valid : language.validate = [])
      {free : FreeTypeContext} {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam}
      (typed : ArgumentsHaveTypes language free bound arguments parameters) :
      appliesBareList (bareLabels language) arguments = false := by
    cases typed with
    | nil => rfl
    | cons _ _ head tail =>
        simp only [appliesBareList, hasType_appliesBare valid head, argumentsHaveTypes_appliesBare valid tail,
          Bool.or_self]
  termination_by sizeOf arguments

  theorem elementsHaveType_appliesBare {language : LanguageDef.Source} (valid : language.validate = [])
      {free : FreeTypeContext} {bound : List TypeExpr} {elements : List Pattern} {type : TypeExpr}
      (typed : ElementsHaveType language free bound elements type) :
      appliesBareList (bareLabels language) elements = false := by
    cases typed with
    | nil => rfl
    | cons head tail =>
        simp only [appliesBareList, hasType_appliesBare valid head, elementsHaveType_appliesBare valid tail,
          Bool.or_self]
  termination_by sizeOf elements
end

mutual
  /-- **A typed schema applies no bare constructor**, in a valid grammar. -/
  theorem scopedHasType_appliesBare {language : LanguageDef.Source} (valid : language.validate = [])
      {metaContext : MetaContext} {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr}
      (typed : ScopedHasType language metaContext bound pattern type) :
      appliesBare (bareLabels language) pattern = false := by
    cases typed with
    | bvar _ => rfl
    | fvar _ => rfl
    | constructor member notBare arguments =>
        simp only [appliesBare, bareLabels_lookup_eq_none valid member notBare, Option.isSome_none,
          Bool.false_or]
        exact scopedArgumentsHaveTypes_appliesBare valid arguments
    | lambda body => simpa only [appliesBare] using scopedHasType_appliesBare valid body
    | multiLambda body => simpa only [appliesBare] using scopedHasType_appliesBare valid body
    | subst body replacement =>
        simp only [appliesBare, scopedHasType_appliesBare valid body, scopedHasType_appliesBare valid replacement,
          Bool.or_self]
    | collection elements _ => exact scopedElementsHaveType_appliesBare valid elements
    | collectionConstructor _ _ elements _ => exact scopedElementsHaveType_appliesBare valid elements
  termination_by sizeOf pattern

  theorem scopedArgumentsHaveTypes_appliesBare {language : LanguageDef.Source} (valid : language.validate = [])
      {metaContext : MetaContext} {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam}
      (typed : ScopedArgumentsHaveTypes language metaContext bound arguments parameters) :
      appliesBareList (bareLabels language) arguments = false := by
    cases typed with
    | nil => rfl
    | cons _ _ head tail =>
        simp only [appliesBareList, scopedHasType_appliesBare valid head,
          scopedArgumentsHaveTypes_appliesBare valid tail, Bool.or_self]
  termination_by sizeOf arguments

  theorem scopedElementsHaveType_appliesBare {language : LanguageDef.Source} (valid : language.validate = [])
      {metaContext : MetaContext} {bound : List TypeExpr} {elements : List Pattern} {type : TypeExpr}
      (typed : ScopedElementsHaveType language metaContext bound elements type) :
      appliesBareList (bareLabels language) elements = false := by
    cases typed with
    | nil => rfl
    | cons head tail =>
        simp only [appliesBareList, scopedHasType_appliesBare valid head,
          scopedElementsHaveType_appliesBare valid tail, Bool.or_self]
  termination_by sizeOf elements
end

/-! ## Matching reflects applications of bare constructors -/

mutual
  /-- **Matching reflects applications of bare constructors**: a term that a pattern applying one matches applies
  one too. -/
  theorem matchRel_appliesBare {bare : List (String × CollType)} {pattern term : Pattern} {bindings : Bindings}
      (matched : MatchRel pattern term bindings) (applies : appliesBare bare pattern = true) :
      appliesBare bare term = true := by
    cases matched with
    | fvar => simp [appliesBare] at applies
    | bvar => simp [appliesBare] at applies
    | apply arguments _ =>
        simp only [appliesBare, Bool.or_eq_true] at applies ⊢
        exact applies.imp id (matchArgsRel_appliesBare arguments)
    | lambda body =>
        simpa only [appliesBare] using matchRel_appliesBare body (by simpa only [appliesBare] using applies)
    | multiLambda body =>
        simpa only [appliesBare] using matchRel_appliesBare body (by simpa only [appliesBare] using applies)
    | collection _ elements => exact matchBagRel_appliesBare elements applies
    | vector elements => exact matchArgsRel_appliesBare elements applies
    | vectorRest elements _ =>
        obtain ⟨element, member, inner⟩ :=
          appliesBareList_eq_true_iff.mp (matchArgsRel_appliesBare elements applies)
        exact appliesBareList_eq_true_iff.mpr ⟨element, List.mem_of_mem_take member, inner⟩
    | subst body replacement _ =>
        simp only [appliesBare, Bool.or_eq_true] at applies ⊢
        exact applies.imp (matchRel_appliesBare body) (matchRel_appliesBare replacement)
  termination_by sizeOf pattern

  theorem matchArgsRel_appliesBare {bare : List (String × CollType)} {patterns terms : List Pattern}
      {bindings : Bindings} (matched : MatchArgsRel patterns terms bindings)
      (applies : appliesBareList bare patterns = true) : appliesBareList bare terms = true := by
    cases matched with
    | nil => simp [appliesBareList] at applies
    | cons head tail _ =>
        simp only [appliesBareList, Bool.or_eq_true] at applies ⊢
        exact applies.imp (matchRel_appliesBare head) (matchArgsRel_appliesBare tail)
  termination_by sizeOf patterns

  theorem matchBagRel_appliesBare {bare : List (String × CollType)} {patterns : List Pattern}
      {rest : Option String} {kind : CollType} {terms : List Pattern} {bindings : Bindings}
      (matched : MatchBagRel patterns rest kind terms bindings)
      (applies : appliesBareList bare patterns = true) : appliesBareList bare terms = true := by
    cases matched with
    | nilNoRest => simp [appliesBareList] at applies
    | nilRest => simp [appliesBareList] at applies
    | cons index below head tail _ =>
        simp only [appliesBareList, Bool.or_eq_true] at applies
        apply appliesBareList_eq_true_iff.mpr
        rcases applies with first | later
        · exact ⟨_, List.getElem_mem below, matchRel_appliesBare head first⟩
        · obtain ⟨term, member, inner⟩ := appliesBareList_eq_true_iff.mp (matchBagRel_appliesBare tail later)
          exact ⟨term, List.mem_of_mem_eraseIdx member, inner⟩
  termination_by sizeOf patterns
end

/-- **A pattern applying a bare constructor matches no term that applies none**, in particular no object term
(`hasType_appliesBare`). -/
theorem matchPattern_eq_nil_of_appliesBare {bare : List (String × CollType)} {pattern term : Pattern}
    (applies : appliesBare bare pattern = true) (free : appliesBare bare term = false) :
    matchPattern pattern term = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro bindings member
  have reflected := matchRel_appliesBare (matchPattern_sound member) applies
  rw [free] at reflected
  cases reflected

/-! ## The reference step -/

/-- **A rule whose left side applies a bare constructor never fires** from a term that applies none. -/
theorem applyRuleUsing_eq_nil_of_appliesBare {bare : List (String × CollType)} {base : BasePremiseEvaluator}
    {language : LanguageDef.Source} {recursiveStep : Pattern → List Pattern} {rule : RewriteRule} {term : Pattern}
    (applies : appliesBare bare rule.left = true) (free : appliesBare bare term = false) :
    applyRuleUsing base language recursiveStep rule term = [] := by
  simp only [applyRuleUsing, Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical.matchPatternForRule_eq_syntactic,
    matchPattern_eq_nil_of_appliesBare applies free, List.flatMap_nil]

private theorem flatMap_filter_of_eq_nil {α β : Type} (keep : α → Bool) (f : α → List β) :
    ∀ items : List α, (∀ item ∈ items, keep item = false → f item = []) →
      items.flatMap f = (items.filter keep).flatMap f
  | [], _ => rfl
  | item :: items, dropped => by
      have rest := flatMap_filter_of_eq_nil keep f items fun other member => dropped other (by simp [member])
      cases kept : keep item with
      | true => simp [kept, rest]
      | false => simp [kept, rest, dropped item (by simp) kept]

/-- **The reference step from a term that applies no bare constructor** is the step of the rules whose left sides
apply none, at every contextual depth. -/
theorem rewriteAt_succ_of_appliesBare_eq_false {bare : List (String × CollType)} {base : BasePremiseEvaluator}
    {language : LanguageDef.Source} {fuel : Nat} {term : Pattern} (free : appliesBare bare term = false) :
    rewriteAt base language (fuel + 1) term =
      (language.rewrites.filter fun rule => !appliesBare bare rule.left).flatMap fun rule =>
        applyRuleUsing base language (rewriteAt base language fuel) rule term := by
  rw [rewriteAt]
  apply flatMap_filter_of_eq_nil
  intro rule _ dropped
  exact applyRuleUsing_eq_nil_of_appliesBare (by simpa using dropped) free

/-! ## The sorted step -/

/-- **A rule a side of which applies a bare constructor has no typing**, in a valid grammar, so it takes no sorted
step from any term. -/
theorem not_ruleTyping_of_appliesBare {language : LanguageDef.Source} (valid : language.validate = [])
    {rule : RewriteRule} {scope : BinderScope} {type : TypeExpr}
    (applies : appliesBare (bareLabels language) rule.left = true ∨
      appliesBare (bareLabels language) rule.right = true) :
    ¬ RuleTyping language rule scope type := by
  intro typed
  rcases applies with left | right
  · rw [scopedHasType_appliesBare valid typed.left] at left
    cases left
  · rw [scopedHasType_appliesBare valid typed.right] at right
    cases right

/-- **An equation a side of which applies a bare constructor has no typing**, in a valid grammar: the compiler,
which reads an equation only at the sorts it is typed at, refuses it (`EquationRules.clausesOf`). -/
theorem not_equationTyping_of_appliesBare {language : LanguageDef.Source} (valid : language.validate = [])
    {equation : Equation} {scope : BinderScope} {type : TypeExpr}
    (applies : appliesBare (bareLabels language) equation.left = true ∨
      appliesBare (bareLabels language) equation.right = true) :
    ¬ EquationTyping language equation scope type := by
  intro typed
  rcases applies with left | right
  · rw [scopedHasType_appliesBare valid typed.left] at left
    cases left
  · rw [scopedHasType_appliesBare valid typed.right] at right
    cases right

/-! ## Unwrapping -/

theorem unwrap_bvar (bare : List (String × CollType)) (index : Nat) :
    unwrap bare (.bvar index) = .bvar index := by
  rw [unwrap]

theorem unwrap_fvar (bare : List (String × CollType)) (name : String) :
    unwrap bare (.fvar name) = .fvar name := by
  rw [unwrap]

theorem unwrap_lambda (bare : List (String × CollType)) (binder : Option String) (body : Pattern) :
    unwrap bare (.lambda binder body) = .lambda binder (unwrap bare body) := by
  rw [unwrap]

theorem unwrap_multiLambda (bare : List (String × CollType)) (arity : Nat) (binders : List String)
    (body : Pattern) :
    unwrap bare (.multiLambda arity binders body) = .multiLambda arity binders (unwrap bare body) := by
  rw [unwrap]

theorem unwrap_subst (bare : List (String × CollType)) (body replacement : Pattern) :
    unwrap bare (.subst body replacement) = .subst (unwrap bare body) (unwrap bare replacement) := by
  rw [unwrap]

theorem unwrap_collection (bare : List (String × CollType)) (kind : CollType) (elements : List Pattern)
    (rest : Option String) :
    unwrap bare (.collection kind elements rest) = .collection kind (elements.map (unwrap bare)) rest := by
  rw [unwrap, Mettapedia.OSLF.MeTTaIL.CoreReduction.unwrapList_eq_map]

/-- An application to anything but one collection stays an application. -/
theorem unwrap_apply_other {bare : List (String × CollType)} {label : String} {arguments : List Pattern}
    (shape : ∀ kind elements rest, arguments.map (unwrap bare) ≠ [.collection kind elements rest]) :
    unwrap bare (.apply label arguments) = .apply label (arguments.map (unwrap bare)) := by
  rw [unwrap, Mettapedia.OSLF.MeTTaIL.CoreReduction.unwrapList_eq_map]
  split
  · split
    · rename_i written
      exact absurd written (shape _ _ _)
    · rfl
  · rfl

mutual
  /-- **Unwrapping changes no pattern that applies no bare constructor.** -/
  theorem unwrap_of_appliesBare_eq_false {bare : List (String × CollType)} :
      ∀ {pattern : Pattern}, appliesBare bare pattern = false → unwrap bare pattern = pattern
    | .bvar _, _ => unwrap_bvar _ _
    | .fvar _, _ => unwrap_fvar _ _
    | .apply label arguments, free => by
        simp only [appliesBare, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
          at free
        rw [unwrap_keeps_named_application bare label arguments free.1,
          map_unwrap_of_appliesBareList_eq_false free.2]
    | .lambda _ body, free => by
        rw [unwrap_lambda, unwrap_of_appliesBare_eq_false (pattern := body) free]
    | .multiLambda _ _ body, free => by
        rw [unwrap_multiLambda, unwrap_of_appliesBare_eq_false (pattern := body) free]
    | .subst body replacement, free => by
        simp only [appliesBare, Bool.or_eq_false_iff] at free
        rw [unwrap_subst, unwrap_of_appliesBare_eq_false free.1, unwrap_of_appliesBare_eq_false free.2]
    | .collection _ elements _, free => by
        rw [unwrap_collection, map_unwrap_of_appliesBareList_eq_false (patterns := elements) free]

  theorem map_unwrap_of_appliesBareList_eq_false {bare : List (String × CollType)} :
      ∀ {patterns : List Pattern}, appliesBareList bare patterns = false → patterns.map (unwrap bare) = patterns
    | [], _ => rfl
    | pattern :: patterns, free => by
        simp only [appliesBareList, Bool.or_eq_false_iff] at free
        rw [List.map_cons, unwrap_of_appliesBare_eq_false free.1, map_unwrap_of_appliesBareList_eq_false free.2]
end

mutual
  /-- **Unwrapping is idempotent.** -/
  theorem unwrap_unwrap (bare : List (String × CollType)) :
      ∀ pattern : Pattern, unwrap bare (unwrap bare pattern) = unwrap bare pattern
    | .bvar _ => by rw [unwrap_bvar, unwrap_bvar]
    | .fvar _ => by rw [unwrap_fvar, unwrap_fvar]
    | .apply label arguments => by
        have inner := map_unwrap_unwrap bare arguments
        by_cases collection : ∃ kind elements rest,
            arguments.map (unwrap bare) = [.collection kind elements rest]
        · obtain ⟨kind, elements, rest, shape⟩ := collection
          cases found : bare.lookup label with
          | none =>
              rw [unwrap_keeps_named_application bare label arguments found,
                unwrap_keeps_named_application bare label _ found, inner]
          | some declared =>
              rw [unwrap_apply_collection found shape, unwrap_collection]
              rw [shape] at inner
              simp only [List.map_cons, List.map_nil, unwrap_collection, List.cons.injEq,
                Pattern.collection.injEq, and_true, true_and] at inner
              rw [inner]
        · have other : ∀ kind elements rest, arguments.map (unwrap bare) ≠ [.collection kind elements rest] :=
            fun kind elements rest shape => collection ⟨kind, elements, rest, shape⟩
          rw [unwrap_apply_other other, unwrap_apply_other (by rwa [inner]), inner]
    | .lambda binder body => by rw [unwrap_lambda, unwrap_lambda, unwrap_unwrap bare body]
    | .multiLambda arity binders body => by
        rw [unwrap_multiLambda, unwrap_multiLambda, unwrap_unwrap bare body]
    | .subst body replacement => by
        rw [unwrap_subst, unwrap_subst, unwrap_unwrap bare body, unwrap_unwrap bare replacement]
    | .collection kind elements rest => by
        rw [unwrap_collection, unwrap_collection, map_unwrap_unwrap bare elements]

  theorem map_unwrap_unwrap (bare : List (String × CollType)) :
      ∀ patterns : List Pattern,
        (patterns.map (unwrap bare)).map (unwrap bare) = patterns.map (unwrap bare)
    | [] => rfl
    | pattern :: patterns => by
        simp only [List.map_cons, unwrap_unwrap bare pattern, map_unwrap_unwrap bare patterns]
end

theorem unwrapPremise_unwrapPremise (bare : List (String × CollType)) :
    ∀ premise : Premise, unwrapPremise bare (unwrapPremise bare premise) = unwrapPremise bare premise
  | .freshness _ => by simp only [unwrapPremise, unwrap_unwrap]
  | .congruence _ _ => by simp only [unwrapPremise, unwrap_unwrap]
  | .scopedStep _ => by simp only [unwrapPremise, unwrap_unwrap]
  | .relationQuery _ arguments => by simp only [unwrapPremise, map_unwrap_unwrap]
  | .forAll _ _ body => by simp only [unwrapPremise, unwrapPremise_unwrapPremise bare body]

theorem map_unwrapPremise_unwrapPremise (bare : List (String × CollType)) (premises : List Premise) :
    (premises.map (unwrapPremise bare)).map (unwrapPremise bare) = premises.map (unwrapPremise bare) := by
  simp only [List.map_map]
  exact List.map_congr_left fun premise _ => unwrapPremise_unwrapPremise bare premise

theorem unwrapRule_unwrapRule (bare : List (String × CollType)) (rule : RewriteRule) :
    unwrapRule bare (unwrapRule bare rule) = unwrapRule bare rule := by
  simp only [unwrapRule, unwrap_unwrap, map_unwrapPremise_unwrapPremise]

theorem unwrapEquation_unwrapEquation (bare : List (String × CollType)) (equation : Equation) :
    unwrapEquation bare (unwrapEquation bare equation) = unwrapEquation bare equation := by
  simp only [unwrapEquation, unwrap_unwrap, map_unwrapPremise_unwrapPremise]

/-- Unwrapping keeps the grammar, so it keeps the declared representations. -/
theorem bareLabels_unwrapLanguage (language : LanguageDef.Source) :
    bareLabels (unwrapLanguage language) = bareLabels language := rfl

theorem unwrapLanguage_rewrites_fixed (language : LanguageDef.Source) :
    (unwrapLanguage language).rewrites.map (unwrapRule (bareLabels language)) =
      (unwrapLanguage language).rewrites := by
  simp only [unwrapLanguage, List.map_map]
  exact List.map_congr_left fun rule _ => unwrapRule_unwrapRule _ rule

theorem unwrapLanguage_equations_fixed (language : LanguageDef.Source) :
    (unwrapLanguage language).equations.map (unwrapEquation (bareLabels language)) =
      (unwrapLanguage language).equations := by
  simp only [unwrapLanguage, List.map_map]
  exact List.map_congr_left fun equation _ => unwrapEquation_unwrapEquation _ equation

/-- A language whose rules and equations unwrapping changes none of is its own unwrapping. -/
theorem unwrapLanguage_eq_self {language : LanguageDef.Source}
    (rules : language.rewrites.map (unwrapRule (bareLabels language)) = language.rewrites)
    (equations : language.equations.map (unwrapEquation (bareLabels language)) = language.equations) :
    unwrapLanguage language = language := by
  simp only [unwrapLanguage, rules, equations]

/-- **Unwrapping a language is idempotent.** -/
theorem unwrapLanguage_unwrapLanguage (language : LanguageDef.Source) :
    unwrapLanguage (unwrapLanguage language) = unwrapLanguage language :=
  unwrapLanguage_eq_self (unwrapLanguage_rewrites_fixed language) (unwrapLanguage_equations_fixed language)

/-! ## Elaboration -/

/-- **A module's entry theory as written**: its declarations in order (`flattenRaw`), before the representation of
its terms is decided, so in the spelling its rows use. -/
def writtenLanguage (library : List (String × ModuleData)) (module : ModuleData) : Option LanguageDef.Source :=
  match module.entry with
  | some (path, arguments) =>
      (applyTheory library module path arguments).toOption.map fun applied => flattenRaw applied.1 applied.2
  | none => none

/-- **A module value as a language is in the representation of its terms**: it is its own unwrapping. -/
theorem unwrapLanguage_flatten (name : String) (value : Value) :
    unwrapLanguage (flatten name value) = flatten name value := by
  let represented := declareAlgebras (keepDeclaredBare value.declaredBare
    (retainSharedCollectionLabels (presentationGrammar name value) (binaryCollectionLabels value)))
    (binaryCollectionLabels value)
  exact unwrapLanguage_eq_self (unwrapLanguage_rewrites_fixed represented)
    (unwrapLanguage_equations_fixed represented)

/-- **The language a module value denotes is in the representation of its terms**: eta-long slots, bound names,
explicit substitutions and the kinds of literals keep it there. -/
theorem unwrapLanguage_normalized (l : LanguageDef.Source) :
    unwrapLanguage (normalizeSyntax (unwrapLanguage l)) = normalizeSyntax (unwrapLanguage l) :=
  CollectionLiteralKinds.unwrapLanguage_rekindLanguage
    (Mettapedia.OSLF.MeTTaIL.ExplicitSubstitution.unwrapLanguage_explicitSubstLanguage
      (Mettapedia.OSLF.MeTTaIL.BinderReading.unwrapLanguage_bindNamesLanguage
        (Mettapedia.OSLF.MeTTaIL.BinderReading.unwrapLanguage_etaLongLanguage
          (Mettapedia.OSLF.MeTTaIL.CoreReduction.unwrapLanguage_canonicalGrammar (unwrapLanguage_unwrapLanguage l)))))

theorem unwrapLanguage_represent (name : String) (value : Value) :
    unwrapLanguage (represent name value) = represent name value :=
  unwrapLanguage_normalized (presented name value)

private theorem forall₂_unwrapEquation {language : LanguageDef.Source} {signatures : List LogicRelationDecl}
    {bare : List (String × CollType)} :
    ∀ {equations sorted : List Equation},
      List.Forall₂ (fun equation sortedEquation => ∃ context : List (String × TypeExpr),
        SchemaSortInference.inferEquationTypeContext language signatures equation = .ok context ∧
          sortedEquation = { equation with typeContext := context }) equations sorted →
      equations.map (unwrapEquation bare) = equations → sorted.map (unwrapEquation bare) = sorted
  | [], [], .nil, _ => rfl
  | equation :: equations, sortedEquation :: sorted, .cons head rest, fixed => by
      obtain ⟨_, _, same⟩ := head
      subst same
      simp only [List.map_cons, List.cons.injEq] at fixed ⊢
      refine ⟨?_, forall₂_unwrapEquation rest fixed.2⟩
      have kept := fixed.1
      cases equation
      simp only [unwrapEquation, Equation.mk.injEq, true_and, and_true] at kept ⊢
      exact kept

/-- Inferring the sorts of the equations' variables keeps a language in the representation of its terms. -/
theorem unwrapLanguage_inferEquationSorts {language sorted : LanguageDef.Source} {signatures : List LogicRelationDecl}
    (computed : inferEquationSorts language signatures = .ok sorted) (fixed : unwrapLanguage language = language) :
    unwrapLanguage sorted = sorted := by
  obtain ⟨shape, pointwise⟩ := inferEquationSorts_spec computed
  have rules : language.rewrites.map (unwrapRule (bareLabels language)) = language.rewrites := by
    simpa only [unwrapLanguage] using congrArg LanguageDef.Source.rewrites fixed
  have equations : language.equations.map (unwrapEquation (bareLabels language)) = language.equations := by
    simpa only [unwrapLanguage] using congrArg LanguageDef.Source.equations fixed
  rw [shape]
  exact unwrapLanguage_eq_self rules (forall₂_unwrapEquation pointwise equations)

private theorem forall₂_unwrapRule {language : LanguageDef.Source} {signatures : List LogicRelationDecl}
    {bare : List (String × CollType)} :
    ∀ {rules sorted : List RewriteRule},
      List.Forall₂ (fun rule sortedRule => ∃ context : List (String × TypeExpr),
        SchemaSortInference.inferRuleTypeContext language signatures rule = .ok context ∧
          sortedRule = { rule with typeContext := context }) rules sorted →
      rules.map (unwrapRule bare) = rules → sorted.map (unwrapRule bare) = sorted
  | [], [], .nil, _ => rfl
  | rule :: rules, sortedRule :: sorted, .cons head rest, fixed => by
      obtain ⟨_, _, same⟩ := head
      subst same
      simp only [List.map_cons, List.cons.injEq] at fixed ⊢
      refine ⟨?_, forall₂_unwrapRule rest fixed.2⟩
      have kept := fixed.1
      cases rule
      simp only [unwrapRule, RewriteRule.mk.injEq, true_and, and_true] at kept ⊢
      exact kept

/-- Inferring the sorts of the rules' variables keeps a language in the representation of its terms. -/
theorem unwrapLanguage_inferRuleSorts {language sorted : LanguageDef.Source} {signatures : List LogicRelationDecl}
    (computed : inferRuleSorts language signatures = .ok sorted) (fixed : unwrapLanguage language = language) :
    unwrapLanguage sorted = sorted := by
  obtain ⟨shape, pointwise⟩ := inferRuleSorts_spec computed
  have rules : language.rewrites.map (unwrapRule (bareLabels language)) = language.rewrites := by
    simpa only [unwrapLanguage] using congrArg LanguageDef.Source.rewrites fixed
  have equations : language.equations.map (unwrapEquation (bareLabels language)) = language.equations := by
    simpa only [unwrapLanguage] using congrArg LanguageDef.Source.equations fixed
  rw [shape]
  exact unwrapLanguage_eq_self (forall₂_unwrapRule pointwise rules) equations

/-- Inferring the sorts of all variables keeps a language in the representation of its terms. -/
theorem unwrapLanguage_inferSorts {language : LanguageDef.Source} {sorted : LogicExtension.layer.Total}
    (computed : inferSorts language = .ok sorted) (fixed : unwrapLanguage language = language) :
    unwrapLanguage sorted.1 = sorted.1 := by
  obtain ⟨_, equationsSorted, _, equations, rules, _⟩ := inferSorts_spec computed
  exact unwrapLanguage_inferRuleSorts rules (unwrapLanguage_inferEquationSorts equations fixed)

/-- **An elaborated module's language is in the representation of its terms.** -/
theorem unwrapLanguage_elaborate {library : List (String × Module)} {module : Module} {language : LanguageDef.Source}
    (computed : elaborate library module = .ok language) : unwrapLanguage language = language := by
  unfold elaborate at computed
  cases logic : elaborateWithLogic library module with
  | error failure => simp [logic, Except.map] at computed
  | ok total =>
      simp only [logic, Except.map, Except.ok.injEq] at computed
      subst computed
      unfold elaborateWithLogic withEntry at logic
      cases entry : module.entry with
      | none => simp [entry] at logic
      | some pair =>
          obtain ⟨path, arguments⟩ := pair
          cases applied : applyTheory library module path arguments with
          | error failure => simp [entry, applied, bind, Except.bind] at logic
          | ok result =>
              simp only [entry, applied, bind, Except.bind] at logic
              obtain ⟨addressed,sortedTotal,_,sorted,installed,_⟩ := elaborateValue_ok logic
              obtain ⟨basis,represented⟩ := interpreted_source result.1 result.2 addressed
              rw [represented] at sorted
              have fixed := unwrapLanguage_inferSorts sorted (unwrapLanguage_normalized basis)
              have rules : sortedTotal.1.rewrites.map (unwrapRule (bareLabels sortedTotal.1)) =
                  sortedTotal.1.rewrites := congrArg LanguageDef.Source.rewrites fixed
              have equations : sortedTotal.1.equations.map (unwrapEquation (bareLabels sortedTotal.1)) =
                  sortedTotal.1.equations := congrArg LanguageDef.Source.equations fixed
              obtain ⟨rules,equations⟩ := installed.rows (fun _ _ => rfl) (fun _ _ => rfl) rules equations
              have labels : bareLabels total.1 = bareLabels sortedTotal.1 := by
                simp only [bareLabels, installed.terms]
              apply unwrapLanguage_eq_self <;> rw [labels] <;> assumption

/-! ## Unwrapped patterns are typed where the applied spelling is -/

/-- **The applied reading of a grammar**: every constructor with its label applied, a bare one too. This is how the
applied spelling `(PPar {P, ...rest})` reads a bare constructor. -/
def wrappedGrammar (language : LanguageDef.Source) : LanguageDef.Source :=
  { language with terms := language.terms.map fun rule => { rule with collectionRepresentation := .wrapped } }

theorem matchesParameterRepresentation_unwrap {bare : List (String × CollType)} {parameter : TermParam}
    {argument : Pattern} (represented : MatchesParameterRepresentation parameter argument) :
    MatchesParameterRepresentation parameter (unwrap bare argument) := by
  cases parameter with
  | simple => trivial
  | abstractionNamed binder name type =>
      obtain ⟨_, body, rfl⟩ :=
        (WellSorted.matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp represented
      rw [unwrap_lambda]
      exact (WellSorted.matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mpr ⟨_, _, rfl⟩
  | multiAbstractionNamed binders name type =>
      obtain ⟨arity, _, body, rfl⟩ :=
        (WellSorted.matchesParameterRepresentation_multiAbstractionNamed_iff _ _ _ _).mp represented
      rw [unwrap_multiLambda]
      exact (WellSorted.matchesParameterRepresentation_multiAbstractionNamed_iff _ _ _ _).mpr ⟨_, _, _, rfl⟩

mutual
  /-- **Unwrapped patterns are typed where the applied spelling is**: a pattern typed in the applied reading of a
  valid grammar, from which unwrapping removes every application of a bare constructor, unwraps to a pattern of the
  same type in the grammar. -/
  theorem scopedHasType_unwrap {language : LanguageDef.Source} (valid : language.validate = [])
      {metaContext : MetaContext} {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr}
      (typed : ScopedHasType (wrappedGrammar language) metaContext bound pattern type)
      (removed : appliesBare (bareLabels language) (unwrap (bareLabels language) pattern) = false) :
      ScopedHasType language metaContext bound (unwrap (bareLabels language) pattern) type := by
    cases typed with
    | bvar found => rw [unwrap_bvar]; exact .bvar found
    | fvar found => rw [unwrap_fvar]; exact .fvar found
    | @constructor _ wrapped arguments member _ argumentsTyped =>
        obtain ⟨rule, ruleMember, rfl⟩ := List.mem_map.mp member
        dsimp only at removed argumentsTyped ⊢
        by_cases bareRule : UsesBareCollection rule
        · obtain ⟨name, kind, element, shape⟩ := bareRule
          have params := ((GrammarRule.bareParams_cons_iff rule _ []).mp shape).2
          have found : (bareLabels language).lookup rule.label = some kind := by
            cases lookup : (bareLabels language).lookup rule.label with
            | some declared => rw [bareLabels_lookup_eq_some valid ruleMember shape lookup]
            | none =>
                have listed : (rule.label, kind) ∈ bareLabels language :=
                  List.mem_filterMap.mpr ⟨rule, ruleMember, by simp only [shape]⟩
                have absent := List.lookup_eq_none_iff.mp lookup _ listed
                simp at absent
          rw [params] at argumentsTyped
          cases argumentsTyped with
          | cons _ expected head tail =>
              cases tail
              simp only [WellSorted.parameterType?, Option.some.injEq] at expected
              subst expected
              cases head with
              | @collection _ literalKind elements rest elementType elementsTyped restTyped =>
                  have shapeArguments : [Pattern.collection kind elements rest].map
                      (unwrap (bareLabels language)) =
                      [.collection kind (elements.map (unwrap (bareLabels language))) rest] := by
                    simp only [List.map_cons, List.map_nil, unwrap_collection]
                  rw [unwrap_apply_collection found shapeArguments] at removed ⊢
                  exact .collectionConstructor (rule := rule) ruleMember shape
                    (scopedElementsHaveType_unwrap valid elementsTyped removed) restTyped
              | bvar _ =>
                  rw [unwrap_apply_other (by simp [unwrap_bvar])] at removed
                  simp [appliesBare, found] at removed
              | fvar _ =>
                  rw [unwrap_apply_other (by simp [unwrap_fvar])] at removed
                  simp [appliesBare, found] at removed
              | subst _ _ =>
                  rw [unwrap_apply_other (by simp [unwrap_subst])] at removed
                  simp [appliesBare, found] at removed
        · have absent := bareLabels_lookup_eq_none valid ruleMember bareRule
          rw [unwrap_keeps_named_application _ _ _ absent] at removed ⊢
          simp only [appliesBare, absent, Option.isSome_none, Bool.false_or] at removed
          exact .constructor (rule := rule) ruleMember bareRule
            (scopedArgumentsHaveTypes_unwrap valid argumentsTyped removed)
    | lambda body =>
        rw [unwrap_lambda] at removed ⊢
        exact .lambda (scopedHasType_unwrap valid body removed)
    | multiLambda body =>
        rw [unwrap_multiLambda] at removed ⊢
        exact .multiLambda (scopedHasType_unwrap valid body removed)
    | subst body replacement =>
        rw [unwrap_subst] at removed ⊢
        simp only [appliesBare, Bool.or_eq_false_iff] at removed
        exact .subst (scopedHasType_unwrap valid body removed.1) (scopedHasType_unwrap valid replacement removed.2)
    | collection elements rest =>
        rw [unwrap_collection] at removed ⊢
        exact .collection (scopedElementsHaveType_unwrap valid elements removed) rest
    | collectionConstructor member shape _ _ =>
        obtain ⟨rule, _, rfl⟩ := List.mem_map.mp member
        simp [GrammarRule.bareParams] at shape
  termination_by sizeOf pattern

  theorem scopedArgumentsHaveTypes_unwrap {language : LanguageDef.Source} (valid : language.validate = [])
      {metaContext : MetaContext} {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam}
      (typed : ScopedArgumentsHaveTypes (wrappedGrammar language) metaContext bound arguments parameters)
      (removed : appliesBareList (bareLabels language) (arguments.map (unwrap (bareLabels language))) = false) :
      ScopedArgumentsHaveTypes language metaContext bound (arguments.map (unwrap (bareLabels language)))
        parameters := by
    cases typed with
    | nil => exact .nil
    | cons represented expected head tail =>
        simp only [List.map_cons, appliesBareList, Bool.or_eq_false_iff] at removed ⊢
        exact .cons (matchesParameterRepresentation_unwrap represented) expected
          (scopedHasType_unwrap valid head removed.1) (scopedArgumentsHaveTypes_unwrap valid tail removed.2)
  termination_by sizeOf arguments

  theorem scopedElementsHaveType_unwrap {language : LanguageDef.Source} (valid : language.validate = [])
      {metaContext : MetaContext} {bound : List TypeExpr} {elements : List Pattern} {type : TypeExpr}
      (typed : ScopedElementsHaveType (wrappedGrammar language) metaContext bound elements type)
      (removed : appliesBareList (bareLabels language) (elements.map (unwrap (bareLabels language))) = false) :
      ScopedElementsHaveType language metaContext bound (elements.map (unwrap (bareLabels language))) type := by
    cases typed with
    | nil => exact .nil _ _
    | cons head tail =>
        simp only [List.map_cons, appliesBareList, Bool.or_eq_false_iff] at removed ⊢
        exact .cons (scopedHasType_unwrap valid head removed.1) (scopedElementsHaveType_unwrap valid tail removed.2)
  termination_by sizeOf elements
end

/-! ## Nothing is lost -/

mutual
  /-- Typing reads the grammar only. -/
  theorem scopedHasType_of_terms_eq {first second : LanguageDef.Source} (same : first.terms = second.terms)
      {metaContext : MetaContext} {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr}
      (typed : ScopedHasType first metaContext bound pattern type) :
      ScopedHasType second metaContext bound pattern type := by
    cases typed with
    | bvar found => exact .bvar found
    | fvar found => exact .fvar found
    | constructor member notBare arguments =>
        exact .constructor (same ▸ member) notBare (scopedArgumentsHaveTypes_of_terms_eq same arguments)
    | lambda body => exact .lambda (scopedHasType_of_terms_eq same body)
    | multiLambda body => exact .multiLambda (scopedHasType_of_terms_eq same body)
    | subst body replacement =>
        exact .subst (scopedHasType_of_terms_eq same body) (scopedHasType_of_terms_eq same replacement)
    | collection elements rest => exact .collection (scopedElementsHaveType_of_terms_eq same elements) rest
    | collectionConstructor member shape elements rest =>
        exact .collectionConstructor (same ▸ member) shape (scopedElementsHaveType_of_terms_eq same elements) rest
  termination_by sizeOf pattern

  theorem scopedArgumentsHaveTypes_of_terms_eq {first second : LanguageDef.Source} (same : first.terms = second.terms)
      {metaContext : MetaContext} {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam}
      (typed : ScopedArgumentsHaveTypes first metaContext bound arguments parameters) :
      ScopedArgumentsHaveTypes second metaContext bound arguments parameters := by
    cases typed with
    | nil => exact .nil
    | cons represented expected head tail =>
        exact .cons represented expected (scopedHasType_of_terms_eq same head)
          (scopedArgumentsHaveTypes_of_terms_eq same tail)
  termination_by sizeOf arguments

  theorem scopedElementsHaveType_of_terms_eq {first second : LanguageDef.Source} (same : first.terms = second.terms)
      {metaContext : MetaContext} {bound : List TypeExpr} {elements : List Pattern} {type : TypeExpr}
      (typed : ScopedElementsHaveType first metaContext bound elements type) :
      ScopedElementsHaveType second metaContext bound elements type := by
    cases typed with
    | nil => exact .nil _ _
    | cons head tail =>
        exact .cons (scopedHasType_of_terms_eq same head) (scopedElementsHaveType_of_terms_eq same tail)
  termination_by sizeOf elements
end

/-- **Spelling separated**: unwrapping changes only rules that apply a bare constructor on a side, rules which have
no typing (`not_ruleTyping_of_appliesBare`). Every module of the corpus is (`BareCollectionSpellingControls`). -/
def SpellingSeparated (language : LanguageDef.Source) : Prop :=
  ∀ rule ∈ language.rewrites, unwrapRule (bareLabels language) rule = rule ∨
    appliesBare (bareLabels language) rule.left = true ∨ appliesBare (bareLabels language) rule.right = true

/-- Whether a language is spelling separated, rule by rule. -/
def checkSpellingSeparated (language : LanguageDef.Source) : Bool :=
  language.rewrites.all fun rule => decide (unwrapRule (bareLabels language) rule = rule) ||
    appliesBare (bareLabels language) rule.left || appliesBare (bareLabels language) rule.right

theorem spellingSeparated_of_check {language : LanguageDef.Source} (checked : checkSpellingSeparated language = true) :
    SpellingSeparated language := by
  intro rule member
  have holds := List.all_eq_true.mp checked rule member
  simp only [Bool.or_eq_true, decide_eq_true_eq] at holds
  rcases holds with (fixed | left) | right
  · exact .inl fixed
  · exact .inr (.inl left)
  · exact .inr (.inr right)

section Separated

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {free : FreeTypeContext}

mutual
  /-- **Nothing is lost**: when unwrapping changes only rules that apply a bare constructor on a side, every sorted
  step of a valid language is a sorted step of its unwrapping, for a base evaluator that does not read the rules. -/
  theorem sortedStepAt_unwrapLanguage (valid : language.validate = []) (separated : SpellingSeparated language)
      (independent : ∀ bindings premise,
        base (unwrapLanguage language) bindings premise = base language bindings premise)
      {fuel : Nat} {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern} :
      SortedStepAt base language free fuel bound type source target →
        SortedStepAt base (unwrapLanguage language) free fuel bound type source target
    | @SortedStepAt.rule _ _ _ _ _ _ _ _ rule _ _ _ member matched premises typing sorted spliced applied =>
        have fixed : unwrapRule (bareLabels language) rule = rule :=
          (separated rule member).resolve_right fun sides => by
            rw [scopedHasType_appliesBare valid typing.left, scopedHasType_appliesBare valid typing.right] at sides
            simp at sides
        .rule (fixed ▸ List.mem_map_of_mem member) matched
          (sortedPremisesAt_unwrapLanguage valid separated independent premises)
          ⟨scopedHasType_of_terms_eq (first := language) (second := unwrapLanguage language) rfl typing.left,
            scopedHasType_of_terms_eq (first := language) (second := unwrapLanguage language) rfl typing.right,
            typing.canonical⟩
          (fun name type declared =>
            let typed := sorted name type declared
            ⟨WellSorted.HasType.of_terms_subset (source := language) (target := unwrapLanguage language)
              (fun _ inside => inside) typed.1, typed.2⟩)
          spliced applied

  theorem sortedPremisesAt_unwrapLanguage (valid : language.validate = []) (separated : SpellingSeparated language)
      (independent : ∀ bindings premise,
        base (unwrapLanguage language) bindings premise = base language bindings premise)
      {fuel : Nat} {bindings : Bindings} {premises : List Premise} {final : Bindings} :
      SortedPremisesAt base language free fuel bindings premises final →
        SortedPremisesAt base (unwrapLanguage language) free fuel bindings premises final
    | .nil _ => .nil _
    | .cons head tail =>
        .cons (sortedPremiseAt_unwrapLanguage valid separated independent head)
          (sortedPremisesAt_unwrapLanguage valid separated independent tail)

  theorem sortedPremiseAt_unwrapLanguage (valid : language.validate = []) (separated : SpellingSeparated language)
      (independent : ∀ bindings premise,
        base (unwrapLanguage language) bindings premise = base language bindings premise)
      {fuel : Nat} {bindings : Bindings} {premise : Premise} {result : Bindings} :
      SortedPremiseAt base language free fuel bindings premise result →
        SortedPremiseAt base (unwrapLanguage language) free fuel bindings premise result
    | .freshness answered => .freshness (by rw [independent]; exact answered)
    | .relationQuery answered => .relationQuery (by rw [independent]; exact answered)
    | .forAll found elements => .forAll found (sortedForAllAt_unwrapLanguage valid separated independent elements)
    | .congruence step matched merged =>
        .congruence (sortedStepAt_unwrapLanguage valid separated independent step) matched merged
    | .scopedRoot unscoped formed step matched merged =>
        .scopedRoot unscoped
          ⟨WellSorted.HasType.of_terms_subset (source := language) (target := unwrapLanguage language)
            (fun _ inside => inside) formed.1, formed.2⟩
          (sortedStepAt_unwrapLanguage valid separated independent step) matched merged

  theorem sortedForAllAt_unwrapLanguage (valid : language.validate = []) (separated : SpellingSeparated language)
      (independent : ∀ bindings premise,
        base (unwrapLanguage language) bindings premise = base language bindings premise)
      {fuel : Nat} {bindings : Bindings} {parameter : String} {body : Premise} {elements : List Pattern} :
      SortedForAllAt base language free fuel bindings parameter body elements →
        SortedForAllAt base (unwrapLanguage language) free fuel bindings parameter body elements
    | .nil => .nil
    | .cons head tail =>
        .cons (sortedPremiseAt_unwrapLanguage valid separated independent head)
          (sortedForAllAt_unwrapLanguage valid separated independent tail)
end

end Separated

/-- The engine's base evaluator does not read the rules, so **nothing is lost** under it. -/
theorem sortedStepAt_unwrapLanguage_engine {relEnv : Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv}
    {language : LanguageDef.Source} {free : FreeTypeContext} (valid : language.validate = [])
    (separated : SpellingSeparated language) {fuel : Nat} {bound : List TypeExpr} {type : TypeExpr}
    {source target : Pattern}
    (step : SortedStepAt (Mettapedia.OSLF.MeTTaIL.ContextualStep.engineBasePremises relEnv) language free fuel bound
      type source target) :
    SortedStepAt (Mettapedia.OSLF.MeTTaIL.ContextualStep.engineBasePremises relEnv) (unwrapLanguage language) free
      fuel bound type source target :=
  sortedStepAt_unwrapLanguage valid separated
    (fun bindings premise => Mettapedia.OSLF.MeTTaIL.ContextualStep.engineBasePremises_language_independent relEnv
      _ _ bindings premise) step

/-- **A rule whose left side applies a bare constructor types its redexes vacuously**, in a valid grammar: no object
term is one. -/
theorem ruleTypesRedexes_of_appliesBare {signatures : List LogicRelationDecl} {language : LanguageDef.Source}
    (valid : language.validate = []) {free : FreeTypeContext} {contexts : Set (List TypeExpr)}
    {rule : RewriteRule} (applies : appliesBare (bareLabels language) rule.left = true) :
    SortedRewriting.RuleTypesRedexes signatures language free contexts rule := by
  intro _ _ _ _ _ sourceObject matched
  have reflected := matchRel_appliesBare matched applies
  rw [hasType_appliesBare valid sourceObject.1] at reflected
  cases reflected

/-- **Nothing is lost on object terms.** For a valid presentation that types its redexes, under a sorted base
evaluator that does not read the rules, every reference step from an object term is a reference step of the
presentation's unwrapping, when unwrapping changes only rules that apply a bare constructor on a side. -/
theorem step_unwrapLanguage {signatures : List LogicRelationDecl} {base : BasePremiseEvaluator}
    {language : LanguageDef.Source} (valid : language.validate = [])
    (choice : WellSorted.CollectionChoiceDeterministic language) {free : FreeTypeContext}
    {contexts : Set (List TypeExpr)} (evaluator : SortedRewriting.SortedEvaluator signatures base language free)
    (presentation : SortedRewriting.TypesRedexes signatures language free contexts)
    (separated : SpellingSeparated language)
    (independent : ∀ bindings premise,
      base (unwrapLanguage language) bindings premise = base language bindings premise)
    {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern} (inContext : bound ∈ contexts)
    (sourceObject : WellSorted.OpenPatternWellSorted language free bound type source)
    (step : Mettapedia.OSLF.MeTTaIL.ContextualStep.Step base language source target) :
    Mettapedia.OSLF.MeTTaIL.ContextualStep.Step base (unwrapLanguage language) source target :=
  let ⟨fuel, sorted⟩ :=
    (SortedRewriting.step_iff_sortedStep valid choice evaluator presentation inContext sourceObject).mp step
  SortedRewriting.step_of_sortedStep ⟨fuel, sortedStepAt_unwrapLanguage valid separated independent sorted⟩

#print axioms hasType_appliesBare
#print axioms scopedHasType_appliesBare
#print axioms matchRel_appliesBare
#print axioms matchPattern_eq_nil_of_appliesBare
#print axioms applyRuleUsing_eq_nil_of_appliesBare
#print axioms rewriteAt_succ_of_appliesBare_eq_false
#print axioms not_ruleTyping_of_appliesBare
#print axioms not_equationTyping_of_appliesBare
#print axioms unwrap_of_appliesBare_eq_false
#print axioms unwrap_unwrap
#print axioms unwrapLanguage_unwrapLanguage
#print axioms unwrapLanguage_flatten
#print axioms unwrapLanguage_represent
#print axioms unwrapLanguage_elaborate
#print axioms scopedHasType_unwrap
#print axioms sortedStepAt_unwrapLanguage
#print axioms sortedStepAt_unwrapLanguage_engine
#print axioms ruleTypesRedexes_of_appliesBare
#print axioms step_unwrapLanguage

end Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling
