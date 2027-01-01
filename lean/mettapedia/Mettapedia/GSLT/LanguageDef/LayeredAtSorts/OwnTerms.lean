module

public import Mettapedia.GSLT.LanguageDef.LayeredAtSorts

/-!
# The terms of the language itself, beside a purse

`LayeredAtSorts` compares a definition with a purse with the language that has the words of the purse in its grammar.
Here these words are taken away again.

* **More words make nothing equal that was not equal already** (`MoreWords.equal`), if only words are applied to words
  and no equation speaks of the words or of their sorts, each equation being used at its own sort. The equations may
  have conditions that are no steps, rests of collections, and variables that move across binders.
* **Beside a purse a term of the language does what it does in the language** (`own_modulo_iff_at_sorts`). If besides
  each purse stays what it is, exactly what is due is taken off (`own_pays_iff_of_acceptsAtSorts`). All that is asked
  for this is computed from the texts: `acceptsAtSorts`, `keepsPurses` and `wordsNew`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.LayeredDefinition

open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule orientedRule_typeContext)
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.RewriteFirings
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (avoids avoidsList avoidsList_iff)
open Mettapedia.GSLT.LanguageDef.FreeWords (Own label_of_own own_of_occurs own_of_parameter mem_of_bareParams)

/-! ## A language with more words -/

/-- **`large` is `small` with the words `added`**: the other constructors are the same, none of the words takes a
collection, only words are applied to words, and the equations are the same and speak neither of the words nor of their
sorts. -/
structure MoreWords (small large : LanguageDef.Source) (added : List String) : Prop where
  old : ∀ rule ∈ large.terms, rule.label ∉ added → rule ∈ small.terms
  plain : ∀ rule ∈ large.terms, rule.label ∈ added → ∀ parameter ∈ rule.params, ∀ kind,
    parameter.typeExpr.mentionsCollection kind = false
  apart : FreeWords.Apart added large
  equations : ∀ equation ∈ large.equations, equation ∈ small.equations ∧ avoids added equation.left = true ∧
    avoids added equation.right = true ∧ ∀ entry ∈ equation.typeContext, Own added large entry.2

section Own

variable {small large : LanguageDef.Source} {added : List String} {free : FreeTypeContext}

theorem MoreWords.collection (more : MoreWords small large added) {rule : GrammarRule} (listed : rule ∈ large.terms)
    {parameter : TermParam} (present : parameter ∈ rule.params) {kind : CollType}
    (mentions : parameter.typeExpr.mentionsCollection kind = true) :
    rule ∈ small.terms ∧ Own added large parameter.typeExpr := by
  have other : rule.label ∉ added := fun word => by
    rw [more.plain rule listed word parameter present kind] at mentions
    cases mentions
  exact ⟨more.old rule listed other, more.apart rule listed parameter present fun word => absurd word other⟩

theorem MoreWords.bare (more : MoreWords small large added) {rule : GrammarRule} (listed : rule ∈ large.terms)
    {name : String} {kind : CollType} {elementType : TypeExpr}
    (shape : rule.bareParams = [.simple name (.collection kind elementType)]) :
    rule ∈ small.terms ∧ Own added large elementType :=
  more.collection listed (mem_of_bareParams shape) (kind := kind)
    (by simp [TermParam.typeExpr, TypeExpr.mentionsCollection])

mutual
  /-- **A term of an own sort is a term of the smaller language.** -/
  theorem MoreWords.typed (more : MoreWords small large added) {bound : List TypeExpr} {pattern : Pattern}
      {type : TypeExpr} (typed : HasType large free bound pattern type) (own : Own added large type)
      (object : isObjectPattern pattern = true) : HasType small free bound pattern type := by
    cases typed with
    | bvar found => exact .bvar found
    | fvar found => exact .fvar found
    | constructor listed ordinary arguments =>
      have other := label_of_own listed own
      exact .constructor (more.old _ listed other) ordinary (more.arguments arguments
        (fun parameter inside => more.apart _ listed parameter inside fun word => absurd word other) object)
    | lambda body =>
      exact .lambda (more.typed body (fun sort inside => own sort (List.mem_append_right _ inside)) object)
    | multiLambda body =>
      exact .multiLambda (more.typed body (fun sort inside => own sort (List.mem_append_right _ inside)) object)
    | subst _ _ => simp [isObjectPattern] at object
    | collection elements =>
      simp only [isObjectPattern, Bool.and_eq_true] at object
      exact .collection (more.elements elements own object.2)
    | collectionConstructor listed shape elements =>
      simp only [isObjectPattern, Bool.and_eq_true] at object
      obtain ⟨there, inner⟩ := more.bare listed shape
      exact .collectionConstructor there shape (more.elements elements inner object.2)
  termination_by sizeOf pattern

  theorem MoreWords.arguments (more : MoreWords small large added) {bound : List TypeExpr} {patterns : List Pattern}
      {parameters : List TermParam} (typed : ArgumentsHaveTypes large free bound patterns parameters)
      (own : ∀ parameter ∈ parameters, Own added large parameter.typeExpr)
      (object : isObjectPatternList patterns = true) : ArgumentsHaveTypes small free bound patterns parameters := by
    cases typed with
    | nil => exact .nil
    | cons represented expected head tail =>
      simp only [isObjectPatternList, Bool.and_eq_true] at object
      exact .cons represented expected
        (more.typed head (own_of_parameter expected (own _ List.mem_cons_self)) object.1)
        (more.arguments tail (fun parameter inside => own parameter (List.mem_cons_of_mem _ inside)) object.2)
  termination_by sizeOf patterns

  theorem MoreWords.elements (more : MoreWords small large added) {bound : List TypeExpr} {patterns : List Pattern}
      {type : TypeExpr} (typed : ElementsHaveType large free bound patterns type) (own : Own added large type)
      (object : isObjectPatternList patterns = true) : ElementsHaveType small free bound patterns type := by
    cases typed with
    | nil => exact .nil _ _
    | cons head tail =>
      simp only [isObjectPatternList, Bool.and_eq_true] at object
      exact .cons (more.typed head own object.1) (more.elements tail own object.2)
  termination_by sizeOf patterns
end

theorem MoreWords.typedAt (more : MoreWords small large added) {focus : Pattern} {context : OneHoleContext}
    {bound found : List TypeExpr} {type result : TypeExpr}
    (selected : TypedAt large free focus context bound type found result) : Own added large type →
      isObjectPattern (context.fill focus) = true →
        TypedAt small free focus context bound type found result ∧ Own added large result := by
  induction selected with
  | here typed => exact fun own object => ⟨.here (more.typed typed own object), own⟩
  | application listed ordinary typed split lengths expected _ inner =>
    intro own object
    have other := label_of_own listed own
    have fields := fun parameter inside => more.apart _ listed parameter inside fun word => absurd word other
    simp only [OneHoleContext.fill, isObjectPattern] at object
    obtain ⟨selected, there⟩ := inner
      (own_of_parameter expected (fields _ (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)))
      (BagNormalForm.isObjectPatternList_iff.mp object _ (List.mem_append_right _ List.mem_cons_self))
    exact ⟨.application (more.old _ listed other) ordinary (more.arguments typed fields object) split lengths expected
      selected, there⟩
  | lambda _ inner =>
    intro own object
    obtain ⟨selected, there⟩ := inner (fun sort inside => own sort (List.mem_append_right _ inside)) object
    exact ⟨.lambda selected, there⟩
  | multiLambda _ inner =>
    intro own object
    obtain ⟨selected, there⟩ := inner (fun sort inside => own sort (List.mem_append_right _ inside)) object
    exact ⟨.multiLambda selected, there⟩
  | substBody _ _ _ | substReplacement _ _ _ =>
    exact fun _ object => by simp [OneHoleContext.fill, isObjectPattern] at object
  | collection typed _ inner =>
    intro own object
    simp only [OneHoleContext.fill, isObjectPattern, Bool.and_eq_true] at object
    obtain ⟨selected, there⟩ := inner own
      (BagNormalForm.isObjectPatternList_iff.mp object.2 _ (List.mem_append_right _ List.mem_cons_self))
    exact ⟨.collection (more.elements typed own object.2) selected, there⟩
  | collectionConstructor listed shape typed _ inner =>
    intro own object
    simp only [OneHoleContext.fill, isObjectPattern, Bool.and_eq_true] at object
    obtain ⟨here, inside⟩ := more.bare listed shape
    obtain ⟨selected, there⟩ := inner inside
      (BagNormalForm.isObjectPatternList_iff.mp object.2 _ (List.mem_append_right _ List.mem_cons_self))
    exact ⟨.collectionConstructor here shape (more.elements typed inside object.2) selected, there⟩

end Own

/-! ## Equations of a language with more words -/

section Schemas

variable {small large : LanguageDef.Source} {added : List String}

theorem MoreWords.scoped (more : MoreWords small large added) {metaContext : MetaContext} {bound : List TypeExpr}
    {pattern : Pattern} {type : TypeExpr} (typed : ScopedHasType large metaContext bound pattern type) :
    avoids added pattern = true → ScopedHasType small metaContext bound pattern type := by
  apply ScopedHasType.rec
    (motive_1 := fun bound pattern type _ => avoids added pattern = true →
      ScopedHasType small metaContext bound pattern type)
    (motive_2 := fun bound patterns parameters _ => avoidsList added patterns = true →
      ScopedArgumentsHaveTypes small metaContext bound patterns parameters)
    (motive_3 := fun bound patterns type _ => avoidsList added patterns = true →
      ScopedElementsHaveType small metaContext bound patterns type)
    (t := typed)
  · exact fun looked _ => .bvar looked
  · exact fun looked _ => .fvar looked
  · intro _ _ _ listed ordinary _ inner quiet
    simp only [avoids, Bool.and_eq_true, decide_eq_true_eq] at quiet
    exact .constructor (more.old _ listed quiet.1) ordinary (inner quiet.2)
  · intro _ _ _ _ _ _ inner quiet
    exact .lambda (inner (by simpa [avoids] using quiet))
  · intro _ _ _ _ _ _ _ inner quiet
    exact .multiLambda (inner (by simpa [avoids] using quiet))
  · intro _ _ _ _ _ _ _ first second quiet
    simp only [avoids, Bool.and_eq_true] at quiet
    exact .subst (first quiet.1) (second quiet.2)
  · intro _ _ _ _ _ _ rest inner quiet
    exact .collection (inner (by simpa [avoids] using quiet)) rest
  · intro _ _ _ _ _ _ _ listed shape _ rest inner quiet
    exact .collectionConstructor (more.bare listed shape).1 shape (inner (by simpa [avoids] using quiet)) rest
  · exact fun _ => .nil
  · intro _ _ _ _ _ _ represented expected _ _ head tail quiet
    simp only [avoidsList, Bool.and_eq_true] at quiet
    exact .cons represented expected (head quiet.1) (tail quiet.2)
  · exact fun _ _ _ => .nil _ _
  · intro _ _ _ _ _ _ head tail quiet
    simp only [avoidsList, Bool.and_eq_true] at quiet
    exact .cons (head quiet.1) (tail quiet.2)

open DeclaredSchemaTyping in
theorem MoreWords.declared (more : MoreWords small large added) {rule : RewriteRule} {spec : RuleBindingSpec}
    {path : List ℕ} {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr}
    (typed : DeclaredHasType large rule spec path bound pattern type) :
    avoids added pattern = true → DeclaredHasType small rule spec path bound pattern type := by
  apply DeclaredHasType.rec
    (motive_1 := fun path bound pattern type _ => avoids added pattern = true →
      DeclaredHasType small rule spec path bound pattern type)
    (motive_2 := fun path bound index patterns parameters _ => avoidsList added patterns = true →
      DeclaredArgumentsHaveTypes small rule spec path bound index patterns parameters)
    (motive_3 := fun path bound index patterns type _ => avoidsList added patterns = true →
      DeclaredElementsHaveType small rule spec path bound index patterns type)
    (t := typed)
  · exact fun looked _ => .bvar looked
  · exact fun looked dependencies arguments given _ => .fvar looked dependencies arguments given
  · intro _ _ _ _ listed ordinary _ inner quiet
    simp only [avoids, Bool.and_eq_true, decide_eq_true_eq] at quiet
    exact .constructor (more.old _ listed quiet.1) ordinary (inner quiet.2)
  · intro _ _ _ _ _ _ _ inner quiet
    exact .lambda (inner (by simpa [avoids] using quiet))
  · intro _ _ _ _ _ _ _ _ inner quiet
    exact .multiLambda (inner (by simpa [avoids] using quiet))
  · intro _ _ _ _ _ _ _ rest inner quiet
    exact .collection (inner (by simpa [avoids] using quiet)) rest
  · intro _ _ _ _ _ _ _ _ listed shape _ rest inner quiet
    exact .collectionConstructor (more.bare listed shape).1 shape (inner (by simpa [avoids] using quiet)) rest
  · exact fun _ => .nil
  · intro _ _ _ _ _ _ _ _ represented expected _ _ head tail quiet
    simp only [avoidsList, Bool.and_eq_true] at quiet
    exact .cons represented expected (head quiet.1) (tail quiet.2)
  · exact fun _ => .nil
  · intro _ _ _ _ _ _ _ _ head tail quiet
    simp only [avoidsList, Bool.and_eq_true] at quiet
    exact .cons (head quiet.1) (tail quiet.2)

end Schemas

section Laws

variable {relations : RelationEnv} {small large : LanguageDef.Source} {added : List String}

theorem MoreWords.oriented (more : MoreWords small large added) {equation : Equation}
    (listed : equation ∈ large.equations) (orientation : Orientation) :
    avoids added (orientedRule equation orientation).left = true ∧
      avoids added (orientedRule equation orientation).right = true := by
  obtain ⟨_, left, right, _⟩ := more.equations equation listed
  cases orientation
  · exact ⟨left, right⟩
  · exact ⟨right, left⟩

theorem MoreWords.sortedBindings (more : MoreWords small large added) {equation : Equation}
    (listed : equation ∈ large.equations) {orientation : Orientation} {free : FreeTypeContext} {bound : List TypeExpr}
    {scope : BinderScope} {bindings : Bindings}
    (sorted : SortedBindings large free bound scope (instanceContext (orientedRule equation orientation)) bindings) :
    SortedBindings small free bound scope (instanceContext (orientedRule equation orientation)) bindings := by
  intro name type inside
  obtain ⟨typed, canonical, object, closed⟩ := sorted name type inside
  have declared := CaptureDeclaredAgreement.mem_typeContext_of_instanceContext inside
  rw [orientedRule_typeContext] at declared
  exact ⟨more.typed typed ((more.equations equation listed).2.2.2 _ declared) object, canonical, object, closed⟩

/-- The parts of an object term are object terms. -/
theorem object_of_fill (context : OneHoleContext) {pattern : Pattern} :
    isObjectPattern (context.fill pattern) = true → isObjectPattern pattern = true := by
  induction context with
  | hole => exact id
  | apply _ _ _ _ more | collection _ _ _ _ _ more =>
    intro object
    simp only [OneHoleContext.fill, isObjectPattern, Bool.and_eq_true, BagNormalForm.isObjectPatternList_iff] at object
    first
      | exact more (object _ (List.mem_append_right _ List.mem_cons_self))
      | exact more (object.2 _ (List.mem_append_right _ List.mem_cons_self))
  | lambda _ _ more | multiLambda _ _ _ more => exact more
  | substBody _ _ _ | substReplacement _ _ _ =>
    exact fun object => by simp [OneHoleContext.fill, isObjectPattern] at object

/-- An equation is used at an own sort of the larger language only as it is in the smaller one. -/
theorem MoreWords.instance (more : MoreWords small large added) (resting : Resting large) {bound : List TypeExpr}
    {type : TypeExpr} {first second : Pattern} (own : Own added large type)
    (law : SortedEquationInstance (engineBasePremises relations) large bound type first second) :
    SortedEquationInstance (engineBasePremises relations) small bound type first second := by
  obtain ⟨fuel, law⟩ := law
  refine ⟨fuel, ?_⟩
  cases law with
  | oriented listed raw source matched premises typed sorted spliced applied =>
    have quiet := more.oriented listed
    refine .oriented (more.equations _ listed).1 raw ⟨more.typed source.1 own source.2.2.1, source.2⟩ matched
      (premises_same (resting _ listed) premises)
      ⟨more.scoped typed.left (quiet _).1, more.scoped typed.right (quiet _).2, typed.canonical⟩
      (more.sortedBindings listed sorted) spliced ?_
    rw [← applied, Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution.applyBindingsForRule_eq_syntactic,
      Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution.applyBindingsForRule_eq_syntactic]
  | declared listed raw premises declared source matched typed sorted spliced reduct =>
    have quiet := more.oriented listed
    exact .declared (more.equations _ listed).1 raw premises declared
      ⟨more.typed source.1 own source.2.2.1, source.2⟩ matched
      ⟨more.scoped typed.left (quiet _).1, more.declared typed.right (quiet _).2, typed.canonical, typed.bound,
        typed.binding, typed.occurrences⟩ (more.sortedBindings listed sorted) spliced reduct

/-- The same for the laws of collections. -/
theorem MoreWords.law (more : MoreWords small large added) {bound : List TypeExpr} {type : TypeExpr}
    {first second : Pattern} (object : isObjectPattern first = true)
    (law : SortedDerivedInstance large bound type first second) :
    SortedDerivedInstance small bound type first second := by
  have collected : ∀ {rule : GrammarRule} {kind : CollType} {elements : List Pattern}, rule ∈ large.terms →
      CollectionTypedAt large rule kind elements → isObjectPattern (.collection kind elements none) = true →
        rule ∈ small.terms ∧ CollectionTypedAt small rule kind elements := by
    rintro rule kind elements listed ⟨parameter, present, elementType, occurs, free, bound, typed⟩ object
    obtain ⟨there, own⟩ := more.collection listed present occurs.mentions
    exact ⟨there, parameter, present, elementType, occurs, free, bound,
      more.typed typed (own_of_occurs (type := parameter.typeExpr) (elementType := elementType) occurs own) object⟩
  have declares : ∀ {rule : GrammarRule} {kind : CollType} {algebra : CollectionAlgebra},
      AlgebraRule large rule kind algebra → AlgebraRule small rule kind algebra ∧
        Own added large (.base rule.category) := by
    intro rule kind algebra declared
    obtain ⟨name, shape⟩ := declared.selfSorted
    obtain ⟨there, own⟩ := more.collection declared.authored
      (parameter := .simple name (.collection kind (.base rule.category)))
      (by rw [shape]; exact List.mem_singleton_self _)
      (kind := kind) (by simp [TermParam.typeExpr, TypeExpr.mentionsCollection])
    refine ⟨⟨there, declared.declared, declared.selfSorted, fun unit named => ?_⟩, own⟩
    obtain ⟨unitRule, listed, label, category, none⟩ := declared.unitAuthored unit named
    exact ⟨unitRule, more.old _ listed (label_of_own listed (category ▸ own)), label, category, none⟩
  have members : ∀ {rule : GrammarRule} {kind : CollType} {elements : List Pattern},
      isObjectPattern (collectionValue rule kind elements) = true →
        ∀ element ∈ elements, isObjectPattern element = true := by
    intro rule kind elements object
    unfold collectionValue at object
    split at object <;> simpa [isObjectPattern, isObjectPatternList, BagNormalForm.isObjectPatternList_iff] using object
  cases law with
  | bagPerm listed typed same =>
    obtain ⟨there, typed⟩ := collected listed typed object
    exact .bagPerm there typed same
  | setPerm listed typed same =>
    obtain ⟨there, typed⟩ := collected listed typed object
    exact .setPerm there typed same
  | setDedup listed typed =>
    obtain ⟨there, typed⟩ := collected listed typed object
    exact .setDedup there typed
  | flatten declared on typed =>
    obtain ⟨there, own⟩ := declares declared
    refine .flatten there on
        (more.elements typed own (BagNormalForm.isObjectPatternList_iff.mpr fun element inside => ?_))
    have outer := members object
    have nested := members (outer _ (List.mem_append_right _ List.mem_cons_self))
    simp only [List.mem_append] at inside
    rcases inside with (inside | inside) | inside
    · exact outer element (List.mem_append_left _ inside)
    · exact nested element inside
    · exact outer element (List.mem_append_right _ (List.mem_cons_of_mem _ inside))
  | singleton declared on typed =>
    obtain ⟨there, own⟩ := declares declared
    exact .singleton there on (more.typed typed own (members object _ (List.mem_singleton_self _)))
  | unitElim declared named typed =>
    obtain ⟨there, own⟩ := declares declared
    refine .unitElim there named (more.elements typed own (BagNormalForm.isObjectPatternList_iff.mpr
      fun element inside => ?_))
    rcases List.mem_append.mp inside with inside | inside
    · exact members object element (List.mem_append_left _ inside)
    · exact members object element (List.mem_append_right _ (List.mem_cons_of_mem _ inside))
  | emptyUnit declared named => exact .emptyUnit (declares declared).1 named

/-- **More words make nothing equal that was not equal already**: terms of the language itself that are equal in the
larger one are equal in the language. -/
theorem MoreWords.equal (more : MoreWords small large added) (resting : Resting large) {type : TypeExpr}
    (own : Own added large type) {first second : Pattern}
    (equal : EqualAt (engineBasePremises relations) large type first second) :
    (isObjectPattern first = true ↔ isObjectPattern second = true) ∧
      (isObjectPattern first = true → EqualAt (engineBasePremises relations) small type first second) := by
  induction equal with
  | rel first second step =>
    cases step with
    | inContext context selected compatible law =>
      have hole := (sortedEquationGenerator_profile law).1
      refine ⟨⟨fun object => BagNormalForm.isObjectPattern_fill_replace context object hole.mp,
        fun object => BagNormalForm.isObjectPattern_fill_replace context object hole.mpr⟩, fun object => ?_⟩
      obtain ⟨selected', there⟩ := more.typedAt selected own object
      exact .rel _ _ (.inContext context selected' compatible (law.imp (more.instance resting there)
        (more.law (object_of_fill context object))))
  | refl _ => exact ⟨Iff.rfl, fun _ => .refl _⟩
  | symm _ _ _ earlier => exact ⟨earlier.1.symm, fun object => .symm _ _ (earlier.2 (earlier.1.mpr object))⟩
  | trans _ _ _ _ _ one two =>
    exact ⟨one.1.trans two.1, fun object => .trans _ _ _ (one.2 object) (two.2 (one.1.mp object))⟩

end Laws

/-! ## Beside a purse -/

section Beside

variable {relations : RelationEnv} {w : Purse} {toll : RewriteRule → Toll} {language : LanguageDef.Source} {sort : String}
  {term next before after : Pattern}

/-- **Beside a purse a term of the language does what it does in the language.** It goes to another one exactly when it
does so in the language, up to the equations of the language at their sorts, and what has fired takes from the purse and
puts back. -/
theorem own_modulo_iff_at_sorts (fit : FitsAll w toll language) (new : PairNew w sort (withWords w language))
    (paired : pairs w sort = true) (resting : Resting language)
    (more : MoreWords language (withWords w language) w.words)
    (own : Own w.words (withWords w language) (.base sort))
    (typed : HasType language FreeTypeContext.empty [] term (.base sort)) (object : isObjectPattern term = true)
    (typed' : HasType language FreeTypeContext.empty [] next (.base sort)) (object' : isObjectPattern next = true)
    (held : HasType (withWords w language) FreeTypeContext.empty [] before w.purseSort)
    (held' : HasType (withWords w language) FreeTypeContext.empty [] after w.purseSort) :
    (gsltModuloSortedEquations (engineBasePremises relations) (layered w toll language)).Step
        (w.beside term before) (w.beside next after) ↔
      ∃ (source target : Pattern) (depth : ℕ) (firing : Firing),
        EqualAt (engineBasePremises relations) language (.base sort) term source ∧
        StepFires (engineBasePremises relations) language depth source target firing ∧
        EqualAt (engineBasePremises relations) language (.base sort) target next ∧
        SpendsAt (engineBasePremises relations) language w toll firing before after := by
  have terms : language.terms ⊆ (withWords w language).terms := fun _ listed => List.mem_append_left _ listed
  rw [modulo_fires fit new paired resting (typed.of_terms_subset terms) (typed'.of_terms_subset terms) held held']
  refine exists_congr fun source => exists_congr fun target => exists_congr fun depth => exists_congr fun firing =>
    and_congr ⟨fun equal => (more.equal resting own equal).2 object, ?_⟩ (and_congr_right fun _ =>
    and_congr_left fun _ =>
      ⟨fun equal => (more.equal resting own equal).2 ((more.equal resting own equal).1.mpr object'), ?_⟩)
  · exact EqualAt.mono (small := language) (large := withWords w language) terms (fun _ listed => listed) resting
  · exact EqualAt.mono (small := language) (large := withWords w language) terms (fun _ listed => listed) resting

/-- **The words of a purse are not used by the language**: no constructor of the language is named so, none of the words
takes a collection, only words are applied to words, and no equation mentions one of the words or their sorts. -/
def wordsNew (w : Purse) (sort : String) (language : LanguageDef.Source) : Bool :=
  (withWords w language).terms.all (fun rule => decide (rule.label ∉ w.words) || rule.params.all fun parameter =>
    [CollType.vec, .hashBag, .hashSet].all fun kind => !parameter.typeExpr.mentionsCollection kind) &&
  FreeWords.apart w.words (withWords w language) &&
  language.equations.all (fun equation => avoids w.words equation.left && avoids w.words equation.right &&
    equation.typeContext.all fun entry => entry.2.baseNames.all fun name =>
      !(FreeWords.wordSorts w.words (withWords w language)).contains name) &&
  !(FreeWords.wordSorts w.words (withWords w language)).contains sort

theorem moreWords_of_check (checked : wordsNew w sort language = true) :
    MoreWords language (withWords w language) w.words ∧ Own w.words (withWords w language) (.base sort) := by
  simp only [wordsNew, Bool.and_eq_true, Bool.not_eq_true'] at checked
  obtain ⟨⟨⟨plain, apart⟩, equations⟩, own⟩ := checked
  refine ⟨⟨fun rule listed other => ?_, fun rule listed word parameter present kind => ?_,
    FreeWords.apart_sound apart, fun equation listed => ?_⟩, fun name inside => ?_⟩
  · exact (List.mem_append.mp listed).resolve_right fun there => other (List.mem_map_of_mem there)
  · have found := List.all_eq_true.mp plain rule listed
    simp only [word, not_true_eq_false, decide_false, Bool.false_or, List.all_eq_true, Bool.not_eq_true'] at found
    exact found parameter present kind (by cases kind <;> simp)
  · have found := List.all_eq_true.mp equations equation listed
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at found
    exact ⟨listed, found.1.1, found.1.2, fun entry inside name there => by simpa using found.2 entry inside name there⟩
  · simp only [TypeExpr.baseNames, List.mem_singleton] at inside
    subst inside
    simpa using own

/-- **The simplest form**: the check says yes, each purse stays what it is, and the words of the purse are new. Then
beside a purse a term goes on exactly as it does in the language, and exactly what is due is taken off. -/
theorem own_pays_iff_of_acceptsAtSorts (checked : acceptsAtSorts w toll sort language = true) {sorts : List String}
    (kept : keepsPurses sorts w language = true) (unused : wordsNew w sort language = true)
    (typed : HasType language FreeTypeContext.empty [] term (.base sort)) (object : isObjectPattern term = true)
    (typed' : HasType language FreeTypeContext.empty [] next (.base sort)) (object' : isObjectPattern next = true)
    (held : OpenPatternWellSorted (withWords w language) FreeTypeContext.empty [] w.purseSort before)
    (held' : OpenPatternWellSorted (withWords w language) FreeTypeContext.empty [] w.purseSort after) :
    (gsltModuloSortedEquations (engineBasePremises relations) (layered w toll language)).Step
        (w.beside term before) (w.beside next after) ↔
      ∃ (source target : Pattern) (depth : ℕ) (firing : Firing),
        EqualAt (engineBasePremises relations) language (.base sort) term source ∧
        StepFires (engineBasePremises relations) language depth source target firing ∧
        EqualAt (engineBasePremises relations) language (.base sort) target next ∧
        Pays (engineBasePremises relations) w toll firing before after := by
  obtain ⟨paired, fit, new, resting⟩ := acceptsAtSorts_parts checked
  obtain ⟨more, own⟩ := moreWords_of_check unused
  rw [own_modulo_iff_at_sorts fit new paired resting more own typed object typed' object' held.1 held'.1]
  simp only [keepsPurses, Bool.and_eq_true] at kept
  obtain ⟨⟨here, shut⟩, apart⟩ := kept
  split at here
  · simp only [spends_iff_pays shut (List.all_eq_true.mp apart) ‹_› (by simpa using here) held.2.2.1 held'.2.2.1]
  · cases here

end Beside

/-! ## Examples -/

namespace Controls

/-- All three checks accept a language in which a rest moves across a binder and an equation has a condition, and one in
which each term equals `a`. -/
theorem words_new : wordsNew gas "T" binding = true ∧ wordsNew gas "T" allEqual = true := by decide +kernel

/-- Words that the language uses already are refused. -/
theorem words_used : wordsNew gas "T" { wrapping with terms := wrapping.terms ++ [
    { label := "none", category := "T", params := [], syntaxPattern := [.terminal "none"] }] } = false := by
  decide +kernel

end Controls

end Mettapedia.GSLT.LanguageDef.LayeredDefinition
