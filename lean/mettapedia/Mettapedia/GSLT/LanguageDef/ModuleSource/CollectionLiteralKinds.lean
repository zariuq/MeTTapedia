module

public import Mettapedia.GSLT.LanguageDef.EquationSortInference
public import Mettapedia.OSLF.MeTTaIL.ExplicitSubstitution
public import Mettapedia.OSLF.MeTTaIL.MatchSpec

/-!
# The kind of a collection literal

A collection literal is written at a kind: `{…}` a bag, `[…]` a vector, `#{…}` a set. A literal that fills a
position of the grammar is read at the kind the position expects, as the sorts of variables are read
(`EquationSortInference.collectionSort?`): at a parameter of collection type the literal takes the
parameter's kind, and at a category of a bare collection constructor it keeps its own. So a rule
`(Reach {(A), (B)})` with `Reach . nodes:HashSet(Node)` denotes `(Reach #{A, B})`.

`rekind` reads every literal of a pattern so, top-down from the sort its position expects: constructor
arguments at their parameters' sorts (`WellSorted.parameterType?`), collection elements at the element sort,
a binder's body at its codomain, a substitution's body at the substitution's sort. A rule side's root and the
patterns of premises are at no expected sort, so only literals at positions of the grammar are read.
`kindMismatch` says whether a pattern has a literal at a position that expects another kind.

**A literal at another kind matches no term.**

* `hasType_kindMismatch`, `scopedHasType_kindMismatch`: in a valid grammar whose collections choose their
  element sorts (`WellSorted.CollectionChoiceDeterministic`), no typed pattern, object term or schema, has
  a literal at another kind;
* `matchRel_kindMismatch`: matching reflects literals at another kind, so a pattern with one matches no object
  term (`matchPattern_eq_nil_of_kindMismatch`), and a rule whose left side has one never fires
  (`applyRuleUsing_eq_nil_of_kindMismatch`);
* `not_ruleTyping_of_kindMismatch`, `not_equationTyping_of_kindMismatch`: a rule or equation a side of which has
  one has no typing.

**Reading the kinds** changes nothing that has no literal at another kind (`rekind_of_kindMismatch_eq_false`), so
nothing typed (`rekind_of_scopedHasType`); it is idempotent (`rekind_rekind`, `rekindLanguage_rekindLanguage`);
and it keeps a language in the representation of its terms (`unwrapLanguage_rekindLanguage`) and its applications
explicit substitutions (`explicitSubstLanguage_rekindLanguage`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionLiteralKinds

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings matchPattern)
open Mettapedia.OSLF.MeTTaIL.MatchSpec (MatchRel MatchArgsRel MatchBagRel matchPattern_sound)
open Mettapedia.OSLF.MeTTaIL.CoreReduction (paramsOf paramsOf_congr unwrap unwrapList_eq_map unwrapPremise unwrapRule
  unwrapEquation unwrapLanguage bareLabels unwrap_apply_collection unwrap_apply_of_not_collection applicationSubst?
  applicationOf applicationOf_eq_or applicationOf_evalHead applicationSubst?_eq_subst explicitSubst
  explicitSubstList_eq_map
  explicitSubstPremise explicitSubstRule explicitSubstEquation explicitSubstLanguage)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator applyRuleUsing rewriteAt)
open Mettapedia.GSLT.LanguageDef.EquationSortInference (collectionSort? collectionSort?_collection
  collectionSort?_eq constructorRule? constructorRule?_eq)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType ArgumentsHaveTypes ElementsHaveType FreeTypeContext
  parameterType? CollectionChoiceDeterministic)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (ScopedHasType ScopedArgumentsHaveTypes ScopedElementsHaveType
  MetaContext RuleTyping)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope EquationTyping)

/-! ## Reading literals at the kinds of their positions -/

/-- The sort a binder's body has, at the sort the binder stands at. -/
def bodySort? : Option TypeExpr → Option TypeExpr
  | some (.arrow _ codomain) => some codomain
  | _ => none

mutual
  /-- **Each collection literal at the kind of the position it fills**, read top-down from the sort the
  position expects (`none` for no sort): a literal takes the kind `collectionSort?` reads it at, and its
  elements stand at the element sort; constructor arguments stand at their parameters' sorts, a binder's body
  at its codomain, a substitution's body at the substitution's sort and its replacement at no sort. It recurses
  structurally, so it evaluates by `decide` and `rfl` on concrete patterns. -/
  def rekind (language : LanguageDef.Source) : Option TypeExpr → Pattern → Pattern
    | _, .bvar index => .bvar index
    | _, .fvar name => .fvar name
    | _, .apply label arguments => .apply label (rekindArguments language (paramsOf language label) arguments)
    | expected, .lambda binder body => .lambda binder (rekind language (bodySort? expected) body)
    | expected, .multiLambda arity binders body =>
        .multiLambda arity binders (rekind language (bodySort? expected) body)
    | expected, .subst body replacement =>
        .subst (rekind language expected body) (rekind language none replacement)
    | expected, .collection kind elements rest =>
        match expected.bind (collectionSort? language kind) with
        | some (actual, element) => .collection actual (rekindList language (some element) elements) rest
        | none => .collection kind (rekindList language none elements) rest
  termination_by structural _ pattern => pattern

  /-- `rekind` at constructor arguments, each at its parameter's sort; arguments beyond the parameters at no
  sort. -/
  def rekindArguments (language : LanguageDef.Source) : List TermParam → List Pattern → List Pattern
    | _, [] => []
    | parameters, argument :: arguments =>
        rekind language (parameters.head?.bind parameterType?) argument ::
          rekindArguments language parameters.tail arguments
  termination_by structural _ arguments => arguments

  /-- `rekind` at each pattern of a list, at one expected sort (`rekindList_eq_map`). -/
  def rekindList (language : LanguageDef.Source) (expected : Option TypeExpr) : List Pattern → List Pattern
    | [] => []
    | pattern :: patterns => rekind language expected pattern :: rekindList language expected patterns
  termination_by structural patterns => patterns
end

mutual
  /-- **Whether a pattern has a collection literal at a position that expects another kind**, read as `rekind`
  reads it. -/
  def kindMismatch (language : LanguageDef.Source) : Option TypeExpr → Pattern → Bool
    | _, .bvar _ => false
    | _, .fvar _ => false
    | _, .apply label arguments => kindMismatchArguments language (paramsOf language label) arguments
    | expected, .lambda _ body => kindMismatch language (bodySort? expected) body
    | expected, .multiLambda _ _ body => kindMismatch language (bodySort? expected) body
    | expected, .subst body replacement =>
        kindMismatch language expected body || kindMismatch language none replacement
    | expected, .collection kind elements _ =>
        match expected.bind (collectionSort? language kind) with
        | some (actual, element) => actual != kind || kindMismatchList language (some element) elements
        | none => kindMismatchList language none elements
  termination_by structural _ pattern => pattern

  /-- `kindMismatch` at constructor arguments, each at its parameter's sort. -/
  def kindMismatchArguments (language : LanguageDef.Source) : List TermParam → List Pattern → Bool
    | _, [] => false
    | parameters, argument :: arguments =>
        kindMismatch language (parameters.head?.bind parameterType?) argument ||
          kindMismatchArguments language parameters.tail arguments
  termination_by structural _ arguments => arguments

  /-- `kindMismatch` at some pattern of a list, at one expected sort. -/
  def kindMismatchList (language : LanguageDef.Source) (expected : Option TypeExpr) : List Pattern → Bool
    | [] => false
    | pattern :: patterns => kindMismatch language expected pattern || kindMismatchList language expected patterns
  termination_by structural patterns => patterns
end

/-- The patterns of a premise, at no expected sort. -/
def rekindPremise (language : LanguageDef.Source) : Premise → Premise
  | .freshness condition => .freshness ⟨condition.varName, rekind language none condition.term⟩
  | .congruence source target => .congruence (rekind language none source) (rekind language none target)
  | .scopedStep step =>
      .scopedStep { step with source := rekind language none step.source, target := rekind language none step.target }
  | .relationQuery relation arguments => .relationQuery relation (rekindList language none arguments)
  | .forAll collection element body => .forAll collection element (rekindPremise language body)

/-- A rule with its literals read at the kinds of their positions. -/
def rekindRule (language : LanguageDef.Source) (rule : RewriteRule) : RewriteRule :=
  { rule with
    premises := rule.premises.map (rekindPremise language)
    left := rekind language none rule.left
    right := rekind language none rule.right }

/-- An equation with its literals read at the kinds of their positions. -/
def rekindEquation (language : LanguageDef.Source) (equation : Equation) : Equation :=
  { equation with
    premises := equation.premises.map (rekindPremise language)
    left := rekind language none equation.left
    right := rekind language none equation.right }

/-- **A language with every collection literal at the kind of the position it fills**, in every rule and
equation (`rekind`). The grammar is kept. -/
def rekindLanguage (language : LanguageDef.Source) : LanguageDef.Source :=
  { language with
    «rewrites» := language.rewrites.map (rekindRule language)
    «equations» := language.equations.map (rekindEquation language) }

/-! ## Basic facts -/

@[simp] theorem rekindList_eq_map (language : LanguageDef.Source) (expected : Option TypeExpr) :
    ∀ patterns : List Pattern, rekindList language expected patterns = patterns.map (rekind language expected)
  | [] => rfl
  | pattern :: patterns => by rw [rekindList, rekindList_eq_map language expected patterns, List.map_cons]

theorem kindMismatchList_eq_true_iff (language : LanguageDef.Source) (expected : Option TypeExpr)
    (patterns : List Pattern) :
    kindMismatchList language expected patterns = true ↔
      ∃ pattern ∈ patterns, kindMismatch language expected pattern = true := by
  induction patterns with
  | nil => simp [kindMismatchList]
  | cons pattern patterns rest =>
      simp only [kindMismatchList, Bool.or_eq_true, rest, List.mem_cons, exists_eq_or_imp]

/-- Each argument read at some sort. -/
theorem rekindArguments_spec (language : LanguageDef.Source) :
    ∀ (parameters : List TermParam) (arguments : List Pattern),
      List.Forall₂ (fun argument read => ∃ expected, read = rekind language expected argument) arguments
        (rekindArguments language parameters arguments)
  | _, [] => by rw [rekindArguments]; exact .nil
  | parameters, argument :: arguments => by
      rw [rekindArguments]
      exact .cons ⟨_, rfl⟩ (rekindArguments_spec language parameters.tail arguments)

/-- **A literal re-read stays at its kind**: the kind `collectionSort?` reads a literal at is the one it reads a
literal of that kind at. -/
theorem collectionSort?_actual {language : LanguageDef.Source} {kind actual : CollType} {expected element : TypeExpr}
    (read : collectionSort? language kind expected = some (actual, element)) :
    collectionSort? language actual expected = some (actual, element) := by
  cases expected with
  | collection written writtenElement =>
      simp only [collectionSort?] at read ⊢
      exact read
  | base category =>
      simp only [collectionSort?, Option.map_eq_some_iff, Prod.mk.injEq] at read
      obtain ⟨found, inside, rfl, rfl⟩ := read
      simp only [collectionSort?, inside, Option.map_some]
  | arrow _ _ => cases read
  | multiBinder _ => cases read

/-- Reading the kinds is read from the grammar alone. -/
theorem collectionSort?_congr {first second : LanguageDef.Source} (same : first.terms = second.terms) :
    collectionSort? first = collectionSort? second := by
  funext kind expected
  cases expected <;> try rfl
  simp only [collectionSort?]
  rw [same]

mutual
  /-- **Reading the kinds reads the grammar only.** -/
  theorem rekind_congr {first second : LanguageDef.Source} (same : first.terms = second.terms) :
      ∀ (expected : Option TypeExpr) (pattern : Pattern),
        rekind first expected pattern = rekind second expected pattern
    | _, .bvar _ => rfl
    | _, .fvar _ => rfl
    | _, .apply label arguments => by
        rw [rekind, rekind, paramsOf_congr same, rekindArguments_congr same]
    | expected, .lambda _ body => by rw [rekind, rekind, rekind_congr same _ body]
    | expected, .multiLambda _ _ body => by rw [rekind, rekind, rekind_congr same _ body]
    | expected, .subst body replacement => by
        rw [rekind, rekind, rekind_congr same _ body, rekind_congr same _ replacement]
    | expected, .collection kind elements rest => by
        rw [rekind, rekind, collectionSort?_congr same]
        cases expected.bind (collectionSort? second kind) with
        | none => dsimp only; rw [rekindList_congr same]
        | some pair => obtain ⟨actual, element⟩ := pair; dsimp only; rw [rekindList_congr same]

  theorem rekindArguments_congr {first second : LanguageDef.Source} (same : first.terms = second.terms) :
      ∀ (parameters : List TermParam) (arguments : List Pattern),
        rekindArguments first parameters arguments = rekindArguments second parameters arguments
    | _, [] => by rw [rekindArguments, rekindArguments]
    | parameters, argument :: arguments => by
        rw [rekindArguments, rekindArguments, rekind_congr same _ argument,
          rekindArguments_congr same parameters.tail]

  theorem rekindList_congr {first second : LanguageDef.Source} (same : first.terms = second.terms) :
      ∀ (expected : Option TypeExpr) (patterns : List Pattern),
        rekindList first expected patterns = rekindList second expected patterns
    | _, [] => rfl
    | expected, pattern :: patterns => by
        rw [rekindList, rekindList, rekind_congr same _ pattern, rekindList_congr same _ patterns]
end

theorem rekindPremise_congr {first second : LanguageDef.Source} (same : first.terms = second.terms) :
    ∀ premise : Premise, rekindPremise first premise = rekindPremise second premise
  | .freshness _ => by simp only [rekindPremise, rekind_congr same]
  | .congruence _ _ => by simp only [rekindPremise, rekind_congr same]
  | .scopedStep _ => by simp only [rekindPremise, rekind_congr same]
  | .relationQuery _ _ => by simp only [rekindPremise, rekindList_congr same]
  | .forAll _ _ body => by simp only [rekindPremise, rekindPremise_congr same body]

theorem rekindRule_congr {first second : LanguageDef.Source} (same : first.terms = second.terms) :
    rekindRule first = rekindRule second := by
  funext rule
  simp only [rekindRule, rekind_congr same, funext (rekindPremise_congr same)]

theorem rekindEquation_congr {first second : LanguageDef.Source} (same : first.terms = second.terms) :
    rekindEquation first = rekindEquation second := by
  funext equation
  simp only [rekindEquation, rekind_congr same, funext (rekindPremise_congr same)]

/-- A literal read at a kind was a literal, with its rest. -/
theorem rekind_eq_collection {language : LanguageDef.Source} {expected : Option TypeExpr} {pattern : Pattern}
    {kind : CollType} {elements : List Pattern} {rest : Option String}
    (read : rekind language expected pattern = .collection kind elements rest) :
    ∃ written writtenElements, pattern = .collection written writtenElements rest := by
  match pattern, read with
  | .collection written writtenElements writtenRest, read =>
      rw [rekind] at read
      split at read <;>
        · simp only [Pattern.collection.injEq] at read
          exact ⟨written, writtenElements, by rw [read.2.2]⟩
  | .bvar _, read => cases read
  | .fvar _, read => cases read
  | .apply _ _, read => cases read
  | .lambda _ _, read => cases read
  | .multiLambda _ _ _, read => cases read
  | .subst _ _, read => cases read

/-! ## Idempotence -/

mutual
  /-- **Reading the kinds is idempotent.** -/
  theorem rekind_rekind (language : LanguageDef.Source) :
      ∀ (expected : Option TypeExpr) (pattern : Pattern),
        rekind language expected (rekind language expected pattern) = rekind language expected pattern
    | _, .bvar _ => rfl
    | _, .fvar _ => rfl
    | _, .apply label arguments => by
        rw [rekind, rekind, rekindArguments_rekindArguments]
    | expected, .lambda _ body => by rw [rekind, rekind, rekind_rekind language _ body]
    | expected, .multiLambda _ _ body => by rw [rekind, rekind, rekind_rekind language _ body]
    | expected, .subst body replacement => by
        rw [rekind, rekind, rekind_rekind language _ body, rekind_rekind language _ replacement]
    | expected, .collection kind elements rest => by
        rw [rekind]
        cases read : expected.bind (collectionSort? language kind) with
        | some pair =>
            obtain ⟨actual, element⟩ := pair
            have again : expected.bind (collectionSort? language actual) = some (actual, element) := by
              cases expected with
              | none => cases read
              | some expected => exact collectionSort?_actual read
            simp only
            rw [rekind, again]
            simp only
            rw [rekindList_rekindList]
        | none =>
            simp only
            rw [rekind, read]
            simp only
            rw [rekindList_rekindList]

  theorem rekindArguments_rekindArguments (language : LanguageDef.Source) :
      ∀ (parameters : List TermParam) (arguments : List Pattern),
        rekindArguments language parameters (rekindArguments language parameters arguments) =
          rekindArguments language parameters arguments
    | _, [] => by rw [rekindArguments, rekindArguments]
    | parameters, argument :: arguments => by
        rw [rekindArguments, rekindArguments, rekind_rekind language _ argument,
          rekindArguments_rekindArguments language parameters.tail]

  theorem rekindList_rekindList (language : LanguageDef.Source) :
      ∀ (expected : Option TypeExpr) (patterns : List Pattern),
        rekindList language expected (rekindList language expected patterns) = rekindList language expected patterns
    | _, [] => rfl
    | expected, pattern :: patterns => by
        rw [rekindList, rekindList, rekind_rekind language _ pattern, rekindList_rekindList language _ patterns]
end

theorem rekindPremise_rekindPremise (language : LanguageDef.Source) :
    ∀ premise : Premise, rekindPremise language (rekindPremise language premise) = rekindPremise language premise
  | .freshness _ => by simp only [rekindPremise, rekind_rekind]
  | .congruence _ _ => by simp only [rekindPremise, rekind_rekind]
  | .scopedStep _ => by simp only [rekindPremise, rekind_rekind]
  | .relationQuery _ _ => by simp only [rekindPremise, rekindList_rekindList]
  | .forAll _ _ body => by simp only [rekindPremise, rekindPremise_rekindPremise language body]

theorem rekindRule_rekindRule (language : LanguageDef.Source) (rule : RewriteRule) :
    rekindRule language (rekindRule language rule) = rekindRule language rule := by
  simp only [rekindRule, rekind_rekind, List.map_map]
  congr 1
  exact List.map_congr_left fun premise _ => rekindPremise_rekindPremise language premise

theorem rekindEquation_rekindEquation (language : LanguageDef.Source) (equation : Equation) :
    rekindEquation language (rekindEquation language equation) = rekindEquation language equation := by
  simp only [rekindEquation, rekind_rekind, List.map_map]
  congr 1
  exact List.map_congr_left fun premise _ => rekindPremise_rekindPremise language premise

/-- A language whose rules and equations reading the kinds changes none of is its own reading. -/
theorem rekindLanguage_eq_self {language : LanguageDef.Source}
    (rules : language.rewrites.map (rekindRule language) = language.rewrites)
    (equations : language.equations.map (rekindEquation language) = language.equations) :
    rekindLanguage language = language := by
  simp only [rekindLanguage, rules, equations]

/-- **Reading the kinds of a language is idempotent.** -/
theorem rekindLanguage_rekindLanguage (language : LanguageDef.Source) :
    rekindLanguage (rekindLanguage language) = rekindLanguage language := by
  have same : (rekindLanguage language).terms = language.terms := rfl
  apply rekindLanguage_eq_self
  · rw [rekindRule_congr same]
    simp only [rekindLanguage, List.map_map]
    exact List.map_congr_left fun rule _ => rekindRule_rekindRule language rule
  · rw [rekindEquation_congr same]
    simp only [rekindLanguage, List.map_map]
    exact List.map_congr_left fun equation _ => rekindEquation_rekindEquation language equation

/-! ## Reading changes only literals at another kind -/

mutual
  /-- **Reading the kinds changes nothing that has no literal at another kind.** -/
  theorem rekind_of_kindMismatch_eq_false (language : LanguageDef.Source) :
      ∀ {expected : Option TypeExpr} {pattern : Pattern},
        kindMismatch language expected pattern = false → rekind language expected pattern = pattern
    | _, .bvar _, _ => rfl
    | _, .fvar _, _ => rfl
    | _, .apply label arguments, fits => by
        rw [kindMismatch] at fits
        rw [rekind, rekindArguments_of_kindMismatchArguments_eq_false language fits]
    | _, .lambda _ body, fits => by
        rw [kindMismatch] at fits
        rw [rekind, rekind_of_kindMismatch_eq_false language fits]
    | _, .multiLambda _ _ body, fits => by
        rw [kindMismatch] at fits
        rw [rekind, rekind_of_kindMismatch_eq_false language fits]
    | _, .subst body replacement, fits => by
        rw [kindMismatch, Bool.or_eq_false_iff] at fits
        rw [rekind, rekind_of_kindMismatch_eq_false language fits.1, rekind_of_kindMismatch_eq_false language fits.2]
    | expected, .collection kind elements rest, fits => by
        rw [kindMismatch] at fits
        rw [rekind]
        cases read : expected.bind (collectionSort? language kind) with
        | some pair =>
            obtain ⟨actual, element⟩ := pair
            rw [read] at fits
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at fits
            simp only [fits.1, rekindList_of_kindMismatchList_eq_false language fits.2]
        | none =>
            rw [read] at fits
            simp only [rekindList_of_kindMismatchList_eq_false language fits]

  theorem rekindArguments_of_kindMismatchArguments_eq_false (language : LanguageDef.Source) :
      ∀ {parameters : List TermParam} {arguments : List Pattern},
        kindMismatchArguments language parameters arguments = false →
          rekindArguments language parameters arguments = arguments
    | _, [], _ => by rw [rekindArguments]
    | _, _ :: _, fits => by
        rw [kindMismatchArguments, Bool.or_eq_false_iff] at fits
        rw [rekindArguments, rekind_of_kindMismatch_eq_false language fits.1,
          rekindArguments_of_kindMismatchArguments_eq_false language fits.2]

  theorem rekindList_of_kindMismatchList_eq_false (language : LanguageDef.Source) :
      ∀ {expected : Option TypeExpr} {patterns : List Pattern},
        kindMismatchList language expected patterns = false → rekindList language expected patterns = patterns
    | _, [], _ => rfl
    | _, _ :: _, fits => by
        rw [kindMismatchList, Bool.or_eq_false_iff] at fits
        rw [rekindList, rekind_of_kindMismatch_eq_false language fits.1,
          rekindList_of_kindMismatchList_eq_false language fits.2]
end

/-! ## Typed patterns have no literal at another kind -/

section Typed

theorem paramsOf_of_mem {language : LanguageDef.Source} (valid : language.validate = []) {rule : GrammarRule}
    (member : rule ∈ language.terms) :
    paramsOf language rule.label = rule.params := by
  have found := constructorRule?_eq valid member
  simp only [constructorRule?] at found
  simp only [paramsOf, found, Option.map_some, Option.getD_some]

/-- The sort of a binder's body at a sort the binder fits. -/
theorem bodySort?_fits {expected : Option TypeExpr} {domain codomain : TypeExpr}
    (fits : expected = none ∨ expected = some (.arrow domain codomain)) :
    bodySort? expected = none ∨ bodySort? expected = some codomain := by
  rcases fits with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

mutual
  /-- **A typed schema has no literal at another kind**, read at no sort or at its own. -/
  theorem scopedHasType_kindMismatch {language : LanguageDef.Source} (valid : language.validate = [])
      (choice : CollectionChoiceDeterministic language) {metaContext : MetaContext} {bound : List TypeExpr}
      {pattern : Pattern}
      {type : TypeExpr} (typed : ScopedHasType language metaContext bound pattern type)
      {expected : Option TypeExpr} (fits : expected = none ∨ expected = some type) :
      kindMismatch language expected pattern = false := by
    cases typed with
    | bvar _ => rw [kindMismatch]
    | fvar _ => rw [kindMismatch]
    | @constructor _ rule arguments member _ argumentsTyped =>
        rw [kindMismatch, paramsOf_of_mem valid member]
        exact scopedArgumentsHaveTypes_kindMismatch valid choice argumentsTyped
    | lambda body =>
        rw [kindMismatch]
        exact scopedHasType_kindMismatch valid choice body (bodySort?_fits fits)
    | multiLambda body =>
        rw [kindMismatch]
        exact scopedHasType_kindMismatch valid choice body (bodySort?_fits fits)
    | subst body replacement =>
        rw [kindMismatch, scopedHasType_kindMismatch valid choice body fits,
          scopedHasType_kindMismatch valid choice replacement (.inl rfl),
          Bool.or_self]
    | @collection _ kind elements _ elementType elementsTyped _ =>
        rw [kindMismatch]
        rcases fits with rfl | rfl
        · exact scopedElementsHaveType_kindMismatch valid choice elementsTyped (.inl rfl)
        · simp only [Option.bind_some, collectionSort?_collection, bne_self_eq_false, Bool.false_or]
          exact scopedElementsHaveType_kindMismatch valid choice elementsTyped (.inr rfl)
    | @collectionConstructor _ rule _ kind elements _ elementType member shape elementsTyped _ =>
        rw [kindMismatch]
        rcases fits with rfl | rfl
        · exact scopedElementsHaveType_kindMismatch valid choice elementsTyped (.inl rfl)
        · simp only [Option.bind_some, collectionSort?_eq choice member shape, bne_self_eq_false, Bool.false_or]
          exact scopedElementsHaveType_kindMismatch valid choice elementsTyped (.inr rfl)
  termination_by sizeOf pattern

  theorem scopedArgumentsHaveTypes_kindMismatch {language : LanguageDef.Source} (valid : language.validate = [])
      (choice : CollectionChoiceDeterministic language) {metaContext : MetaContext} {bound : List TypeExpr}
      {arguments : List Pattern} {parameters : List TermParam}
      (typed : ScopedArgumentsHaveTypes language metaContext bound arguments parameters) :
      kindMismatchArguments language parameters arguments = false := by
    cases typed with
    | nil => rw [kindMismatchArguments]
    | cons _ expected head tail =>
        rw [kindMismatchArguments, List.head?_cons, Option.bind_some, expected,
          scopedHasType_kindMismatch valid choice head (.inr rfl), List.tail_cons,
          scopedArgumentsHaveTypes_kindMismatch valid choice tail,
          Bool.or_self]
  termination_by sizeOf arguments

  theorem scopedElementsHaveType_kindMismatch {language : LanguageDef.Source} (valid : language.validate = [])
      (choice : CollectionChoiceDeterministic language) {metaContext : MetaContext} {bound : List TypeExpr}
      {elements : List Pattern} {type : TypeExpr}
      (typed : ScopedElementsHaveType language metaContext bound elements type)
      {expected : Option TypeExpr} (fits : expected = none ∨ expected = some type) :
      kindMismatchList language expected elements = false := by
    cases typed with
    | nil => rw [kindMismatchList]
    | cons head tail =>
        rw [kindMismatchList, scopedHasType_kindMismatch valid choice head fits,
          scopedElementsHaveType_kindMismatch valid choice tail fits,
          Bool.or_self]
  termination_by sizeOf elements
end

mutual
  /-- **An object term has no literal at another kind**, read at no sort or at its own. -/
  theorem hasType_kindMismatch {language : LanguageDef.Source} (valid : language.validate = [])
      (choice : CollectionChoiceDeterministic language) {free : FreeTypeContext} {bound : List TypeExpr}
      {pattern : Pattern}
      {type : TypeExpr} (typed : HasType language free bound pattern type)
      {expected : Option TypeExpr} (fits : expected = none ∨ expected = some type) :
      kindMismatch language expected pattern = false := by
    cases typed with
    | bvar _ => rw [kindMismatch]
    | fvar _ => rw [kindMismatch]
    | @constructor _ rule arguments member _ argumentsTyped =>
        rw [kindMismatch, paramsOf_of_mem valid member]
        exact argumentsHaveTypes_kindMismatch valid choice argumentsTyped
    | lambda body =>
        rw [kindMismatch]
        exact hasType_kindMismatch valid choice body (bodySort?_fits fits)
    | multiLambda body =>
        rw [kindMismatch]
        exact hasType_kindMismatch valid choice body (bodySort?_fits fits)
    | subst body replacement =>
        rw [kindMismatch, hasType_kindMismatch valid choice body fits,
          hasType_kindMismatch valid choice replacement (.inl rfl), Bool.or_self]
    | @collection _ kind elements _ elementType elementsTyped =>
        rw [kindMismatch]
        rcases fits with rfl | rfl
        · exact elementsHaveType_kindMismatch valid choice elementsTyped (.inl rfl)
        · simp only [Option.bind_some, collectionSort?_collection, bne_self_eq_false, Bool.false_or]
          exact elementsHaveType_kindMismatch valid choice elementsTyped (.inr rfl)
    | @collectionConstructor _ rule _ kind elements _ elementType member shape elementsTyped =>
        rw [kindMismatch]
        rcases fits with rfl | rfl
        · exact elementsHaveType_kindMismatch valid choice elementsTyped (.inl rfl)
        · simp only [Option.bind_some, collectionSort?_eq choice member shape, bne_self_eq_false, Bool.false_or]
          exact elementsHaveType_kindMismatch valid choice elementsTyped (.inr rfl)
  termination_by sizeOf pattern

  theorem argumentsHaveTypes_kindMismatch {language : LanguageDef.Source} (valid : language.validate = [])
      (choice : CollectionChoiceDeterministic language) {free : FreeTypeContext} {bound : List TypeExpr}
      {arguments : List Pattern} {parameters : List TermParam}
      (typed : ArgumentsHaveTypes language free bound arguments parameters) :
      kindMismatchArguments language parameters arguments = false := by
    cases typed with
    | nil => rw [kindMismatchArguments]
    | cons _ expected head tail =>
        rw [kindMismatchArguments, List.head?_cons, Option.bind_some, expected,
          hasType_kindMismatch valid choice head (.inr rfl),
          List.tail_cons, argumentsHaveTypes_kindMismatch valid choice tail, Bool.or_self]
  termination_by sizeOf arguments

  theorem elementsHaveType_kindMismatch {language : LanguageDef.Source} (valid : language.validate = [])
      (choice : CollectionChoiceDeterministic language) {free : FreeTypeContext} {bound : List TypeExpr}
      {elements : List Pattern} {type : TypeExpr} (typed : ElementsHaveType language free bound elements type)
      {expected : Option TypeExpr} (fits : expected = none ∨ expected = some type) :
      kindMismatchList language expected elements = false := by
    cases typed with
    | nil => rw [kindMismatchList]
    | cons head tail =>
        rw [kindMismatchList, hasType_kindMismatch valid choice head fits,
          elementsHaveType_kindMismatch valid choice tail fits, Bool.or_self]
  termination_by sizeOf elements
end

/-- **Reading the kinds changes no typed schema.** -/
theorem rekind_of_scopedHasType {language : LanguageDef.Source} (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language) {metaContext : MetaContext} {bound : List TypeExpr}
    {pattern : Pattern} {type : TypeExpr} (typed : ScopedHasType language metaContext bound pattern type)
    {expected : Option TypeExpr} (fits : expected = none ∨ expected = some type) :
    rekind language expected pattern = pattern :=
  rekind_of_kindMismatch_eq_false language (scopedHasType_kindMismatch valid choice typed fits)

/-- **A rule a side of which has a literal at another kind has no typing.** -/
theorem not_ruleTyping_of_kindMismatch {language : LanguageDef.Source} (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language) {rule : RewriteRule} {scope : BinderScope} {type : TypeExpr}
    (mismatched : kindMismatch language none rule.left = true ∨ kindMismatch language none rule.right = true) :
    ¬ RuleTyping language rule scope type := by
  intro typed
  rcases mismatched with left | right
  · rw [scopedHasType_kindMismatch valid choice typed.left (.inl rfl)] at left
    cases left
  · rw [scopedHasType_kindMismatch valid choice typed.right (.inl rfl)] at right
    cases right

/-- **An equation a side of which has a literal at another kind has no typing.** -/
theorem not_equationTyping_of_kindMismatch {language : LanguageDef.Source} (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language) {equation : Equation} {scope : BinderScope} {type : TypeExpr}
    (mismatched : kindMismatch language none equation.left = true ∨
      kindMismatch language none equation.right = true) :
    ¬ EquationTyping language equation scope type := by
  intro typed
  rcases mismatched with left | right
  · rw [scopedHasType_kindMismatch valid choice typed.left (.inl rfl)] at left
    cases left
  · rw [scopedHasType_kindMismatch valid choice typed.right (.inl rfl)] at right
    cases right

end Typed

/-! ## Matching reflects literals at another kind -/

mutual
  /-- **Matching reflects literals at another kind**: a term that a pattern with one matches has one too, at the
  same position. -/
  theorem matchRel_kindMismatch {language : LanguageDef.Source} {expected : Option TypeExpr} {pattern term : Pattern}
      {bindings : Bindings} (matched : MatchRel pattern term bindings)
      (mismatched : kindMismatch language expected pattern = true) : kindMismatch language expected term = true := by
    cases matched with
    | fvar => rw [kindMismatch] at mismatched; cases mismatched
    | bvar => exact mismatched
    | apply arguments _ =>
        rw [kindMismatch] at mismatched ⊢
        exact matchArgsRel_kindMismatchArguments arguments mismatched
    | lambda body =>
        rw [kindMismatch] at mismatched ⊢
        exact matchRel_kindMismatch body mismatched
    | multiLambda body =>
        rw [kindMismatch] at mismatched ⊢
        exact matchRel_kindMismatch body mismatched
    | collection _ elements =>
        rw [kindMismatch] at mismatched ⊢
        split at mismatched
        · rename_i actual element read
          simp only [Bool.or_eq_true] at mismatched ⊢
          exact mismatched.imp id (matchBagRel_kindMismatchList elements)
        · rename_i read
          exact matchBagRel_kindMismatchList elements mismatched
    | vector elements =>
        rw [kindMismatch] at mismatched ⊢
        split at mismatched
        · rename_i actual element read
          simp only [Bool.or_eq_true] at mismatched ⊢
          exact mismatched.imp id (matchArgsRel_kindMismatchList elements)
        · rename_i read
          exact matchArgsRel_kindMismatchList elements mismatched
    | vectorRest elements _ =>
        rw [kindMismatch] at mismatched ⊢
        have taken : ∀ {expected : Option TypeExpr} {patterns terms : List Pattern},
            kindMismatchList language expected (terms.take patterns.length) = true →
              kindMismatchList language expected terms = true := fun inside => by
          obtain ⟨term, member, found⟩ := (kindMismatchList_eq_true_iff language _ _).mp inside
          exact (kindMismatchList_eq_true_iff language _ _).mpr ⟨term, List.mem_of_mem_take member, found⟩
        split at mismatched
        · rename_i actual element read
          simp only [Bool.or_eq_true] at mismatched ⊢
          exact mismatched.imp id fun inside => taken (matchArgsRel_kindMismatchList elements inside)
        · rename_i read
          exact taken (matchArgsRel_kindMismatchList elements mismatched)
    | subst body replacement _ =>
        rw [kindMismatch, Bool.or_eq_true] at mismatched ⊢
        exact mismatched.imp (matchRel_kindMismatch body) (matchRel_kindMismatch replacement)
  termination_by sizeOf pattern

  theorem matchArgsRel_kindMismatchArguments {language : LanguageDef.Source} {parameters : List TermParam}
      {patterns terms : List Pattern} {bindings : Bindings} (matched : MatchArgsRel patterns terms bindings)
      (mismatched : kindMismatchArguments language parameters patterns = true) :
      kindMismatchArguments language parameters terms = true := by
    cases matched with
    | nil => rw [kindMismatchArguments] at mismatched; cases mismatched
    | cons head tail _ =>
        rw [kindMismatchArguments, Bool.or_eq_true] at mismatched ⊢
        exact mismatched.imp (matchRel_kindMismatch head) (matchArgsRel_kindMismatchArguments tail)
  termination_by sizeOf patterns

  theorem matchArgsRel_kindMismatchList {language : LanguageDef.Source} {expected : Option TypeExpr}
      {patterns terms : List Pattern} {bindings : Bindings} (matched : MatchArgsRel patterns terms bindings)
      (mismatched : kindMismatchList language expected patterns = true) :
      kindMismatchList language expected terms = true := by
    cases matched with
    | nil => rw [kindMismatchList] at mismatched; cases mismatched
    | cons head tail _ =>
        rw [kindMismatchList, Bool.or_eq_true] at mismatched ⊢
        exact mismatched.imp (matchRel_kindMismatch head) (matchArgsRel_kindMismatchList tail)
  termination_by sizeOf patterns

  theorem matchBagRel_kindMismatchList {language : LanguageDef.Source} {expected : Option TypeExpr}
      {patterns : List Pattern} {rest : Option String} {kind : CollType} {terms : List Pattern}
      {bindings : Bindings} (matched : MatchBagRel patterns rest kind terms bindings)
      (mismatched : kindMismatchList language expected patterns = true) :
      kindMismatchList language expected terms = true := by
    cases matched with
    | nilNoRest => rw [kindMismatchList] at mismatched; cases mismatched
    | nilRest => rw [kindMismatchList] at mismatched; cases mismatched
    | cons index below head tail _ =>
        rw [kindMismatchList, Bool.or_eq_true] at mismatched
        apply (kindMismatchList_eq_true_iff language expected _).mpr
        rcases mismatched with first | later
        · exact ⟨_, List.getElem_mem below, matchRel_kindMismatch head first⟩
        · obtain ⟨term, member, inner⟩ :=
            (kindMismatchList_eq_true_iff language expected _).mp (matchBagRel_kindMismatchList tail later)
          exact ⟨term, List.mem_of_mem_eraseIdx member, inner⟩
  termination_by sizeOf patterns
end

/-- **A pattern with a literal at another kind matches no object term.** -/
theorem matchPattern_eq_nil_of_kindMismatch {language : LanguageDef.Source} (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language) {pattern term : Pattern} {free : FreeTypeContext}
    {bound : List TypeExpr} {type : TypeExpr} (mismatched : kindMismatch language none pattern = true)
    (object : HasType language free bound term type) :
    matchPattern pattern term = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro bindings member
  have reflected := matchRel_kindMismatch (matchPattern_sound member) mismatched
  rw [hasType_kindMismatch valid choice object (.inl rfl)] at reflected
  cases reflected

/-- **A rule whose left side has a literal at another kind never fires** from an object term. -/
theorem applyRuleUsing_eq_nil_of_kindMismatch {language : LanguageDef.Source} (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language) {base : BasePremiseEvaluator}
    {recursiveStep : Pattern → List Pattern} {rule : RewriteRule} {term : Pattern} {free : FreeTypeContext}
    {bound : List TypeExpr} {type : TypeExpr} (mismatched : kindMismatch language none rule.left = true)
    (object : HasType language free bound term type) :
    applyRuleUsing base language recursiveStep rule term = [] := by
  simp only [applyRuleUsing, Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical.matchPatternForRule_eq_syntactic,
    matchPattern_eq_nil_of_kindMismatch valid choice mismatched object, List.flatMap_nil]

/-! ## Reading the kinds keeps the other representations -/

theorem map_eq_self_of_forall {α : Type} {f : α → α} :
    ∀ {items : List α}, (∀ item ∈ items, f item = item) → items.map f = items
  | [], _ => rfl
  | item :: items, fixed => by
      rw [List.map_cons, fixed item List.mem_cons_self,
        map_eq_self_of_forall fun other member => fixed other (List.mem_cons_of_mem _ member)]

theorem forall_of_map_eq_self {α : Type} {f : α → α} : ∀ {items : List α}, items.map f = items →
    ∀ item ∈ items, f item = item
  | [], _, _, member => absurd member List.not_mem_nil
  | item :: items, fixed, other, member => by
      rw [List.map_cons, List.cons.injEq] at fixed
      rcases List.mem_cons.mp member with rfl | later
      · exact fixed.1
      · exact forall_of_map_eq_self fixed.2 other later

theorem exists_of_forall₂_mem {α β : Type} {relation : α → β → Prop} :
    ∀ {left : List α} {right : List β}, List.Forall₂ relation left right → ∀ {item}, item ∈ right →
      ∃ written ∈ left, relation written item
  | _, _, .nil, _, member => absurd member List.not_mem_nil
  | _, _, .cons head tail, _, member => by
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨_, List.mem_cons_self, head⟩
      · obtain ⟨written, writtenMember, related⟩ := exists_of_forall₂_mem tail later
        exact ⟨written, List.mem_cons_of_mem _ writtenMember, related⟩

/-- **Reading the kinds keeps a pattern in the representation of its terms.** -/
theorem unwrap_rekind (language : LanguageDef.Source) (bare : List (String × CollType)) (pattern : Pattern) :
    ∀ expected : Option TypeExpr, unwrap bare pattern = pattern →
      unwrap bare (rekind language expected pattern) = rekind language expected pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intros; rfl
  | hfvar _ => intros; rfl
  | happly label arguments ih =>
      intro expected fixed
      have notCollection : ∀ declared kind elements rest, bare.lookup label = some declared →
          arguments.map (unwrap bare) ≠ [.collection kind elements rest] := by
        intro declared kind elements rest found shape
        rw [unwrap_apply_collection found shape] at fixed
        cases fixed
      rw [unwrap_apply_of_not_collection notCollection, Pattern.apply.injEq] at fixed
      have argumentsFixed : ∀ argument ∈ arguments, unwrap bare argument = argument :=
        forall_of_map_eq_self fixed.2
      have spec := rekindArguments_spec language (paramsOf language label) arguments
      have readFixed : (rekindArguments language (paramsOf language label) arguments).map (unwrap bare) =
          rekindArguments language (paramsOf language label) arguments := by
        apply map_eq_self_of_forall
        intro read member
        obtain ⟨argument, argumentMember, expected, rfl⟩ := exists_of_forall₂_mem spec member
        exact ih argument argumentMember expected (argumentsFixed argument argumentMember)
      rw [rekind, unwrap_apply_of_not_collection, readFixed]
      intro declared kind elements rest found shape
      rw [readFixed] at shape
      rw [shape] at spec
      match arguments, spec with
      | [single], .cons ⟨expected, read⟩ .nil =>
          obtain ⟨written, writtenElements, rfl⟩ := rekind_eq_collection read.symm
          exact notCollection declared written writtenElements rest found
            (by rw [List.map_singleton, argumentsFixed _ List.mem_cons_self])
  | hlambda binder body ih =>
      intro expected fixed
      rw [unwrap, Pattern.lambda.injEq] at fixed
      rw [rekind, unwrap, ih _ fixed.2]
  | hmultiLambda arity binders body ih =>
      intro expected fixed
      rw [unwrap, Pattern.multiLambda.injEq] at fixed
      rw [rekind, unwrap, ih _ fixed.2.2]
  | hsubst body replacement ihBody ihReplacement =>
      intro expected fixed
      rw [unwrap, Pattern.subst.injEq] at fixed
      rw [rekind, unwrap, ihBody _ fixed.1, ihReplacement _ fixed.2]
  | hcollection kind elements rest ih =>
      intro expected fixed
      rw [unwrap, unwrapList_eq_map, Pattern.collection.injEq] at fixed
      have elementsFixed : ∀ element ∈ elements, unwrap bare element = element :=
        forall_of_map_eq_self fixed.2.1
      have readFixed : ∀ read : Option TypeExpr,
          (elements.map (rekind language read)).map (unwrap bare) = elements.map (rekind language read) := by
        intro read
        apply map_eq_self_of_forall
        intro pattern member
        obtain ⟨element, elementMember, rfl⟩ := List.mem_map.mp member
        exact ih element elementMember read (elementsFixed element elementMember)
      rw [rekind]
      split <;> simp only [unwrap, unwrapList_eq_map, rekindList_eq_map, readFixed]

/-- A pattern whose kinds are read applies the same functions: its applications denote substitutions exactly when
the pattern's do. -/
theorem applicationSubst?_rekind (language : LanguageDef.Source) :
    ∀ {expected : Option TypeExpr} {function : Pattern} {read : Pattern} (written : Pattern),
      (applicationSubst? (rekind language expected function) read).isSome = true →
        ∃ result, applicationSubst? function written = some result
  | _, .lambda _ body, _, written, _ => ⟨.subst body written, rfl⟩
  | expected, .subst function replacement, read, written, applies => by
      rw [rekind] at applies
      simp only [applicationSubst?, Option.isSome_map] at applies
      obtain ⟨result, found⟩ := applicationSubst?_rekind language
        (Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars 0 1 written) applies
      exact ⟨.subst result replacement, by simp [applicationSubst?, found]⟩
  | _, .bvar _, _, _, applies => by rw [rekind] at applies; cases applies
  | _, .fvar _, _, _, applies => by rw [rekind] at applies; cases applies
  | _, .apply _ _, _, _, applies => by rw [rekind] at applies; cases applies
  | _, .multiLambda 0 _ _, _, _, applies => by rw [rekind] at applies; simp [applicationSubst?] at applies
  | _, .multiLambda 1 _ body, _, written, _ => ⟨.subst body written, rfl⟩
  | _, .multiLambda (_ + 2) binders body, _, written, _ => ⟨.subst (.multiLambda _ (binders.drop 1) body) written, rfl⟩
  | expected, .collection kind _ _, _, _, applies => by
      rw [rekind] at applies
      split at applies <;> cases applies

/-- **Reading the kinds keeps the applications of a pattern explicit substitutions.** -/
theorem explicitSubst_rekind (language : LanguageDef.Source) (pattern : Pattern) :
    ∀ expected : Option TypeExpr, explicitSubst pattern = pattern →
      explicitSubst (rekind language expected pattern) = rekind language expected pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intros; rfl
  | hfvar _ => intros; rfl
  | happly label arguments ih =>
      intro expected fixed
      rw [explicitSubst, explicitSubstList_eq_map] at fixed
      obtain ⟨argumentsFixed, node⟩ : arguments.map explicitSubst = arguments ∧
          applicationOf label arguments = .apply label arguments := by
        rcases applicationOf_eq_or label (arguments.map explicitSubst) with node |
          ⟨_, _, result, _, _, inside, lowered⟩
        · rw [node, Pattern.apply.injEq] at fixed
          rw [fixed.2] at node
          exact ⟨fixed.2, node⟩
        · obtain ⟨_, _, rfl⟩ := applicationSubst?_eq_subst inside
          rw [lowered] at fixed
          cases fixed
      have spec := rekindArguments_spec language (paramsOf language label) arguments
      have readFixed : (rekindArguments language (paramsOf language label) arguments).map explicitSubst =
          rekindArguments language (paramsOf language label) arguments := by
        apply map_eq_self_of_forall
        intro read member
        obtain ⟨argument, argumentMember, expected, rfl⟩ := exists_of_forall₂_mem spec member
        exact ih argument argumentMember expected (forall_of_map_eq_self argumentsFixed argument argumentMember)
      rw [rekind, explicitSubst, explicitSubstList_eq_map, readFixed]
      rcases applicationOf_eq_or label (rekindArguments language (paramsOf language label) arguments) with
        readNode | ⟨function, argument, result, shape, rfl, inside, -⟩
      · exact readNode
      · exfalso
        rw [shape] at spec
        match arguments, spec with
        | [first, second], .cons ⟨_, rfl⟩ (.cons ⟨_, rfl⟩ .nil) =>
            obtain ⟨written, found⟩ := applicationSubst?_rekind language second (by rw [inside]; rfl)
            rw [applicationOf_evalHead, found, Option.getD_some] at node
            obtain ⟨_, _, rfl⟩ := applicationSubst?_eq_subst found
            cases node
  | hlambda binder body ih =>
      intro expected fixed
      rw [explicitSubst, Pattern.lambda.injEq] at fixed
      rw [rekind, explicitSubst, ih _ fixed.2]
  | hmultiLambda arity binders body ih =>
      intro expected fixed
      rw [explicitSubst, Pattern.multiLambda.injEq] at fixed
      rw [rekind, explicitSubst, ih _ fixed.2.2]
  | hsubst body replacement ihBody ihReplacement =>
      intro expected fixed
      rw [explicitSubst, Pattern.subst.injEq] at fixed
      rw [rekind, explicitSubst, ihBody _ fixed.1, ihReplacement _ fixed.2]
  | hcollection kind elements rest ih =>
      intro expected fixed
      rw [explicitSubst, explicitSubstList_eq_map, Pattern.collection.injEq] at fixed
      have readFixed : ∀ read : Option TypeExpr,
          (elements.map (rekind language read)).map explicitSubst = elements.map (rekind language read) := by
        intro read
        apply map_eq_self_of_forall
        intro pattern member
        obtain ⟨element, elementMember, rfl⟩ := List.mem_map.mp member
        exact ih element elementMember read (forall_of_map_eq_self fixed.2.1 element elementMember)
      rw [rekind]
      split <;> simp only [explicitSubst, explicitSubstList_eq_map, rekindList_eq_map, readFixed]

/-! ## Languages -/

theorem unwrapPremise_rekindPremise (language : LanguageDef.Source) (bare : List (String × CollType)) :
    ∀ premise : Premise, unwrapPremise bare premise = premise →
      unwrapPremise bare (rekindPremise language premise) = rekindPremise language premise
  | .freshness condition, fixed => by
      have term : unwrap bare condition.term = condition.term := by
        simp only [unwrapPremise, Premise.freshness.injEq] at fixed
        exact congrArg FreshnessCondition.term fixed
      simp only [unwrapPremise, rekindPremise, unwrap_rekind language bare _ none term]
  | .congruence _ _, fixed => by
      simp only [unwrapPremise, Premise.congruence.injEq] at fixed
      simp only [unwrapPremise, rekindPremise, unwrap_rekind language bare _ none fixed.1,
        unwrap_rekind language bare _ none fixed.2]
  | .scopedStep step, fixed => by
      have sides : unwrap bare step.source = step.source ∧ unwrap bare step.target = step.target := by
        simp only [unwrapPremise, Premise.scopedStep.injEq] at fixed
        exact ⟨congrArg ScopedStepPremise.source fixed, congrArg ScopedStepPremise.target fixed⟩
      simp only [unwrapPremise, rekindPremise, unwrap_rekind language bare _ none sides.1,
        unwrap_rekind language bare _ none sides.2]
  | .relationQuery _ arguments, fixed => by
      simp only [unwrapPremise, Premise.relationQuery.injEq, true_and] at fixed
      simp only [unwrapPremise, rekindPremise, rekindList_eq_map, Premise.relationQuery.injEq, true_and]
      apply map_eq_self_of_forall
      intro read member
      obtain ⟨argument, argumentMember, rfl⟩ := List.mem_map.mp member
      exact unwrap_rekind language bare argument none (forall_of_map_eq_self fixed argument argumentMember)
  | .forAll _ _ body, fixed => by
      simp only [unwrapPremise, Premise.forAll.injEq, true_and] at fixed
      simp only [unwrapPremise, rekindPremise, unwrapPremise_rekindPremise language bare body fixed]

theorem explicitSubstPremise_rekindPremise (language : LanguageDef.Source) :
    ∀ premise : Premise, explicitSubstPremise premise = premise →
      explicitSubstPremise (rekindPremise language premise) = rekindPremise language premise
  | .freshness condition, fixed => by
      have term : explicitSubst condition.term = condition.term := by
        simp only [explicitSubstPremise, Premise.freshness.injEq] at fixed
        exact congrArg FreshnessCondition.term fixed
      simp only [explicitSubstPremise, rekindPremise, explicitSubst_rekind language _ none term]
  | .congruence _ _, fixed => by
      simp only [explicitSubstPremise, Premise.congruence.injEq] at fixed
      simp only [explicitSubstPremise, rekindPremise, explicitSubst_rekind language _ none fixed.1,
        explicitSubst_rekind language _ none fixed.2]
  | .scopedStep step, fixed => by
      have sides : explicitSubst step.source = step.source ∧ explicitSubst step.target = step.target := by
        simp only [explicitSubstPremise, Premise.scopedStep.injEq] at fixed
        exact ⟨congrArg ScopedStepPremise.source fixed, congrArg ScopedStepPremise.target fixed⟩
      simp only [explicitSubstPremise, rekindPremise, explicitSubst_rekind language _ none sides.1,
        explicitSubst_rekind language _ none sides.2]
  | .relationQuery _ arguments, fixed => by
      simp only [explicitSubstPremise, Premise.relationQuery.injEq, true_and] at fixed
      simp only [explicitSubstPremise, rekindPremise, rekindList_eq_map, Premise.relationQuery.injEq, true_and]
      apply map_eq_self_of_forall
      intro read member
      obtain ⟨argument, argumentMember, rfl⟩ := List.mem_map.mp member
      exact explicitSubst_rekind language argument none (forall_of_map_eq_self fixed argument argumentMember)
  | .forAll _ _ body, fixed => by
      simp only [explicitSubstPremise, Premise.forAll.injEq, true_and] at fixed
      simp only [explicitSubstPremise, rekindPremise, explicitSubstPremise_rekindPremise language body fixed]

/-- The premises a normalization `normalize` leaves fixed stay fixed when their kinds are read. -/
theorem map_rekindPremise_fixed (language : LanguageDef.Source) {normalize : Premise → Premise}
    (keeps : ∀ premise, normalize premise = premise →
      normalize (rekindPremise language premise) = rekindPremise language premise)
    {premises : List Premise} (fixed : premises.map normalize = premises) :
    (premises.map (rekindPremise language)).map normalize = premises.map (rekindPremise language) := by
  apply map_eq_self_of_forall
  intro read member
  obtain ⟨premise, premiseMember, rfl⟩ := List.mem_map.mp member
  exact keeps premise (forall_of_map_eq_self fixed premise premiseMember)

theorem unwrapRule_rekindRule (language : LanguageDef.Source) (bare : List (String × CollType)) {rule : RewriteRule}
    (fixed : unwrapRule bare rule = rule) : unwrapRule bare (rekindRule language rule) = rekindRule language rule := by
  have left : unwrap bare rule.left = rule.left := congrArg RewriteRule.left fixed
  have right : unwrap bare rule.right = rule.right := congrArg RewriteRule.right fixed
  have premises := map_rekindPremise_fixed language (unwrapPremise_rekindPremise language bare)
    (congrArg RewriteRule.premises fixed)
  show { rekindRule language rule with
      premises := (rule.premises.map (rekindPremise language)).map (unwrapPremise bare)
      left := unwrap bare (rekind language none rule.left)
      right := unwrap bare (rekind language none rule.right) } = rekindRule language rule
  rw [premises, unwrap_rekind language bare _ none left, unwrap_rekind language bare _ none right]
  rfl

theorem unwrapEquation_rekindEquation (language : LanguageDef.Source) (bare : List (String × CollType))
    {equation : Equation} (fixed : unwrapEquation bare equation = equation) :
    unwrapEquation bare (rekindEquation language equation) = rekindEquation language equation := by
  have left : unwrap bare equation.left = equation.left := congrArg Equation.left fixed
  have right : unwrap bare equation.right = equation.right := congrArg Equation.right fixed
  have premises := map_rekindPremise_fixed language (unwrapPremise_rekindPremise language bare)
    (congrArg Equation.premises fixed)
  show { rekindEquation language equation with
      premises := (equation.premises.map (rekindPremise language)).map (unwrapPremise bare)
      left := unwrap bare (rekind language none equation.left)
      right := unwrap bare (rekind language none equation.right) } = rekindEquation language equation
  rw [premises, unwrap_rekind language bare _ none left, unwrap_rekind language bare _ none right]
  rfl

theorem explicitSubstRule_rekindRule (language : LanguageDef.Source) {rule : RewriteRule}
    (fixed : explicitSubstRule rule = rule) :
    explicitSubstRule (rekindRule language rule) = rekindRule language rule := by
  have left : explicitSubst rule.left = rule.left := congrArg RewriteRule.left fixed
  have right : explicitSubst rule.right = rule.right := congrArg RewriteRule.right fixed
  have premises := map_rekindPremise_fixed language (explicitSubstPremise_rekindPremise language)
    (congrArg RewriteRule.premises fixed)
  show { rekindRule language rule with
      premises := (rule.premises.map (rekindPremise language)).map explicitSubstPremise
      left := explicitSubst (rekind language none rule.left)
      right := explicitSubst (rekind language none rule.right) } = rekindRule language rule
  rw [premises, explicitSubst_rekind language _ none left, explicitSubst_rekind language _ none right]
  rfl

theorem explicitSubstEquation_rekindEquation (language : LanguageDef.Source) {equation : Equation}
    (fixed : explicitSubstEquation equation = equation) :
    explicitSubstEquation (rekindEquation language equation) = rekindEquation language equation := by
  have left : explicitSubst equation.left = equation.left := congrArg Equation.left fixed
  have right : explicitSubst equation.right = equation.right := congrArg Equation.right fixed
  have premises := map_rekindPremise_fixed language (explicitSubstPremise_rekindPremise language)
    (congrArg Equation.premises fixed)
  show { rekindEquation language equation with
      premises := (equation.premises.map (rekindPremise language)).map explicitSubstPremise
      left := explicitSubst (rekind language none equation.left)
      right := explicitSubst (rekind language none equation.right) } = rekindEquation language equation
  rw [premises, explicitSubst_rekind language _ none left, explicitSubst_rekind language _ none right]
  rfl

/-- **Reading the kinds keeps a language in the representation of its terms.** -/
theorem unwrapLanguage_rekindLanguage {language : LanguageDef.Source} (fixed : unwrapLanguage language = language) :
    unwrapLanguage (rekindLanguage language) = rekindLanguage language := by
  have rules : language.rewrites.map (unwrapRule (bareLabels language)) = language.rewrites :=
    congrArg LanguageDef.Source.rewrites fixed
  have equations : language.equations.map (unwrapEquation (bareLabels language)) = language.equations :=
    congrArg LanguageDef.Source.equations fixed
  have rulesRead : (language.rewrites.map (rekindRule language)).map (unwrapRule (bareLabels language)) =
      language.rewrites.map (rekindRule language) := by
    apply map_eq_self_of_forall
    intro read member
    obtain ⟨rule, ruleMember, rfl⟩ := List.mem_map.mp member
    exact unwrapRule_rekindRule language _ (forall_of_map_eq_self rules rule ruleMember)
  have equationsRead : (language.equations.map (rekindEquation language)).map (unwrapEquation (bareLabels language)) =
      language.equations.map (rekindEquation language) := by
    apply map_eq_self_of_forall
    intro read member
    obtain ⟨equation, equationMember, rfl⟩ := List.mem_map.mp member
    exact unwrapEquation_rekindEquation language _ (forall_of_map_eq_self equations equation equationMember)
  show { rekindLanguage language with
      «rewrites» := (language.rewrites.map (rekindRule language)).map (unwrapRule (bareLabels language))
      «equations» := (language.equations.map (rekindEquation language)).map (unwrapEquation (bareLabels language)) } =
    rekindLanguage language
  rw [rulesRead, equationsRead]
  rfl

/-- **Reading the kinds keeps the applications of a language explicit substitutions.** -/
theorem explicitSubstLanguage_rekindLanguage {language : LanguageDef.Source}
    (fixed : explicitSubstLanguage language = language) :
    explicitSubstLanguage (rekindLanguage language) = rekindLanguage language := by
  have rules : language.rewrites.map explicitSubstRule = language.rewrites := congrArg LanguageDef.Source.rewrites fixed
  have equations : language.equations.map explicitSubstEquation = language.equations :=
    congrArg LanguageDef.Source.equations fixed
  have rulesRead : (language.rewrites.map (rekindRule language)).map explicitSubstRule =
      language.rewrites.map (rekindRule language) := by
    apply map_eq_self_of_forall
    intro read member
    obtain ⟨rule, ruleMember, rfl⟩ := List.mem_map.mp member
    exact explicitSubstRule_rekindRule language (forall_of_map_eq_self rules rule ruleMember)
  have equationsRead : (language.equations.map (rekindEquation language)).map explicitSubstEquation =
      language.equations.map (rekindEquation language) := by
    apply map_eq_self_of_forall
    intro read member
    obtain ⟨equation, equationMember, rfl⟩ := List.mem_map.mp member
    exact explicitSubstEquation_rekindEquation language (forall_of_map_eq_self equations equation equationMember)
  show { rekindLanguage language with
      «rewrites» := (language.rewrites.map (rekindRule language)).map explicitSubstRule
      «equations» := (language.equations.map (rekindEquation language)).map explicitSubstEquation } =
    rekindLanguage language
  rw [rulesRead, equationsRead]
  rfl

#print axioms scopedHasType_kindMismatch
#print axioms hasType_kindMismatch
#print axioms matchRel_kindMismatch
#print axioms matchPattern_eq_nil_of_kindMismatch
#print axioms applyRuleUsing_eq_nil_of_kindMismatch
#print axioms not_ruleTyping_of_kindMismatch
#print axioms not_equationTyping_of_kindMismatch
#print axioms rekind_of_kindMismatch_eq_false
#print axioms rekind_rekind
#print axioms rekindLanguage_rekindLanguage
#print axioms unwrapLanguage_rekindLanguage
#print axioms explicitSubstLanguage_rekindLanguage

end Mettapedia.GSLT.LanguageDef.ModuleSource.CollectionLiteralKinds
