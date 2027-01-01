module

public import Mettapedia.GSLT.LanguageDef.SortedStep
public import Mettapedia.OSLF.MeTTaIL.GeneralTypedSites

/-!
# The positions of an equation's variables

In many-sorted logic every variable has a sort, and an equation or a rewrite rule is stated at a sort: both of its sides
are terms of it. A written schema leaves the sorts of its variables to their positions, as concrete syntax does: an
argument of a constructor has the sort of the constructor's parameter, the root of a side has the sort of its
constructor, and an element of a collection has the collection's element sort. This module reads the positions off the
grammar; `SchemaSortInference` reads the sorts of the variables of equations and rules from them, and
`LanguageSortInference` the sorts of the arguments of the relations their premises query (`RelationArgument`).

* **Candidates.** The root of a side determines the sorts the side can stand at (`rootSorts`): the categories of the
  rules of its label, the declared sort of a variable, and, for a collection, the categories of the bare
  rules of its kind together with the collection type whose element sort its rest's declared sort or its first
  element's root determines. The candidates of an equation are those of both sides (`candidates`).
* **Occurrences.** At a sort, a top-down descent of a side records each occurrence of a variable and of a collection
  rest, with the binders above it and the sort its position expects (`occurrences`). Constructor parameters, binder
  domains and collection elements give the sorts below; an explicit substitution, whose domain no position fixes,
  determines nothing. The positions are those of the authored notation, where a bare collection constructor is applied
  to its collection, `(PPar {P, Q})`, and a collection literal filling a parameter takes the parameter's kind; the
  schema typing reads the core, where that collection is bare, so such an application determines the sorts of its
  variables but has no typing itself.
* **Scopes.** The first occurrence of each variable on the sides gives its binder scope (`equationScope`), read with the
  matched side first for one orientation (`orientationScope`).

For a valid grammar whose bare collection choice is deterministic, and sides free of explicit substitutions:

* `occurrences_recorded`: the descent of a typed side records, at each occurrence, what the typing's context answers:
  with exact captures, exactly the typing's scope, and in every context, the typing's sorts;
* `rootSorts_complete`: a typing's sort is among the candidates its side's root determines, and `mem_candidates`: when a
  side's root is a constructor application, every typing of an equation is at a candidate.

**Collection roots.** A side that is a collection literal stands at the category of a bare collection constructor of
its kind, or at a collection type; at a collection type its typings are Curry-style, one at every element sort its
contents allow: `{x, y} = {y, x}` is typed at `HashBag(τ)` with `x, y : τ`, for every `τ`. The candidates read a
collection root as the grammar authors it: at the categories of its kind's bare constructors, whose parameter types
fix the element sort, and at the collection type whose element sort a declared rest or the first element's root fixes;
never at an element sort that nothing written determines. So `mem_candidates` asks for an application at a root.

All definitions recurse structurally, so they evaluate by `decide` and `rfl` on concrete presentations.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.EquationSortInference

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution (noExplicitSubst allNoExplicitSubst)
open Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope EquationTyping)

/-! ## The candidate sorts of a side -/

/-- The categories of the bare collection rules of a kind. -/
def bareCategories (language : LanguageDef.Source) (kind : CollType) : List TypeExpr :=
  language.terms.filterMap fun rule =>
    match rule.bareParams with
    | [.simple _ (.collection actual _)] => if actual = kind then some (.base rule.category) else none
    | _ => none

/-- **The sorts a side's root determines**, under the declared sorts of the equation's variables: the categories of
the rules of a label, the declared sort of a variable, and for a collection, the categories of the bare
rules of its kind and the collection type whose element sort its rest's declared sort, or else its first element,
determines. A binder, an explicit substitution, a bound index and an empty collection without a rest determine
nothing (`none`). -/
def rootSorts (language : LanguageDef.Source) (typeContext : List (String × TypeExpr)) :
    Pattern → Option (List TypeExpr)
  | .apply label _ => some (language.terms.filterMap fun rule =>
      if rule.label = label then some (.base rule.category) else none)
  | .fvar name => some (FreeTypeContext.ofList typeContext name).toList
  | .collection kind elements rest =>
      (match rest, elements with
        | some name, _ => some (match FreeTypeContext.ofList typeContext name with
            | some (.collection actual element) => if actual = kind then [element] else []
            | _ => [])
        | none, element :: _ => rootSorts language typeContext element
        | none, [] => none).map fun (elementSorts : List TypeExpr) =>
        bareCategories language kind ++ elementSorts.map (TypeExpr.collection kind)
  | _ => none

/-- **The candidate sorts of an equation**: those the roots of its two sides determine. -/
def candidates (language : LanguageDef.Source) (equation : Equation) : List TypeExpr :=
  ((rootSorts language equation.typeContext equation.left).getD [] ++
    (rootSorts language equation.typeContext equation.right).getD []).eraseDups

/-! ## Occurrences -/

/-- The rule of a label, if the grammar has one. An application of a bare collection constructor to its collection is
the authored spelling of the collection (`CoreReduction.unwrap`), so its arguments too stand at the rule's
parameters. -/
def constructorRule? (language : LanguageDef.Source) (label : String) : Option GrammarRule :=
  language.terms.find? fun rule => rule.label == label

/-- Read a collection literal at a single element sort. At an explicit
collection type, the expected kind determines the literal's notation. At a
base sort, all candidate declarations must agree on the element type.
`CollectionCarrier.elementType?` resolves a particular declaration. -/
def collectionSort? (language : LanguageDef.Source) (kind : CollType) : TypeExpr → Option (CollType × TypeExpr)
  | .collection actual element => some (actual, element)
  | .base category =>
      let carriers := CollectionCarrier.declarations language.terms kind (.base category)
      (carriers.head?.bind fun (_, element) =>
        if carriers.all (fun candidate => candidate.2 == element) then some element else none).map (kind, ·)
  | _ => none

/-- An occurrence of a schema variable or of a collection rest, read top-down: the binders above it, innermost first,
and the sort its position expects. -/
structure Occurrence where
  name : String
  binders : List TypeExpr
  sort : TypeExpr
  deriving DecidableEq, Repr

mutual
  /-- **The occurrences of the variables of a schema** read top-down at an expected sort: each variable and each rest,
  with the binders above it and the sort of its position. Constructor parameters, binder domains and collection
  elements give the expected sorts below; an explicit substitution gives up. -/
  def occurrences (language : LanguageDef.Source) (bound : List TypeExpr) (expected : TypeExpr) :
      Pattern → List Occurrence
    | .bvar _ => []
    | .fvar name => [⟨name, bound, expected⟩]
    | .apply label arguments =>
        match constructorRule? language label with
        | some rule => argumentOccurrences language bound arguments rule.params
        | none => []
    | .lambda _ body =>
        match expected with
        | .arrow domain codomain => occurrences language (domain :: bound) codomain body
        | _ => []
    | .multiLambda arity _ body =>
        match expected with
        | .arrow (.multiBinder domain) codomain =>
            occurrences language (List.replicate arity domain ++ bound) codomain body
        | _ => []
    | .subst _ _ => []
    | .collection kind elements rest =>
        match collectionSort? language kind expected with
        | some (actual, element) =>
            elementOccurrences language bound element elements ++
              rest.toList.map fun name => ⟨name, bound, .collection actual element⟩
        | none => []

  /-- The occurrences in constructor arguments, each at its parameter's sort. -/
  def argumentOccurrences (language : LanguageDef.Source) (bound : List TypeExpr) :
      List Pattern → List TermParam → List Occurrence
    | argument :: arguments, parameter :: parameters =>
        (match parameterType? parameter with
          | some expected => occurrences language bound expected argument
          | none => []) ++ argumentOccurrences language bound arguments parameters
    | _, _ => []

  /-- The occurrences in collection elements, each at the element sort. -/
  def elementOccurrences (language : LanguageDef.Source) (bound : List TypeExpr) (element : TypeExpr) :
      List Pattern → List Occurrence
    | [] => []
    | pattern :: patterns =>
        occurrences language bound element pattern ++ elementOccurrences language bound element patterns
end

/-- **The occurrence at an address**, read by the descent of `occurrences`: the variable or rest at the address, with
the binders above it and the sort its position expects. An address is the path of argument, body and element indices
from the root, the rest of a collection after its elements. Where the descent records nothing, below an explicit
substitution or a position whose sort determines nothing, there is none (`mem_occurrences_of_occurrenceAt?`). -/
def occurrenceAt? (language : LanguageDef.Source) (bound : List TypeExpr) (expected : TypeExpr) :
    Pattern → List Nat → Option Occurrence
  | .fvar name, [] => some ⟨name, bound, expected⟩
  | .apply label arguments, index :: path => do
      let rule ← constructorRule? language label
      let parameter ← rule.params[index]?
      let argument ← arguments[index]?
      let type ← parameterType? parameter
      occurrenceAt? language bound type argument path
  | .lambda _ body, 0 :: path =>
      match expected with
      | .arrow domain codomain => occurrenceAt? language (domain :: bound) codomain body path
      | _ => none
  | .multiLambda arity _ body, 0 :: path =>
      match expected with
      | .arrow (.multiBinder domain) codomain =>
          occurrenceAt? language (List.replicate arity domain ++ bound) codomain body path
      | _ => none
  | .collection kind elements rest, index :: path => do
      let (actual, element) ← collectionSort? language kind expected
      if index < elements.length then
        let item ← elements[index]?
        occurrenceAt? language bound element item path
      else if index = elements.length ∧ path = [] then
        rest.map fun name => ⟨name, bound, .collection actual element⟩
      else none
  | _, _ => none

/-- The occurrences of both sides of an equation at a sort. -/
def sideOccurrences (language : LanguageDef.Source) (equation : Equation) (type : TypeExpr) : List Occurrence :=
  occurrences language [] type equation.left ++ occurrences language [] type equation.right

/-- The scope recorded occurrences give: the binders of each variable's first occurrence. -/
def scopeOf (found : List Occurrence) : BinderScope :=
  fun name =>
    match found.find? fun occurrence => occurrence.name == name with
    | some occurrence => occurrence.binders
    | none => []

/-- **The scope a sort gives an equation**: the binders of the first occurrence of each variable on its sides. -/
def equationScope (language : LanguageDef.Source) (equation : Equation) (type : TypeExpr) : BinderScope :=
  scopeOf (sideOccurrences language equation type)

/-- **The scope a sort gives one orientation of an equation**: the scope of the equation read with its matched side
first, so each variable the matched side captures has the scope of its capture. -/
def orientationScope (language : LanguageDef.Source) (equation : Equation)
    (orientation : Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution.Orientation) (type : TypeExpr) : BinderScope :=
  equationScope language
    { equation with
      left := (Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution.orientedRule equation orientation).left
      right := (Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution.orientedRule equation orientation).right } type

/-! ## Refusals and first occurrences -/

/-- **An argument of a relation**: the argument at `index`, from zero, of the relation `relation` queried with `arity`
arguments. A relation's arguments have sorts, as variables do. -/
structure RelationArgument where
  relation : String
  arity : Nat
  index : Nat
  deriving DecidableEq, Repr

/-- Why the variables of an equation or a rule, or the arguments of a relation, have no unique sort
(`SchemaSortInference.inferTypeContext`, `LanguageSortInference.inferSignatures`). -/
inductive SortInferenceError where
  /-- In the first reading, the variable `name` stands at a position of the first sort, which its declaration or its
  first occurrence gives it, and at a position of the second. -/
  | illSorted (name : String) (first second : TypeExpr)
  /-- The variable `name` stands at no position that determines its sort. -/
  | undetermined (name : String)
  /-- Two readings that hold give the variables different sorts. -/
  | ambiguous (first second : List (String × TypeExpr))
  /-- A relation argument has the first sort, which its signature or a query gives it, and stands in a query at a
  position whose root determines the second and not the first. -/
  | relationIllSorted (argument : RelationArgument) (first second : TypeExpr)
  /-- No query determines the sort of a relation argument. -/
  | relationUndetermined (argument : RelationArgument)
  /-- Two readings that hold give a relation argument different sorts. -/
  | relationAmbiguous (argument : RelationArgument) (first second : TypeExpr)
  deriving DecidableEq, Repr

/-- The variables of an equation's sides, each once, in order of first occurrence. -/
def sideVariables (equation : Equation) : List String :=
  (equation.left.freeFvarNames ++ equation.right.freeFvarNames).eraseDups

/-- The sort the first occurrence of a name gives it. -/
def firstSort (found : List Occurrence) (name : String) : Option TypeExpr :=
  (found.find? fun occurrence => occurrence.name == name).map (·.sort)

/-! ## Lookups -/

theorem ofList_append (first second : List (String × TypeExpr)) (name : String) :
    FreeTypeContext.ofList (first ++ second) name =
      (FreeTypeContext.ofList first name).or (FreeTypeContext.ofList second name) := by
  induction first with
  | nil => rfl
  | cons entry rest inductionHypothesis =>
      obtain ⟨key, value⟩ := entry
      by_cases same : key = name
      · simp [FreeTypeContext.ofList, same]
      · simp [FreeTypeContext.ofList, same, inductionHypothesis]

theorem mem_sideVariables {equation : Equation} {name : String} :
    name ∈ sideVariables equation ↔ name ∈ equation.left.freeFvarNames ++ equation.right.freeFvarNames :=
  List.mem_eraseDups

/-! ## The candidates hold every typing's sort -/

theorem mem_bareCategories {language : LanguageDef.Source} {rule : GrammarRule} (member : rule ∈ language.terms)
    {parameterName : String} {kind : CollType} {element : TypeExpr}
    (shape : rule.bareParams = [.simple parameterName (.collection kind element)]) :
    TypeExpr.base rule.category ∈ bareCategories language kind := by
  simp only [bareCategories, List.mem_filterMap]
  exact ⟨rule, member, by simp [shape]⟩

/-- **A typing's sort is among the candidates its side determines**, in any metavariable context that answers only
what the declarations answer. -/
theorem rootSorts_complete {language : LanguageDef.Source} {metaContext : MetaContext}
    {typeContext : List (String × TypeExpr)}
    (sound : ∀ bound name type, metaContext bound name = some type →
      FreeTypeContext.ofList typeContext name = some type) (pattern : Pattern) :
    ∀ {bound : List TypeExpr} {type : TypeExpr} {sorts : List TypeExpr},
      ScopedHasType language metaContext bound pattern type →
        rootSorts language typeContext pattern = some sorts → type ∈ sorts := by
  induction pattern using Pattern.inductionOn with
  | hbvar index => intro _ _ _ _ computed; simp [rootSorts] at computed
  | hfvar name =>
      intro bound type sorts typed computed
      simp only [rootSorts, Option.some.injEq] at computed
      subst computed
      cases typed with
      | fvar lookup => simp [sound _ _ _ lookup]
  | happly label arguments _ =>
      intro bound type sorts typed computed
      simp only [rootSorts, Option.some.injEq] at computed
      subst computed
      cases typed with
      | @constructor _ rule _ member _ _ =>
          simp only [List.mem_filterMap]
          exact ⟨rule, member, by simp⟩
  | hlambda binder body _ => intro _ _ _ _ computed; simp [rootSorts] at computed
  | hmultiLambda arity binders body _ => intro _ _ _ _ computed; simp [rootSorts] at computed
  | hsubst body replacement _ _ => intro _ _ _ _ computed; simp [rootSorts] at computed
  | hcollection kind elements rest recurse =>
      intro bound type sorts typed computed
      rw [rootSorts.eq_def] at computed
      simp only [Option.map_eq_some_iff] at computed
      obtain ⟨elementSorts, inner, rfl⟩ := computed
      cases typed with
      | @collection _ _ _ _ element elementsTyped restTyped =>
          refine List.mem_append_right _ (List.mem_map.mpr ⟨element, ?_, rfl⟩)
          cases rest with
          | some name =>
              have declared := sound _ _ _ (restTyped : metaContext bound name = some (.collection kind element))
              simp [declared] at inner
              subst inner
              exact List.mem_singleton_self _
          | none =>
              cases elements with
              | nil => simp at inner
              | cons first others =>
                  cases elementsTyped with
                  | cons firstTyped _ => exact recurse first List.mem_cons_self firstTyped inner
      | @collectionConstructor _ rule parameterName _ _ _ _ member shape _ _ =>
          exact List.mem_append_left _ (mem_bareCategories member shape)

/-- **When a side's root is a constructor application, every typing is at a candidate**: an application's root sorts
do not read the declarations. -/
theorem mem_candidates {language : LanguageDef.Source} {equation : Equation} {context : List (String × TypeExpr)}
    (applied : (∃ label arguments, equation.left = .apply label arguments) ∨
      ∃ label arguments, equation.right = .apply label arguments)
    {scope : BinderScope} {type : TypeExpr}
    (typed : EquationTyping language { equation with typeContext := context } scope type) :
    type ∈ candidates language equation := by
  unfold candidates
  rw [List.mem_eraseDups]
  rcases applied with ⟨label, arguments, shape⟩ | ⟨label, arguments, shape⟩
  · have computed : rootSorts language context equation.left = rootSorts language equation.typeContext equation.left := by
      rw [shape]
      rfl
    obtain ⟨sorts, found⟩ : ∃ sorts, rootSorts language context equation.left = some sorts := by
      rw [shape]
      exact ⟨_, rfl⟩
    refine List.mem_append_left _ ?_
    rw [← computed, found]
    exact rootSorts_complete weakeningContext_sound _ typed.left found
  · have computed : rootSorts language context equation.right =
        rootSorts language equation.typeContext equation.right := by
      rw [shape]
      rfl
    obtain ⟨sorts, found⟩ : ∃ sorts, rootSorts language context equation.right = some sorts := by
      rw [shape]
      exact ⟨_, rfl⟩
    refine List.mem_append_right _ ?_
    rw [← computed, found]
    exact rootSorts_complete weakeningContext_sound _ typed.right found

/-! ## The descent follows every typing -/

theorem constructorRule?_eq {language : LanguageDef.Source} (valid : language.validate = []) {rule : GrammarRule}
    (member : rule ∈ language.terms) : constructorRule? language rule.label = some rule := by
  cases found : constructorRule? language rule.label with
  | none =>
      simp only [constructorRule?, List.find?_eq_none] at found
      exact absurd (by simp) (found rule member)
  | some other =>
      simp only [constructorRule?] at found
      have otherMember := List.mem_of_find?_eq_some found
      have holds := List.find?_some found
      simp only [beq_iff_eq] at holds
      have same : other = rule :=
        List.inj_on_of_nodup_map (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil language valid)
          otherMember member holds
      rw [same]

theorem collectionSort?_collection (language : LanguageDef.Source) (kind : CollType) (element : TypeExpr) :
    collectionSort? language kind (.collection kind element) = some (kind, element) := rfl

theorem collectionSort?_eq {language : LanguageDef.Source} (choice : CollectionChoiceDeterministic language)
    {rule : GrammarRule} (member : rule ∈ language.terms) {parameterName : String} {kind : CollType}
    {element : TypeExpr} (shape : rule.bareParams = [.simple parameterName (.collection kind element)]) :
    collectionSort? language kind (.base rule.category) = some (kind, element) := by
  let carriers := CollectionCarrier.declarations language.terms kind (.base rule.category)
  obtain ⟨index, entry⟩ := List.getElem?_of_mem member
  have present : (TypingFrame.authoredCollection index, element) ∈ carriers :=
    CollectionCarrier.mem_declarations.mpr ⟨rule, parameterName, entry, rfl, shape⟩
  have agrees : ∀ carrier ∈ carriers, carrier.2 = element := by
    rintro ⟨frame, otherType⟩ inside
    have declared := CollectionCarrier.mem_declarations.mp inside
    cases frame with
    | authoredCollection index =>
        obtain ⟨other, parameter, entry, category, otherShape⟩ := declared
        exact choice (List.mem_of_getElem? entry) member otherShape shape (TypeExpr.base.inj category).symm
    | directCollection _ => cases declared.2
    | application | lambda | multiLambda => exact declared.elim
  change (carriers.head?.bind fun (_, first) =>
    if carriers.all (fun candidate => candidate.2 == first) then some first else none).map
      (kind, ·) = some (kind, element)
  cases found : carriers with
  | nil =>
      simp [found] at present
  | cons first later =>
      obtain ⟨frame, firstType⟩ := first
      have firstEq : firstType = element := agrees (frame, firstType) (by simp [found])
      subst firstType
      have allAgree : ((frame, element) :: later).all (fun carrier => carrier.2 == element) = true :=
        List.all_eq_true.mpr fun carrier listed => beq_iff_eq.mpr (agrees carrier (found.symm ▸ listed))
      simp only [List.head?_cons, Option.bind_some, allAgree, ite_true, Option.map_some]

/-- What a descent records agrees with a metavariable context: the context answers every occurrence, at its binders,
with its sort, and every variable of the schema has an occurrence. -/
def Recorded (metaContext : MetaContext) (found : List Occurrence) (names : List String) : Prop :=
  (∀ occurrence ∈ found, metaContext occurrence.binders occurrence.name = some occurrence.sort) ∧
    ∀ name ∈ names, ∃ occurrence ∈ found, occurrence.name = name

theorem Recorded.append {metaContext : MetaContext} {first second : List Occurrence}
    {firstNames secondNames : List String} (left : Recorded metaContext first firstNames)
    (right : Recorded metaContext second secondNames) :
    Recorded metaContext (first ++ second) (firstNames ++ secondNames) := by
  refine ⟨fun occurrence member => ?_, fun name member => ?_⟩
  · rcases List.mem_append.mp member with inFirst | inSecond
    · exact left.1 occurrence inFirst
    · exact right.1 occurrence inSecond
  · rcases List.mem_append.mp member with inFirst | inSecond
    · obtain ⟨occurrence, found, named⟩ := left.2 name inFirst
      exact ⟨occurrence, List.mem_append_left _ found, named⟩
    · obtain ⟨occurrence, found, named⟩ := right.2 name inSecond
      exact ⟨occurrence, List.mem_append_right _ found, named⟩

section Occurrences

variable {language : LanguageDef.Source} {metaContext : MetaContext}

mutual
  /-- **The descent of a typed schema records what the typing's context answers**: at every occurrence, its binders
  and its sort. -/
  theorem occurrences_recorded (valid : language.validate = []) (choice : CollectionChoiceDeterministic language) :
      ∀ {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr},
        ScopedHasType language metaContext bound pattern type →
        noExplicitSubst pattern = true →
        Recorded metaContext (occurrences language bound type pattern) pattern.freeFvarNames
    | _, _, _, .bvar _, _ => ⟨by simp [occurrences], by simp [Pattern.freeFvarNames]⟩
    | bound, .fvar name, type, .fvar lookup, _ => by
        refine ⟨fun occurrence member => ?_, fun other member => ?_⟩
        · simp only [occurrences, List.mem_singleton] at member
          subst member
          exact lookup
        · simp only [Pattern.freeFvarNames, List.mem_singleton] at member
          subst member
          simp [occurrences]
    | _, _, _, .constructor member _ arguments, plain => by
        simp only [noExplicitSubst] at plain
        simp only [occurrences, constructorRule?_eq valid member, Pattern.freeFvarNames]
        exact argumentOccurrences_recorded valid choice arguments plain
    | _, _, _, .lambda body, plain => by
        simp only [noExplicitSubst] at plain
        simpa only [occurrences, Pattern.freeFvarNames] using occurrences_recorded valid choice body plain
    | _, _, _, .multiLambda body, plain => by
        simp only [noExplicitSubst] at plain
        simpa only [occurrences, Pattern.freeFvarNames] using occurrences_recorded valid choice body plain
    | _, _, _, .subst _ _, plain => by simp [noExplicitSubst] at plain
    | bound, _, _, @ScopedHasType.collection _ _ _ kind _ rest _ elements restTyped, plain => by
        simp only [noExplicitSubst] at plain
        simp only [occurrences, collectionSort?_collection, Pattern.freeFvarNames]
        refine (elementOccurrences_recorded valid choice elements plain).append ⟨fun occurrence member => ?_,
          fun name member => ?_⟩
        · cases rest with
          | none => simp at member
          | some name =>
              simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at member
              subst member
              exact (restTyped : metaContext bound name = _)
        · exact ⟨_, List.mem_map.mpr ⟨name, member, rfl⟩, rfl⟩
    | bound, _, _, @ScopedHasType.collectionConstructor _ _ _ rule _ kind _ rest _ member shape elements restTyped,
        plain => by
        simp only [noExplicitSubst] at plain
        simp only [occurrences, collectionSort?_eq choice member shape, Pattern.freeFvarNames]
        refine (elementOccurrences_recorded valid choice elements plain).append ⟨fun occurrence member => ?_,
          fun name member => ?_⟩
        · cases rest with
          | none => simp at member
          | some name =>
              simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at member
              subst member
              exact (restTyped : metaContext bound name = _)
        · exact ⟨_, List.mem_map.mpr ⟨name, member, rfl⟩, rfl⟩

  theorem argumentOccurrences_recorded (valid : language.validate = [])
      (choice : CollectionChoiceDeterministic language) :
      ∀ {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam},
        ScopedArgumentsHaveTypes language metaContext bound arguments parameters →
        allNoExplicitSubst arguments = true →
        Recorded metaContext (argumentOccurrences language bound arguments parameters)
          (Pattern.freeFvarNamesList arguments)
    | _, _, _, .nil, _ => ⟨by simp [argumentOccurrences], by simp [Pattern.freeFvarNamesList]⟩
    | _, _, _, .cons _ expected argument arguments, plain => by
        simp only [allNoExplicitSubst, Bool.and_eq_true] at plain
        simp only [argumentOccurrences, expected, Pattern.freeFvarNamesList]
        exact (occurrences_recorded valid choice argument plain.1).append
          (argumentOccurrences_recorded valid choice arguments plain.2)

  theorem elementOccurrences_recorded (valid : language.validate = [])
      (choice : CollectionChoiceDeterministic language) :
      ∀ {bound : List TypeExpr} {elements : List Pattern} {element : TypeExpr},
        ScopedElementsHaveType language metaContext bound elements element →
        allNoExplicitSubst elements = true →
        Recorded metaContext (elementOccurrences language bound element elements)
          (Pattern.freeFvarNamesList elements)
    | _, _, _, .nil _ _, _ => ⟨by simp [elementOccurrences], by simp [Pattern.freeFvarNamesList]⟩
    | _, _, _, .cons first others, plain => by
        simp only [allNoExplicitSubst, Bool.and_eq_true] at plain
        simp only [elementOccurrences, Pattern.freeFvarNamesList]
        exact (occurrences_recorded valid choice first plain.1).append
          (elementOccurrences_recorded valid choice others plain.2)
end

end Occurrences

mutual
  /-- Every occurrence the descent records is of a variable of the schema. -/
  theorem occurrences_names (language : LanguageDef.Source) :
      ∀ (pattern : Pattern) {bound : List TypeExpr} {expected : TypeExpr},
        ∀ occurrence ∈ occurrences language bound expected pattern, occurrence.name ∈ pattern.freeFvarNames
    | .bvar _, _, _ => by simp [occurrences]
    | .fvar name, _, _ => by
        intro occurrence member
        simp only [occurrences, List.mem_singleton] at member
        subst member
        simp [Pattern.freeFvarNames]
    | .apply label arguments, bound, _ => by
        intro occurrence member
        simp only [occurrences] at member
        split at member
        · simpa only [Pattern.freeFvarNames] using argumentOccurrences_names language arguments _ occurrence member
        · cases member
    | .lambda _ body, bound, expected => by
        intro occurrence member
        simp only [occurrences] at member
        split at member
        · simpa only [Pattern.freeFvarNames] using occurrences_names language body occurrence member
        · cases member
    | .multiLambda _ _ body, bound, expected => by
        intro occurrence member
        simp only [occurrences] at member
        split at member
        · simpa only [Pattern.freeFvarNames] using occurrences_names language body occurrence member
        · cases member
    | .subst _ _, _, _ => by simp [occurrences]
    | .collection kind elements rest, bound, expected => by
        intro occurrence member
        simp only [occurrences] at member
        split at member
        · simp only [Pattern.freeFvarNames, List.mem_append]
          rcases List.mem_append.mp member with inElements | inRest
          · exact .inl (elementOccurrences_names language elements occurrence inElements)
          · obtain ⟨name, named, rfl⟩ := List.mem_map.mp inRest
            exact .inr named
        · cases member

  theorem argumentOccurrences_names (language : LanguageDef.Source) :
      ∀ (arguments : List Pattern) (parameters : List TermParam) {bound : List TypeExpr},
        ∀ occurrence ∈ argumentOccurrences language bound arguments parameters,
          occurrence.name ∈ Pattern.freeFvarNamesList arguments
    | [], _, _ => by simp [argumentOccurrences]
    | _ :: _, [], _ => by simp [argumentOccurrences]
    | argument :: arguments, parameter :: parameters, bound => by
        intro occurrence member
        simp only [argumentOccurrences, List.mem_append] at member
        simp only [Pattern.freeFvarNamesList, List.mem_append]
        rcases member with here | later
        · refine .inl ?_
          split at here
          · exact occurrences_names language argument occurrence here
          · cases here
        · exact .inr (argumentOccurrences_names language arguments parameters occurrence later)

  theorem elementOccurrences_names (language : LanguageDef.Source) :
      ∀ (elements : List Pattern) {bound : List TypeExpr} {element : TypeExpr},
        ∀ occurrence ∈ elementOccurrences language bound element elements,
          occurrence.name ∈ Pattern.freeFvarNamesList elements
    | [], _, _ => by simp [elementOccurrences]
    | first :: others, bound, element => by
        intro occurrence member
        simp only [elementOccurrences, List.mem_append] at member
        simp only [Pattern.freeFvarNamesList, List.mem_append]
        rcases member with here | later
        · exact .inl (occurrences_names language first occurrence here)
        · exact .inr (elementOccurrences_names language others occurrence later)
end

/-- **The occurrence at an address is an occurrence of the descent**: what `occurrenceAt?` reads at an address,
`occurrences` records. -/
theorem mem_occurrences_of_occurrenceAt? (language : LanguageDef.Source) :
    ∀ (path : List Nat) {pattern : Pattern} {bound : List TypeExpr} {expected : TypeExpr} {occurrence : Occurrence},
      occurrenceAt? language bound expected pattern path = some occurrence →
        occurrence ∈ occurrences language bound expected pattern
  | [], .fvar _, _, _, _, read => by
      simp only [occurrenceAt?, Option.some.injEq] at read
      subst read
      simp [occurrences]
  | index :: path, .apply label arguments, bound, _, occurrence, read => by
      simp only [occurrenceAt?, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
      obtain ⟨rule, found, parameter, atParameter, argument, atArgument, type, typed, read⟩ := read
      simp only [occurrences, found]
      have inner := mem_occurrences_of_occurrenceAt? language path read
      suffices general : ∀ (arguments : List Pattern) (parameters : List TermParam) (index : Nat),
          parameters[index]? = some parameter → arguments[index]? = some argument →
          occurrence ∈ argumentOccurrences language bound arguments parameters from
        general arguments rule.params index atParameter atArgument
      intro arguments parameters index
      induction arguments generalizing parameters index with
      | nil => simp
      | cons first others recurse =>
          cases parameters with
          | nil => simp
          | cons head tail =>
              cases index with
              | zero =>
                  intro atHead atFirst
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at atHead atFirst
                  subst atHead atFirst
                  simp only [argumentOccurrences, typed]
                  exact List.mem_append_left _ inner
              | succ index =>
                  intro atTail atOthers
                  simp only [List.getElem?_cons_succ] at atTail atOthers
                  simp only [argumentOccurrences]
                  exact List.mem_append_right _ (recurse tail index atTail atOthers)
  | 0 :: path, .lambda _ body, bound, expected, occurrence, read => by
      cases expected with
      | arrow domain codomain =>
          simp only [occurrenceAt?] at read
          simp only [occurrences]
          exact mem_occurrences_of_occurrenceAt? language path read
      | base _ | multiBinder _ | collection _ _ => simp [occurrenceAt?] at read
  | 0 :: path, .multiLambda _ _ body, bound, expected, occurrence, read => by
      cases expected with
      | arrow domain codomain =>
          cases domain with
          | multiBinder domain =>
              simp only [occurrenceAt?] at read
              simp only [occurrences]
              exact mem_occurrences_of_occurrenceAt? language path read
          | base _ | arrow _ _ | collection _ _ => simp [occurrenceAt?] at read
      | base _ | multiBinder _ | collection _ _ => simp [occurrenceAt?] at read
  | index :: path, .collection kind elements rest, bound, expected, occurrence, read => by
      simp only [occurrenceAt?, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
      obtain ⟨⟨actual, element⟩, sorted, read⟩ := read
      simp only [occurrences, sorted]
      split at read
      · rename_i inside
        simp only [Option.bind_eq_some_iff] at read
        obtain ⟨item, atItem, read⟩ := read
        refine List.mem_append_left _ ?_
        have inner := mem_occurrences_of_occurrenceAt? language path read
        suffices general : ∀ (items : List Pattern) (index : Nat), items[index]? = some item →
            occurrence ∈ elementOccurrences language bound element items from general elements index atItem
        intro items
        induction items with
        | nil => simp
        | cons first others recurse =>
            intro index atItem
            cases index with
            | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at atItem
                subst atItem
                exact List.mem_append_left _ inner
            | succ index =>
                simp only [List.getElem?_cons_succ] at atItem
                exact List.mem_append_right _ (recurse index atItem)
      · split at read
        · cases rest with
          | none => cases read
          | some name =>
              simp only [Option.map_some, Option.some.injEq] at read
              subst read
              simp
        · cases read
  | [], .bvar _, _, _, _, read | [], .apply _ _, _, _, _, read | [], .lambda _ _, _, _, _, read
  | [], .multiLambda _ _ _, _, _, _, read | [], .subst _ _, _, _, _, read
  | [], .collection _ _ _, _, _, _, read | _ :: _, .bvar _, _, _, _, read
  | _ :: _, .fvar _, _, _, _, read | (_ + 1) :: _, .lambda _ _, _, _, _, read
  | (_ + 1) :: _, .multiLambda _ _ _, _, _, _, read | _ :: _, .subst _ _, _, _, _, read => by
      simp [occurrenceAt?] at read

/-- Every occurrence on the sides of an equation is of a variable of its sides. -/
theorem sideOccurrences_names {language : LanguageDef.Source} {equation : Equation} {type : TypeExpr}
    {occurrence : Occurrence} (member : occurrence ∈ sideOccurrences language equation type) :
    occurrence.name ∈ sideVariables equation := by
  rw [mem_sideVariables]
  rcases List.mem_append.mp member with inLeft | inRight
  · exact List.mem_append_left _ (occurrences_names language _ occurrence inLeft)
  · exact List.mem_append_right _ (occurrences_names language _ occurrence inRight)

/-- **The first occurrence of a variable gives its scope** when every occurrence of it stands at its scope. -/
theorem scopeOf_eq_of {scope : BinderScope} {found : List Occurrence} {name : String}
    (present : ∃ occurrence ∈ found, occurrence.name = name)
    (exact : ∀ occurrence ∈ found, occurrence.name = name → occurrence.binders = scope name) :
    scopeOf found name = scope name := by
  obtain ⟨occurrence, recorded, named⟩ := present
  unfold scopeOf
  cases first : found.find? fun entry => entry.name == name with
  | none =>
      rw [List.find?_eq_none] at first
      exact absurd (by simp [named]) (first _ recorded)
  | some entry =>
      have key : entry.name = name := by simpa using List.find?_some first
      exact exact entry (List.mem_of_find?_eq_some first) key

/-- The scope of a variable occurring in the first of two lists of occurrences is read there. -/
theorem scopeOf_append_left {first second : List Occurrence} {name : String}
    (present : ∃ occurrence ∈ first, occurrence.name = name) :
    scopeOf (first ++ second) name = scopeOf first name := by
  obtain ⟨occurrence, recorded, named⟩ := present
  have found : (first.find? fun entry => entry.name == name).isSome := by
    rw [List.find?_isSome]
    exact ⟨occurrence, recorded, by simp [named]⟩
  obtain ⟨entry, entryFound⟩ := Option.isSome_iff_exists.mp found
  simp only [scopeOf, List.find?_append, entryFound, Option.some_or]

/-- The scope of a variable occurring nowhere in the first of two lists of occurrences is read in the second. -/
theorem scopeOf_append_right {first second : List Occurrence} {name : String}
    (absent : ∀ occurrence ∈ first, occurrence.name ≠ name) :
    scopeOf (first ++ second) name = scopeOf second name := by
  have missing : (first.find? fun entry => entry.name == name) = none := by
    rw [List.find?_eq_none]
    intro occurrence member same
    exact absent occurrence member (by simpa using same)
  simp only [scopeOf, List.find?_append, missing, Option.none_or]

/-- The first occurrence of a variable recorded with exact captures gives its scope. -/
theorem scopeOf_eq {scope : BinderScope} {typeContext : List (String × TypeExpr)} {found : List Occurrence}
    {names : List String} (records : Recorded (captureContext scope typeContext) found names) {name : String}
    (member : name ∈ names) : scopeOf found name = scope name :=
  scopeOf_eq_of (records.2 name member) fun occurrence recorded named =>
    named ▸ (captureContext_eq_some (records.1 occurrence recorded)).1

/-- The first occurrence of a recorded variable gives its sort, in a context that answers only what the declarations
answer. -/
theorem firstSort_eq {metaContext : MetaContext} {typeContext : List (String × TypeExpr)} {found : List Occurrence}
    (sound : ∀ bound name type, metaContext bound name = some type →
      FreeTypeContext.ofList typeContext name = some type)
    {names : List String} (records : Recorded metaContext found names) {name : String} (member : name ∈ names) :
    firstSort found name = FreeTypeContext.ofList typeContext name := by
  obtain ⟨occurrence, recorded, named⟩ := records.2 name member
  unfold firstSort
  cases first : found.find? fun entry => entry.name == name with
  | none =>
      rw [List.find?_eq_none] at first
      exact absurd (by simp [named]) (first _ recorded)
  | some entry =>
      have key : entry.name = name := by simpa using List.find?_some first
      have value := sound _ _ _ (records.1 entry (List.mem_of_find?_eq_some first))
      rw [Option.map_some, ← value, key]

/-! ## A typing reads its context only at its variables -/

theorem scopedRestHasType_congr {first second : MetaContext} {bound : List TypeExpr} {kind : CollType}
    {element : TypeExpr} {rest : Option String}
    (agree : ∀ name ∈ rest.toList, ∀ binders, second binders name = first binders name)
    (typed : ScopedRestHasType first bound kind element rest) : ScopedRestHasType second bound kind element rest := by
  cases rest with
  | none => trivial
  | some name =>
      change second bound name = some _
      rw [agree name (by simp) bound]
      exact typed

mutual
  /-- **A schema typing reads its metavariable context only at the schema's variables.** -/
  theorem scopedHasType_congr {language : LanguageDef.Source} {first second : MetaContext} :
      ∀ {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr},
        ScopedHasType language first bound pattern type →
        (∀ name ∈ pattern.freeFvarNames, ∀ binders, second binders name = first binders name) →
        ScopedHasType language second bound pattern type
    | _, _, _, .bvar lookup, _ => .bvar lookup
    | bound, .fvar name, _, .fvar lookup, agree => .fvar (by
        rw [agree name (by simp [Pattern.freeFvarNames]) bound]
        exact lookup)
    | _, _, _, .constructor member notBare arguments, agree =>
        .constructor member notBare (scopedArgumentsHaveTypes_congr arguments (by
          simpa only [Pattern.freeFvarNames] using agree))
    | _, _, _, .lambda body, agree =>
        .lambda (scopedHasType_congr body (by simpa only [Pattern.freeFvarNames] using agree))
    | _, _, _, .multiLambda body, agree =>
        .multiLambda (scopedHasType_congr body (by simpa only [Pattern.freeFvarNames] using agree))
    | _, _, _, .subst body replacement, agree =>
        .subst (scopedHasType_congr body fun name member => agree name (by
            simp only [Pattern.freeFvarNames, List.mem_append]
            exact .inl member))
          (scopedHasType_congr replacement fun name member => agree name (by
            simp only [Pattern.freeFvarNames, List.mem_append]
            exact .inr member))
    | _, _, _, .collection elements rest, agree =>
        .collection
          (scopedElementsHaveType_congr elements fun name member => agree name (by
            simp only [Pattern.freeFvarNames, List.mem_append]
            exact .inl member))
          (scopedRestHasType_congr (fun name member => agree name (by
            simp only [Pattern.freeFvarNames, List.mem_append]
            exact .inr member)) rest)
    | _, _, _, .collectionConstructor member shape elements rest, agree =>
        .collectionConstructor member shape
          (scopedElementsHaveType_congr elements fun name member => agree name (by
            simp only [Pattern.freeFvarNames, List.mem_append]
            exact .inl member))
          (scopedRestHasType_congr (fun name member => agree name (by
            simp only [Pattern.freeFvarNames, List.mem_append]
            exact .inr member)) rest)

  theorem scopedArgumentsHaveTypes_congr {language : LanguageDef.Source} {first second : MetaContext} :
      ∀ {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam},
        ScopedArgumentsHaveTypes language first bound arguments parameters →
        (∀ name ∈ Pattern.freeFvarNamesList arguments, ∀ binders, second binders name = first binders name) →
        ScopedArgumentsHaveTypes language second bound arguments parameters
    | _, _, _, .nil, _ => .nil
    | _, _, _, .cons represented expected argument arguments, agree =>
        .cons represented expected
          (scopedHasType_congr argument fun name member => agree name (by
            simp only [Pattern.freeFvarNamesList, List.mem_append]
            exact .inl member))
          (scopedArgumentsHaveTypes_congr arguments fun name member => agree name (by
            simp only [Pattern.freeFvarNamesList, List.mem_append]
            exact .inr member))

  theorem scopedElementsHaveType_congr {language : LanguageDef.Source} {first second : MetaContext} :
      ∀ {bound : List TypeExpr} {elements : List Pattern} {element : TypeExpr},
        ScopedElementsHaveType language first bound elements element →
        (∀ name ∈ Pattern.freeFvarNamesList elements, ∀ binders, second binders name = first binders name) →
        ScopedElementsHaveType language second bound elements element
    | _, _, _, .nil bound element, _ => .nil bound element
    | _, _, _, .cons head tail, agree =>
        .cons
          (scopedHasType_congr head fun name member => agree name (by
            simp only [Pattern.freeFvarNamesList, List.mem_append]
            exact .inl member))
          (scopedElementsHaveType_congr tail fun name member => agree name (by
            simp only [Pattern.freeFvarNamesList, List.mem_append]
            exact .inr member))
end

/-- **An equation's typing reads its context only at the variables of its sides.** -/
theorem equationTyping_congr {language : LanguageDef.Source} {equation : Equation} {first second : List (String × TypeExpr)}
    (agree : ∀ name ∈ sideVariables equation, FreeTypeContext.ofList second name = FreeTypeContext.ofList first name)
    {scope : BinderScope} {type : TypeExpr}
    (typed : EquationTyping language { equation with typeContext := first } scope type) :
    EquationTyping language { equation with typeContext := second } scope type := by
  have reads : ∀ name ∈ sideVariables equation, ∀ binders,
      weakeningContext scope second binders name = weakeningContext scope first binders name := by
    intro name member binders
    simp only [weakeningContext, agree name member]
  exact ⟨scopedHasType_congr typed.left fun name member => reads name
      (mem_sideVariables.mpr (List.mem_append_left _ member)),
    scopedHasType_congr typed.right fun name member => reads name
      (mem_sideVariables.mpr (List.mem_append_right _ member)),
    typed.leftCanonical, typed.rightCanonical⟩

/-! ## The checker is complete without explicit substitutions -/

theorem checkScopedRestHasType_complete {metaContext : MetaContext} {bound : List TypeExpr} {kind : CollType}
    {element : TypeExpr} {rest : Option String} (typed : ScopedRestHasType metaContext bound kind element rest) :
    checkScopedRestHasType metaContext bound kind element rest = true := by
  cases rest with
  | none => rfl
  | some name =>
      have lookup : metaContext bound name = some (.collection kind element) := typed
      simp [checkScopedRestHasType, lookup]

mutual
  /-- **The scoped checker accepts every typing of a schema free of explicit substitutions.** -/
  theorem checkScopedHasType_complete {language : LanguageDef.Source} {metaContext : MetaContext} :
      ∀ {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr},
        ScopedHasType language metaContext bound pattern type → noExplicitSubst pattern = true →
        checkScopedHasType language metaContext bound pattern type = true
    | _, _, _, .bvar lookup, _ => by simp [checkScopedHasType, lookup]
    | _, _, _, .fvar lookup, _ => by simp [checkScopedHasType, lookup]
    | _, _, _, @ScopedHasType.constructor _ _ _ rule _ member notBare arguments, plain => by
        simp only [noExplicitSubst] at plain
        have bare : usesBareCollection? rule = false := by
          cases checked : usesBareCollection? rule with
          | false => rfl
          | true => exact absurd ((usesBareCollection?_eq_true_iff rule).mp checked) notBare
        simp only [checkScopedHasType]
        refine List.any_eq_true.mpr ⟨rule, member, ?_⟩
        simp [bare, checkScopedArguments_complete arguments plain]
    | _, _, _, .lambda body, plain => by
        simp only [noExplicitSubst] at plain
        simpa only [checkScopedHasType] using checkScopedHasType_complete body plain
    | _, _, _, .multiLambda body, plain => by
        simp only [noExplicitSubst] at plain
        simpa only [checkScopedHasType] using checkScopedHasType_complete body plain
    | _, _, _, .subst _ _, plain => by simp [noExplicitSubst] at plain
    | _, _, _, .collection elements rest, plain => by
        simp only [noExplicitSubst] at plain
        simp [checkScopedHasType, checkScopedElements_complete elements plain,
          checkScopedRestHasType_complete rest]
    | _, _, _, @ScopedHasType.collectionConstructor _ _ _ rule _ kind _ _ element member shape elements rest,
        plain => by
        simp only [noExplicitSubst] at plain
        simp only [checkScopedHasType, Bool.or_eq_true, List.any_eq_true]
        refine .inr ⟨rule, member, ?_⟩
        have «given» : bareCollectionElementType? rule kind (.base rule.category) = some element :=
          (bareCollectionElementType?_eq_some_iff _ _ _ _).mpr ⟨rfl, _, shape⟩
        rw [«given»]
        simp only [Bool.and_eq_true]
        exact ⟨checkScopedElements_complete elements plain, checkScopedRestHasType_complete rest⟩

  theorem checkScopedArguments_complete {language : LanguageDef.Source} {metaContext : MetaContext} :
      ∀ {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam},
        ScopedArgumentsHaveTypes language metaContext bound arguments parameters →
        allNoExplicitSubst arguments = true →
        checkScopedArguments language metaContext bound arguments parameters = true
    | _, _, _, .nil, _ => by simp [checkScopedArguments]
    | _, _, _, @ScopedArgumentsHaveTypes.cons _ _ _ argument _ parameter _ _ represented expected argumentTyped
        arguments, plain => by
        simp only [allNoExplicitSubst, Bool.and_eq_true] at plain
        simp only [checkScopedArguments, expected, Bool.and_eq_true]
        exact ⟨⟨(matchesParameterRepresentation?_eq_true_iff parameter argument).mpr represented,
          checkScopedHasType_complete argumentTyped plain.1⟩, checkScopedArguments_complete arguments plain.2⟩

  theorem checkScopedElements_complete {language : LanguageDef.Source} {metaContext : MetaContext} :
      ∀ {bound : List TypeExpr} {elements : List Pattern} {element : TypeExpr},
        ScopedElementsHaveType language metaContext bound elements element →
        allNoExplicitSubst elements = true →
        checkScopedElements language metaContext bound elements element = true
    | _, _, _, .nil _ _, _ => by simp [checkScopedElements]
    | _, _, _, .cons head tail, plain => by
        simp only [allNoExplicitSubst, Bool.and_eq_true] at plain
        simp only [checkScopedElements, Bool.and_eq_true]
        exact ⟨checkScopedHasType_complete head plain.1, checkScopedElements_complete tail plain.2⟩
end

end Mettapedia.GSLT.LanguageDef.EquationSortInference

#print axioms Mettapedia.GSLT.LanguageDef.EquationSortInference.mem_candidates
