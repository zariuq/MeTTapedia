module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CanonicalRegions
public import Mettapedia.OSLF.MeTTaIL.CanonicalBags
public import Mettapedia.OSLF.MeTTaIL.MatchSpec
public import Mettapedia.OSLF.MeTTaIL.RuleComparison
public import Mettapedia.OSLF.MeTTaIL.CapturedResult
public import Mettapedia.GSLT.LanguageDef.WellSortedChecker
public import Mettapedia.GSLT.Compilation.Correctness.OpenTypingSearch
public import Mettapedia.Data.List.OptionMapM

/-!
# Canonical forms for bags

A language whose collections are bags reads them modulo the order of their elements: its bag laws
permute the elements of a bag at a declared collection type. Sorting every bag bottom up
(`CanonicalBags.canon`) gives canonical forms in the sense of `Canonical`, and rules whose premises are
guards, or queries over captured values in a relation environment that respects canonical forms, are
coherent with them. The front door computes them by structural recursion (`sortBags`, equal to
`canon` by `sortBags_eq`), which the kernel evaluates.

- The domain consists of object terms without sets whose canonical form types each bag
  at a collection type found in the grammar. This includes bags inside named constructors.
- **Canonical forms** (`canonical`): in a language with no authored equations and no collection
  algebra, an admitted term is equivalent to its canonical form (`equivalent_canon`), and equivalent
  terms have the same canonical form (`canon_eq_of_equivalent`).
- **Matching commutes with sorting** (`matchRel_canon`): a match at a term with no set is a match at its
  canonical form, with every capture replaced by its canonical form. A bag pattern's elements select
  from the sorted elements, and what remains of a sorted list is sorted, so a rest captures the
  canonical form of what it captured before.
- **Instantiation respects sorting** (`applyBindingsScoped_same`): captures with the same canonical
  forms give right sides with the same canonical form. A rule read by the capture convention has the
  scope-correct applier's reduct (`ReferenceStep.ruleReduct?_of_readsByCapture`), so the rules below are
  read so.
- **Coherence** (`coherent`): when the comparison checks succeed and every premise is a guard, a relation query with no arguments, a step
  from an admitted term is matched by a step of the same rule from its canonical form (`simulates`). A
  guard reads no binding, so it holds at canonical captures whenever it holds (`guards_canon`), in every
  relation environment.
- **Queries over captured values** (`coherentQueries`): a relation query whose arguments are
  metavariables reads the presentation of what they captured. When the relation environment respects
  canonical forms (`RespectsCanon`: the answers to the canonical forms of a query include the canonical
  forms of its answers), a query answered at a match is answered at the canonical match
  (`query_canon`), and such rules are coherent too. The builtin relations respect canonical forms
  (`builtin_canon`).

Sets are left out of the domain. The matcher selects a set's elements by position, as it does a
bag's, so `{A, A}` and `{A}` have different matches although the set laws identify them.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.BagForms

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.Engine
  (RelationEnv premiseStepWithEnv relationQueryStep matchRelationArgs builtinRelationTuples matchRelationArgument)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.CanonicalBags
  (canon Same BagStep arrange Presents canon_collection canon_apply canon_idempotent to_canon setFree
    setFreeList setFreeList_iff setFree_collection arrange_bag arrange_vec same_refl same_of_bagStep same_map
    same_apply_congr same_collection_congr same_lambda_congr same_multiLambda_congr instantiateBVar_same
    same_collection same_splice select_partner arrange_eq arrange_eq_of_presents arrange_mem eqvGen_reflTransGen
    canon_iff)
open Mettapedia.OSLF.MeTTaIL.PatternLexOrder (sortLex PatternLe sortLex_perm sortLex_pairwise)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.GSLT.LanguageDef.WellSorted
  (isObjectPattern isObjectPatternList FreeTypeContext CollectionTypeOccurs CollectionTypedAt
    checkOpenPatternWellSorted checkOpenPatternWellSorted_sound)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (DerivedInstance AlgebraRule)
open Mettapedia.GSLT.Compilation.Correctness.OpenTypingSearch (elementTypes occurs_iff)

/-! ## What sorting keeps -/

theorem objectList_eq_all : ∀ patterns : List Pattern, isObjectPatternList patterns = patterns.all isObjectPattern
  | [] => rfl
  | pattern :: patterns => by simp [isObjectPatternList, objectList_eq_all patterns]

theorem objectList_iff (patterns : List Pattern) :
    isObjectPatternList patterns = true ↔ ∀ pattern ∈ patterns, isObjectPattern pattern = true := by
  rw [objectList_eq_all, List.all_eq_true]

theorem setFreeList_eq_all : ∀ patterns : List Pattern, setFreeList patterns = patterns.all setFree
  | [] => rfl
  | pattern :: patterns => by simp [setFreeList, setFreeList_eq_all patterns]

private theorem all_eq_of_members {test : Pattern → Bool} {left right : List Pattern}
    (members : ∀ a, a ∈ left ↔ a ∈ right) : left.all test = right.all test :=
  Bool.eq_iff_iff.mpr (by
    simp only [List.all_eq_true]
    exact ⟨fun all a member => all a ((members a).mpr member), fun all a member => all a ((members a).mp member)⟩)

/-- A permutation keeps objectness. -/
theorem bagStep_object {left right : Pattern} (step : BagStep left right) :
    isObjectPattern left = isObjectPattern right := by
  induction step with
  | permute _ permutation =>
    simp only [isObjectPattern, objectList_eq_all, all_eq_of_members fun a => permutation.mem_iff]
  | members same => simp only [isObjectPattern, objectList_eq_all, all_eq_of_members same]
  | apply _ ih => simp only [isObjectPattern, objectList_eq_all, List.all_append, List.all_cons, ih]
  | lambda _ ih => simp only [isObjectPattern, ih]
  | multiLambda _ ih => simp only [isObjectPattern, ih]
  | substBody _ _ => simp only [isObjectPattern]
  | substReplacement _ _ => simp only [isObjectPattern]
  | element _ ih => simp only [isObjectPattern, objectList_eq_all, List.all_append, List.all_cons, ih]

/-- A permutation keeps the absence of sets. -/
theorem bagStep_setFree {left right : Pattern} (step : BagStep left right) : setFree left = setFree right := by
  induction step with
  | permute _ permutation =>
    simp only [setFree, setFreeList_eq_all, all_eq_of_members fun a => permutation.mem_iff]
  | members same => simp only [setFree, setFreeList_eq_all, all_eq_of_members same]
  | apply _ ih => simp only [setFree, setFreeList_eq_all, List.all_append, List.all_cons, ih]
  | lambda _ ih => simp only [setFree, ih]
  | multiLambda _ ih => simp only [setFree, ih]
  | substBody _ ih => simp only [setFree, ih]
  | substReplacement _ ih => simp only [setFree, ih]
  | element _ ih => simp only [setFree, setFreeList_eq_all, List.all_append, List.all_cons, ih]

theorem eqvGen_invariant {α : Type} {test : Pattern → α} (keeps : ∀ {a b : Pattern}, BagStep a b → test a = test b)
    {a b : Pattern} (related : Relation.EqvGen BagStep a b) : test a = test b := by
  induction related with
  | rel _ _ step => exact keeps step
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first second => exact first.trans second

theorem canon_object (term : Pattern) : isObjectPattern (canon term) = isObjectPattern term :=
  (eqvGen_invariant bagStep_object (to_canon term)).symm

theorem canon_setFree (term : Pattern) : setFree (canon term) = setFree term :=
  (eqvGen_invariant bagStep_setFree (to_canon term)).symm

theorem canon_wellScoped (term : Pattern) (depth : ℕ) :
    (canon term).isWellScopedAt depth = term.isWellScopedAt depth :=
  (eqvGen_invariant (fun step => step.wellScoped depth) (to_canon term)).symm

/-! ## Sorting by structural recursion -/

mutual
/-- `CanonicalBags.canon` by structural recursion: every bag sorted, every set sorted without repetition,
bottom up. -/
def sortBags : Pattern → Pattern
  | .bvar index => .bvar index
  | .fvar name => .fvar name
  | .apply label arguments => .apply label (sortBagsList arguments)
  | .lambda binder body => .lambda binder (sortBags body)
  | .multiLambda arity binders body => .multiLambda arity binders (sortBags body)
  | .subst body replacement => .subst (sortBags body) (sortBags replacement)
  | .collection kind elements rest => .collection kind (arrange kind (sortBagsList elements)) rest

/-- Sorting each term of a list. -/
def sortBagsList : List Pattern → List Pattern
  | [] => []
  | pattern :: patterns => sortBags pattern :: sortBagsList patterns
end

theorem sortBagsList_eq_map : ∀ patterns : List Pattern, sortBagsList patterns = patterns.map sortBags
  | [] => rfl
  | pattern :: patterns => by simp only [sortBagsList, List.map_cons, sortBagsList_eq_map patterns]

/-- **Structural sorting is `canon`.** -/
theorem sortBags_eq : ∀ pattern : Pattern, sortBags pattern = canon pattern
  | .bvar _ => by rw [canon, sortBags]
  | .fvar _ => by rw [canon, sortBags]
  | .apply label arguments => by
    rw [canon_apply, sortBags, sortBagsList_eq_map]
    congr 1
    exact List.map_congr_left fun argument member =>
      have : sizeOf argument < sizeOf (Pattern.apply label arguments) := by
        have := List.sizeOf_lt_of_mem member; simp only [Pattern.apply.sizeOf_spec]; omega
      sortBags_eq argument
  | .lambda binder body => by rw [canon, sortBags, sortBags_eq body]
  | .multiLambda arity binders body => by rw [canon, sortBags, sortBags_eq body]
  | .subst body replacement => by rw [canon, sortBags, sortBags_eq body, sortBags_eq replacement]
  | .collection kind elements rest => by
    rw [canon_collection, sortBags, sortBagsList_eq_map]
    congr 2
    exact List.map_congr_left fun element member =>
      have : sizeOf element < sizeOf (Pattern.collection kind elements rest) := by
        have := List.sizeOf_lt_of_mem member; simp only [Pattern.collection.sizeOf_spec]; omega
      sortBags_eq element
termination_by pattern => sizeOf pattern

theorem sortBags_eq_canon : sortBags = canon := funext sortBags_eq

/-! ## The domain -/

variable (language : LanguageDef.Source)

/-- The permutation law is indexed by the collection's element type.
For example a jar of colours has a field of type HashBag(Colour).
The bag itself need not have the result sort of the jar. -/
def bagElementTypes : List TypeExpr :=
  language.terms.flatMap fun rule =>
    rule.params.flatMap fun param => elementTypes .hashBag param.typeExpr

theorem mem_bagElementTypes {element : TypeExpr} :
    element ∈ bagElementTypes language ↔
      ∃ rule ∈ language.terms, ∃ p ∈ rule.params, CollectionTypeOccurs .hashBag element p.typeExpr := by
  simp only [bagElementTypes, List.mem_flatMap, occurs_iff]

/-- The empty context and a homogeneous context for each declared sort.
An external relation may introduce free names which are ordinary data
at a declared sort. -/
def nameContexts : List FreeTypeContext :=
  FreeTypeContext.empty :: language.typeNames.map (fun sort _ => some (.base sort))

/-- A typing witness at a declared bag type. -/
def sortedBag (bag : Pattern) : Bool :=
  (bagElementTypes language).any fun element =>
    (nameContexts language).any fun free =>
      checkOpenPatternWellSorted language free [] (.collection .hashBag element) bag

mutual
/-- Every bag in a term has a declared bag type. -/
def bagsSorted : Pattern → Bool
  | .bvar _ => true
  | .fvar _ => true
  | .apply _ arguments => bagsSortedList arguments
  | .lambda _ body => bagsSorted body
  | .multiLambda _ _ body => bagsSorted body
  | .subst body replacement => bagsSorted body && bagsSorted replacement
  | .collection .hashBag elements rest =>
    sortedBag language (.collection .hashBag elements rest) && bagsSortedList elements
  | .collection _ elements _ => bagsSortedList elements

/-- Every bag in a list of terms has a declared bag type. -/
def bagsSortedList : List Pattern → Bool
  | [] => true
  | pattern :: patterns => bagsSorted pattern && bagsSortedList patterns
end

/-- Object terms without sets whose canonical form has a typing witness for every bag. -/
def domain (term : Pattern) : Bool :=
  isObjectPattern (sortBags term) && setFree (sortBags term) && bagsSorted language (sortBags term)

variable {language}

theorem bagsSortedList_iff : ∀ patterns : List Pattern,
    bagsSortedList language patterns = true ↔ ∀ pattern ∈ patterns, bagsSorted language pattern = true
  | [] => by simp [bagsSortedList]
  | pattern :: patterns => by simp [bagsSortedList, bagsSortedList_iff patterns]

/-- Recover the declaration and typing premise of the bag permutation law. -/
theorem sortedBag_sound {xs : List Pattern}
    (sorted : sortedBag language (.collection .hashBag xs none) = true) :
    ∃ rule ∈ language.terms, CollectionTypedAt language rule .hashBag xs := by
  obtain ⟨element,found,checks⟩ := List.any_eq_true.mp sorted
  obtain ⟨rule,member,p,field,atType⟩ := (mem_bagElementTypes language).mp found
  obtain ⟨free,_,typed⟩ := List.any_eq_true.mp checks
  exact ⟨rule,member,p,field,element,atType,free,[],(checkOpenPatternWellSorted_sound typed).1⟩

/-! ## Canonical forms -/

variable {relEnv : RelationEnv}

/-- **An admitted term is equivalent to its canonical form**: each element is replaced by its canonical
form inside its context, and each bag is then sorted by one bag law, read from the sorted side. -/
theorem equivalent_canon : ∀ term : Pattern, isObjectPattern term = true → setFree term = true →
    bagsSorted language (canon term) = true → ObjectEquivalent relEnv language .syntax term (canon term)
  | .bvar _, _, _, _ => by rw [canon]; exact Relation.EqvGen.refl _
  | .fvar _, _, _, _ => by rw [canon]; exact Relation.EqvGen.refl _
  | .apply label arguments, object, free, sorted => by
    rw [canon_apply] at sorted ⊢
    have objects := (objectList_iff arguments).mp object
    have frees := setFreeList_iff.mp free
    have sorteds := (bagsSortedList_iff _).mp sorted
    have each : ∀ argument ∈ arguments,
        IsObject argument ∧ ObjectEquivalent relEnv language .syntax argument (canon argument) := fun argument member =>
      have : sizeOf argument < sizeOf (Pattern.apply label arguments) := by
        have := List.sizeOf_lt_of_mem member; simp only [Pattern.apply.sizeOf_spec]; omega
      And.intro (objects argument member) (equivalent_canon argument (objects argument member) (frees argument member)
        (sorteds _ (List.mem_map_of_mem member)))
    have congr := ObjectEquivalent.list_congr canon (fun pattern object => (canon_object pattern).trans object)
      (.apply label) (.apply label · .hole ·) (fun _ _ _ => rfl)
      (fun patterns all => (objectList_iff patterns).mpr all) arguments [] (fun _ member => nomatch member) each
    rw [List.nil_append, List.nil_append] at congr
    exact congr
  | .lambda binder body, object, free, sorted => by
    rw [canon] at sorted ⊢
    exact ObjectEquivalent.fill (.lambda binder .hole) (fun _ inner => inner) (equivalent_canon body object free sorted)
  | .multiLambda arity binders body, object, free, sorted => by
    rw [canon] at sorted ⊢
    exact ObjectEquivalent.fill (.multiLambda arity binders .hole) (fun _ inner => inner)
      (equivalent_canon body object free sorted)
  | .subst _ _, object, _, _ => by simp [isObjectPattern] at object
  | .collection kind elements rest, object, free, sorted => by
    cases rest with
    | some _ => simp [isObjectPattern] at object
    | none =>
      have objects : ∀ element ∈ elements, isObjectPattern element = true :=
        (objectList_iff elements).mp (by simpa [isObjectPattern] using object)
      obtain ⟨notSet, frees⟩ := setFree_collection free
      rw [canon_collection] at sorted ⊢
      have sortedElements : ∀ element ∈ elements, bagsSorted language (canon element) = true := by
        intro element member
        have inArranged : canon element ∈ arrange kind (elements.map canon) :=
          (arrange_mem _).mpr (List.mem_map_of_mem member)
        cases kind <;> simp only [bagsSorted, Bool.and_eq_true] at sorted
        · exact (bagsSortedList_iff _).mp sorted _ inArranged
        · exact (bagsSortedList_iff _).mp sorted.2 _ inArranged
        · exact (bagsSortedList_iff _).mp sorted _ inArranged
      have each : ∀ element ∈ elements,
          IsObject element ∧ ObjectEquivalent relEnv language .syntax element (canon element) := fun element member =>
        have : sizeOf element < sizeOf (Pattern.collection kind elements none) := by
          have := List.sizeOf_lt_of_mem member; simp only [Pattern.collection.sizeOf_spec]; omega
        And.intro (objects element member) (equivalent_canon element (objects element member) (frees element member)
          (sortedElements element member))
      have collectionObject : ∀ patterns : List Pattern, (∀ pattern ∈ patterns, IsObject pattern) →
          IsObject (.collection kind patterns none) := fun patterns all => by
        show isObjectPattern (.collection kind patterns none) = true
        simpa [isObjectPattern] using (objectList_iff patterns).mpr all
      have mapped := ObjectEquivalent.list_congr canon (fun pattern object => (canon_object pattern).trans object)
        (.collection kind · none) (.collection kind · .hole · none) (fun _ _ _ => rfl) collectionObject elements []
        (fun _ member => nomatch member) each
      rw [List.nil_append, List.nil_append] at mapped
      cases kind with
      | vec => exact mapped
      | hashSet => exact absurd rfl notSet
      | hashBag =>
        rw [arrange_bag] at sorted ⊢
        simp only [bagsSorted, Bool.and_eq_true] at sorted
        obtain ⟨_, member, typed⟩ := sortedBag_sound sorted.1
        have mappedObject : ∀ pattern ∈ elements.map canon, IsObject pattern := by
          intro pattern member
          obtain ⟨element, inside, rfl⟩ := List.mem_map.mp member
          exact (canon_object element).trans (objects element inside)
        have step : ObjectStep relEnv language .syntax (.collection .hashBag (sortLex (elements.map canon)) none)
            (.collection .hashBag (elements.map canon) none) :=
          ⟨collectionObject _ fun pattern member => mappedObject pattern ((sortLex_perm _).subset member),
            collectionObject _ mappedObject,
            .inContext .hole (Or.inr (.bagPerm member typed (sortLex_perm _)))⟩
        exact Relation.EqvGen.trans _ _ _ mapped (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ step))
termination_by term => sizeOf term

/-- A permutation inside a context is a permutation. -/
theorem bagStep_fill (context : OneHoleContext) {left right : Pattern} (step : BagStep left right) :
    BagStep (context.fill left) (context.fill right) := by
  induction context with
  | hole => exact step
  | apply _ _ _ _ ih => exact .apply ih
  | lambda _ _ ih => exact .lambda ih
  | multiLambda _ _ _ ih => exact .multiLambda ih
  | substBody _ _ ih => exact .substBody ih
  | substReplacement _ _ ih => exact .substReplacement ih
  | collection _ _ _ _ _ ih => exact .element ih

/-- A language without collection-algebra declarations has no algebra rule. -/
theorem no_algebraRule (noAlgebra : language.hasAlgebraDeclarations = false) {rule : GrammarRule}
    {kind : CollType} {algebra : CollectionAlgebra} (declared : AlgebraRule language rule kind algebra) : False := by
  have declares : language.hasAlgebraDeclarations = true :=
    List.any_eq_true.mpr ⟨rule, declared.authored, by simp [declared.declared]⟩
  rw [noAlgebra] at declares
  cases declares

/-- **Each generator is a permutation** when no equation is authored and no algebra is declared. -/
theorem generator_bagStep (noEquations : language.equations = []) (noAlgebra : language.hasAlgebraDeclarations = false)
    {source target : Pattern} (generator : Generator relEnv language source target) : BagStep source target := by
  rcases generator with authored | derived
  · cases authored with
    | forward member _ _ _ => rw [noEquations] at member; cases member
    | reverse member _ _ _ => rw [noEquations] at member; cases member
    | declared member _ _ => rw [noEquations] at member; cases member
    | premised member _ _ _ => rw [noEquations] at member; cases member
  · cases derived with
    | bagPerm _ _ permutation => exact .permute rfl permutation
    | setPerm _ _ permutation => exact .permute rfl permutation
    | setDedup _ _ => exact .members fun a => by simp
    | flatten declared _ _ => exact (no_algebraRule noAlgebra declared).elim
    | singleton declared _ _ => exact (no_algebraRule noAlgebra declared).elim
    | unitElim declared _ _ => exact (no_algebraRule noAlgebra declared).elim
    | emptyUnit declared _ _ => exact (no_algebraRule noAlgebra declared).elim

/-- **Equivalent terms have the same canonical form.** -/
theorem canon_eq_of_equivalent (noEquations : language.equations = [])
    (noAlgebra : language.hasAlgebraDeclarations = false) {first second : Pattern}
    (equivalent : ObjectEquivalent relEnv language .syntax first second) : canon first = canon second := by
  induction equivalent with
  | rel _ _ step =>
    obtain ⟨_, _, step⟩ := step
    cases step with
    | inContext context generator =>
      exact (bagStep_fill context (generator_bagStep noEquations noAlgebra generator)).canon_eq
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first second => exact first.trans second

/-- **Sorting every bag gives canonical forms on the domain**, which is read off them. -/
theorem canonicalDetermined (noEquations : language.equations = [])
    (noAlgebra : language.hasAlgebraDeclarations = false) :
    CanonicalDetermined relEnv language sortBags (domain language) := by
  rw [sortBags_eq_canon]
  exact {
    object := fun admitted => by
      simp only [domain, sortBags_eq_canon, Bool.and_eq_true] at admitted
      exact (canon_object _).symm.trans admitted.1.1
    determined := fun term => by simp only [domain, sortBags_eq_canon, canon_idempotent]
    equivalent := fun admitted => by
      simp only [domain, sortBags_eq_canon, Bool.and_eq_true] at admitted
      exact equivalent_canon _ ((canon_object _).symm.trans admitted.1.1) ((canon_setFree _).symm.trans admitted.1.2)
        admitted.2
    same := fun _ equivalent => canon_eq_of_equivalent noEquations noAlgebra equivalent
    closed := fun _ => canon_wellScoped _ 0 }

/-- **Sorting every bag gives canonical forms on the domain.** -/
theorem canonical (noEquations : language.equations = []) (noAlgebra : language.hasAlgebraDeclarations = false) :
    Canonical relEnv language sortBags (domain language) :=
  (canonicalDetermined noEquations noAlgebra).canonical

/-! ## Matching commutes with sorting -/

/-- Every capture replaced by its canonical form. -/
def canonBindings (bindings : Bindings) : Bindings := bindings.map fun entry => (entry.1, canon entry.2)

theorem find?_canonBindings (bindings : Bindings) (name : String) :
    (canonBindings bindings).find? (fun entry : String × Pattern => entry.1 == name) =
      (bindings.find? (fun entry : String × Pattern => entry.1 == name)).map fun entry => (entry.1, canon entry.2) := by
  simp only [canonBindings, List.find?_map]
  rfl

/-- **Merging commutes with taking canonical forms**: equal captures stay equal. -/
theorem mergeBindings_canon : ∀ (second : Bindings) {first result : Bindings},
    mergeBindings first second = some result →
      mergeBindings (canonBindings first) (canonBindings second) = some (canonBindings result)
  | [], first, result, merged => by
    simp only [mergeBindings, List.foldlM_nil] at merged
    cases merged
    rfl
  | (name, value) :: rest, first, result, merged => by
    have unfold : ∀ (initial : Bindings) (entries : List (String × Pattern)) (entry : String × Pattern),
        mergeBindings initial (entry :: entries) =
          (match initial.find? (fun item : String × Pattern => item.1 == entry.1) with
            | none => some (entry :: initial)
            | some (_, existing) => if existing == entry.2 then some initial else none).bind
            fun accumulated => mergeBindings accumulated entries := by
      intro initial entries entry
      obtain ⟨entryName, entryValue⟩ := entry
      rfl
    rw [unfold] at merged
    rw [show canonBindings ((name, value) :: rest) = (name, canon value) :: canonBindings rest from rfl, unfold,
      find?_canonBindings]
    cases found : first.find? (·.1 == name) with
    | none =>
      rw [found] at merged
      exact mergeBindings_canon rest merged
    | some entry =>
      obtain ⟨entryName, existing⟩ := entry
      rw [found] at merged
      by_cases same : existing = value
      · subst same
        simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some, Option.map_some] at merged ⊢
        exact mergeBindings_canon rest merged
      · simp [beq_iff_eq, same] at merged

mutual
/-- **A match at a term with no set is a match at its canonical form**, with canonical captures. -/
theorem matchRel_canon : ∀ (pattern term : Pattern) (bindings : Bindings), setFree term = true →
    MatchRel pattern term bindings → MatchRel pattern (canon term) (canonBindings bindings)
  | .fvar _, _, _, _, matched => by
    cases matched
    exact .fvar
  | .bvar _, _, _, _, matched => by
    cases matched
    rw [canon]
    exact .bvar
  | .apply label patterns, _, bindings, free, matched => by
    cases matched with
    | apply arguments lengths =>
      rename_i terms
      rw [canon_apply]
      exact .apply (matchArgsRel_canon patterns terms bindings (setFreeList_iff.mp free) arguments)
        (by rw [List.length_map]; exact lengths)
  | .lambda _ body, _, bindings, free, matched => by
    cases matched with
    | lambda inner =>
      rw [canon]
      exact .lambda (matchRel_canon body _ bindings free inner)
  | .multiLambda _ _ body, _, bindings, free, matched => by
    cases matched with
    | multiLambda inner =>
      rw [canon]
      exact .multiLambda (matchRel_canon body _ bindings free inner)
  | .collection kind patterns rest, _, bindings, free, matched => by
    cases matched with
    | collection notVector bag =>
      rename_i terms termRest
      obtain ⟨notSet, frees⟩ := setFree_collection free
      have bagKind : kind = .hashBag := by cases kind <;> simp_all
      subst bagKind
      rw [canon_collection, arrange_bag]
      refine .collection notVector (matchBagRel_canon patterns rest terms (sortLex (terms.map canon)) bindings frees
        (sortLex_perm _) (sortLex_pairwise _) ?_ bag)
      intro other member
      obtain ⟨term, _, rfl⟩ := List.mem_map.mp ((sortLex_perm _).subset member)
      exact canon_idempotent term
    | vector arguments =>
      rename_i terms termRest
      obtain ⟨_, frees⟩ := setFree_collection free
      rw [canon_collection, arrange_vec]
      exact .vector (matchArgsRel_canon patterns terms bindings frees arguments)
    | vectorRest prefixMatch merged =>
      rename_i prefixBindings name terms termRest
      obtain ⟨_, frees⟩ := setFree_collection free
      rw [canon_collection, arrange_vec]
      refine .vectorRest (prefixBindings := canonBindings prefixBindings) ?_ ?_
      · rw [← List.map_take]
        exact matchArgsRel_canon patterns (terms.take patterns.length) prefixBindings
          (fun term member => frees term (List.mem_of_mem_take member)) prefixMatch
      · have canonMerged := mergeBindings_canon _ merged
        simpa [canonBindings, canon_collection, arrange_vec, List.map_drop] using canonMerged
  | .subst body replacement, _, bindings, free, matched => by
    cases matched with
    | subst bodyMatch replacementMatch merged =>
      rename_i termBody first termReplacement second
      simp only [setFree, Bool.and_eq_true] at free
      rw [canon]
      exact .subst (matchRel_canon body termBody first free.1 bodyMatch)
        (matchRel_canon replacement termReplacement second free.2 replacementMatch) (mergeBindings_canon _ merged)
termination_by pattern => sizeOf pattern

/-- Argument lists. -/
theorem matchArgsRel_canon : ∀ (patterns terms : List Pattern) (bindings : Bindings),
    (∀ term ∈ terms, setFree term = true) →
    MatchArgsRel patterns terms bindings → MatchArgsRel patterns (terms.map canon) (canonBindings bindings)
  | [], _, _, _, matched => by
    cases matched
    exact .nil
  | pattern :: patterns, _, _, free, matched => by
    cases matched with
    | cons head tail merged =>
      rename_i term headBindings terms tailBindings
      exact .cons (matchRel_canon pattern term headBindings (free term List.mem_cons_self) head)
        (matchArgsRel_canon patterns terms tailBindings (fun other member => free other (List.mem_cons_of_mem _ member))
          tail)
        (mergeBindings_canon _ merged)
termination_by patterns => sizeOf patterns

/-- **Bags**: a selection from a bag's elements has a counterpart among the sorted canonical elements, and
the rest captures the sorted remainder. -/
theorem matchBagRel_canon : ∀ (patterns : List Pattern) (rest : Option String) (terms others : List Pattern)
    (bindings : Bindings), (∀ term ∈ terms, setFree term = true) → others.Perm (terms.map canon) →
    others.Pairwise PatternLe → (∀ other ∈ others, canon other = other) →
    MatchBagRel patterns rest .hashBag terms bindings → MatchBagRel patterns rest .hashBag others (canonBindings bindings)
  | [], none, _, others, _, _, perm, _, _, matched => by
    cases matched
    rw [List.map_nil, List.perm_nil] at perm
    subst perm
    exact .nilNoRest
  | [], some _, terms, others, _, _, perm, sorted, _, matched => by
    cases matched
    have arranged : others = sortLex (terms.map canon) :=
      List.Perm.eq_of_pairwise' sorted (sortLex_pairwise _) (perm.trans (sortLex_perm _).symm)
    simp only [canonBindings, List.map_cons, List.map_nil, canon_collection, arrange_bag, ← arranged]
    exact .nilRest
  | pattern :: patterns, rest, terms, others, _, free, perm, sorted, fixed, matched => by
    cases matched with
    | cons index within head tail merged =>
      rename_i headBindings restBindings
      have othersFixed : others.map canon = others := by
        conv_rhs => rw [← List.map_id others]
        exact List.map_congr_left fixed
      obtain ⟨partner, partnerWithin, same, remainder⟩ :=
        select_partner (targets := terms) (others := others) (by rw [othersFixed]; exact perm.symm) within
      have atPartner : canon terms[index] = others[partner] :=
        (show canon terms[index] = canon others[partner] from same).trans (fixed _ (List.getElem_mem partnerWithin))
      have head' := matchRel_canon pattern terms[index] headBindings (free _ (List.getElem_mem within)) head
      rw [atPartner] at head'
      have eraseFixed : (others.eraseIdx partner).map canon = others.eraseIdx partner := by
        conv_rhs => rw [← List.map_id (others.eraseIdx partner)]
        exact List.map_congr_left fun other member => fixed other (List.mem_of_mem_eraseIdx member)
      have tail' := matchBagRel_canon patterns rest (terms.eraseIdx index) (others.eraseIdx partner) restBindings
        (fun other member => free other (List.mem_of_mem_eraseIdx member))
        (by rw [← eraseFixed]; exact remainder.symm)
        (sorted.sublist (List.eraseIdx_sublist _ _))
        (fun other member => fixed other (List.mem_of_mem_eraseIdx member))
        tail
      exact .cons partner partnerWithin head' tail' (mergeBindings_canon _ merged)
termination_by patterns => sizeOf patterns
end

/-! ## Instantiation respects sorting -/

/-- Bindings with the same names, in order, and captures with the same canonical forms. -/
def BindingsSame (left right : Bindings) : Prop :=
  List.Forall₂ (fun first second => first.1 = second.1 ∧ Same first.2 second.2) left right

theorem BindingsSame.symm {left right : Bindings} (same : BindingsSame left right) : BindingsSame right left := by
  induction same with
  | nil => exact .nil
  | cons head _ ih => exact .cons ⟨head.1.symm, head.2.symm⟩ ih

theorem bindingsSame_canon (bindings : Bindings) : BindingsSame (canonBindings bindings) bindings := by
  induction bindings with
  | nil => exact .nil
  | cons entry rest ih => exact .cons ⟨rfl, canon_idempotent entry.2⟩ ih

theorem find?_same {left right : Bindings} (same : BindingsSame left right) (name : String) :
    (left.find? (·.1 == name) = none ∧ right.find? (·.1 == name) = none) ∨
      ∃ first second, left.find? (·.1 == name) = some first ∧ right.find? (·.1 == name) = some second ∧
        first.1 = second.1 ∧ Same first.2 second.2 := by
  induction same with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons heads tail ih =>
    rename_i first second _ _
    by_cases hit : first.1 = name
    · have hit' : second.1 = name := heads.1 ▸ hit
      exact Or.inr ⟨first, second, by simp [hit], by simp [hit'], heads⟩
    · have miss' : ¬ second.1 = name := heads.1 ▸ hit
      simpa [List.find?_cons, hit, miss'] using ih

/-- A value that is not a collection without a rest variable leaves a rest variable unresolved. -/
theorem restSplice_other (lhs : Pattern) {bindings : Bindings} (depth : ℕ) (kind : CollType) {name : String}
    {entry : String × Pattern} (found : bindings.find? (·.1 == name) = some entry)
    (other : ∀ boundKind elements, entry.2 ≠ .collection boundKind elements none) :
    restSplice lhs bindings depth kind (some name) = ([], some name) := by
  obtain ⟨entryName, value⟩ := entry
  simp only [restSplice, found]
  split
  · rename_i heq
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    exact absurd heq.2 (other _ _)
  · rfl

/-- What a rest variable bound to a collection splices. -/
theorem restSplice_collection (lhs : Pattern) {bindings : Bindings} (depth : ℕ) (kind boundKind : CollType)
    {name entryName : String} {elements : List Pattern}
    (found : bindings.find? (·.1 == name) = some (entryName, .collection boundKind elements none)) :
    restSplice lhs bindings depth kind (some name) =
      if boundKind == kind then
        ((match captureDepth name 0 lhs with
          | some captured => elements.map (Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars 0 (depth - captured))
          | none => elements), none)
      else ([], some name) := by
  simp only [restSplice, found]
  rfl

/-- Two values with the same canonical form are both collections without a rest variable, of one kind and
with elements presenting the same collection, or neither is. -/
theorem shape_same {first second : Pattern} (same : Same first second) :
    (∃ kind elements others, first = .collection kind elements none ∧ second = .collection kind others none ∧
        arrange kind (elements.map canon) = arrange kind (others.map canon)) ∨
      ((∀ kind elements, first ≠ .collection kind elements none) ∧
        (∀ kind elements, second ≠ .collection kind elements none)) := by
  cases first with
  | collection kind elements rest =>
    obtain ⟨others, rfl, arranged⟩ := same_collection same
    cases rest with
    | none => exact Or.inl ⟨kind, elements, others, rfl, rfl, arranged⟩
    | some _ => exact Or.inr ⟨fun _ _ => by simp, fun _ _ => by simp⟩
  | _ =>
    refine Or.inr ⟨fun _ _ => by simp, fun kind elements equal => ?_⟩
    subst equal
    obtain ⟨_, impossible, _⟩ := same_collection same.symm
    cases impossible

/-- Re-presenting a captured value preserves the kind of a splice and
the existence of each successful declared result. -/
theorem BindingsSame.cover {a b : Bindings} {r : RewriteRule} (same : BindingsSame a b)
    (sufficient : CoverRight r a) : CoverRight r b := by
  intro o inside
  obtain ⟨v,f,k⟩ := sufficient o inside
  unfold Bindings.lookup at f
  rcases find?_same same o.occurrence.name with ⟨none,_⟩ | ⟨x,y,h,g,_,alike⟩
  · rw [none] at f; cases f
  rw [h] at f
  cases Option.some.inj f
  refine ⟨y.2,by simp [Bindings.lookup,g],?_⟩
  intro kind present
  obtain ⟨xs,eq⟩ := k kind present
  change x.2 = _ at eq
  rw [eq] at alike
  obtain ⟨ys,other,_⟩ := same_collection alike
  exact ⟨ys,other⟩

theorem BindingsSame.complete {a b : Bindings} {r : RewriteRule} (same : BindingsSame a b)
    (enough : Fixed.CompleteRight r a) : Fixed.CompleteRight r b :=
  fun spec named => ⟨(enough spec named).1,fun reads => same.cover ((enough spec named).2 reads)⟩

/-- A proof at an equivalent presentation is listed as soon as the
scoped search certifies coverage at that very subject. -/
theorem listed {l : LanguageDef.Source} {n : ℕ} {s t : Pattern} {w : Witness}
    (complete : ruleEnough relEnv l n LanguageReading.syntax.rules s)
    (valid : StepValid relEnv l s w t) :
    (w,t) ∈ ruleSteps relEnv l n LanguageReading.syntax.rules s :=
  Mettapedia.GSLT.Compilation.Correctness.ScopedSearch.steps_complete relEnv l complete valid

theorem forall₂_map_of {f g : Pattern → Pattern} {relation : Pattern → Pattern → Prop} :
    ∀ {items : List Pattern}, (∀ item ∈ items, relation (f item) (g item)) →
      List.Forall₂ relation (items.map f) (items.map g)
  | [], _ => .nil
  | item :: _, each => .cons (each item List.mem_cons_self)
      (forall₂_map_of fun other member => each other (List.mem_cons_of_mem _ member))

/-- Lifting respects permutation-equality. -/
theorem lift_same {left right : Pattern} (same : Same left right) (cutoff shift : ℕ) :
    Same (Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars cutoff shift left)
      (Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars cutoff shift right) :=
  same_map (fun step => same_of_bagStep (step.liftBVars cutoff shift)) same

/-- Spliced elements present the same collection when the bound collections do. -/
theorem spliced_presents (kind : CollType) (transform : Pattern → Pattern)
    (respects : ∀ {a b : Pattern}, Same a b → Same (transform a) (transform b)) {elements others : List Pattern}
    (arranged : arrange kind (elements.map canon) = arrange kind (others.map canon)) :
    arrange kind ((elements.map transform).map canon) = arrange kind ((others.map transform).map canon) := by
  have through : ∀ items : List Pattern,
      (items.map transform).map canon = (items.map canon).map (canon ∘ transform) := by
    intro items
    simp only [List.map_map]
    exact List.map_congr_left fun item _ => respects (canon_idempotent item).symm
  rw [through, through]
  exact arrange_eq_of_presents ((arrange_eq arranged).map _)

/-- **Captures with the same canonical forms give right sides with the same canonical form.** -/
theorem applyBindingsScoped_same (lhs : Pattern) {left right : Bindings} (same : BindingsSame left right) :
    ∀ (depth : ℕ) (pattern : Pattern),
      Same (applyBindingsScoped lhs left depth pattern) (applyBindingsScoped lhs right depth pattern)
  | depth, .fvar name => by
    simp only [applyBindingsScoped]
    rcases find?_same same name with ⟨leftNone, rightNone⟩ |
        ⟨⟨_, firstValue⟩, ⟨_, secondValue⟩, leftFound, rightFound, _, sameValue⟩
    · rw [leftNone, rightNone]
      exact same_refl _
    · rw [leftFound, rightFound]
      cases captureDepth name 0 lhs with
      | none => exact sameValue
      | some captured => exact lift_same sameValue 0 (depth - captured)
  | _, .bvar _ => same_refl _
  | depth, .apply label arguments => by
    rw [applyBindingsScoped_apply, applyBindingsScoped_apply]
    refine same_apply_congr label (forall₂_map_of fun argument member => ?_)
    have : sizeOf argument < sizeOf (Pattern.apply label arguments) := by
      have := List.sizeOf_lt_of_mem member; simp only [Pattern.apply.sizeOf_spec]; omega
    exact applyBindingsScoped_same lhs same depth argument
  | depth, .lambda binder body => by
    simp only [applyBindingsScoped]
    exact same_lambda_congr binder (applyBindingsScoped_same lhs same (depth + 1) body)
  | depth, .multiLambda arity binders body => by
    simp only [applyBindingsScoped]
    exact same_multiLambda_congr arity binders (applyBindingsScoped_same lhs same (depth + arity) body)
  | depth, .subst body replacement => by
    simp only [applyBindingsScoped]
    exact instantiateBVar_same (applyBindingsScoped_same lhs same depth replacement)
      (applyBindingsScoped_same lhs same (depth + 1) body)
  | depth, .collection kind elements rest => by
    simp only [applyBindingsScoped, applyBindingsScopedList_eq_map]
    have pointwise : List.Forall₂ Same (elements.map (applyBindingsScoped lhs left depth))
        (elements.map (applyBindingsScoped lhs right depth)) := forall₂_map_of fun element member =>
      have : sizeOf element < sizeOf (Pattern.collection kind elements rest) := by
        have := List.sizeOf_lt_of_mem member; simp only [Pattern.collection.sizeOf_spec]; omega
      applyBindingsScoped_same lhs same depth element
    cases rest with
    | none =>
      simp only [restSplice, List.append_nil]
      exact same_collection_congr kind none pointwise
    | some name =>
      rcases find?_same same name with ⟨leftNone, rightNone⟩ |
          ⟨⟨firstName, firstValue⟩, ⟨secondName, secondValue⟩, leftFound, rightFound, _, sameValue⟩
      · simp only [restSplice, leftNone, rightNone, List.append_nil]
        exact same_collection_congr kind (some name) pointwise
      · rcases shape_same sameValue with ⟨boundKind, firstElements, secondElements, rfl, rfl, arranged⟩ |
            ⟨firstOther, secondOther⟩
        · rw [restSplice_collection lhs depth kind boundKind leftFound,
            restSplice_collection lhs depth kind boundKind rightFound]
          by_cases sameKind : boundKind = kind
          · subst sameKind
            simp only [beq_self_eq_true, ↓reduceIte]
            refine same_splice boundKind pointwise ?_
            cases captureDepth name 0 lhs with
            | none => exact arranged
            | some captured =>
              exact spliced_presents boundKind _ (fun same => lift_same same 0 (depth - captured)) arranged
          · have different : (boundKind == kind) = false := by simpa using sameKind
            simp only [different, Bool.false_eq_true, ↓reduceIte, List.append_nil]
            exact same_collection_congr kind (some name) pointwise
        · rw [restSplice_other lhs depth kind leftFound firstOther,
            restSplice_other lhs depth kind rightFound secondOther]
          simp only [List.append_nil]
          exact same_collection_congr kind (some name) pointwise
termination_by _ pattern => sizeOf pattern

/-! ## The capture convention respects sorting

Moving a value between depths lifts it or lowers it (`ReferenceStep.moveBVars`). A permutation inside a bag or a
re-presentation of a set renames no bound variable, so it lowers exactly when its source does, to a step of the same kind
(`lowerBVars?_bagStep`); permutation-equal values move to permutation-equal values (`moveBVars_same`), and the capture
convention gives permutation-equal instances at permutation-equal captures (`applyBindingsMoved?_same`). -/

section Moving

theorem lowerBVarsList?_eq_some_iff {cutoff shift : ℕ} : ∀ (patterns lowered : List Pattern),
    Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVarsList? cutoff shift patterns = some lowered ↔
      List.Forall₂ (fun pattern image => Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars? cutoff shift pattern =
        some image) patterns lowered
  | [], lowered => by
      cases lowered <;> simp [Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVarsList?]
  | pattern :: patterns, lowered => by
      constructor
      · intro found
        simp only [Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVarsList?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
        obtain ⟨image, imageFound, rest, restFound, rfl⟩ := found
        exact .cons imageFound ((lowerBVarsList?_eq_some_iff patterns rest).mp restFound)
      · intro found
        cases found with
        | cons head tail =>
            simp only [Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVarsList?, head, Option.bind_some,
              (lowerBVarsList?_eq_some_iff patterns _).mpr tail, Option.map_some]

/-- What a list a function maps to holds: the images of the list's patterns. -/
theorem mem_of_forall₂_some {g : Pattern → Option Pattern} :
    ∀ {inputs outputs : List Pattern}, List.Forall₂ (fun value image => g value = some image) inputs outputs →
      ∀ image, image ∈ outputs ↔ ∃ value ∈ inputs, g value = some image
  | _, _, .nil, image => by simp
  | _, _, .cons head tail, image => by
      simp only [List.mem_cons, mem_of_forall₂_some tail image, exists_eq_or_imp]
      constructor
      · rintro (rfl | inner)
        · exact .inl head
        · exact .inr inner
      · rintro (here | inner)
        · exact .inl (Option.some.inj (here.symm.trans head))
        · exact .inr inner

/-- A pattern of a list a function maps has an image. -/
theorem exists_of_mem_forall₂ {g : Pattern → Option Pattern} :
    ∀ {inputs outputs : List Pattern}, List.Forall₂ (fun value image => g value = some image) inputs outputs →
      ∀ {value : Pattern}, value ∈ inputs → ∃ image, g value = some image
  | _, _, .nil, _, inside => absurd inside List.not_mem_nil
  | _, _, .cons head tail, _, inside => by
      rcases List.mem_cons.mp inside with rfl | later
      · exact ⟨_, head⟩
      · exact exists_of_mem_forall₂ tail later

/-- A list every pattern of which lowers is lowered. -/
theorem forall₂_lower_of_forall {cutoff shift : ℕ} : ∀ {patterns : List Pattern},
    (∀ pattern ∈ patterns, ∃ image, Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars? cutoff shift pattern =
      some image) →
      ∃ lowered, List.Forall₂ (fun pattern image => Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars? cutoff shift
        pattern = some image) patterns lowered
  | [], _ => ⟨[], .nil⟩
  | pattern :: patterns, each => by
      obtain ⟨image, found⟩ := each pattern List.mem_cons_self
      obtain ⟨rest, restFound⟩ := forall₂_lower_of_forall fun other inside => each other (List.mem_cons_of_mem _ inside)
      exact ⟨image :: rest, .cons found restFound⟩

theorem forall₂_append_of {R : Pattern → Pattern → Prop} :
    ∀ {first firstImages second secondImages : List Pattern}, List.Forall₂ R first firstImages →
      List.Forall₂ R second secondImages → List.Forall₂ R (first ++ second) (firstImages ++ secondImages)
  | _, _, _, _, .nil, rest => rest
  | _, _, _, _, .cons head tail, rest => .cons head (forall₂_append_of tail rest)

/-- Lowering a list with one pattern changed. -/
theorem forall₂_lower_middle {cutoff shift : ℕ} {argument : Pattern} {after : List Pattern} :
    ∀ {before lowered : List Pattern},
      List.Forall₂ (fun pattern image => Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars? cutoff shift pattern = some image) (before ++ argument :: after)
        lowered →
      ∃ before' image after', lowered = before' ++ image :: after' ∧
        List.Forall₂ (fun pattern image => Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars? cutoff shift pattern = some image) before before' ∧
        Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars? cutoff shift argument = some image ∧
        List.Forall₂ (fun pattern image => Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars? cutoff shift pattern = some image) after after'
  | [], _, found => by
      cases found with
      | cons head tail => exact ⟨[], _, _, rfl, .nil, head, tail⟩
  | first :: before, _, found => by
      cases found with
      | cons head tail =>
          obtain ⟨before', image, after', rfl, beforeFound, argumentFound, afterFound⟩ := forall₂_lower_middle tail
          exact ⟨_ :: before', image, after', rfl, .cons head beforeFound, argumentFound, afterFound⟩

/-- **A bag step lowers with its source**: lowering renames no binder a permutation moves, so the lowered terms are
related by a step of the same kind. -/
theorem lowerBVars?_bagStep {left right : Pattern} (step : BagStep left right) (shift : ℕ) :
    ∀ (cutoff : ℕ) {lowered : Pattern}, Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars? cutoff shift left = some lowered →
      ∃ other, Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars? cutoff shift right = some other ∧ BagStep lowered other := by
  induction step with
  | @permute kind elements permuted rest unordered permutation =>
      intro cutoff lowered found
      simp only [Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars?, Option.map_eq_some_iff] at found
      obtain ⟨images, imagesFound, rfl⟩ := found
      rw [lowerBVarsList?_eq_some_iff] at imagesFound
      obtain ⟨others, othersFound, othersPerm⟩ := List.perm_comp_forall₂ permutation.symm imagesFound
      refine ⟨.collection kind others rest, ?_, .permute unordered othersPerm.symm⟩
      simp only [Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars?, Option.map_eq_some_iff]
      exact ⟨others, (lowerBVarsList?_eq_some_iff _ _).mpr othersFound, rfl⟩
  | @members elements others rest same =>
      intro cutoff lowered found
      simp only [Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars?, Option.map_eq_some_iff] at found
      obtain ⟨images, imagesFound, rfl⟩ := found
      rw [lowerBVarsList?_eq_some_iff] at imagesFound
      obtain ⟨otherImages, otherFound⟩ := forall₂_lower_of_forall fun other inside =>
        exists_of_mem_forall₂ imagesFound ((same other).mpr inside)
      refine ⟨.collection .hashSet otherImages rest, ?_, .members fun image => ?_⟩
      · simp only [Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars?, Option.map_eq_some_iff]
        exact ⟨otherImages, (lowerBVarsList?_eq_some_iff _ _).mpr otherFound, rfl⟩
      · rw [mem_of_forall₂_some imagesFound, mem_of_forall₂_some otherFound]
        exact ⟨fun ⟨pattern, inside, image⟩ => ⟨pattern, (same pattern).mp inside, image⟩,
          fun ⟨pattern, inside, image⟩ => ⟨pattern, (same pattern).mpr inside, image⟩⟩
  | @apply label before after argument changed _ ih =>
      intro cutoff lowered found
      simp only [Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars?, Option.map_eq_some_iff] at found
      obtain ⟨images, imagesFound, rfl⟩ := found
      rw [lowerBVarsList?_eq_some_iff] at imagesFound
      obtain ⟨before', image, after', rfl, beforeFound, argumentFound, afterFound⟩ := forall₂_lower_middle imagesFound
      obtain ⟨changedImage, changedFound, stepped⟩ := ih cutoff argumentFound
      refine ⟨.apply label (before' ++ changedImage :: after'), ?_, .apply stepped⟩
      simp only [Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars?, Option.map_eq_some_iff]
      exact ⟨_, (lowerBVarsList?_eq_some_iff _ _).mpr (forall₂_append_of beforeFound (.cons changedFound afterFound)),
        rfl⟩
  | @lambda binder body changed _ ih =>
      intro cutoff lowered found
      simp only [Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars?, Option.map_eq_some_iff] at found
      obtain ⟨body', bodyFound, rfl⟩ := found
      obtain ⟨changed', changedFound, stepped⟩ := ih (cutoff + 1) bodyFound
      exact ⟨_, by simp only [Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars?, changedFound, Option.map_some], .lambda stepped⟩
  | @multiLambda arity binders body changed _ ih =>
      intro cutoff lowered found
      simp only [Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars?, Option.map_eq_some_iff] at found
      obtain ⟨body', bodyFound, rfl⟩ := found
      obtain ⟨changed', changedFound, stepped⟩ := ih (cutoff + arity) bodyFound
      exact ⟨_, by simp only [Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars?, changedFound, Option.map_some], .multiLambda stepped⟩
  | @substBody body changed replacement _ ih =>
      intro cutoff lowered found
      simp only [Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
      obtain ⟨body', bodyFound, replacement', replacementFound, rfl⟩ := found
      obtain ⟨changed', changedFound, stepped⟩ := ih (cutoff + 1) bodyFound
      exact ⟨.subst changed' replacement', by
        simp only [Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars?, changedFound, replacementFound, Option.bind_some, Option.map_some], .substBody stepped⟩
  | @substReplacement body replacement changed _ ih =>
      intro cutoff lowered found
      simp only [Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
      obtain ⟨body', bodyFound, replacement', replacementFound, rfl⟩ := found
      obtain ⟨changed', changedFound, stepped⟩ := ih cutoff replacementFound
      exact ⟨.subst body' changed', by
        simp only [Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars?, bodyFound, changedFound, Option.bind_some, Option.map_some], .substReplacement stepped⟩
  | @element kind before after element changed rest _ ih =>
      intro cutoff lowered found
      simp only [Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars?, Option.map_eq_some_iff] at found
      obtain ⟨images, imagesFound, rfl⟩ := found
      rw [lowerBVarsList?_eq_some_iff] at imagesFound
      obtain ⟨before', image, after', rfl, beforeFound, elementFound, afterFound⟩ := forall₂_lower_middle imagesFound
      obtain ⟨changedImage, changedFound, stepped⟩ := ih cutoff elementFound
      refine ⟨.collection kind (before' ++ changedImage :: after') rest, ?_, .element stepped⟩
      simp only [Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars?, Option.map_eq_some_iff]
      exact ⟨_, (lowerBVarsList?_eq_some_iff _ _).mpr (forall₂_append_of beforeFound (.cons changedFound afterFound)),
        rfl⟩

/-- **Permutation-equal terms lower alike.** -/
theorem lowerBVars?_same {left right : Pattern} (same : Same left right) (cutoff shift : ℕ) {lowered : Pattern}
    (found : Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars? cutoff shift left = some lowered) :
    ∃ other, Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars? cutoff shift right = some other ∧ Same lowered other := by
  have chain := eqvGen_reflTransGen ((canon_iff _ _).mp same)
  clear same
  induction chain with
  | refl => exact ⟨lowered, found, rfl⟩
  | tail _ step ih =>
      obtain ⟨middle, middleFound, sameMiddle⟩ := ih
      obtain ⟨other, otherFound, stepped⟩ := lowerBVars?_bagStep step shift cutoff middleFound
      exact ⟨other, otherFound, sameMiddle.trans (same_of_bagStep stepped)⟩

/-- **Permutation-equal values move alike.** -/
theorem moveBVars_same {left right : Pattern} (same : Same left right) (capture use : ℕ) {moved : Pattern}
    (found : moveBVars capture use left = some moved) :
    ∃ other, moveBVars capture use right = some other ∧ Same moved other := by
  unfold moveBVars at found ⊢
  split at found
  · rename_i below
    cases found
    exact ⟨_, by simp only [below, ↓reduceIte], lift_same same 0 (use - capture)⟩
  · rename_i above
    simp only [above, ↓reduceIte]
    exact lowerBVars?_same same 0 (capture - use) found

/-- A traversal whose every step succeeds succeeds, with those results. -/
theorem mapM_of_forall₂ {f : Pattern → Option Pattern} :
    ∀ {inputs outputs : List Pattern}, List.Forall₂ (fun input output => f input = some output) inputs outputs →
      inputs.mapM f = some outputs
  | _, _, .nil => rfl
  | _, _, .cons head tail => by simp [List.mapM_cons, head, mapM_of_forall₂ tail]

/-- **The canonical form of a moved value** is that of its canonical form moved. -/
theorem canon_moveBVars {capture use : ℕ} {value moved : Pattern} (found : moveBVars capture use value = some moved) :
    (moveBVars capture use (canon value)).map canon = some (canon moved) := by
  obtain ⟨other, otherFound, same⟩ :=
    moveBVars_same ((canon_idempotent value).symm : Same value (canon value)) capture use found
  rw [otherFound, Option.map_some, Option.some.injEq]
  exact same.symm

/-- Moving values, read through their canonical forms. -/
theorem forall₂_canonMove {capture use : ℕ} :
    ∀ {values moved : List Pattern}, List.Forall₂ (fun value image => moveBVars capture use value = some image)
      values moved →
      List.Forall₂ (fun value image => (moveBVars capture use value).map canon = some image) (values.map canon)
        (moved.map canon)
  | _, _, .nil => .nil
  | _, _, .cons head tail => .cons (canon_moveBVars head) (forall₂_canonMove tail)

/-- Values whose canonical forms move, move to values with the canonical forms they moved to. -/
theorem lift_canonMove {capture use : ℕ} :
    ∀ {values : List Pattern} {images : List Pattern},
      List.Forall₂ (fun value image => (moveBVars capture use value).map canon = some image) (values.map canon)
        images →
      ∃ moved, List.Forall₂ (fun value image => moveBVars capture use value = some image) values moved ∧
        moved.map canon = images
  | [], _, found => by
      cases found
      exact ⟨[], .nil, rfl⟩
  | value :: values, _, found => by
      cases found with
      | cons head tail =>
          rename_i image images
          obtain ⟨canonMoved, canonFound, rfl⟩ := Option.map_eq_some_iff.mp head
          obtain ⟨other, otherFound, same⟩ :=
            moveBVars_same (canon_idempotent value : Same (canon value) value) capture use canonFound
          obtain ⟨moved, movedFound, movedCanon⟩ := lift_canonMove tail
          exact ⟨other :: moved, .cons otherFound movedFound, by rw [List.map_cons, movedCanon, ← same]⟩

/-- A deterministic step along collections presenting the same collection gives results presenting the same
collection. -/
theorem presents_forall₂ {g : Pattern → Option Pattern} :
    ∀ (kind : CollType) {first second images : List Pattern}, Presents kind first second →
      List.Forall₂ (fun value image => g value = some image) first images →
      ∃ others, List.Forall₂ (fun value image => g value = some image) second others ∧ Presents kind images others
  | .vec, _, _, images, presents, found => by
      cases presents
      exact ⟨images, found, rfl⟩
  | .hashBag, _, _, _, presents, found => by
      obtain ⟨others, othersFound, othersPerm⟩ := List.perm_comp_forall₂ (presents : List.Perm _ _).symm found
      exact ⟨others, othersFound, othersPerm.symm⟩
  | .hashSet, first, second, images, presents, found => by
      have members : ∀ value ∈ first, ∃ image, g value = some image :=
        fun _ inside => exists_of_mem_forall₂ found inside
      obtain ⟨others, othersFound⟩ : ∃ others, List.Forall₂ (fun value image => g value = some image) second others := by
        obtain ⟨others, computed⟩ := Mettapedia.Data.List.option_mapM_exists g second fun value inside =>
          members value (((presents : ∀ a, a ∈ first ↔ a ∈ second) value).mpr inside)
        exact ⟨others, Mettapedia.Data.List.option_mapM_forall₂ g second others computed⟩
      refine ⟨others, othersFound, fun image => ?_⟩
      rw [mem_of_forall₂_some found, mem_of_forall₂_some othersFound]
      exact ⟨fun ⟨value, inside, image⟩ => ⟨value, ((presents : ∀ a, a ∈ first ↔ a ∈ second) value).mp inside, image⟩,
        fun ⟨value, inside, image⟩ => ⟨value, ((presents : ∀ a, a ∈ first ↔ a ∈ second) value).mpr inside, image⟩⟩

/-- **Moved elements of collections presenting the same collection present the same collection.** -/
theorem mapM_moveBVars_presents (kind : CollType) (capture use : ℕ) {elements others moved : List Pattern}
    (arranged : arrange kind (elements.map canon) = arrange kind (others.map canon))
    (found : elements.mapM (moveBVars capture use) = some moved) :
    ∃ otherMoved, others.mapM (moveBVars capture use) = some otherMoved ∧
      arrange kind (moved.map canon) = arrange kind (otherMoved.map canon) := by
  have canonFound := forall₂_canonMove (Mettapedia.Data.List.option_mapM_forall₂ _ _ _ found)
  obtain ⟨images, imagesFound, imagesPresent⟩ := presents_forall₂ kind (arrange_eq arranged) canonFound
  obtain ⟨otherMoved, otherFound, rfl⟩ := lift_canonMove imagesFound
  exact ⟨otherMoved, mapM_of_forall₂ otherFound, arrange_eq_of_presents imagesPresent⟩

/-- **What a rest splices, by the capture convention, at permutation-equal captures**: elements presenting the same
collection, and the same unresolved rest. -/
theorem restSpliceMoved?_same (lhs : Pattern) {left right : Bindings} (same : BindingsSame left right) (depth : ℕ)
    (kind : CollType) (rest : Option String) {spliced : List Pattern × Option String}
    (found : restSpliceMoved? lhs left depth kind rest = some spliced) :
    ∃ other, restSpliceMoved? lhs right depth kind rest = some other ∧
      arrange kind (spliced.1.map canon) = arrange kind (other.1.map canon) ∧ spliced.2 = other.2 := by
  cases rest with
  | none =>
      simp only [restSpliceMoved?, Option.some.injEq] at found
      subst found
      exact ⟨([], none), rfl, rfl, rfl⟩
  | some name =>
      rcases find?_same same name with ⟨leftNone, rightNone⟩ |
          ⟨⟨firstName, firstValue⟩, ⟨secondName, secondValue⟩, leftFound, rightFound, _, sameValue⟩
      · simp only [restSpliceMoved?, leftNone, Option.some.injEq] at found
        subst found
        exact ⟨([], some name), by simp only [restSpliceMoved?, rightNone], rfl, rfl⟩
      · rcases shape_same sameValue with ⟨boundKind, firstElements, secondElements, rfl, rfl, arranged⟩ |
            ⟨firstOther, secondOther⟩
        · by_cases sameKind : boundKind = kind
          · subst sameKind
            cases captured : captureDepth name 0 lhs with
            | none =>
                simp only [restSpliceMoved?, leftFound, beq_self_eq_true, ↓reduceIte, captured,
                  Option.some.injEq] at found
                subst found
                exact ⟨(secondElements, none), by
                  simp only [restSpliceMoved?, rightFound, beq_self_eq_true, ↓reduceIte, captured], arranged, rfl⟩
            | some capture =>
                simp only [restSpliceMoved?, leftFound, beq_self_eq_true, ↓reduceIte, captured,
                  Option.map_eq_some_iff] at found
                obtain ⟨moved, movedFound, rfl⟩ := found
                obtain ⟨otherMoved, otherFound, otherArranged⟩ :=
                  mapM_moveBVars_presents boundKind capture depth arranged movedFound
                exact ⟨(otherMoved, none), by
                  simp only [restSpliceMoved?, rightFound, beq_self_eq_true, ↓reduceIte, captured, otherFound,
                    Option.map_some], otherArranged, rfl⟩
          · have different : (boundKind == kind) = false := by simpa using sameKind
            simp only [restSpliceMoved?, leftFound, different, Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq] at found
            subst found
            exact ⟨([], some name), by
              simp only [restSpliceMoved?, rightFound, different, Bool.false_eq_true, ↓reduceIte], rfl, rfl⟩
        · have leftSplice : restSpliceMoved? lhs left depth kind (some name) = some ([], some name) := by
            simp only [restSpliceMoved?, leftFound]
            split
            · rename_i heq
              simp only [Option.some.injEq, Prod.mk.injEq] at heq
              exact absurd heq.2 (firstOther _ _)
            · rfl
          have rightSplice : restSpliceMoved? lhs right depth kind (some name) = some ([], some name) := by
            simp only [restSpliceMoved?, rightFound]
            split
            · rename_i heq
              simp only [Option.some.injEq, Prod.mk.injEq] at heq
              exact absurd heq.2 (secondOther _ _)
            · rfl
          rw [leftSplice, Option.some.injEq] at found
          subst found
          exact ⟨([], some name), rightSplice, rfl, rfl⟩

mutual
/-- **The capture convention gives permutation-equal instances at permutation-equal captures**: an instance at one
exists exactly when one at the other does. -/
theorem applyBindingsMoved?_same (lhs : Pattern) {left right : Bindings} (same : BindingsSame left right) :
    ∀ (depth : ℕ) (pattern : Pattern) {instance_ : Pattern}, applyBindingsMoved? lhs left depth pattern = some instance_ →
      ∃ other, applyBindingsMoved? lhs right depth pattern = some other ∧ Same instance_ other
  | depth, .fvar name, instance_, found => by
      simp only [applyBindingsMoved?] at found ⊢
      rcases find?_same same name with ⟨leftNone, rightNone⟩ |
          ⟨⟨firstName, firstValue⟩, ⟨secondName, secondValue⟩, leftFound, rightFound, _, sameValue⟩
      · rw [leftNone, Option.some.injEq] at found
        subst found
        exact ⟨_, by rw [rightNone], rfl⟩
      · rw [leftFound] at found
        rw [rightFound]
        cases captured : captureDepth name 0 lhs with
        | none =>
            simp only [captured, Option.some.injEq] at found ⊢
            subst found
            exact ⟨_, rfl, sameValue⟩
        | some capture =>
            simp only [captured] at found ⊢
            exact moveBVars_same sameValue capture depth found
  | _, .bvar index, instance_, found => by
      simp only [applyBindingsMoved?, Option.some.injEq] at found
      subst found
      exact ⟨_, rfl, rfl⟩
  | depth, .apply label arguments, instance_, found => by
      simp only [applyBindingsMoved?, Option.map_eq_some_iff] at found
      obtain ⟨images, imagesFound, rfl⟩ := found
      obtain ⟨others, othersFound, pointwise⟩ := applyBindingsMovedList?_same lhs same depth arguments imagesFound
      exact ⟨.apply label others, by simp only [applyBindingsMoved?, othersFound, Option.map_some],
        same_apply_congr label pointwise⟩
  | depth, .lambda binder body, instance_, found => by
      simp only [applyBindingsMoved?, Option.map_eq_some_iff] at found
      obtain ⟨image, imageFound, rfl⟩ := found
      obtain ⟨other, otherFound, sameBody⟩ := applyBindingsMoved?_same lhs same (depth + 1) body imageFound
      exact ⟨.lambda binder other, by simp only [applyBindingsMoved?, otherFound, Option.map_some],
        same_lambda_congr binder sameBody⟩
  | depth, .multiLambda arity binders body, instance_, found => by
      simp only [applyBindingsMoved?, Option.map_eq_some_iff] at found
      obtain ⟨image, imageFound, rfl⟩ := found
      obtain ⟨other, otherFound, sameBody⟩ := applyBindingsMoved?_same lhs same (depth + arity) body imageFound
      exact ⟨.multiLambda arity binders other, by simp only [applyBindingsMoved?, otherFound, Option.map_some],
        same_multiLambda_congr arity binders sameBody⟩
  | depth, .subst body replacement, instance_, found => by
      simp only [applyBindingsMoved?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
      obtain ⟨replacementImage, replacementFound, bodyImage, bodyFound, rfl⟩ := found
      obtain ⟨replacementOther, replacementOtherFound, sameReplacement⟩ :=
        applyBindingsMoved?_same lhs same depth replacement replacementFound
      obtain ⟨bodyOther, bodyOtherFound, sameBody⟩ := applyBindingsMoved?_same lhs same (depth + 1) body bodyFound
      exact ⟨_, by simp only [applyBindingsMoved?, replacementOtherFound, bodyOtherFound, Option.bind_some,
        Option.map_some], instantiateBVar_same sameReplacement sameBody⟩
  | depth, .collection kind elements rest, instance_, found => by
      simp only [applyBindingsMoved?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
      obtain ⟨images, imagesFound, spliced, splicedFound, rfl⟩ := found
      obtain ⟨others, othersFound, pointwise⟩ := applyBindingsMovedList?_same lhs same depth elements imagesFound
      obtain ⟨otherSpliced, otherSplicedFound, arranged, sameRest⟩ :=
        restSpliceMoved?_same lhs same depth kind rest splicedFound
      refine ⟨.collection kind (others ++ otherSpliced.1) otherSpliced.2, by
        simp only [applyBindingsMoved?, othersFound, otherSplicedFound, Option.bind_some, Option.map_some], ?_⟩
      rw [sameRest]
      cases otherRest : otherSpliced.2 with
      | none => exact same_splice kind pointwise arranged
      | some name =>
          have splicedEmpty : spliced.1 = [] := by
            cases rest with
            | none =>
                simp only [restSpliceMoved?, Option.some.injEq] at splicedFound
                subst splicedFound
                rfl
            | some restName =>
                simp only [restSpliceMoved?] at splicedFound
                split at splicedFound
                · split at splicedFound
                  · split at splicedFound
                    · simp only [Option.map_eq_some_iff] at splicedFound
                      obtain ⟨_, _, rfl⟩ := splicedFound
                      simp [← sameRest] at otherRest
                    · simp only [Option.some.injEq] at splicedFound
                      subst splicedFound
                      simp [← sameRest] at otherRest
                  · simp only [Option.some.injEq] at splicedFound
                    subst splicedFound
                    rfl
                · simp only [Option.some.injEq] at splicedFound
                  subst splicedFound
                  rfl
          have otherEmpty : otherSpliced.1 = [] := by
            have length := arrange_eq arranged
            rw [splicedEmpty] at length
            cases kind with
            | vec => simpa using length.symm
            | hashBag => simpa using (length : List.Perm _ _).symm.length_eq
            | hashSet =>
                cases found : otherSpliced.1 with
                | nil => rfl
                | cons head tail =>
                    have inside := (length (canon head)).mpr (by simp [found])
                    simp at inside
          rw [splicedEmpty, otherEmpty]
          simp only [List.append_nil]
          exact same_collection_congr kind (some name) pointwise
termination_by _ pattern => sizeOf pattern

/-- The capture convention gives pointwise permutation-equal instances of a list at permutation-equal captures. -/
theorem applyBindingsMovedList?_same (lhs : Pattern) {left right : Bindings} (same : BindingsSame left right) :
    ∀ (depth : ℕ) (patterns : List Pattern) {instances : List Pattern},
      applyBindingsMovedList? lhs left depth patterns = some instances →
      ∃ others, applyBindingsMovedList? lhs right depth patterns = some others ∧ List.Forall₂ Same instances others
  | _, [], instances, found => by
      simp only [applyBindingsMovedList?, Option.some.injEq] at found
      subst found
      exact ⟨[], rfl, .nil⟩
  | depth, pattern :: patterns, instances, found => by
      simp only [applyBindingsMovedList?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
      obtain ⟨image, imageFound, images, imagesFound, rfl⟩ := found
      obtain ⟨other, otherFound, sameHead⟩ := applyBindingsMoved?_same lhs same depth pattern imageFound
      obtain ⟨others, othersFound, sameTail⟩ := applyBindingsMovedList?_same lhs same depth patterns imagesFound
      exact ⟨other :: others, by simp only [applyBindingsMovedList?, otherFound, othersFound, Option.bind_some,
        Option.map_some], .cons sameHead sameTail⟩
termination_by _ patterns => sizeOf patterns
end

end Moving



/-! ## Coherence -/

/-- A label reads only a rule witness's rule and the steps among its premises. -/
theorem admits_rule (label : StepLabel) (index : ℕ) (first second : Bindings) {premises premises' : List Witness}
    (steps : premiseStepsList premises = premiseStepsList premises') :
    label.admits (.rule index first premises) = label.admits (.rule index second premises') := by
  cases label <;> simp only [StepLabel.admits, ruleOf, steps]

/-- **A guard**: a relation query with no arguments. It reads no binding. -/
abbrev guard := RuleComparison.guard

/-- Sorting by a fixed-input calculation is licensed here by checking
the captures of each rule and every declared port of each guard. -/
def guardedRule (r : RewriteRule) : Bool :=
  RuleComparison.accepts RuleComparison.query r && r.premises.all guard

theorem guarded_reading (ok : language.rewrites.all guardedRule) (source : Pattern) :
    LocalReading relEnv language source := by
  apply RuleComparison.reading
  intro r m
  have ⟨valid,guards⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok r m)
  exact ⟨valid,.inl guards⟩

/-- A guard holds or fails whatever the bindings, and adds none. -/
theorem guard_result {bindings result : Bindings} {relation : String}
    (member : result ∈ premiseStepWithEnv relEnv language bindings (.relationQuery relation [])) :
    result = bindings ∧ ∀ other : Bindings, other ∈ premiseStepWithEnv relEnv language other (.relationQuery relation []) := by
  simp only [premiseStepWithEnv, relationQueryStep, List.map_nil, List.mem_flatMap, List.mem_filterMap] at member ⊢
  obtain ⟨tuple, inTuples, extension, matched, merged⟩ := member
  cases tuple with
  | nil =>
    simp only [matchRelationArgs, List.mem_singleton] at matched
    subst matched
    simp only [mergeBindings, List.foldlM_nil] at merged
    cases merged
    refine ⟨rfl, fun other => ⟨[], inTuples, [], ?_, ?_⟩⟩
    · simp only [matchRelationArgs, List.mem_singleton]
    · simp only [mergeBindings, List.foldlM_nil]; rfl
  | cons _ _ => simp [matchRelationArgs] at matched

/-- **Guards hold at canonical captures** when they hold, and contribute no step. -/
theorem guards_canon : ∀ (premises : List Premise) {sites : Pattern} {initial final : Bindings}
    {witnesses : List Witness}, premises.all guard = true →
    Fixed.PremisesValid relEnv language sites initial premises witnesses final →
    final = initial ∧ premiseStepsList witnesses = [] ∧ ∃ witnesses',
      Fixed.PremisesValid relEnv language sites (canonBindings initial) premises witnesses' (canonBindings initial) ∧
        premiseStepsList witnesses' = []
  | [], _, _, _, _, _, valid => by
    cases valid
    exact ⟨rfl, rfl, [], .nil _, rfl⟩
  | premise :: premises, sites, initial, final, _, guarded, valid => by
    simp only [List.all_cons, Bool.and_eq_true] at guarded
    obtain ⟨isGuard, restGuards⟩ := guarded
    cases valid with
    | cons head tail =>
      rename_i middle witness witnesses
      cases premise with
      | relationQuery relation arguments =>
        cases arguments with
        | cons _ _ => cases isGuard
        | nil =>
          cases head with
          | base _ member =>
            obtain ⟨same, holds⟩ := guard_result member
            subst same
            obtain ⟨finalSame, noSteps, witnesses', canonValid, canonNoSteps⟩ := guards_canon premises restGuards tail
            exact ⟨finalSame, by simpa [premiseStepsList, premiseSteps] using noSteps, .base _ :: witnesses',
              .cons (.base rfl (holds _)) canonValid, by simpa [premiseStepsList, premiseSteps] using canonNoSteps⟩
          | step endpoints _ _ _ => simp [stepEndpoints] at endpoints
      | freshness _ => cases isGuard
      | congruence _ _ => cases isGuard
      | scopedStep _ => cases isGuard
      | forAll _ _ _ => cases isGuard

/-- **A step of a guarded rule from a term with no set is matched by a step of the same rule from its
canonical form**, to a term with the same canonical form. -/
theorem simulates
    (guarded : language.rewrites.all guardedRule = true)
    {redex : Pattern} {witness : Witness} {contractum : Pattern} (free : setFree redex = true)
    (valid : StepValid relEnv language redex witness contractum) :
    ∃ witness' contractum', StepValid relEnv language (canon redex) witness' contractum' ∧
      (∀ label : StepLabel, label.admits witness = label.admits witness') ∧ canon contractum' = canon contractum := by
  have fixed := ((guarded_reading guarded redex).iff).mpr valid
  cases fixed with
  | rule found matched premises reduced =>
    rename_i index rule initial final witnesses
    have ⟨checked,guards⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp guarded rule (List.mem_of_getElem? found))
    have ⟨reads,plain⟩ := RuleComparison.reads checked
    rw [ruleReduct?_of_readsByCapture reads, Option.some.injEq] at reduced
    subst reduced
    obtain ⟨finalSame, noSteps, witnesses', canonValid, canonNoSteps⟩ := guards_canon rule.premises guards premises
    subst finalSame
    rw [Inputs.left_literal,matchRule_eq_matchPattern plain, matchPattern_iff_matchRel] at matched
    refine ⟨.rule index (canonBindings final) witnesses',
      applyBindingsScoped (captureSites rule) (canonBindings final) 0 rule.right,
      ((guarded_reading guarded _).iff).mp (.rule found ?_ canonValid (ruleReduct?_of_readsByCapture reads _)),
      fun label => admits_rule label index _ _ (noSteps.trans canonNoSteps.symm), ?_⟩
    · rw [Inputs.left_literal,matchRule_eq_matchPattern plain, matchPattern_iff_matchRel]
      exact matchRel_canon rule.left redex final free matched
    · exact applyBindingsScoped_same _ (bindingsSame_canon final) 0 rule.right

/-- **Guarded rules read by the capture convention are coherent with sorted bags.** -/
theorem coherent (noEquations : language.equations = []) (noAlgebra : language.hasAlgebraDeclarations = false)
    (guarded : language.rewrites.all guardedRule = true)
    (fuel : ℕ) :
    Coherent relEnv language fuel sortBags (domain language) List.singleton :=
  coherent_of_simulation (canonical noEquations noAlgebra) fun {redex _ _} _ admitted valid => by
    simp only [domain, sortBags_eq_canon, Bool.and_eq_true] at admitted
    rw [sortBags_eq_canon]
    exact simulates guarded ((canon_setFree redex).symm.trans admitted.1.2) valid

/-- **Canonical forms for a bag language** with no authored equations, no collection algebra, and rules read by the
capture convention whose premises are guards, for the front door. -/
def forms (noEquations : language.equations = []) (noAlgebra : language.hasAlgebraDeclarations = false)
    (guarded : language.rewrites.all guardedRule = true)
    (fuel : ℕ) :
    CanonicalForms relEnv language fuel :=
  .ofCoherent (canonical noEquations noAlgebra) (coherent noEquations noAlgebra guarded fuel)

/-! ## Relation queries over metavariables -/

/-- A metavariable. -/
def isMetavariable : Pattern → Bool
  | .fvar _ => true
  | _ => false

/-- **A query over metavariables**: a relation query whose arguments are metavariables. A guard is one. -/
def query : Premise → Bool
  | .relationQuery _ arguments => arguments.all isMetavariable
  | _ => false

/-- **A relation environment that respects canonical forms**: the answers to the canonical forms of a query
include the canonical forms of its answers. -/
def RespectsCanon (relEnv : RelationEnv) : Prop :=
  ∀ relation arguments tuple, tuple ∈ relEnv.tuples relation arguments →
    tuple.map canon ∈ relEnv.tuples relation (arguments.map canon)

/-- An observation through fixed table inputs also requires the service
to distinguish the written values of its input columns. A provider may
freely choose its outputs, including differently named binders. -/
structure RespectsQueries (env : RelationEnv) : Prop where
  sorted : RespectsCanon env
  inputs : RootQueries.Echoes env

def queriedRule (r : RewriteRule) : Bool :=
  RuleComparison.accepts RuleComparison.query r && r.premises.all query

theorem queried_reading (ok : language.rewrites.all queriedRule) (respects : RespectsQueries relEnv)
    (source : Pattern) : LocalReading relEnv language source := by
  apply RuleComparison.reading
  intro r m
  exact ⟨(Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok r m)).1,.inr respects.inputs⟩

/-- The empty relation environment respects canonical forms. -/
theorem respectsCanon_empty : RespectsCanon RelationEnv.empty := fun _ _ _ member => by
  simp [RelationEnv.empty] at member

theorem respectsQueries_empty : RespectsQueries RelationEnv.empty :=
  ⟨respectsCanon_empty,RootQueries.Echoes.empty⟩

/-- The builtin relations respect canonical forms. -/
theorem builtin_canon {relation : String} {arguments tuple : List Pattern}
    (member : tuple ∈ builtinRelationTuples language relation arguments) :
    tuple.map canon ∈ builtinRelationTuples language relation (arguments.map canon) := by
  unfold builtinRelationTuples at member
  split at member
  · rename_i lhs rhs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [List.map_cons, List.map_nil, builtinRelationTuples, List.mem_cons, List.not_mem_nil, or_false]
    rcases member with rfl | rfl <;> simp
  · simp at member

theorem lookup_canonBindings (bindings : Bindings) (name : String) :
    Bindings.lookup (canonBindings bindings) name = (Bindings.lookup bindings name).map canon := by
  simp only [Bindings.lookup, find?_canonBindings, Option.map_map]
  rfl

theorem applyBindings_var (bindings : Bindings) (name : String) :
    applyBindings bindings (.fvar name) = (Bindings.lookup bindings name).getD (.fvar name) := by
  simp only [applyBindings, Bindings.lookup]
  cases bindings.find? (fun pair => pair.1 == name) <;> rfl

/-- Binding application to a metavariable commutes with taking canonical forms. -/
theorem applyBindings_metavariable_canon (bindings : Bindings) {argument : Pattern}
    (metavariable : isMetavariable argument = true) :
    applyBindings (canonBindings bindings) argument = canon (applyBindings bindings argument) := by
  cases argument with
  | fvar name =>
    rw [applyBindings_var, applyBindings_var, lookup_canonBindings]
    cases Bindings.lookup bindings name with
    | none => show Pattern.fvar name = canon (.fvar name); rw [canon]
    | some value => rfl
  | _ => simp [isMetavariable] at metavariable

/-- **Matching a query's answer commutes with taking canonical forms**, for arguments that are
metavariables. -/
theorem matchRelationArgs_canon : ∀ (arguments : List Pattern) {seed : Bindings} {tuple : List Pattern}
    {extension : Bindings}, arguments.all isMetavariable = true →
    extension ∈ matchRelationArgs seed arguments tuple →
      canonBindings extension ∈ matchRelationArgs (canonBindings seed) arguments (tuple.map canon)
  | [], seed, tuple, extension, _, matched => by
    cases tuple with
    | nil =>
      simp only [matchRelationArgs, List.mem_singleton] at matched
      subst matched
      simp [matchRelationArgs, canonBindings]
    | cons _ _ => simp [matchRelationArgs] at matched
  | argument :: arguments, seed, tuple, extension, metavariables, matched => by
    simp only [List.all_cons, Bool.and_eq_true] at metavariables
    obtain ⟨isVar, restVars⟩ := metavariables
    cases argument with
    | fvar name =>
      cases tuple with
      | nil => simp [matchRelationArgs] at matched
      | cons value values =>
        simp only [matchRelationArgs, List.mem_flatMap] at matched
        obtain ⟨head, headMatched, inner⟩ := matched
        simp only [List.map_cons, matchRelationArgs, List.mem_flatMap]
        cases merged : mergeBindings seed head with
        | none => rw [merged] at inner; cases inner
        | some extended =>
          rw [merged] at inner
          simp only [List.mem_filterMap] at inner
          obtain ⟨tail, tailMatched, tailMerged⟩ := inner
          refine ⟨canonBindings head, ?_, ?_⟩
          · simp only [matchRelationArgument] at headMatched ⊢
            rw [lookup_canonBindings]
            cases found : Bindings.lookup seed name with
            | none =>
              rw [found] at headMatched
              simp only [List.mem_singleton] at headMatched
              subst headMatched
              simp [canonBindings]
            | some existing =>
              rw [found] at headMatched
              by_cases same : existing = value
              · subst same
                simp only [↓reduceIte, List.mem_singleton] at headMatched
                subst headMatched
                simp [canonBindings]
              · simp [same] at headMatched
          · rw [mergeBindings_canon _ merged]
            simp only [List.mem_filterMap]
            exact ⟨canonBindings tail, matchRelationArgs_canon arguments restVars tailMatched,
              mergeBindings_canon _ tailMerged⟩
    | _ => simp [isMetavariable] at isVar

/-- **A query over metavariables answered at a match is answered at the canonical match**, when the
relation environment respects canonical forms. -/
theorem query_canon (respects : RespectsCanon relEnv) {bindings result : Bindings} {relation : String}
    {arguments : List Pattern} (metavariables : arguments.all isMetavariable = true)
    (member : result ∈ premiseStepWithEnv relEnv language bindings (.relationQuery relation arguments)) :
    canonBindings result ∈
      premiseStepWithEnv relEnv language (canonBindings bindings) (.relationQuery relation arguments) := by
  simp only [premiseStepWithEnv, relationQueryStep, List.mem_flatMap, List.mem_filterMap, List.mem_append] at member ⊢
  obtain ⟨tuple, inTuples, extension, matched, merged⟩ := member
  have argumentsCanon : arguments.map (applyBindings (canonBindings bindings)) =
      (arguments.map (applyBindings bindings)).map canon := by
    rw [List.map_map]
    exact List.map_congr_left fun argument member =>
      applyBindings_metavariable_canon bindings (List.all_eq_true.mp metavariables argument member)
  refine ⟨tuple.map canon, ?_, canonBindings extension, matchRelationArgs_canon arguments metavariables matched,
    mergeBindings_canon _ merged⟩
  rw [argumentsCanon]
  rcases inTuples with builtin | environment
  · exact Or.inl (builtin_canon builtin)
  · exact Or.inr (respects _ _ _ environment)

/-- **Queries over metavariables hold at canonical captures** when they hold, and contribute no step. -/
theorem queries_canon (respects : RespectsCanon relEnv) : ∀ (premises : List Premise) {sites : Pattern}
    {initial final : Bindings} {witnesses : List Witness}, premises.all query = true →
    Fixed.PremisesValid relEnv language sites initial premises witnesses final →
    premiseStepsList witnesses = [] ∧ ∃ witnesses',
      Fixed.PremisesValid relEnv language sites (canonBindings initial) premises witnesses' (canonBindings final) ∧
        premiseStepsList witnesses' = []
  | [], _, _, _, _, _, valid => by
    cases valid
    exact ⟨rfl, [], .nil _, rfl⟩
  | premise :: premises, sites, initial, final, _, queried, valid => by
    simp only [List.all_cons, Bool.and_eq_true] at queried
    obtain ⟨isQuery, restQueries⟩ := queried
    cases valid with
    | cons head tail =>
      rename_i middle witness witnesses
      cases premise with
      | relationQuery relation arguments =>
        cases head with
        | base _ member =>
          obtain ⟨noSteps, witnesses', canonValid, canonNoSteps⟩ := queries_canon respects premises restQueries tail
          exact ⟨by simpa [premiseStepsList, premiseSteps] using noSteps, .base _ :: witnesses',
            .cons (.base rfl (query_canon respects (by simpa [query] using isQuery) member)) canonValid,
            by simpa [premiseStepsList, premiseSteps] using canonNoSteps⟩
        | step endpoints _ _ _ => simp [stepEndpoints] at endpoints
      | freshness _ => simp [query] at isQuery
      | congruence _ _ => simp [query] at isQuery
      | scopedStep _ => simp [query] at isQuery
      | forAll _ _ _ => simp [query] at isQuery

/-- **A step of a rule whose premises are queries over metavariables is matched by a step of the same rule
from the canonical form**, when the relation environment respects canonical forms. -/
theorem simulatesQueries (respects : RespectsQueries relEnv)
    (queried : language.rewrites.all queriedRule = true)
    {redex : Pattern} {witness : Witness} {contractum : Pattern} (free : setFree redex = true)
    (valid : StepValid relEnv language redex witness contractum) :
    ∃ witness' contractum', StepValid relEnv language (canon redex) witness' contractum' ∧
      (∀ label : StepLabel, label.admits witness = label.admits witness') ∧ canon contractum' = canon contractum := by
  have fixed := ((queried_reading queried respects redex).iff).mpr valid
  cases fixed with
  | rule found matched premises reduced =>
    rename_i index rule initial final witnesses
    have ⟨checked,queries⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp queried rule (List.mem_of_getElem? found))
    have ⟨reads,plain⟩ := RuleComparison.reads checked
    rw [ruleReduct?_of_readsByCapture reads, Option.some.injEq] at reduced
    subst reduced
    obtain ⟨noSteps, witnesses', canonValid, canonNoSteps⟩ := queries_canon respects.sorted rule.premises queries premises
    rw [Inputs.left_literal,matchRule_eq_matchPattern plain, matchPattern_iff_matchRel] at matched
    refine ⟨.rule index (canonBindings initial) witnesses',
      applyBindingsScoped (captureSites rule) (canonBindings final) 0 rule.right,
      ((queried_reading queried respects _).iff).mp (.rule found ?_ canonValid (ruleReduct?_of_readsByCapture reads _)),
      fun label => admits_rule label index _ _ (noSteps.trans canonNoSteps.symm), ?_⟩
    · rw [Inputs.left_literal,matchRule_eq_matchPattern plain, matchPattern_iff_matchRel]
      exact matchRel_canon rule.left redex initial free matched
    · exact applyBindingsScoped_same _ (bindingsSame_canon final) 0 rule.right

/-- **Rules read by the capture convention whose premises are queries over metavariables are coherent with sorted
bags**, in a relation environment that respects canonical forms. -/
theorem coherentQueries (noEquations : language.equations = []) (noAlgebra : language.hasAlgebraDeclarations = false)
    (queried : language.rewrites.all queriedRule = true)
    (respects : RespectsQueries relEnv)
    (fuel : ℕ) : Coherent relEnv language fuel sortBags (domain language) List.singleton :=
  coherent_of_simulation (canonical noEquations noAlgebra) fun {redex _ _} _ admitted valid => by
    simp only [domain, sortBags_eq_canon, Bool.and_eq_true] at admitted
    rw [sortBags_eq_canon]
    exact simulatesQueries respects queried ((canon_setFree redex).symm.trans admitted.1.2) valid

/-- **Canonical forms for a bag language whose rules query captured values**, in a relation environment that
respects canonical forms. -/
def formsQueries (noEquations : language.equations = []) (noAlgebra : language.hasAlgebraDeclarations = false)
    (queried : language.rewrites.all queriedRule = true)
    (respects : RespectsQueries relEnv)
    (fuel : ℕ) : CanonicalForms relEnv language fuel :=
  .ofCoherent (canonical noEquations noAlgebra) (coherentQueries noEquations noAlgebra queried respects fuel)

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.BagForms
