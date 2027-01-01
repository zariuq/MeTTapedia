module

public import Mettapedia.GSLT.Compilation.Uniform.WellFormedCheck

/-!
# Deciding that a presentation types its redexes at a set of sorts

A presentation types its redexes at a set of sorts (`SortedRewriting.TypesRedexesOn`) when every rule that matches an
object term of a sort of the set, in a context of a family, has a match-sorted typing at that sort whose step premises
step at sorts of the set. The definition quantifies over every context of the family, every object term and every
match; `checkTypesRedexesOn` decides it over a finite list of sorts, on the contexts with no variable of a collection
type, and evaluates to `true` only when it holds (`typesRedexesOn_of_check`).

* **Where a rule can fire.** The sort of an object term that a left side matches is read off the left side
  (`matchesAt_of_match`): a constructor application matches only terms of the categories of the rules of its label; a
  collection matches only collections of its kind, of a collection type of that kind or of the category of a bare rule
  that reads such a collection, each element schema matching an element of the collection's element sort. Any other
  left side may match a term of any sort. At a sort where the left side matches nothing, the definition asks nothing,
  and neither does the check.
* **The typing at a sort.** Where the left side may match, matching must sort the rule at the sort, at the scope its
  sides give there (`ruleScope`, decided by `WellFormedCheck.checkMatchSorted`). Over the contexts with no variable of
  a collection type, the closure the definition asks under the binders of the premises and the splicing of the right
  rests reduce to those binders and scopes holding no collection type.
* **The sorts of the step premises.** A step premise steps at every sort its source can be typed at, under any binders
  (`SortedRewriting.StepSortsIn`). The sorts the root of the source determines contain all of them
  (`EquationSortInference.rootSorts_complete`), so the check asks that they be listed (`stepSortsIn_of_check`); a
  source whose root determines no sort is refused.

**The sorts a run reads.** The step relation at a sort reads the step relations at the sorts of the premises of the
rules that fire there. `stepSorts language type` collects them from `type` on: the sorts the premises of the
equations' orientations step at, since an equation fires at every place, and then, until nothing is added, the sorts
the premises of each rule step at whose left side may match at a sort already collected. The check of the presentation
at these sorts asks exactly that they be closed under the premises of the rules that fire there.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.TypesRedexesCheck

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings)
open Mettapedia.OSLF.MeTTaIL.MatchSpec (MatchRel)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (orientedRule)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext HasType ElementsHaveType
  declared_constructor_of_hasType_apply hasType_collection_inversion bareCollectionElementType?
  bareCollectionElementType?_eq_some_iff)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope)
open Mettapedia.GSLT.LanguageDef.EquationSortInference (rootSorts rootSorts_complete)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (TypesRedexesOn TypesRedexesAt StepSortsIn stepSource? premiseContext
  collectionFreeContexts captureContext_eq_some ScopedHasType collection_of_matchRel matchRel_collection_element)
open WellFormedCheck (ruleScope checkMatchSorted matchSorted_of_check orientations)

/-! ## Where a left side can match -/

mutual
  /-- **Whether a left side may match an object term of a sort**: a constructor application only at the category of a
  rule of its label; a collection only at a collection type of its kind, or at the category of a bare rule reading a
  collection of its kind, each element schema matching at the element sort; any other left side at every sort. -/
  def matchesAt (language : LanguageDef.Source) : Pattern → TypeExpr → Bool
    | .apply label _, type =>
        language.terms.any fun rule => decide (rule.label = label) && decide (type = .base rule.category)
    | .collection kind elements _, .collection actual element =>
        decide (actual = kind) && matchesAtList language elements element
    | .collection kind elements _, .base category =>
        language.terms.any fun rule =>
          match bareCollectionElementType? rule kind (.base category) with
          | some element => matchesAtList language elements element
          | none => false
    | .collection _ _ _, _ => false
    | _, _ => true

  /-- Whether each schema of a list may match an object term of a sort. -/
  def matchesAtList (language : LanguageDef.Source) : List Pattern → TypeExpr → Bool
    | [], _ => true
    | pattern :: patterns, type => matchesAt language pattern type && matchesAtList language patterns type
end

theorem matchesAtList_iff {language : LanguageDef.Source} {type : TypeExpr} :
    ∀ {patterns : List Pattern},
      matchesAtList language patterns type = true ↔ ∀ pattern ∈ patterns, matchesAt language pattern type = true
  | [] => by simp [matchesAtList]
  | pattern :: patterns => by
      simp only [matchesAtList, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      rw [matchesAtList_iff]

/-- The element schemas of a collection that matches a collection whose elements have a sort may match at that
sort. -/
private theorem elements_matchAt {language : LanguageDef.Source} {free : FreeTypeContext} {bound : List TypeExpr}
    {kind : CollType} {elements : List Pattern} {rest : Option String} {bindings : Bindings}
    {targetElements : List Pattern} {targetRest : Option String} {element : TypeExpr}
    (inductionHypothesis : ∀ pattern ∈ elements, ∀ {source : Pattern} {bindings : Bindings} {type : TypeExpr},
      MatchRel pattern source bindings → HasType language free bound source type →
        matchesAt language pattern type = true)
    (matched : MatchRel (.collection kind elements rest) (.collection kind targetElements targetRest) bindings)
    (typed : ElementsHaveType language free bound targetElements element) :
    matchesAtList language elements element = true := by
  refine matchesAtList_iff.mpr fun pattern member => ?_
  obtain ⟨found, foundRest, same, target, targetMember, captures, targetMatched⟩ :=
    matchRel_collection_element matched member
  cases same
  exact inductionHypothesis pattern member targetMatched
    ((Mettapedia.GSLT.LanguageDef.BagNormalForm.elementsHaveType_iff (language := language)).mp typed target
      targetMember)

/-- **A left side matching a term of a sort may match at that sort.** -/
theorem matchesAt_of_match {language : LanguageDef.Source} {free : FreeTypeContext} {bound : List TypeExpr}
    (pattern : Pattern) :
    ∀ {source : Pattern} {bindings : Bindings} {type : TypeExpr},
      MatchRel pattern source bindings → HasType language free bound source type →
        matchesAt language pattern type = true := by
  induction pattern using Pattern.inductionOn with
  | hbvar index => intro _ _ _ _ _; simp [matchesAt]
  | hfvar name => intro _ _ _ _ _; simp [matchesAt]
  | happly label arguments _ =>
      intro source bindings type matched typed
      cases matched
      obtain ⟨rule, member, labelled, rfl⟩ := declared_constructor_of_hasType_apply typed
      simp only [matchesAt, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨rule, member, labelled, rfl⟩
  | hlambda binder body _ => intro _ _ _ _ _; simp [matchesAt]
  | hmultiLambda arity binders body _ => intro _ _ _ _ _; simp [matchesAt]
  | hsubst body replacement _ _ => intro _ _ _ _ _; simp [matchesAt]
  | hcollection kind elements rest inductionHypothesis =>
      intro source bindings type matched typed
      obtain ⟨targetElements, targetRest, rfl⟩ := collection_of_matchRel matched
      rcases hasType_collection_inversion typed with
        ⟨element, rfl, elementsTyped⟩ | ⟨rule, parameterName, element, member, shape, rfl, elementsTyped⟩
      · simp only [matchesAt, Bool.and_eq_true, decide_eq_true_eq, true_and]
        exact elements_matchAt (fun pattern inside => inductionHypothesis pattern inside) matched elementsTyped
      · simp only [matchesAt, List.any_eq_true]
        refine ⟨rule, member, ?_⟩
        rw [(bareCollectionElementType?_eq_some_iff rule kind (.base rule.category) element).mpr
          ⟨rfl, parameterName, shape⟩]
        exact elements_matchAt (fun pattern inside => inductionHypothesis pattern inside) matched elementsTyped

/-! ## The sorts of the step premises -/

/-- **A check that a premise steps at sorts of `sorts`**: the sorts the root of a step premise's source determines
are listed, and the body of a universal premise over a declared collection passes the check with its parameter
declared at the element sort. -/
def checkStepSortsIn (language : LanguageDef.Source) (sorts : List TypeExpr) :
    List (String × TypeExpr) → Premise → Bool
  | context, .forAll collection parameter body =>
      match FreeTypeContext.ofList context collection with
      | some (.collection _ elementType) => checkStepSortsIn language sorts ((parameter, elementType) :: context) body
      | _ => true
  | context, .congruence source _ =>
      match rootSorts language context source with
      | some found => found.all fun type => decide (type ∈ sorts)
      | none => false
  | context, .scopedStep step =>
      match rootSorts language context step.source with
      | some found => found.all fun type => decide (type ∈ sorts)
      | none => false
  | _, .freshness _ => true
  | _, .relationQuery _ _ => true

/-- Every typing of a source, in the capture context of any scope, is at a sort its root determines. -/
private theorem sort_of_rootSorts {language : LanguageDef.Source} {scope : BinderScope}
    {context : List (String × TypeExpr)} {sorts : List TypeExpr} {source : Pattern}
    (checked : (match rootSorts language context source with
      | some found => found.all fun type => decide (type ∈ sorts)
      | none => false) = true)
    {bound : List TypeExpr} {type : TypeExpr}
    (typed : ScopedHasType language (Mettapedia.GSLT.LanguageDef.SortedRewriting.captureContext scope context) bound
      source type) :
    type ∈ {type : TypeExpr | type ∈ sorts} := by
  split at checked
  · rename_i found computed
    exact of_decide_eq_true (List.all_eq_true.mp checked type
      (rootSorts_complete (fun _ _ _ lookup => (captureContext_eq_some lookup).2) source typed computed))
  · cases checked

/-- **The check is sound**: a premise it accepts steps at sorts of `sorts`, at every scope. -/
theorem stepSortsIn_of_check {language : LanguageDef.Source} {scope : BinderScope} {sorts : List TypeExpr} :
    ∀ {context : List (String × TypeExpr)} {premise : Premise},
      checkStepSortsIn language sorts context premise = true →
        StepSortsIn language scope {type | type ∈ sorts} context premise
  | context, .forAll collection parameter body, checked => fun lookup => by
      simp only [checkStepSortsIn, lookup] at checked
      exact stepSortsIn_of_check checked
  | _, .congruence _ _, checked => fun same {_} {_} typed => by
      simp only [stepSource?, Option.some.injEq] at same
      subst same
      exact sort_of_rootSorts checked typed
  | _, .scopedStep _, checked => fun same {_} {_} typed => by
      simp only [stepSource?, Option.some.injEq] at same
      subst same
      exact sort_of_rootSorts checked typed
  | _, .freshness _, _ => fun same => by simp [stepSource?] at same
  | _, .relationQuery _ _, _ => fun same => by simp [stepSource?] at same

/-! ## Presentations -/

/-- **A check that a rule types its redexes at a sort**, over the contexts with no variable of a collection type: where
its left side may match an object term of the sort, matching sorts it there, at the scope its sides give, and its step
premises step at sorts of `sorts`. -/
def checkRuleRedexesAt (signatures : List LogicRelationDecl) (language : LanguageDef.Source) (sorts : List TypeExpr)
    (rule : RewriteRule) (type : TypeExpr) : Bool :=
  !matchesAt language rule.left type ||
    (checkMatchSorted signatures language rule (ruleScope language rule type) type &&
      rule.premises.all (checkStepSortsIn language sorts (premiseContext rule)))

/-- **A check that a presentation types its redexes at the sorts `sorts`**: each rule does at each of them. -/
def checkTypesRedexesOn (signatures : List LogicRelationDecl) (language : LanguageDef.Source) (sorts : List TypeExpr) :
    Bool :=
  language.rewrites.all fun rule => sorts.all (checkRuleRedexesAt signatures language sorts rule)

/-- **The check is sound**: a presentation it accepts types its redexes at the sorts `sorts`, over the contexts with no
variable of a collection type. -/
theorem typesRedexesOn_of_check {signatures : List LogicRelationDecl} {language : LanguageDef.Source}
    {sorts : List TypeExpr} (checked : checkTypesRedexesOn signatures language sorts = true) :
    TypesRedexesOn signatures language FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty)
      {type | type ∈ sorts} := by
  intro rule member bound type source bindings _ sort sourceObject matched
  have atSort := List.all_eq_true.mp (List.all_eq_true.mp checked rule member) type sort
  simp only [checkRuleRedexesAt, matchesAt_of_match rule.left matched sourceObject.1, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, List.all_eq_true] at atSort
  exact ⟨_, matchSorted_of_check atSort.1, fun premise inside => stepSortsIn_of_check (atSort.2 premise inside)⟩

/-! ## The sorts a run reads -/

/-- **The sorts a premise steps at**: those the root of a step premise's source determines, and those of the body of a
universal premise over a declared collection, its parameter declared at the element sort. -/
def premiseStepSorts (language : LanguageDef.Source) : List (String × TypeExpr) → Premise → List TypeExpr
  | context, .forAll collection parameter body =>
      match FreeTypeContext.ofList context collection with
      | some (.collection _ elementType) => premiseStepSorts language ((parameter, elementType) :: context) body
      | _ => []
  | context, .congruence source _ => (rootSorts language context source).getD []
  | context, .scopedStep step => (rootSorts language context step.source).getD []
  | _, .freshness _ => []
  | _, .relationQuery _ _ => []

/-- The sorts the premises of a rule step at. -/
def ruleStepSorts (language : LanguageDef.Source) (rule : RewriteRule) : List TypeExpr :=
  rule.premises.flatMap (premiseStepSorts language (premiseContext rule))

/-- **The sorts the rules that may fire at the sorts `sorts` step at.** -/
def reachedSorts (language : LanguageDef.Source) (sorts : List TypeExpr) : List TypeExpr :=
  language.rewrites.flatMap fun rule =>
    if sorts.any (matchesAt language rule.left) then ruleStepSorts language rule else []

/-- **The sorts the premises of the equations' orientations step at.** An equation fires at every place. -/
def equationStepSorts (language : LanguageDef.Source) : List TypeExpr :=
  language.equations.flatMap fun equation => orientations.flatMap fun orientation =>
    ruleStepSorts language (orientedRule equation orientation)

/-- Add the sorts `more` not already among `sorts`. -/
def addSorts (sorts more : List TypeExpr) : List TypeExpr :=
  more.foldl (fun found type => found.insert type) sorts

theorem mem_addSorts {sorts : List TypeExpr} {type : TypeExpr} :
    ∀ {more : List TypeExpr}, type ∈ sorts → type ∈ addSorts sorts more
  | [], member => member
  | _ :: more, member => by
      simp only [addSorts, List.foldl_cons]
      exact mem_addSorts (more := more) (List.mem_insert_of_mem member)

/-- Close the sorts `sorts` under the sorts the rules that may fire there step at, for at most `fuel` rounds. -/
def closeSorts (language : LanguageDef.Source) : ℕ → List TypeExpr → List TypeExpr
  | 0, sorts => sorts
  | fuel + 1, sorts =>
      let next := addSorts sorts (reachedSorts language sorts)
      if next.length = sorts.length then sorts else closeSorts language fuel next

theorem mem_closeSorts {language : LanguageDef.Source} {type : TypeExpr} :
    ∀ {fuel : ℕ} {sorts : List TypeExpr}, type ∈ sorts → type ∈ closeSorts language fuel sorts
  | 0, _, member => member
  | fuel + 1, sorts, member => by
      simp only [closeSorts]
      split
      · exact member
      · exact mem_closeSorts (mem_addSorts member)

/-- **The sorts the run from a sort reads**: the sort, the sorts the premises of the equations' orientations step at,
closed under the sorts the premises of the rules that may fire there step at. Each round that adds a sort lets at
least one more rule fire, so as many rounds as there are rules reach the closure. -/
def stepSorts (language : LanguageDef.Source) (type : TypeExpr) : List TypeExpr :=
  closeSorts language (language.rewrites.length + 1) (addSorts [type] (equationStepSorts language))

theorem mem_stepSorts (language : LanguageDef.Source) (type : TypeExpr) : type ∈ stepSorts language type :=
  mem_closeSorts (mem_addSorts (List.mem_singleton_self type))

/-- **A presentation the check accepts at the sorts the run from a sort reads types its redexes at that sort.** -/
theorem typesRedexesAt_of_check {signatures : List LogicRelationDecl} {language : LanguageDef.Source} {type : TypeExpr}
    (checked : checkTypesRedexesOn signatures language (stepSorts language type) = true) :
    TypesRedexesAt signatures language FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) type :=
  ⟨_, mem_stepSorts language type, typesRedexesOn_of_check checked⟩

end Mettapedia.GSLT.Compilation.Uniform.TypesRedexesCheck
