module

public import Mettapedia.GSLT.Compilation.Uniform.TypedEquations

/-!
# The source of a sorted step

A sorted step at a binder context `bound` and a type `type` produces an object term of `type`
(`SortedRewriting.sortedStepAt_preserves`). This module shows that from a data term it also starts at one, so that the
sorted step at `(bound, type)`, read on data, is a relation between the object terms of `type` in `bound`: one-step
reduction at each sort is a subobject of `Pr × Pr`.

**Matching reflects typing.** The left side of a typed rule is a schema of the rule's type with every variable captured
in its scope, and the final bindings of a sorted step put an object term of its declared type at every variable of the
instance. Matching a typed schema binds only variables the schema's context declares (`matchRel_declared`); when the
premises keep what matching bound, each of those values is an object term of its declared type, and a data term that a
typed schema without explicit substitutions matches at such captures is an object term of the schema's type
(`TypedEquations.matchRel_typed`). So the source of a sorted step is an object term of the step's type
(`sortedStepAt_source_wellSorted`), and the sorted step on data factors through the object terms
(`sortedStep_iff_sortedStepOn`).

**The conditions, each necessary.**
* *The premises keep what matching bound.* Step and universal premises do; freshness and relation-query premises are
  answered by the base evaluator, which must extend the bindings it is asked at (`ExtendingEvaluator`), as the engine's
  does (`engineBasePremises_extending`). An evaluator that answers a query by replacing a matched value lets a sorted
  step start at a term that is no object term of the step's type (`Controls.replacing_sortedStep`).
* *The source is data.* The matcher reads neither the display names of the source's binders nor the open tail of a
  source collection, and an object term has neither; so a source with either one is matched as the object term without
  it, and its sorted step starts at no object term (`TypedCorrespondenceAmbients.named_sortedStep`,
  `TypedCorrespondenceAmbients.tail_sortedStep`).
* *Left sides carry no explicit substitution.* An explicit substitution in a left side matches only an explicit
  substitution, which no object term holds (`Controls.subst_sortedStep`).

**On object terms the sorted step is the reference step.** Where the presentation types its redexes at the sort
(`SortedRewriting.TypesRedexesAt`) and its evaluator is sorted and extending, a pair of data terms is a sorted step at
the sort exactly when its source is an object term of the sort and the pair is a reference step
(`typesRedexesAt_sortedStep_iff_step`). Over the empty free context, a sorted step from data is a rewrite of the
sorted GSLT between its carrier terms (`objectGSLT_step_of_data`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.SortedStepSources

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec (MatchRel MatchArgsRel MatchBagRel BindingsExtends matchPattern_sound
  mergeBindings_subsumed_left)
open Mettapedia.OSLF.MeTTaIL.Substitution (noExplicitSubst)
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator engineBasePremises Step)
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule_eq_syntactic)
open Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection (merge_members)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open OrderedMatching (isData extends_refl extends_trans)
open TypedEquations (matchRel_typed object_of_data)

/-! ## Matching binds declared variables -/

section Declared

variable {language : LanguageDef.Source} {metaContext : MetaContext}

mutual
  /-- **Matching a typed schema binds only declared variables.** Every pair that matching binds for a schema typed in
  a metavariable context is at a variable that context declares, under some binders. -/
  theorem matchRel_declared {schema target : Pattern} {bindings : Bindings} (matched : MatchRel schema target bindings)
      {schemaBound : List TypeExpr} {type : TypeExpr}
      (typed : ScopedHasType language metaContext schemaBound schema type) :
      ∀ entry ∈ bindings, ∃ site declared, metaContext site entry.1 = some declared := by
    cases matched with
    | fvar =>
        cases typed with
        | fvar lookup =>
            intro entry member
            rw [List.mem_singleton] at member
            subst member
            exact ⟨_, _, lookup⟩
    | bvar => intro _ member; cases member
    | apply argumentsMatched _ =>
        cases typed with
        | constructor _ _ arguments => exact matchArgs_declared argumentsMatched arguments
    | lambda bodyMatched =>
        cases typed with
        | lambda body => exact matchRel_declared bodyMatched body
    | multiLambda bodyMatched =>
        cases typed with
        | multiLambda body => exact matchRel_declared bodyMatched body
    | collection _ bagMatched =>
        cases typed with
        | collection elements rest => exact matchBag_declared bagMatched elements rest
        | collectionConstructor _ _ elements rest => exact matchBag_declared bagMatched elements rest
    | vector elementsMatched =>
        cases typed with
        | collection elements _ => exact matchElements_declared elementsMatched elements
        | collectionConstructor _ _ elements _ => exact matchElements_declared elementsMatched elements
    | @vectorRest elements _ restName _ _ _ prefixMatched merged =>
        have split : ∀ {elementType : TypeExpr},
            ScopedElementsHaveType language metaContext schemaBound elements elementType →
            ScopedRestHasType metaContext schemaBound .vec elementType (some restName) →
            ∀ entry ∈ bindings, ∃ site declared, metaContext site entry.1 = some declared := by
          intro elementType elementsTyped rest entry member
          rcases List.mem_append.mp (merge_members merged member) with fromPrefix | fromRest
          · exact matchElements_declared prefixMatched elementsTyped entry fromPrefix
          · rw [List.mem_singleton] at fromRest
            subst fromRest
            exact ⟨_, _, rest⟩
        cases typed with
        | collection elements rest => exact split elements rest
        | collectionConstructor _ _ elements rest => exact split elements rest
    | subst bodyMatched replacementMatched merged =>
        cases typed with
        | subst body replacement =>
            intro entry member
            rcases List.mem_append.mp (merge_members merged member) with fromBody | fromReplacement
            · exact matchRel_declared bodyMatched body entry fromBody
            · exact matchRel_declared replacementMatched replacement entry fromReplacement
  termination_by sizeOf schema

  theorem matchArgs_declared {schemas targets : List Pattern} {bindings : Bindings}
      (matched : MatchArgsRel schemas targets bindings) {schemaBound : List TypeExpr} {parameters : List TermParam}
      (typed : ScopedArgumentsHaveTypes language metaContext schemaBound schemas parameters) :
      ∀ entry ∈ bindings, ∃ site declared, metaContext site entry.1 = some declared := by
    cases matched with
    | nil => intro _ member; cases member
    | cons headMatched tailMatched merged =>
        cases typed with
        | cons _ _ head tail =>
            intro entry member
            rcases List.mem_append.mp (merge_members merged member) with fromHead | fromTail
            · exact matchRel_declared headMatched head entry fromHead
            · exact matchArgs_declared tailMatched tail entry fromTail
  termination_by sizeOf schemas

  theorem matchElements_declared {schemas targets : List Pattern} {bindings : Bindings}
      (matched : MatchArgsRel schemas targets bindings) {schemaBound : List TypeExpr} {elementType : TypeExpr}
      (typed : ScopedElementsHaveType language metaContext schemaBound schemas elementType) :
      ∀ entry ∈ bindings, ∃ site declared, metaContext site entry.1 = some declared := by
    cases matched with
    | nil => intro _ member; cases member
    | cons headMatched tailMatched merged =>
        cases typed with
        | cons head tail =>
            intro entry member
            rcases List.mem_append.mp (merge_members merged member) with fromHead | fromTail
            · exact matchRel_declared headMatched head entry fromHead
            · exact matchElements_declared tailMatched tail entry fromTail
  termination_by sizeOf schemas

  theorem matchBag_declared {schemas : List Pattern} {rest : Option String} {kind : CollType}
      {targets : List Pattern} {bindings : Bindings} (matched : MatchBagRel schemas rest kind targets bindings)
      {schemaBound : List TypeExpr} {elementType : TypeExpr}
      (typed : ScopedElementsHaveType language metaContext schemaBound schemas elementType)
      (restTyped : ScopedRestHasType metaContext schemaBound kind elementType rest) :
      ∀ entry ∈ bindings, ∃ site declared, metaContext site entry.1 = some declared := by
    cases matched with
    | nilNoRest => intro _ member; cases member
    | nilRest =>
        intro entry member
        rw [List.mem_singleton] at member
        subst member
        exact ⟨_, _, restTyped⟩
    | cons _ _ headMatched tailMatched merged =>
        cases typed with
        | cons head tail =>
            intro entry member
            rcases List.mem_append.mp (merge_members merged member) with fromHead | fromTail
            · exact matchRel_declared headMatched head entry fromHead
            · exact matchBag_declared tailMatched tail restTyped entry fromTail
  termination_by sizeOf schemas
end

end Declared

/-! ## Evaluators that extend the bindings asked with -/

/-- **A base evaluator whose answers extend the bindings asked with**: every answer to a freshness or relation-query
premise keeps each lookup of the bindings the premise is asked at. The step consults the evaluator on no other
premise. A sorted evaluator (`SortedRewriting.SortedEvaluator`) asks this of the queries of declared relations only. -/
structure ExtendingEvaluator (base : BasePremiseEvaluator) (language : LanguageDef.Source) : Prop where
  freshness : ∀ {bindings result : Bindings} {condition : FreshnessCondition},
    result ∈ base language bindings (.freshness condition) → BindingsExtends bindings result
  relationQuery : ∀ {bindings result : Bindings} {relation : String} {arguments : List Pattern},
    result ∈ base language bindings (.relationQuery relation arguments) → BindingsExtends bindings result

/-- **The engine's evaluator extends the bindings asked with**, over every relation environment: a freshness premise
is a test, and a query merges the bindings asked with into its answer. -/
theorem engineBasePremises_extending (relEnv : RelationEnv) (language : LanguageDef.Source) :
    ExtendingEvaluator (engineBasePremises relEnv) language where
  freshness member := by
    rw [premiseStepWithEnv_freshness_mem (relEnv := relEnv) (lang := language) member]
    exact extends_refl _
  relationQuery member := by
    simp only [engineBasePremises, premiseStepWithEnv, relationQueryStep, List.mem_flatMap,
      List.mem_append, List.mem_filterMap] at member
    obtain ⟨_, _, _, _, merged⟩ := member
    exact fun _ _ found => mergeBindings_subsumed_left merged found

section Premises

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {free : FreeTypeContext} {fuel : Nat}

/-- **A premise of a sorted step keeps what is bound before it**, for an extending evaluator. -/
theorem sortedPremiseAt_extends (extending : ExtendingEvaluator base language) {bindings result : Bindings}
    {premise : Premise} (evidence : SortedPremiseAt base language free fuel bindings premise result) :
    BindingsExtends bindings result := by
  cases evidence with
  | freshness member => exact extending.freshness member
  | relationQuery member => exact extending.relationQuery member
  | forAll _ _ => exact extends_refl _
  | congruence _ _ merged => exact fun _ _ found => mergeBindings_subsumed_left merged found
  | scopedRoot _ _ _ _ merged => exact fun _ _ found => mergeBindings_subsumed_left merged found

/-- **The premises of a sorted step keep what matching bound**, for an extending evaluator. -/
theorem sortedPremisesAt_extends (extending : ExtendingEvaluator base language) :
    ∀ {premises : List Premise} {initial final : Bindings},
      SortedPremisesAt base language free fuel initial premises final → BindingsExtends initial final
  | [], _, _, evidence => by
      cases evidence
      exact extends_refl _
  | _ :: _, _, _, evidence => by
      cases evidence with
      | cons first rest =>
          exact extends_trans (sortedPremiseAt_extends extending first) (sortedPremisesAt_extends extending rest)

end Premises

/-! ## The source of a sorted step -/

section Sources

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {free : FreeTypeContext}

/-- **The source of a sorted step is an object term of the step's type**, under the step's binders, when it is data,
the presentation's left sides carry no explicit substitution, and the evaluator extends the bindings asked with. The
left side is typed at the step's type with every variable captured in its scope; matching binds only those variables,
the premises keep their values, and the final bindings put an object term of its declared type at each of them; so the
matched data term is an object term of the left side's type. -/
theorem sortedStepAt_source_wellSorted (extending : ExtendingEvaluator base language)
    (substFree : ∀ rule ∈ language.rewrites, noExplicitSubst rule.left = true) {fuel : Nat}
    {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
    (step : SortedStepAt base language free fuel bound type source target) (data : isData source = true) :
    OpenPatternWellSorted language free bound type source := by
  cases step with
  | @rule _ _ _ _ _ rule scope initial final member matched premises typed sorted _ _ =>
      rw [matchPatternForRule_eq_syntactic] at matched
      have relation := matchPattern_sound matched
      have keeps := sortedPremisesAt_extends extending premises
      have declared := matchRel_declared relation typed.left
      have captured : ∀ name value, initial.find? (fun entry => entry.1 == name) = some (name, value) →
          ∃ expected, FreeTypeContext.ofList (instanceContext rule) name = some expected ∧
            OpenPatternWellSorted language free (scope name ++ bound) expected value := by
        intro name value found
        obtain ⟨_, expected, lookup⟩ := declared (name, value) (List.mem_of_find?_eq_some found)
        have inContext := (captureContext_eq_some lookup).2
        refine ⟨expected, inContext, ?_⟩
        have carrier := sorted name expected (mem_of_ofList_eq_some inContext)
        rwa [applyBindings, keeps name value found] at carrier
      obtain ⟨typedSource, object⟩ := matchRel_typed relation typed.left captured (substFree rule member) data
      rw [List.nil_append] at typedSource
      exact object_of_data typedSource object data

/-- **The source of a sorted step is an object term of the step's type** (`sortedStepAt_source_wellSorted`), at every
contextual depth. -/
theorem sortedStep_source_wellSorted (extending : ExtendingEvaluator base language)
    (substFree : ∀ rule ∈ language.rewrites, noExplicitSubst rule.left = true) {bound : List TypeExpr}
    {type : TypeExpr} {source target : Pattern} (step : SortedStep base language free bound type source target)
    (data : isData source = true) : OpenPatternWellSorted language free bound type source :=
  let ⟨_, step⟩ := step
  sortedStepAt_source_wellSorted extending substFree step data

/-- **The sorted step at a sort, between its object terms**: one-step reduction at the binders `bound` and the type
`type`, read on the object terms of `type` under `bound`. -/
def SortedStepOn (base : BasePremiseEvaluator) (language : LanguageDef.Source) (free : FreeTypeContext)
    (bound : List TypeExpr) (type : TypeExpr) (source target : OpenPattern language free bound type) : Prop :=
  SortedStep base language free bound type source.1 target.1

/-- **On data, the sorted step at a sort is a relation between object terms of the sort.** A sorted step at
`(bound, type)` from a data term is a step of `SortedStepOn` between object terms of `type` under `bound`, and every
step of `SortedStepOn` is a sorted step between the underlying terms. So the sorted step at `(bound, type)`, read on
data, is the image of a relation on the object terms of the sort: a subobject of `Pr × Pr`. -/
theorem sortedStep_iff_sortedStepOn (extending : ExtendingEvaluator base language)
    (substFree : ∀ rule ∈ language.rewrites, noExplicitSubst rule.left = true) {bound : List TypeExpr}
    {type : TypeExpr} {source target : Pattern} (data : isData source = true) :
    SortedStep base language free bound type source target ↔
      ∃ (sourceObject : OpenPatternWellSorted language free bound type source)
        (targetObject : OpenPatternWellSorted language free bound type target),
        SortedStepOn base language free bound type ⟨source, sourceObject⟩ ⟨target, targetObject⟩ :=
  ⟨fun step => ⟨sortedStep_source_wellSorted extending substFree step data, sortedStep_preserves step, step⟩,
    fun ⟨_, _, step⟩ => step⟩

/-- **On data, the sorted step at a sort is the reference step from object terms of the sort**, in every context of a
family, for a validated presentation that types its redexes at the sort over the family, with left sides free of
explicit substitutions, and a sorted, extending evaluator. -/
theorem typesRedexesAt_sortedStep_iff_step
    {signatures : List LogicRelationDecl} {contexts : Set (List TypeExpr)} {type : TypeExpr}
    (presentation : TypesRedexesAt signatures language free contexts type) (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language) (evaluator : SortedEvaluator signatures base language free)
    (extending : ExtendingEvaluator base language)
    (substFree : ∀ rule ∈ language.rewrites, noExplicitSubst rule.left = true) {bound : List TypeExpr}
    {source target : Pattern} (inContext : bound ∈ contexts) (data : isData source = true) :
    SortedStep base language free bound type source target ↔
      OpenPatternWellSorted language free bound type source ∧ Step base language source target :=
  ⟨fun step => ⟨sortedStep_source_wellSorted extending substFree step data, step_of_sortedStep step⟩,
    fun ⟨sourceObject, step⟩ =>
      (presentation.step_iff_sortedStep valid choice evaluator inContext sourceObject).mp step⟩

/-- **A sorted step from a data term is a rewrite of the sorted GSLT** at its binders and type (`objectGSLT`): its
source and its target are carrier terms. -/
theorem objectGSLT_step_of_data (extending : ExtendingEvaluator base language)
    (substFree : ∀ rule ∈ language.rewrites, noExplicitSubst rule.left = true) {bound : List TypeExpr}
    {type : TypeExpr} {source target : Pattern}
    (step : SortedStep base language FreeTypeContext.empty bound type source target) (data : isData source = true) :
    ∃ (sourceObject : OpenPatternWellSorted language FreeTypeContext.empty bound type source)
      (targetObject : OpenPatternWellSorted language FreeTypeContext.empty bound type target),
      (objectGSLT base language bound type).Step ⟨source, sourceObject⟩ ⟨target, targetObject⟩ :=
  ⟨sortedStep_source_wellSorted extending substFree step data, sortedStep_preserves step,
    objectGSLT_step_of_sortedStep ⟨source, sortedStep_source_wellSorted extending substFree step data⟩ step⟩

end Sources

/-! ## Controls -/

namespace Controls

open Mettapedia.GSLT.LanguageDef.SortedRewritingControls (queryLanguage nextRule elementSort atomA atomB zeroTerm)

/-- An evaluator that answers every relation query with `x := a, y := b`, whatever was bound before. -/
def replacingBase : BasePremiseEvaluator := fun _ _ premise =>
  match premise with
  | .relationQuery _ _ => [[("y", atomB), ("x", atomA)]]
  | _ => []

/-- **Negative: the evaluator must extend the bindings asked with.** The evaluator `replacingBase` answers the query
of `Q(x) ~> R(y)` by replacing the matched value of `x`. From `Q(zero)`, a data term and no object term of `P`, where
`x` is matched to `zero`, an object term of `N`, the step is sorted at `P`: its final bindings put object terms of `P`
at `x` and `y`. So the evaluator extends no bindings, and the source of a sorted step need not be an object term of
its type. -/
theorem replacing_sortedStep :
    isData (.apply "Q" [zeroTerm]) = true ∧
      ¬ OpenPatternWellSorted queryLanguage FreeTypeContext.empty [] elementSort (.apply "Q" [zeroTerm]) ∧
      SortedStep replacingBase queryLanguage FreeTypeContext.empty [] elementSort (.apply "Q" [zeroTerm])
        (.apply "R" [atomB]) ∧
      ¬ ExtendingEvaluator replacingBase queryLanguage := by
  have object : ¬ OpenPatternWellSorted queryLanguage FreeTypeContext.empty [] elementSort
      (.apply "Q" [zeroTerm]) :=
    fun object => absurd (checkOpenPatternWellSorted_complete object) (by decide +kernel)
  have step : SortedStep replacingBase queryLanguage FreeTypeContext.empty [] elementSort (.apply "Q" [zeroTerm])
      (.apply "R" [atomB]) :=
    ⟨1, .rule (rule := nextRule) (scope := Mettapedia.GSLT.LanguageDef.EquationSemantics.BinderScope.empty)
      (initialBindings := [("x", zeroTerm)]) (finalBindings := [("y", atomB), ("x", atomA)])
      (by simp [queryLanguage]) (by decide +kernel) (.cons (.relationQuery (by simp [replacingBase])) (.nil _))
      (ruleTyping_of_check (by decide +kernel)) (sortedBindings_of_check (by decide +kernel))
      (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩
  refine ⟨by decide, object, step, fun extending => object ?_⟩
  exact sortedStep_source_wellSorted extending (by decide +kernel) step (by decide)

/-- `[v/#0]body ~> v`: a left side that is an explicit substitution. -/
def substRule : RewriteRule where
  «name» := "Unsubst"
  typeContext := [("body", elementSort), ("v", elementSort)]
  premises := []
  left := .subst (.fvar "body") (.fvar "v")
  right := .fvar "v"

/-- The grammar of the query controls, with the one rule `substRule`. -/
def substLanguage : LanguageDef.Source := { queryLanguage with «rewrites» := [substRule] }

/-- The scope of `substRule`: `body` lies under the binder the substitution instantiates. -/
def substScope : Mettapedia.GSLT.LanguageDef.EquationSemantics.BinderScope := fun name =>
  if name = "body" then [elementSort] else []

/-- **Negative: left sides must carry no explicit substitution.** `[v/#0]body ~> v` is typed at `P`, `body` under
the binder of its substitution. It matches the data term `[a/#0]#0`, which is no object term of any sort, at object
terms of `P`, so the step to `a` is sorted at `P` over the engine's evaluator, which extends what it is asked at. -/
theorem subst_sortedStep :
    isData (.subst (.bvar 0) atomA) = true ∧
      (∀ type, ¬ OpenPatternWellSorted substLanguage FreeTypeContext.empty [] type (.subst (.bvar 0) atomA)) ∧
      SortedStep (engineBasePremises RelationEnv.empty) substLanguage FreeTypeContext.empty [] elementSort
        (.subst (.bvar 0) atomA) atomA :=
  ⟨by decide, fun _ object => absurd object.2.2.1 (by decide),
    1, .rule (rule := substRule) (scope := substScope) (initialBindings := [("v", atomA), ("body", .bvar 0)])
      (finalBindings := [("v", atomA), ("body", .bvar 0)]) (by simp [substLanguage]) (by decide +kernel) (.nil _)
      (ruleTyping_of_check (by decide +kernel)) (sortedBindings_of_check (by decide +kernel))
      (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩

/-- `Q(x) ~> R(x)` when the provider admits `bound(x)`. -/
def indexQueryRule : RewriteRule where
  name := "Bound"
  typeContext := [("x", elementSort)]
  premises := [.relationQuery "bound" [.fvar "x"]]
  left := .apply "Q" [.fvar "x"]
  right := .apply "R" [.fvar "x"]

def indexQueryLanguage : LanguageDef.Source := { queryLanguage with rewrites := [indexQueryRule] }

/-- A provider that preserves its input bindings and tests for a bound index. -/
def indexSensitiveBase : BasePremiseEvaluator := fun _ bindings premise =>
  match premise with
  | .relationQuery "bound" _ => if bindings.lookup "x" = some (.bvar 0) then [bindings] else []
  | _ => []

/-- A provider may distinguish a bound index from every fresh name. The
sorted step under the binder then gives no step in any of its openings. -/
theorem binder_opening_distinguished :
    SortedStep indexSensitiveBase indexQueryLanguage FreeTypeContext.empty [elementSort]
      elementSort (.apply "Q" [.bvar 0]) (.apply "R" [.bvar 0]) ∧
      ∀ name : String, ¬ SortedStep indexSensitiveBase indexQueryLanguage
        (FreeTypeContext.ofList [(name, elementSort)]) [] elementSort
          (.apply "Q" [.fvar name]) (.apply "R" [.fvar name]) := by
  constructor
  · refine ⟨1, .rule (rule := indexQueryRule)
      (scope := Mettapedia.GSLT.LanguageDef.EquationSemantics.BinderScope.empty)
      (initialBindings := [("x", .bvar 0)]) (finalBindings := [("x", .bvar 0)])
      (by simp [indexQueryLanguage]) (by decide +kernel) ?_ (ruleTyping_of_check (by decide +kernel))
      (sortedBindings_of_check (by decide +kernel)) (restsSpliced_of_check (by decide +kernel))
      (by decide +kernel)⟩
    exact .cons (.relationQuery (by decide +kernel)) (.nil _)
  · rintro name ⟨_, fired⟩
    cases fired with
    | rule declared matched premises _ _ _ _ =>
        simp only [indexQueryLanguage, List.mem_singleton] at declared
        subst declared
        rw [matchPatternForRule_eq_syntactic] at matched
        simp [indexQueryRule, matchPattern, matchArgs, mergeBindings] at matched
        subst matched
        cases premises with
        | cons query _ =>
            cases query with
            | relationQuery accepted => simp [indexSensitiveBase, Bindings.lookup] at accepted

end Controls

end Mettapedia.GSLT.Compilation.Uniform.SortedStepSources

#print axioms Mettapedia.GSLT.Compilation.Uniform.SortedStepSources.matchRel_declared
#print axioms Mettapedia.GSLT.Compilation.Uniform.SortedStepSources.engineBasePremises_extending
#print axioms Mettapedia.GSLT.Compilation.Uniform.SortedStepSources.sortedStepAt_source_wellSorted
#print axioms Mettapedia.GSLT.Compilation.Uniform.SortedStepSources.sortedStep_iff_sortedStepOn
#print axioms Mettapedia.GSLT.Compilation.Uniform.SortedStepSources.typesRedexesAt_sortedStep_iff_step
#print axioms Mettapedia.GSLT.Compilation.Uniform.SortedStepSources.objectGSLT_step_of_data
#print axioms Mettapedia.GSLT.Compilation.Uniform.SortedStepSources.Controls.replacing_sortedStep
#print axioms Mettapedia.GSLT.Compilation.Uniform.SortedStepSources.Controls.subst_sortedStep
#print axioms Mettapedia.GSLT.Compilation.Uniform.SortedStepSources.Controls.binder_opening_distinguished
