module

public import Mettapedia.GSLT.Compilation.Uniform.EquationRules
public import Mettapedia.GSLT.LanguageDef.SortedStepCompleteness
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepAgreement

/-!
# The compiled step on object terms

The compiled relation of steps is the reference step relation at data whose steps close their splices
(`DemandRules.derives_step_iff`): every reference step from the source binds each right rest to a closed collection
of its kind, nested steps included (`StepPremises.SplicesClose`), and the rows a query with an open bag or set
can match are data (`StepPremises.OpenRows`). On object terms of a typed presentation both follow from typing.

**Splices.** A reference witness at a source is a contextual derivation with the same bindings at every rule
instance (`ReferenceStep.contextualStep_iff_step`'s constructions). Read along the witness, matching and the
premises deliver sorted values, as for the sorted step (`SortedRewriting.TypesRedexesAt.step_iff_sortedStep`): at
the witness's own final bindings, every instance variable holds an object term of its declared type in its scope, and
every right rest a collection value (`instance_sorted`). The step is read at a sort: the source is an object term of a sort at
which the presentation types its redexes, and the steps its premises take start at sorts of the same set
(`SortedRewriting.TypesRedexesOn`). A right rest of a typed rule is declared at a collection of its own kind
(`kindedRests_declared`), and an object term of that type which is a collection value has that kind; so the
instance binds every right rest to a closed collection of its kind (`bagSettled_of_sorted`). Every step the
premises take starts at an object term of a sort of the set in a context of the family (`FromObject`), so the
witness closes its splices
by induction on its size (`fromObject_closes`, `splicesClose_of_object`).

**Rows.** A typed query asks a declared relation; when the rows the environment and the built-in relations offer
for a declared relation are object terms of its argument types, as the sorted evaluator asks
(`SortedRewriting.engineBasePremises_sorted`), they are data, so every row a typed open query can match is data
(`openRows_of_typed`). Object terms are data (`isData_of_object`).

**The compiled step.** Only the rules that fire on object terms need their open rows, and typing gives them. So at
an object term of a sort at which the presentation types its redexes (`SortedRewriting.TypesRedexesAt`), in a context
of the family, the compiled program derives exactly the reference steps, and their targets are object terms of the
source's sort (`derives_step_iff_typed`), with no condition on splices or open rows beyond typing.

**The run.** The object terms of one type in one context, with the reference step, correspond to the run of the
compiled clauses that moves along the relation of steps, on the transform step (`objectStepCorrespondence`): a term
is related to its row, every move of the run from it is a reference step to an object term, and every reference step
is a move.

**Equations.** An orientation of an equation is read as a rule, so the instance a reference witness takes at an object
term through a match-sorted orientation is sorted the same way (`witness_sorted`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondence

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec (MatchRel matchPattern_sound)
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep (PremiseAt StepAt engineBasePremises)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (StepValid PremiseValid PremisesValid ForAllValid Step)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Witness Inputs
  ReferenceProfile premiseAligned ruleAligned ruleAligned_parts ruleAligned_leftByCapture
  matchRule_eq_matchPattern stepEndpoints isBase bindParameter captureSitesOf
  instantiate_source premiseAt_of_premiseValid contextualStep_iff_step ruleReduct?_of_readsByCapture)
open Mettapedia.OSLF.Framework.PredFiniteSufficient (lookupOrFvar)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (SortedBindings BinderScope)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions (relationGraph
  programSystem specialized rows)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open MatchesAndInstances (vectorRests bagRests vectorRestsList bagRestsList BagSettled)
open StepPremises (StepWithin closes SplicesClose kindedRests closes_rule_iff nested_lt OpenRows openQueries
  premiseOpenQueries OpenQuery premisesValid_finalOf)
open OrderedMatching (isData isDataList)
open QueryPremises (DataRows queryRows)
open DemandTransformation (Clause Derives Moves runRules)
open DemandRules (premiseRelations stepRelation RuleClauses)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (encode)

/-! ## Object terms are data -/

mutual
  /-- **An object term is data**: it has no open collection tail, no pending substitution and no binder names. -/
  theorem isData_of_object : ∀ {pattern : Pattern}, isObjectPattern pattern = true →
      pattern.hasCanonicalBinderMetadata = true → isData pattern = true
    | .bvar _, _, _ => rfl
    | .fvar _, _, _ => rfl
    | .apply _ arguments, object, canonical => by
        simp only [isObjectPattern] at object
        simp only [Pattern.hasCanonicalBinderMetadata] at canonical
        simpa only [isData] using isDataList_of_object object canonical
    | .lambda _ body, object, canonical => by
        simp only [isObjectPattern] at object
        simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at canonical
        simp only [isData, Bool.and_eq_true]
        exact ⟨canonical.1, isData_of_object object canonical.2⟩
    | .multiLambda _ _ body, object, canonical => by
        simp only [isObjectPattern] at object
        simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at canonical
        simp only [isData, Bool.and_eq_true]
        exact ⟨canonical.1, isData_of_object object canonical.2⟩
    | .subst _ _, object, _ => by simp [isObjectPattern] at object
    | .collection _ elements _, object, canonical => by
        simp only [isObjectPattern, Bool.and_eq_true] at object
        simp only [Pattern.hasCanonicalBinderMetadata] at canonical
        simp only [isData, Bool.and_eq_true]
        exact ⟨object.1, isDataList_of_object object.2 canonical⟩

  theorem isDataList_of_object : ∀ {patterns : List Pattern}, isObjectPatternList patterns = true →
      Pattern.hasCanonicalBinderMetadataList patterns = true → isDataList patterns = true
    | [], _, _ => rfl
    | _ :: _, object, canonical => by
        simp only [isObjectPatternList, Bool.and_eq_true] at object
        simp only [Pattern.hasCanonicalBinderMetadataList, Bool.and_eq_true] at canonical
        simp only [isDataList, Bool.and_eq_true]
        exact ⟨isData_of_object object.1 canonical.1, isDataList_of_object object.2 canonical.2⟩
end

/-- An object term of some type is data. -/
theorem isData_of_wellSorted {language : LanguageDef.Source} {free : FreeTypeContext}
    {bound : List TypeExpr} {type : TypeExpr} {pattern : Pattern}
    (object : OpenPatternWellSorted language free bound type pattern) : isData pattern = true :=
  isData_of_object object.2.2.1 object.2.1

/-! ## A right rest is declared at a collection of its kind -/

/-- The rest of a typed collection is declared at a collection of the collection's own kind. -/
private theorem collection_rests_declared {metaContext : MetaContext} {bound : List TypeExpr}
    {kind : CollType} {elementType : TypeExpr} {elements : List Pattern} {rest : Option String}
    (vectors : ∀ name ∈ vectorRestsList elements, ∃ site elementType,
      metaContext site name = some (.collection .vec elementType))
    (bags : ∀ pair ∈ bagRestsList elements, ∃ site elementType,
      metaContext site pair.1 = some (.collection pair.2 elementType))
    (restTyped : ScopedRestHasType metaContext bound kind elementType rest) :
    (∀ name ∈ vectorRests (.collection kind elements rest), ∃ site elementType,
        metaContext site name = some (.collection .vec elementType)) ∧
      ∀ pair ∈ bagRests (.collection kind elements rest), ∃ site elementType,
        metaContext site pair.1 = some (.collection pair.2 elementType) := by
  cases rest with
  | none => cases kind <;> simpa [vectorRests, bagRests] using And.intro vectors bags
  | some name =>
      have declared : metaContext bound name = some (.collection kind elementType) := restTyped
      cases kind with
      | vec =>
          simp only [vectorRests, bagRests, List.mem_append, Option.toList_some, List.mem_singleton]
          exact ⟨fun other inside => inside.elim (vectors other) fun same =>
            same ▸ ⟨bound, elementType, declared⟩, bags⟩
      | hashBag =>
          simp only [vectorRests, bagRests, List.mem_append, Option.map_some, Option.toList_some,
            List.mem_singleton]
          exact ⟨vectors, fun pair inside => inside.elim (bags pair) fun same =>
            same ▸ ⟨bound, elementType, declared⟩⟩
      | hashSet =>
          simp only [vectorRests, bagRests, List.mem_append, Option.map_some, Option.toList_some,
            List.mem_singleton]
          exact ⟨vectors, fun pair inside => inside.elim (bags pair) fun same =>
            same ▸ ⟨bound, elementType, declared⟩⟩

mutual
  private theorem rests_declared {language : LanguageDef.Source} {metaContext : MetaContext} :
      ∀ {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr},
        ScopedHasType language metaContext bound pattern type →
        (∀ name ∈ vectorRests pattern, ∃ site elementType,
            metaContext site name = some (.collection .vec elementType)) ∧
          ∀ pair ∈ bagRests pattern, ∃ site elementType,
            metaContext site pair.1 = some (.collection pair.2 elementType)
    | _, _, _, .bvar _ => ⟨by simp [vectorRests], by simp [bagRests]⟩
    | _, _, _, .fvar _ => ⟨by simp [vectorRests], by simp [bagRests]⟩
    | _, _, _, .constructor _ _ arguments => by
        simpa only [vectorRests, bagRests] using rests_declared_arguments arguments
    | _, _, _, .lambda body => by simpa only [vectorRests, bagRests] using rests_declared body
    | _, _, _, .multiLambda body => by simpa only [vectorRests, bagRests] using rests_declared body
    | _, _, _, .subst body replacement => by
        obtain ⟨bodyVectors, bodyBags⟩ := rests_declared body
        obtain ⟨replacementVectors, replacementBags⟩ := rests_declared replacement
        simp only [vectorRests, bagRests, List.mem_append]
        exact ⟨fun name inside => inside.elim (bodyVectors name) (replacementVectors name),
          fun pair inside => inside.elim (bodyBags pair) (replacementBags pair)⟩
    | bound, _, _, @ScopedHasType.collection _ _ _ kind _ rest elementType elements restTyped => by
        obtain ⟨vectors, bags⟩ := rests_declared_elements elements
        exact collection_rests_declared vectors bags restTyped
    | bound, _, _, @ScopedHasType.collectionConstructor _ _ _ _ _ kind _ rest elementType _ _ elements
        restTyped => by
        obtain ⟨vectors, bags⟩ := rests_declared_elements elements
        exact collection_rests_declared vectors bags restTyped

  private theorem rests_declared_arguments {language : LanguageDef.Source} {metaContext : MetaContext} :
      ∀ {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam},
        ScopedArgumentsHaveTypes language metaContext bound arguments parameters →
        (∀ name ∈ vectorRestsList arguments, ∃ site elementType,
            metaContext site name = some (.collection .vec elementType)) ∧
          ∀ pair ∈ bagRestsList arguments, ∃ site elementType,
            metaContext site pair.1 = some (.collection pair.2 elementType)
    | _, _, _, .nil => ⟨by simp [vectorRestsList], by simp [bagRestsList]⟩
    | _, _, _, .cons _ _ argument arguments => by
        obtain ⟨headVectors, headBags⟩ := rests_declared argument
        obtain ⟨tailVectors, tailBags⟩ := rests_declared_arguments arguments
        simp only [vectorRestsList, bagRestsList, List.mem_append]
        exact ⟨fun name inside => inside.elim (headVectors name) (tailVectors name),
          fun pair inside => inside.elim (headBags pair) (tailBags pair)⟩

  private theorem rests_declared_elements {language : LanguageDef.Source} {metaContext : MetaContext} :
      ∀ {bound : List TypeExpr} {elements : List Pattern} {elementType : TypeExpr},
        ScopedElementsHaveType language metaContext bound elements elementType →
        (∀ name ∈ vectorRestsList elements, ∃ site elementType,
            metaContext site name = some (.collection .vec elementType)) ∧
          ∀ pair ∈ bagRestsList elements, ∃ site elementType,
            metaContext site pair.1 = some (.collection pair.2 elementType)
    | _, _, _, .nil _ _ => ⟨by simp [vectorRestsList], by simp [bagRestsList]⟩
    | _, _, _, .cons element elements => by
        obtain ⟨headVectors, headBags⟩ := rests_declared element
        obtain ⟨tailVectors, tailBags⟩ := rests_declared_elements elements
        simp only [vectorRestsList, bagRestsList, List.mem_append]
        exact ⟨fun name inside => inside.elim (headVectors name) (tailVectors name),
          fun pair inside => inside.elim (headBags pair) (tailBags pair)⟩

end

/-- **Every rest of a typed schema, with its kind, is declared at a collection of that kind**, at the binders of an
occurrence. -/
theorem kindedRests_declared {language : LanguageDef.Source} {metaContext : MetaContext} {bound : List TypeExpr}
    {pattern : Pattern} {type : TypeExpr} (typed : ScopedHasType language metaContext bound pattern type) :
    ∀ pair ∈ kindedRests pattern, ∃ site elementType,
      metaContext site pair.1 = some (.collection pair.2 elementType) := by
  obtain ⟨vectors, bags⟩ := rests_declared typed
  intro pair inside
  rcases List.mem_append.mp inside with inVectors | inBags
  · obtain ⟨name, member, rfl⟩ := List.mem_map.mp inVectors
    exact vectors name member
  · exact bags pair inBags

mutual
  private theorem vectorRests_restNames : ∀ {pattern : Pattern} {name : String},
      name ∈ vectorRests pattern → name ∈ restNames pattern
    | .bvar _, _, inside => by simp [vectorRests] at inside
    | .fvar _, _, inside => by simp [vectorRests] at inside
    | .apply _ arguments, _, inside => by
        simp only [vectorRests, restNames] at inside ⊢
        exact vectorRestsList_restNamesList inside
    | .lambda _ body, _, inside => by
        simp only [vectorRests, restNames] at inside ⊢
        exact vectorRests_restNames inside
    | .multiLambda _ _ body, _, inside => by
        simp only [vectorRests, restNames] at inside ⊢
        exact vectorRests_restNames inside
    | .subst body replacement, _, inside => by
        simp only [vectorRests, restNames, List.mem_append] at inside ⊢
        exact inside.imp vectorRests_restNames vectorRests_restNames
    | .collection kind elements rest, _, inside => by
        simp only [restNames, List.mem_append]
        cases kind with
        | vec =>
            simp only [vectorRests, List.mem_append] at inside
            exact inside.imp_left vectorRestsList_restNamesList
        | hashBag =>
            simp only [vectorRests] at inside
            exact .inl (vectorRestsList_restNamesList inside)
        | hashSet =>
            simp only [vectorRests] at inside
            exact .inl (vectorRestsList_restNamesList inside)

  private theorem vectorRestsList_restNamesList : ∀ {patterns : List Pattern} {name : String},
      name ∈ vectorRestsList patterns → name ∈ restNamesList patterns
    | [], _, inside => by simp [vectorRestsList] at inside
    | _ :: _, _, inside => by
        simp only [vectorRestsList, restNamesList, List.mem_append] at inside ⊢
        exact inside.imp vectorRests_restNames vectorRestsList_restNamesList
end

mutual
  private theorem bagRests_restNames : ∀ {pattern : Pattern} {pair : String × CollType},
      pair ∈ bagRests pattern → pair.1 ∈ restNames pattern
    | .bvar _, _, inside => by simp [bagRests] at inside
    | .fvar _, _, inside => by simp [bagRests] at inside
    | .apply _ arguments, _, inside => by
        simp only [bagRests, restNames] at inside ⊢
        exact bagRestsList_restNamesList inside
    | .lambda _ body, _, inside => by
        simp only [bagRests, restNames] at inside ⊢
        exact bagRests_restNames inside
    | .multiLambda _ _ body, _, inside => by
        simp only [bagRests, restNames] at inside ⊢
        exact bagRests_restNames inside
    | .subst body replacement, _, inside => by
        simp only [bagRests, restNames, List.mem_append] at inside ⊢
        exact inside.imp bagRests_restNames bagRests_restNames
    | .collection kind elements rest, pair, inside => by
        simp only [restNames, List.mem_append]
        cases kind with
        | vec =>
            simp only [bagRests] at inside
            exact .inl (bagRestsList_restNamesList inside)
        | hashBag =>
            simp only [bagRests, List.mem_append] at inside
            refine inside.imp bagRestsList_restNamesList fun atRest => ?_
            cases rest with
            | none => simp at atRest
            | some name =>
                simp only [Option.map_some, Option.toList_some, List.mem_singleton] at atRest
                simp [atRest]
        | hashSet =>
            simp only [bagRests, List.mem_append] at inside
            refine inside.imp bagRestsList_restNamesList fun atRest => ?_
            cases rest with
            | none => simp at atRest
            | some name =>
                simp only [Option.map_some, Option.toList_some, List.mem_singleton] at atRest
                simp [atRest]

  private theorem bagRestsList_restNamesList : ∀ {patterns : List Pattern} {pair : String × CollType},
      pair ∈ bagRestsList patterns → pair.1 ∈ restNamesList patterns
    | [], _, inside => by simp [bagRestsList] at inside
    | _ :: _, _, inside => by
        simp only [bagRestsList, restNamesList, List.mem_append] at inside ⊢
        exact inside.imp bagRests_restNames bagRestsList_restNamesList
end

/-- A rest of a pattern, with its kind, is a rest of the pattern. -/
theorem kindedRests_restNames {pattern : Pattern} {pair : String × CollType} (inside : pair ∈ kindedRests pattern) :
    pair.1 ∈ restNames pattern := by
  rcases List.mem_append.mp inside with inVectors | inBags
  · obtain ⟨name, member, rfl⟩ := List.mem_map.mp inVectors
    exact vectorRests_restNames member
  · exact bagRests_restNames inBags

/-- **A sorted instance of a typed schema closes its splices**: at bindings that respect the type context its
metavariable context reads and bind its rests to collection values, every rest is bound to a closed collection of
its own kind. -/
theorem bagSettled_of_sorted {language : LanguageDef.Source} {free : FreeTypeContext} {bound : List TypeExpr}
    {metaContext : MetaContext} {typeContext : List (String × TypeExpr)} {pattern : Pattern}
    {scope : BinderScope} {type : TypeExpr} {bindings : Bindings}
    (typed : ScopedHasType language metaContext [] pattern type)
    (declared : ∀ site name declaredType, metaContext site name = some declaredType →
      (name, declaredType) ∈ typeContext)
    (sorted : SortedBindings language free bound scope typeContext bindings)
    (spliced : RestsSpliced pattern bindings) : BagSettled bindings (kindedRests pattern) := by
  intro pair inside
  obtain ⟨site, elementType, lookup⟩ := kindedRests_declared typed pair inside
  have value := (sorted pair.1 _ (declared _ _ _ lookup)).1
  obtain ⟨kind, elements, literal⟩ := spliced pair.1 (kindedRests_restNames inside)
  rw [literal] at value
  cases value
  exact ⟨elements, CollectionMatching.find_of_lookup_collection literal⟩

/-! ## Witnesses read along their bindings -/

/-- **A witness taken from an object term**: it is valid at an object term of a sort of `sorts` in a context of the
family. -/
def FromObject (relEnv : RelationEnv) (language : LanguageDef.Source) (free : FreeTypeContext)
    (contexts : Set (List TypeExpr)) (sorts : Set TypeExpr) (witness : Witness) : Prop :=
  ∃ bound type source target, bound ∈ contexts ∧ type ∈ sorts ∧ OpenPatternWellSorted language free bound type source ∧
    StepValid relEnv language source witness target

/-- The witness of each element of a quantified premise holds the body at that element. -/
theorem forAllValid_bodies_mem {relEnv : RelationEnv} {language : LanguageDef.Source} {sites : Pattern}
    {bindings : Bindings} {parameter : String} {body : Premise} :
    ∀ {elements : List Pattern} {bodies : List Witness},
      ForAllValid relEnv language sites bindings parameter body elements bodies → ∀ witness ∈ bodies,
        ∃ element ∈ elements, ∃ result,
          PremiseValid relEnv language sites (bindParameter bindings parameter element) body witness result
  | _, _, .nil, _, inside => absurd inside List.not_mem_nil
  | _, _, .cons here later, witness, inside => by
      rcases List.mem_cons.mp inside with rfl | inLater
      · exact ⟨_, List.mem_cons_self, _, here⟩
      · obtain ⟨element, member, result, valid⟩ := forAllValid_bodies_mem later witness inLater
        exact ⟨element, List.mem_cons_of_mem _ member, result, valid⟩

section Witnesses

variable {signatures : List LogicRelationDecl} {relEnv : RelationEnv} {language : LanguageDef.Source}
  {free : FreeTypeContext} {contexts : Set (List TypeExpr)} {sorts : Set TypeExpr}

/-- **The steps a premise witness takes start at object terms**, when the bindings before the premise are sorted:
a step premise's source, typed in the capture context and reading only bound values, instantiates to an object term
of a sort of `sorts` in a context of the family; a quantified premise's body is read with the parameter bound to an
element of a sorted collection, at the body's binding sites. -/
private theorem premise_nested {ambient : List TypeExpr} (inContext : ambient ∈ contexts) {scope : BinderScope}
    {sites : Pattern} :
    ∀ {premise : Premise} {typeContext : List (String × TypeExpr)} {names rests : List String}
      {initial final : Bindings} {witness : Witness},
    (∃ binders, PremiseTyping language signatures scope typeContext binders premise ∧
      ∀ ambient ∈ contexts, binders ++ ambient ∈ contexts) →
    StepSortsIn language scope sorts typeContext premise →
    readsFrom names rests premise = true →
    PremiseState language free ambient scope typeContext names rests initial →
    premiseAligned sites premise = true →
    PremiseValid relEnv language sites initial premise witness final →
    ∀ step, StepWithin step witness → FromObject relEnv language free contexts sorts step := by
  intro premise
  induction premise generalizing sites with
  | freshness _ =>
      intro _ _ _ _ _ _ _ _ _ _ _ valid step within
      cases valid with
      | base _ _ => cases within
      | step endpoints _ _ _ => simp [stepEndpoints] at endpoints
  | relationQuery _ _ =>
      intro _ _ _ _ _ _ _ _ _ _ _ valid step within
      cases valid with
      | base _ _ => cases within
      | step endpoints _ _ _ => simp [stepEndpoints] at endpoints
  | congruence _ _ =>
      intro _ _ _ initial _ _ typed steps reads state aligned valid step within
      obtain ⟨binders, typed, closure⟩ := typed
      cases valid with
      | base base _ => simp [isBase] at base
      | step endpoints moved stepped _ _ =>
          simp only [stepEndpoints, Option.some.injEq, Prod.mk.injEq] at endpoints
          obtain ⟨rfl, rfl⟩ := endpoints
          cases within
          cases typed with
          | congruence stepTyped =>
              simp only [readsFrom, stepSource?, Option.all_some, Bool.and_eq_true, List.all_eq_true,
                decide_eq_true_eq] at reads
              simp only [Inputs.request?, Inputs.enter?, bind, Option.bind, Inputs.send, Inputs.level,
                instantiate_source sites initial aligned rfl, Option.some.injEq] at moved
              subst moved
              exact ⟨_, _, _, _, closure ambient inContext, steps rfl stepTyped.sourceTyped,
                applyBindings_scoped_typed stepTyped.sourceTyped stepTyped.sourceCanonical
                  (PremiseState.values state reads.1) (PremiseState.restsSpliced state reads.2), stepped⟩
  | scopedStep _ =>
      intro _ _ _ initial _ _ typed steps reads state aligned valid step within
      obtain ⟨binders, typed, closure⟩ := typed
      cases valid with
      | base base _ => simp [isBase] at base
      | step endpoints moved stepped _ _ =>
          simp only [stepEndpoints, Option.some.injEq, Prod.mk.injEq] at endpoints
          obtain ⟨rfl, rfl⟩ := endpoints
          cases within
          cases typed with
          | scopedStep stepTyped =>
              simp only [readsFrom, stepSource?, Option.all_some, Bool.and_eq_true, List.all_eq_true,
                decide_eq_true_eq] at reads
              simp only [Inputs.request?, Inputs.enter?, bind, Option.bind, Inputs.send, Inputs.level,
                instantiate_source sites initial aligned rfl, Option.some.injEq] at moved
              subst moved
              exact ⟨_, _, _, _, closure ambient inContext, steps rfl stepTyped.sourceTyped,
                applyBindings_scoped_typed stepTyped.sourceTyped stepTyped.sourceCanonical
                  (PremiseState.values state reads.1) (PremiseState.restsSpliced state reads.2), stepped⟩
  | forAll _ _ _ bodyNested =>
      intro _ _ _ _ _ _ typed steps reads state aligned valid step within
      obtain ⟨binders, typed, closure⟩ := typed
      cases typed with
      | forAll declared sameScope bodyTyped =>
          cases valid with
          | base base _ => simp [isBase] at base
          | step endpoints _ _ _ => simp [stepEndpoints] at endpoints
          | forAll found bodies =>
              cases within with
              | forAll inside within =>
                  obtain ⟨element, elementMember, _, bodyValid⟩ := forAllValid_bodies_mem bodies _ inside
                  have keyFound := CollectionMatching.find_of_lookup_collection
                    (StepPremises.lookupOrFvar_of_lookup found)
                  obtain ⟨expected, expectedLookup, carrier⟩ :=
                    PremiseState.captured state _ (List.mem_of_find?_eq_some keyFound)
                  rw [declared, Option.some.injEq] at expectedLookup
                  subst expectedLookup
                  exact bodyNested ⟨binders, bodyTyped, closure⟩ (steps declared)
                    (by simpa only [readsFrom] using reads)
                    (PremiseState.bindElement state sameScope (collection_element_carrier carrier elementMember))
                    (by simpa only [premiseAligned] using aligned) bodyValid step within

/-- **Premise witnesses read along sorted bindings**: the bindings stay sorted, as the sorted step's premises keep
them, and every step the witnesses take starts at an object term of a sort of `sorts` in a context of the family. -/
theorem premises_walk (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (evaluator : SortedEvaluator signatures (engineBasePremises relEnv) language free)
    (presentation : TypesRedexesOn signatures language free contexts sorts) {ambient : List TypeExpr}
    (inContext : ambient ∈ contexts) {scope : BinderScope} {typeContext : List (String × TypeExpr)}
    {sites : Pattern} :
    ∀ {premises : List Premise} {names rests : List String} {initial final : Bindings}
      {witnesses : List Witness},
    (∀ premise ∈ premises, ∃ binders, PremiseTyping language signatures scope typeContext binders premise ∧
      ∀ ambient ∈ contexts, binders ++ ambient ∈ contexts) →
    (∀ premise ∈ premises, StepSortsIn language scope sorts typeContext premise) →
    flowsFrom names rests premises = true →
    PremiseState language free ambient scope typeContext names rests initial →
    (∀ premise ∈ premises, premiseAligned sites premise = true) →
    PremisesValid relEnv language sites initial premises witnesses final →
    PremiseState language free ambient scope typeContext (names ++ premises.flatMap (LanguageDef.Source.premiseProducedFvarNames []))
        (rests ++ premises.flatMap premiseRests) final ∧
      ∀ step, (∃ witness ∈ witnesses, StepWithin step witness) → FromObject relEnv language free contexts sorts step
  | [], _, _, _, _, _, _, _, _, state, _, passed => by
      cases passed
      exact ⟨by simpa only [List.flatMap_nil, List.append_nil] using state,
        fun _ ⟨_, inside, _⟩ => absurd inside List.not_mem_nil⟩
  | premise :: premises, _, _, _, _, _, typed, steps, flows, state, aligned, passed => by
      cases passed with
      | cons first rest =>
          simp only [flowsFrom, Bool.and_eq_true] at flows
          obtain ⟨fuel, evidence⟩ :=
            premiseAt_of_premiseValid relEnv language profile _ (aligned premise List.mem_cons_self) first
          obtain ⟨-, middle⟩ := premise_sorted valid choice evaluator
            (fun inContext sort object step =>
              stepAt_sortedStepAt valid choice evaluator presentation inContext sort object step)
            inContext (typed premise List.mem_cons_self) (steps premise List.mem_cons_self) flows.1 state evidence
          have here := premise_nested inContext (typed premise List.mem_cons_self) (steps premise List.mem_cons_self)
            flows.1 state (aligned premise List.mem_cons_self) first
          obtain ⟨finish, later⟩ := premises_walk valid choice profile evaluator presentation inContext
            (fun other member => typed other (List.mem_cons_of_mem _ member))
            (fun other member => steps other (List.mem_cons_of_mem _ member)) flows.2 middle
            (fun other member => aligned other (List.mem_cons_of_mem _ member)) rest
          refine ⟨by simpa only [List.flatMap_cons, List.append_assoc] using finish, ?_⟩
          rintro step ⟨witness, member, within⟩
          rcases List.mem_cons.mp member with rfl | inRest
          · exact here step within
          · exact later step ⟨witness, inRest, within⟩

/-- **A reference witness of a match-sorted rule at an object term is sorted.** The witness's own final bindings
respect the rule's instance variables in the scope of the typing, bind every right rest to a closed collection of its
kind, and every step its premises take starts at an object term in a context of the family. The rule need not be one of
the language's rewrites: an orientation of an equation, read as a rule, is one too. Its step premises lie at sorts of
`sorts`, at which the presentation types its redexes. -/
theorem witness_sorted (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (evaluator : SortedEvaluator signatures (engineBasePremises relEnv) language free)
    (presentation : TypesRedexesOn signatures language free contexts sorts) {rule : RewriteRule} {scope : BinderScope}
    {type : TypeExpr} (sorted : MatchSorted signatures language free contexts rule scope type)
    (steps : ∀ premise ∈ rule.premises, StepSortsIn language scope sorts (premiseContext rule) premise)
    (aligned : ∀ premise ∈ rule.premises, premiseAligned (captureSitesOf rule.left rule.premises) premise = true)
    {source : Pattern} {initial final : Bindings} {witnesses : List Witness}
    (matched : MatchRel rule.left source initial)
    (passed : PremisesValid relEnv language (captureSitesOf rule.left rule.premises) initial rule.premises witnesses
      final)
    {bound : List TypeExpr} (inContext : bound ∈ contexts)
    (sourceObject : OpenPatternWellSorted language free bound type source) :
    SortedBindings language free bound scope (instanceContext rule) final ∧ RestsSpliced rule.right final ∧
      BagSettled final (kindedRests rule.right) ∧
      ∀ step, (∃ witness ∈ witnesses, StepWithin step witness) →
        FromObject relEnv language free contexts sorts step := by
  obtain ⟨finish, nested⟩ := premises_walk valid choice profile evaluator presentation inContext
    (fun premise inside => (sorted.premisesTyped premise inside).imp fun _ typed => ⟨typed.1, typed.2.1⟩) steps
    sorted.flows
    (PremiseState.of_match valid choice sorted.typed.left_premiseContext matched sourceObject) aligned passed
  obtain ⟨bindingsSorted, spliced⟩ := sorted.final_sorted inContext finish
  exact ⟨bindingsSorted, spliced, bagSettled_of_sorted sorted.typed.right
    (fun _ _ _ lookup => (ruleUseContext_eq_some lookup).2) bindingsSorted spliced, nested⟩

/-- **The instance a reference witness takes at an object term of a sort of `sorts` is sorted.** The witness's own
final bindings respect the rule's type context in the scope a match-sorted typing gives, they bind every right rest to
a collection value, and every step its premises take starts at an object term of a sort of `sorts` in a context of the
family. This is the sorted step's rule case (`SortedRewriting.stepAt_sortedStepAt`) at the bindings the witness
records. -/
theorem instance_sorted (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (evaluator : SortedEvaluator signatures (engineBasePremises relEnv) language free)
    (presentation : TypesRedexesOn signatures language free contexts sorts) {rule : RewriteRule}
    (member : rule ∈ language.rewrites) {source : Pattern} {initial final : Bindings} {witnesses : List Witness}
    (matched : MatchRel rule.left source initial)
    (passed : PremisesValid relEnv language (captureSitesOf rule.left rule.premises) initial rule.premises witnesses
      final)
    {bound : List TypeExpr} {type : TypeExpr} (inContext : bound ∈ contexts) (sort : type ∈ sorts)
    (sourceObject : OpenPatternWellSorted language free bound type source) :
    ∃ scope, MatchSorted signatures language free contexts rule scope type ∧
      SortedBindings language free bound scope (instanceContext rule) final ∧ RestsSpliced rule.right final ∧
      ∀ step, (∃ witness ∈ witnesses, StepWithin step witness) →
        FromObject relEnv language free contexts sorts step := by
  obtain ⟨scope, sorted, steps⟩ := presentation rule member inContext sort sourceObject matched
  have aligned := (ruleAligned_parts (profile rule member)).2.1
  obtain ⟨bindingsSorted, spliced, -, nested⟩ := witness_sorted valid choice profile evaluator presentation sorted
    steps aligned matched passed inContext sourceObject
  exact ⟨scope, sorted, bindingsSorted, spliced, nested⟩

/-! ## Splices close on object terms -/

/-- **A witness taken from an object term closes its splices**, by induction on its size: its instance is sorted, so
it binds every right rest to a closed collection of its kind, and every step its premises take is taken from an
object term. -/
theorem fromObject_closes (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (evaluator : SortedEvaluator signatures (engineBasePremises relEnv) language free)
    (presentation : TypesRedexesOn signatures language free contexts sorts) {witness : Witness}
    (fromObject : FromObject relEnv language free contexts sorts witness) : closes language witness = true := by
  suffices every : ∀ (n : ℕ) {witness : Witness}, sizeOf witness < n →
      FromObject relEnv language free contexts sorts witness → closes language witness = true from
    every _ (Nat.lt_succ_self _) fromObject
  intro n
  induction n with
  | zero => exact fun small => absurd small (Nat.not_lt_zero _)
  | succ n ih =>
      rintro witness small ⟨bound, type, source, target, inContext, sort, sourceObject, stepped⟩
      cases stepped with
      | rule found matched passed _reduced =>
          rename_i index rule initial final witnesses
          have ruleIn := List.mem_iff_getElem?.mpr ⟨index, found⟩
          rw [Mettapedia.OSLF.MeTTaIL.ReferenceStep.Inputs.left_literal,
            matchRule_eq_matchPattern (ruleAligned_leftByCapture (profile rule ruleIn))] at matched
          obtain ⟨_, sorted, bindingsSorted, spliced, nested⟩ := instance_sorted valid choice profile evaluator
            presentation ruleIn (matchPattern_sound matched) passed inContext
            sort sourceObject
          refine (closes_rule_iff found passed).mpr ⟨bagSettled_of_sorted sorted.typed.right
            (fun _ _ _ lookup => (ruleUseContext_eq_some lookup).2) bindingsSorted spliced,
            fun step inside => ih ?_ (nested step inside)⟩
          have := nested_lt (index := index) (initial := initial) inside
          omega

/-- **On object terms, the splices of the reference steps close**: for a validated, aligned presentation that types
its redexes at a sort over a family of contexts, and a relation environment whose engine evaluator is sorted, every
reference step from an object term of that sort in a context of the family closes its splices, nested steps
included. -/
theorem splicesClose_of_object (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (evaluator : SortedEvaluator signatures (engineBasePremises relEnv) language free) {type : TypeExpr}
    (presentation : TypesRedexesAt signatures language free contexts type) {bound : List TypeExpr}
    {source : Pattern} (inContext : bound ∈ contexts)
    (sourceObject : OpenPatternWellSorted language free bound type source) :
    SplicesClose relEnv language source :=
  let ⟨_, sort, rules⟩ := presentation
  fun _ target stepped =>
    fromObject_closes valid choice profile evaluator rules
      ⟨bound, type, source, target, inContext, sort, sourceObject, stepped⟩

/-- **Preservation for the reference step**: on an aligned presentation that types its redexes at the sorts `sorts`,
with a sorted engine evaluator, the target of a reference step from an object term of a sort of `sorts` is an object
term of the source's type in the source's context. -/
theorem step_preserves (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (evaluator : SortedEvaluator signatures (engineBasePremises relEnv) language free)
    (presentation : TypesRedexesOn signatures language free contexts sorts) {bound : List TypeExpr}
    {type : TypeExpr} {source target : Pattern} (inContext : bound ∈ contexts) (sort : type ∈ sorts)
    (sourceObject : OpenPatternWellSorted language free bound type source)
    (stepped : Step relEnv language source target) :
    OpenPatternWellSorted language free bound type target :=
  let ⟨_, step⟩ := (contextualStep_iff_step relEnv language profile).mpr stepped
  sortedStepAt_preserves (stepAt_sortedStepAt valid choice evaluator presentation inContext sort sourceObject step)

/-- A witness determines its target. -/
theorem stepValid_target_eq {witness : Witness} {source source' target target' : Pattern}
    (first : StepValid relEnv language source witness target)
    (second : StepValid relEnv language source' witness target') : target = target' := by
  cases first with
  | rule found _ passed reduced =>
      cases second with
      | rule found' _ passed' reduced' =>
          rw [found, Option.some.injEq] at found'
          subst found'
          rw [← premisesValid_finalOf passed, premisesValid_finalOf passed'] at reduced
          exact Option.some.inj (reduced.symm.trans reduced')

end Witnesses

/-! ## Open rows on typed queries -/

section Rows

variable {signatures : List LogicRelationDecl} {relEnv : RelationEnv} {language : LanguageDef.Source}
  {free : FreeTypeContext}

/-- A row of object terms is data. -/
theorem rowSorted_isDataList {argTypes : List TypeExpr} {row : List Pattern}
    (sorted : RowSorted language free argTypes row) : isDataList row = true := by
  unfold RowSorted at sorted
  induction sorted with
  | nil => rfl
  | cons head _ tail =>
      simp only [isDataList, Bool.and_eq_true]
      exact ⟨isData_of_wellSorted head, tail⟩

/-- **A typed query asks a declared relation**, at every query a typed premise leaves open, its quantified bodies
included. -/
theorem declared_of_openQuery {scope : BinderScope} :
    ∀ {premise : Premise} {typeContext : List (String × TypeExpr)} {binders : List TypeExpr}
      {bound : List String}, PremiseTyping language signatures scope typeContext binders premise →
      ∀ query ∈ premiseOpenQueries bound premise,
        ∃ argTypes, relationArgTypes? signatures query.relation query.arguments.length = some argTypes := by
  intro premise
  induction premise with
  | relationQuery _ _ =>
      intro _ _ _ typed query inside
      cases typed with
      | relationQuery declared _ =>
          simp only [premiseOpenQueries] at inside
          split at inside
          · exact absurd inside List.not_mem_nil
          · rw [List.mem_singleton] at inside
            subst inside
            exact ⟨_, declared⟩
  | congruence _ _ => intro _ _ _ _ query inside; simp [premiseOpenQueries] at inside
  | scopedStep _ => intro _ _ _ _ query inside; simp [premiseOpenQueries] at inside
  | freshness _ => intro _ _ _ _ query inside; simp [premiseOpenQueries] at inside
  | forAll _ _ _ bodyDeclared =>
      intro _ _ _ typed query inside
      cases typed with
      | forAll _ _ bodyTyped => exact bodyDeclared bodyTyped query inside

/-- Every query typed premises leave open asks a declared relation. -/
theorem declared_of_openQueries {scope : BinderScope} {typeContext : List (String × TypeExpr)} :
    ∀ {premises : List Premise} {bound : List String},
      (∀ premise ∈ premises, ∃ binders, PremiseTyping language signatures scope typeContext binders premise) →
      ∀ query ∈ openQueries bound premises,
        ∃ argTypes, relationArgTypes? signatures query.relation query.arguments.length = some argTypes
  | [], _, _, _, inside => absurd inside List.not_mem_nil
  | premise :: _, _, typed, query, inside => by
      simp only [openQueries, List.mem_append] at inside
      rcases inside with here | later
      · obtain ⟨_, premiseTyped⟩ := typed premise List.mem_cons_self
        exact declared_of_openQuery premiseTyped query here
      · exact declared_of_openQueries (fun other member => typed other (List.mem_cons_of_mem _ member)) query
          later

/-- **The rows a typed open query can match are data**, when the rows offered for a declared relation, by the
environment and by the built-in relations, are object terms of its argument types. -/
theorem openRows_of_typed
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted language free argTypes row)
    (builtinRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ builtinRelationTuples language relation asked → RowSorted language free argTypes row)
    {scope : BinderScope} {typeContext : List (String × TypeExpr)} :
    ∀ {premises : List Premise} {bound : List String},
      (∀ premise ∈ premises, ∃ binders, PremiseTyping language signatures scope typeContext binders premise) →
      OpenRows relEnv language bound premises := by
  have rows : ∀ query : OpenQuery, (∃ argTypes, relationArgTypes? signatures query.relation
      query.arguments.length = some argTypes) → ∀ bindings : Bindings,
      ∀ row ∈ queryRows relEnv language query.relation (query.arguments.map (applyBindings bindings)),
        isDataList row = true := by
    rintro query ⟨argTypes, declared⟩ bindings row offered
    have asked : relationArgTypes? signatures query.relation
        (query.arguments.map (applyBindings bindings)).length = some argTypes := by
      rwa [List.length_map]
    rcases List.mem_append.mp offered with builtin | environment
    · exact rowSorted_isDataList (builtinRows asked builtin)
    · exact rowSorted_isDataList (envRows asked environment)
  intro premises bound typed query inside bindings _ _ row offered _ _ _
  exact rows query (declared_of_openQueries typed query inside) bindings row offered

end Rows

/-! ## The compiled step on object terms -/

section Compiled

variable {signatures : List LogicRelationDecl} {relEnv : RelationEnv} {language : LanguageDef.Source}
  {free : FreeTypeContext} {contexts : Set (List TypeExpr)} {sorts : Set TypeExpr} {program : List Clause}

/-- **Every reference step from data whose witness is taken from an object term of a sort of `sorts` is a derivation of
the relation of steps**, by the size of the witness. The rule of each instance is typed at an object term, so its open rows are
data; its instance closes its splices; and every step its premises take is taken from an object term. -/
theorem derives_of_fromObject (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted language free argTypes row)
    (builtinRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ builtinRelationTuples language relation asked → RowSorted language free argTypes row)
    (dataRows : DataRows relEnv language) (presentation : TypesRedexesOn signatures language free contexts sorts)
    (clauses : RuleClauses language program) :
    ∀ (n : ℕ) {witness : Witness} {s t : Pattern}, sizeOf witness < n →
      FromObject relEnv language free contexts sorts witness → isData s = true →
      StepValid relEnv language s witness t →
      Derives (premiseRelations relEnv language) program stepRelation (encode s) (encode t)
  | 0, _, _, _, small, _, _, _ => absurd small (Nat.not_lt_zero _)
  | n + 1, _, _, _, small, ⟨bound, type, source, target, inContext, sort, sourceObject, typedStep⟩, data, stepped => by
      have evaluator := engineBasePremises_sorted envRows builtinRows
      have keeps : ∀ {witness : Witness} {u v : Pattern}, FromObject relEnv language free contexts sorts witness →
          StepValid relEnv language u witness v → isData v = true := by
        rintro witness u v ⟨bound', type', source', target', inContext', sort', object', typed'⟩ valid'
        rw [stepValid_target_eq valid' typed']
        exact isData_of_wellSorted
          (step_preserves valid choice profile evaluator presentation inContext' sort' object' ⟨_, typed'⟩)
      cases stepped with
      | rule found matched passed reduced =>
        rename_i index rule initial final witnesses
        cases typedStep with
        | rule found' matched' passed' _reduced =>
          rw [found, Option.some.injEq] at found'
          subst found'
          have ruleIn := List.mem_iff_getElem?.mpr ⟨index, found⟩
          rw [Mettapedia.OSLF.MeTTaIL.ReferenceStep.Inputs.left_literal] at matched matched'
          have readMatched := matched
          rw [StepPremises.matchRule_of_captureReadable (clauses.byCapture rule ruleIn)] at readMatched
          rw [matchRule_eq_matchPattern (ruleAligned_leftByCapture (profile rule ruleIn))] at matched matched'
          have reads := (ruleAligned_parts (profile rule ruleIn)).1
          rw [ruleReduct?_of_readsByCapture reads, Option.some.injEq] at reduced
          subst reduced
          obtain ⟨_, sorted, bindingsSorted, spliced, nested⟩ := instance_sorted valid choice profile evaluator
            presentation ruleIn (matchPattern_sound matched') passed inContext sort sourceObject
          obtain ⟨c, member, lowered⟩ := clauses.clause rule ruleIn
          obtain ⟨θ, input, output, goals⟩ := DemandRules.readTriple_complete clauses.collections clauses.build
            clauses.forAlls dataRows (clauses.shape rule ruleIn)
            (StepPremises.restsAtCapture_of_captureReadable (clauses.byCapture rule ruleIn))
            (openRows_of_typed envRows builtinRows fun premise inside =>
              (sorted.premisesTyped premise inside).imp fun _ typed => typed.1)
            (clauses.quantified rule ruleIn) lowered
            (S := fun u v => ∃ w, sizeOf w < n ∧ FromObject relEnv language free contexts sorts w ∧
              StepValid relEnv language u w v)
            (fun _ _ _ ⟨_, _, wFrom, wValid⟩ => keeps wFrom wValid)
            (fun _ _ uData ⟨_, wSmall, wFrom, wValid⟩ =>
              derives_of_fromObject valid choice profile envRows builtinRows dataRows presentation clauses n wSmall
                wFrom uData wValid)
            data (fun step inside u v valid' =>
              ⟨step, by have := StepPremises.nested_lt (index := index) (initial := initial) inside; omega,
                nested step inside, valid'⟩)
            readMatched passed (bagSettled_of_sorted sorted.typed.right
            (fun _ _ _ lookup => (ruleUseContext_eq_some lookup).2) bindingsSorted spliced)
            (Mettapedia.OSLF.MeTTaIL.ReferenceStep.applyBindingsMoved?_of_keepsCaptures
              (Mettapedia.OSLF.MeTTaIL.ReferenceStep.keepsCaptures_of_readsByCapture reads) final)
          have clause := DemandTransformation.derives_of_clause member θ goals
          rw [DemandRules.readTriple_relation lowered, input, output] at clause
          exact clause

/-- **On object terms of a sort the compiled program derives exactly the reference steps, to object terms of the
sort.** For a validated, aligned presentation that types its redexes at a sort over a family of contexts, a relation
environment that answers requests of data with data and offers, for each declared relation, rows of object terms of
its argument types, and a program holding the clauses of the presentation's rules: from an object term of the sort in
a context of the family, the relation of steps derives exactly the reference steps, and their targets are object terms
of the sort in the source's context. No condition on splices or on the rows of open queries is asked: typing gives
them. -/
theorem derives_step_iff_typed (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted language free argTypes row)
    (builtinRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ builtinRelationTuples language relation asked → RowSorted language free argTypes row)
    (dataRows : DataRows relEnv language) {type : TypeExpr}
    (presentation : TypesRedexesAt signatures language free contexts type)
    (clauses : RuleClauses language program) {bound : List TypeExpr} {s : Pattern}
    (inContext : bound ∈ contexts) (sourceObject : OpenPatternWellSorted language free bound type s) {w : Expr} :
    Derives (premiseRelations relEnv language) program stepRelation (encode s) w ↔
      ∃ t, w = encode t ∧ Step relEnv language s t ∧ OpenPatternWellSorted language free bound type t := by
  have evaluator := engineBasePremises_sorted envRows builtinRows
  obtain ⟨sorts, sort, rules⟩ := presentation
  constructor
  · rintro ⟨depth, derived⟩
    obtain ⟨t, rfl, stepped⟩ := DemandRules.step_of_derivesAt clauses depth derived
    exact ⟨t, rfl, stepped,
      step_preserves valid choice profile evaluator rules inContext sort sourceObject stepped⟩
  · rintro ⟨t, rfl, ⟨witness, stepped⟩, -⟩
    exact derives_of_fromObject valid choice profile envRows builtinRows dataRows rules clauses
      (sizeOf witness + 1) (Nat.lt_succ_self _) ⟨bound, type, s, t, inContext, sort, sourceObject, stepped⟩
      (isData_of_wellSorted sourceObject) stepped

/-- **The step of a typed presentation on its object terms of a sort is the compiled run's.** For a validated, aligned
presentation the compiler accepts, typing its redexes at a sort over a family of contexts, and a relation environment
as in `derives_step_iff_typed`: the object terms of the sort in a context of the family, related by the reference
step, correspond to the run of the compiled clauses that moves along the relation of steps, on the transform step. A
term is related to the states of the run at its row. -/
def objectStepCorrespondence {O : Type} [DecidableEq O] [Infinite O] {supply : List String}
    (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted language free argTypes row)
    (builtinRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ builtinRelationTuples language relation asked → RowSorted language free argTypes row)
    (dataRows : DataRows relEnv language) {type : TypeExpr}
    (presentation : TypesRedexesAt signatures language free contexts type)
    (computed : EquationRules.clausesOf language supply = .ok program) {bound : List TypeExpr}
    (inContext : bound ∈ contexts) :
    OperationalCorrespondence
      (equalityGSLT (OpenPattern language free bound type) fun s t => Step relEnv language s.1 t.1)
      (programSystem O (specialized rows (relationGraph (premiseRelations relEnv language))
        {ρ | ρ ∈ runRules program [stepRelation]})) :=
  let typed := fun (s : OpenPattern language free bound type) {w : Expr} =>
    derives_step_iff_typed valid choice profile envRows builtinRows dataRows presentation
      (EquationRules.clausesOf_spec computed).1 inContext s.2 (w := w)
  OperationalCorrespondence.comp
    (middle := equalityGSLT Expr (Moves (premiseRelations relEnv language) program [stepRelation]))
    { related := fun s x => x = encode s.1
      readStep := by
        rintro s x y rfl ⟨relation, member, derived⟩
        rw [List.mem_singleton] at member
        subst member
        obtain ⟨t, rfl, stepped, object⟩ := (typed s).mp derived
        exact .inr ⟨⟨t, object⟩, stepped, rfl⟩
      forward := by
        rintro s t x rfl stepped
        exact ⟨encode t.1, (executionPath_nonempty_iff_multiStep _ _ _).mpr (.step ⟨stepRelation,
          List.mem_singleton_self _, (typed s).mpr ⟨t.1, rfl, stepped, t.2⟩⟩ (.refl _)), rfl⟩ }
    (DemandTransformation.stepCorrespondence (premiseRelations relEnv language) program
      (EquationRules.clausesOf_spec computed).2.2.2 [stepRelation])

end Compiled

end Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondence

#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondence.splicesClose_of_object
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondence.derives_step_iff_typed
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondence.objectStepCorrespondence
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondence.witness_sorted
