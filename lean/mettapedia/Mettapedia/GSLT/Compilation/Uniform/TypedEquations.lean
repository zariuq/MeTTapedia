import Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondence
import Mettapedia.GSLT.Compilation.Uniform.DeclaredTripleInstances
import Mettapedia.OSLF.MeTTaIL.ReferenceStepDisciplines

/-!
# The compiled equation steps at typed places

The sorted equation theory replaces only at places of an equation's sort
(`EquationSemantics.SortedEquationContextStep`), and the carrier of the sorted GSLT is the object terms of one sort
under one binder context, closed in free atoms (`SortedRewriting.ObjectTerm`). The compiled relation of one equation
step reads a place (`EquationRules.placeRow`); this module reads its clauses on that carrier.

**Generators at places.** An orientation of an equation is read as a rule, at a sort at which that rule is typed
(`EquationSorts.orientationSorts_sound`); an orientation that binds the variables of its instances is match-sorted at
each of its sorts, at the scope its sides give there (`OrientationsMatchSorted`), so the triple clause, which lifts a
value captured outside a binder to its use under it as the rule applier does (`instantiate_oriented`), derives, from the
row of an object term at a place of the sort, exactly its sorted instances (`triple_sorted`, `sorted_triple`). Taken
back, the converse lowers what the triple lifted, chooses the names the other side lacks over a supply, and its guard
keeps only a term read back that is an object term of the place: then the instance is a sorted instance there
(`converse_sorted`). So the direction that moves a value out from under a binder is read only through the lowering,
which fails exactly when the value uses the bound index. Over a supply that holds the labels of the grammar's
constructors every chosen value of a sorted instance is over the supply, since an object term holds no other label
(`labels_of_hasType`). A law is read at the type of its place (`CollectionLaws.law_sound`), relating object terms of the
place (`SortedDerivedInstance.object_iff`). So a generator clause at a place derives exactly the sorted generators
either way there that keep the binder representation (`generator_typed`, `generator_derives`).

**Orientations under binding declarations.** An equation with binders that declares its binding dependencies is read
under its declaration: an orientation is typed against the declaration at each of its sorts
(`EquationSorts.orientationSorts_declared_sound`), the bindings matching an object term are sorted at the scope of the
typing (`declaredBindings_sorted`), and its triple, which holds each occurrence of a metavariable as the renaming of the
value its arguments give, derives exactly the instances of the declaration's reduct (`DeclaredTripleInstances`). The
per-sort theorems read the reference reduct of an orientation (`ReferenceStep.ruleReduct?`) in either reading
(`sortedInstance_of_reference`, `triple_sorted`, `sorted_triple`, `converse_sorted`, `sorted_converse`).

**The sorts and the contexts.** The step relation lives at a sort: a presentation types its redexes at a set of sorts
`sorts` (`SortedRewriting.TypesRedexesOn`), and the premises of the rules and of the orientations step at sorts of the
set (`SortedRewriting.StepSortsIn`, `OrientationStepsIn`). An equation fires at the places inside a term, at their own
sorts, which need not lie in `sorts`: a generator is read at its place's type, and only the steps its premises take
are read at `sorts`. The context of a place is the term's context under the binders crossed on the way, each the
domain of an arrow that the term's type or a constructor parameter of the grammar declares (`binderPrefix_declared`);
a family closed under these binders (`BindersClosed`) holds every place (`focus_inContext`). The contexts with no
variable of a collection type are closed under binders of no collection type (`bindersClosed_collectionFree`).

**The relation.** For a presentation whose equations the clauses read on object terms at the sorts `sorts`
(`EquationsOnObjects`: the orientations the ordinary matcher reads are aligned rules, match-sorted at the scopes
their sides give, an equation with a binding declaration declares distinct names, the step premises of the orientations
step at sorts of `sorts`, and the sides are free of explicit substitutions; equations read plainly are, at every set
of sorts, `onObjects_of_readPlainly`), and a supply holding the constructors' labels wherever a converse chooses a name
(`SuppliesChoices`), every derivation of the equation relation at the place
of an object term in a family closed under its binders is one typed-place sorted equation step either way, to an
object term of the place, and every such step is a derivation (`derives_equation_typed`). No condition on the heads of
the sides or on the laws is asked: the place decides where a generator fires, the guard what a converse chooses, and
the place's type which laws hold.

**The run.** The object terms of one sort of `sorts` in a context of the family, moving by sorted steps and
typed-place sorted equation steps either way (`ObjectMove`), are exactly the run of the compiled clauses at their
places (`compiledMove_iff`), on the transform step (`objectMoveCorrespondence`). A path of these moves reaches exactly
what the rewrites of `objectGSLT` reach modulo `objectEquations` (`objectMoves_iff`), and so does a path of the run's
moves from the row of an object term (`compiledReach_iff`): every move from the row of an object term at a place is to
the row of an object term there, so the run passes through no other row (`compiledReach_rows`).
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.TypedEquations

open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec (MatchRel MatchArgsRel MatchBagRel matchPattern_sound matchPattern_iff_matchRel
  mergeBindings_subsumed_left mergeBindings_subsumed_right)
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.Substitution (noExplicitSubst allNoExplicitSubst)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (PremisesAt engineBasePremises)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (PremisesValid StepValid Witness ReferenceProfile premiseAligned
  captureSitesOf captureSites ruleAligned ruleAligned_parts instantiate_right ruleReduct? readsByCapture
  ruleReduct?_of_readsByCapture premisesAt_of_premisesValid premisesValid_of_premisesAt)
open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping (DeclaredTyping)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule orientedRule_premises
  orientedRule_typeContext)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.BagNormalForm (elementsHaveType_iff)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (SortedBindings BinderScope SortedEquationInstance
  SortedEquationInstanceAt SortedEquationGenerator SortedDerivedInstance SortedEquationContextStep DerivedInstance
  derivedInstance_of_sorted readsRaw)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open EquationRules (equationRelation GeneratorClause EquationClauses)
open DemandRules (mem_freeNames)
open Mettapedia.GSLT.LanguageDef.WellSorted (hasType_collection_inversion)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (AlgebraRule)
open Mettapedia.GSLT.LanguageDef.EquationSortInference (orientationScope)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Presentation.Schematic (inst)
open MatchesAndInstances (BagSettled)
open StepPremises (StepWithin kindedRests)
open OrderedMatching (isData isDataList)
open QueryPremises (DataRows)
open DemandTransformation (Clause Derives DerivesAt goalHolds)
open DemandRules (premiseRelations stepRelation tripleClause converseClause RuleClauses triple_sound triple_complete
  converse_sound converse_complete derivesAt_unfolds step_of_derivesAt QuantifiedPresent premisesQuantified freeNames
  mem_freeNames)
open StepPremises (TripleShape)
open OrderedMatching (names)
open MatchesAndInstances (vectorRests bagRests)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (encode appTerm symTerm)
open TypedCorrespondence (FromObject witness_sorted derives_of_fromObject step_preserves openRows_of_typed
  isData_of_wellSorted stepValid_target_eq derives_step_iff_typed)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step contextualStep_iff_step)
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions (relationGraph
  programSystem specialized rows)
open DemandTransformation (Moves runRules)

/-! ## Terms read back from typed schemas -/

section ReadBack

variable {language : LanguageDef} {free : FreeTypeContext} {bound : List TypeExpr} {scope : BinderScope}
  {typeContext : List (String × TypeExpr)}

/-- The representation an authored parameter asks of a schema is the one its matched data term has. -/
theorem representation_of_match {parameter : TermParam} {schema target : Pattern} {bindings : Bindings}
    (represented : MatchesParameterRepresentation parameter schema) (matched : MatchRel schema target bindings)
    (data : isData target = true) : MatchesParameterRepresentation parameter target := by
  cases parameter with
  | simple => trivial
  | abstractionNamed binderName bodyName type =>
      obtain ⟨body, rfl⟩ := (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp represented
      cases matched with
      | lambda _ =>
          rename_i binder _ _
          simp only [isData, Bool.and_eq_true, Option.isNone_iff_eq_none] at data
          rw [data.1]
          trivial
  | multiAbstractionNamed binderNames bodyName type =>
      obtain ⟨arity, body, rfl⟩ :=
        (matchesParameterRepresentation_multiAbstractionNamed_iff _ _ _ _).mp represented
      cases matched with
      | multiLambda _ =>
          rename_i binders _ _
          simp only [isData, Bool.and_eq_true, List.isEmpty_iff] at data
          rw [data.1]
          trivial

/-- An element of a list is the one at an index or an element of the list with that index erased. -/
private theorem mem_eraseIdx_or {α : Type} {list : List α} {index : ℕ} (inBounds : index < list.length) {x : α}
    (member : x ∈ list) : x = list[index] ∨ x ∈ list.eraseIdx index := by
  obtain ⟨position, positionBound, rfl⟩ := List.getElem_of_mem member
  by_cases same : position = index
  · subst same
    exact .inl rfl
  · exact .inr (List.mem_eraseIdx_iff_getElem.mpr ⟨position, positionBound, same, rfl⟩)

mutual
  /-- **A term matched by a typed schema with sorted captures is sorted**, the converse of
  `SortedRewriting.matchRel_capturesScoped`. A data term that a schema typed with exact captures and free of explicit
  substitutions matches, at bindings whose every lookup is an object term of its declared type in its scope, is an
  object term of the schema's type under the schema's binders and the ambient ones. -/
  theorem matchRel_typed {schema target : Pattern} {bindings : Bindings} (matched : MatchRel schema target bindings)
      {schemaBound : List TypeExpr} {type : TypeExpr}
      (schemaTyped : ScopedHasType language (captureContext scope typeContext) schemaBound schema type)
      (captured : ∀ name value, bindings.find? (fun entry => entry.1 == name) = some (name, value) →
        ∃ expected, FreeTypeContext.ofList typeContext name = some expected ∧
          OpenPatternWellSorted language free (scope name ++ bound) expected value)
      (noSubst : noExplicitSubst schema = true) (data : isData target = true) :
      HasType language free (schemaBound ++ bound) target type ∧ isObjectPattern target = true := by
    cases matched with
    | @fvar name _ =>
        cases schemaTyped with
        | fvar lookup =>
            obtain ⟨scopeEq, declared⟩ := captureContext_eq_some lookup
            obtain ⟨expected, expectedLookup, value⟩ := captured name target (by simp)
            rw [declared, Option.some.injEq] at expectedLookup
            subst expectedLookup scopeEq
            exact ⟨value.1, value.2.2.1⟩
    | bvar =>
        cases schemaTyped with
        | bvar lookup =>
            refine ⟨.bvar ?_, rfl⟩
            rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp lookup).1]
            exact lookup
    | apply argumentsMatched _ =>
        cases schemaTyped with
        | constructor member ordinary schemaArguments =>
            simp only [noExplicitSubst] at noSubst
            simp only [isData] at data
            obtain ⟨arguments, object⟩ := matchArgs_typed argumentsMatched schemaArguments
              (fun name value found => captured name value found) noSubst data
            exact ⟨.constructor member ordinary arguments, by simpa only [isObjectPattern] using object⟩
    | lambda bodyMatched =>
        cases schemaTyped with
        | lambda schemaBody =>
            simp only [noExplicitSubst] at noSubst
            simp only [isData, Bool.and_eq_true] at data
            obtain ⟨body, object⟩ := matchRel_typed bodyMatched schemaBody captured noSubst data.2
            exact ⟨.lambda body, by simpa only [isObjectPattern] using object⟩
    | multiLambda bodyMatched =>
        cases schemaTyped with
        | multiLambda schemaBody =>
            simp only [noExplicitSubst] at noSubst
            simp only [isData, Bool.and_eq_true] at data
            obtain ⟨body, object⟩ := matchRel_typed bodyMatched schemaBody captured noSubst data.2
            exact ⟨.multiLambda (by simpa only [List.append_assoc] using body),
              by simpa only [isObjectPattern] using object⟩
    | collection _ bagMatched =>
        simp only [noExplicitSubst] at noSubst
        simp only [isData, Bool.and_eq_true, Option.isNone_iff_eq_none] at data
        obtain ⟨rfl, elementsData⟩ := data
        cases schemaTyped with
        | collection schemaElements schemaRest =>
            have all := matchBag_typed bagMatched schemaElements schemaRest captured noSubst elementsData
            exact ⟨.collection ((elementsHaveType_iff (language := language)).mpr fun element member =>
              (all element member).1), by simpa [isObjectPattern] using
                (Mettapedia.OSLF.MeTTaIL.GeneralPremise.objectList_iff _).mpr fun element member =>
                  (all element member).2⟩
        | collectionConstructor member shape schemaElements schemaRest =>
            have all := matchBag_typed bagMatched schemaElements schemaRest captured noSubst elementsData
            exact ⟨.collectionConstructor member shape ((elementsHaveType_iff (language := language)).mpr
              fun element member => (all element member).1), by simpa [isObjectPattern] using
                (Mettapedia.OSLF.MeTTaIL.GeneralPremise.objectList_iff _).mpr fun element member =>
                  (all element member).2⟩
    | vector argumentsMatched =>
        simp only [noExplicitSubst] at noSubst
        simp only [isData, Bool.and_eq_true, Option.isNone_iff_eq_none] at data
        obtain ⟨rfl, elementsData⟩ := data
        cases schemaTyped with
        | collection schemaElements _ =>
            have all := matchElements_typed argumentsMatched schemaElements captured noSubst elementsData
            exact ⟨.collection ((elementsHaveType_iff (language := language)).mpr fun element member =>
              (all element member).1), by simpa [isObjectPattern] using
                (Mettapedia.OSLF.MeTTaIL.GeneralPremise.objectList_iff _).mpr fun element member =>
                  (all element member).2⟩
        | collectionConstructor member shape schemaElements _ =>
            have all := matchElements_typed argumentsMatched schemaElements captured noSubst elementsData
            exact ⟨.collectionConstructor member shape ((elementsHaveType_iff (language := language)).mpr
              fun element member => (all element member).1), by simpa [isObjectPattern] using
                (Mettapedia.OSLF.MeTTaIL.GeneralPremise.objectList_iff _).mpr fun element member =>
                  (all element member).2⟩
    | @vectorRest elements prefixBindings restName _ targets _ prefixMatched merged =>
        simp only [noExplicitSubst] at noSubst
        simp only [isData, Bool.and_eq_true, Option.isNone_iff_eq_none] at data
        obtain ⟨rfl, elementsData⟩ := data
        have restValue : ∀ {elementType : TypeExpr},
            ScopedRestHasType (captureContext scope typeContext) schemaBound .vec elementType (some restName) →
            ∀ element ∈ targets.drop elements.length,
              HasType language free (schemaBound ++ bound) element elementType ∧ isObjectPattern element = true := by
          intro elementType restTyped element member
          obtain ⟨scopeEq, declared⟩ := captureContext_eq_some restTyped
          obtain ⟨expected, expectedLookup, value⟩ :=
            captured restName (.collection .vec (targets.drop elements.length) none)
              (mergeBindings_subsumed_right merged (by simp))
          rw [declared, Option.some.injEq] at expectedLookup
          subst expectedLookup
          rw [← scopeEq] at value
          have carrier := collection_element_carrier value member
          exact ⟨carrier.1, carrier.2.2.1⟩
        have prefixTyped : ∀ {elementType : TypeExpr},
            ScopedElementsHaveType language (captureContext scope typeContext) schemaBound elements elementType →
            ∀ element ∈ targets.take elements.length,
              HasType language free (schemaBound ++ bound) element elementType ∧ isObjectPattern element = true :=
          fun schemaElements => matchElements_typed prefixMatched schemaElements
            (fun name value found => captured name value (mergeBindings_subsumed_left merged found))
            noSubst (OrderedMatching.isDataList_iff.mpr fun element member =>
              OrderedMatching.isDataList_iff.mp elementsData element (List.mem_of_mem_take member))
        have whole : ∀ {elementType : TypeExpr},
            ScopedElementsHaveType language (captureContext scope typeContext) schemaBound elements elementType →
            ScopedRestHasType (captureContext scope typeContext) schemaBound .vec elementType (some restName) →
            ∀ element ∈ targets,
              HasType language free (schemaBound ++ bound) element elementType ∧ isObjectPattern element = true := by
          intro elementType schemaElements restTyped element member
          rw [← List.take_append_drop elements.length targets] at member
          rcases List.mem_append.mp member with inTake | inDrop
          · exact prefixTyped schemaElements element inTake
          · exact restValue restTyped element inDrop
        cases schemaTyped with
        | collection schemaElements schemaRest =>
            have all := whole schemaElements schemaRest
            have objects : isObjectPatternList targets = true :=
              (Mettapedia.OSLF.MeTTaIL.GeneralPremise.objectList_iff _).mpr fun element member =>
                (all element member).2
            exact ⟨.collection ((elementsHaveType_iff (language := language)).mpr fun element member =>
              (all element member).1), by simpa [isObjectPattern] using objects⟩
        | collectionConstructor member shape schemaElements schemaRest =>
            have all := whole schemaElements schemaRest
            have objects : isObjectPatternList targets = true :=
              (Mettapedia.OSLF.MeTTaIL.GeneralPremise.objectList_iff _).mpr fun element member =>
                (all element member).2
            exact ⟨.collectionConstructor member shape ((elementsHaveType_iff (language := language)).mpr
              fun element member => (all element member).1), by simpa [isObjectPattern] using objects⟩
    | subst => simp [noExplicitSubst] at noSubst
  termination_by sizeOf schema

  theorem matchArgs_typed {schemas targets : List Pattern} {bindings : Bindings}
      (matched : MatchArgsRel schemas targets bindings) {schemaBound : List TypeExpr} {parameters : List TermParam}
      (schemasTyped : ScopedArgumentsHaveTypes language (captureContext scope typeContext) schemaBound schemas
        parameters)
      (captured : ∀ name value, bindings.find? (fun entry => entry.1 == name) = some (name, value) →
        ∃ expected, FreeTypeContext.ofList typeContext name = some expected ∧
          OpenPatternWellSorted language free (scope name ++ bound) expected value)
      (noSubst : allNoExplicitSubst schemas = true) (data : isDataList targets = true) :
      ArgumentsHaveTypes language free (schemaBound ++ bound) targets parameters ∧
        isObjectPatternList targets = true := by
    cases matched with
    | nil =>
        cases schemasTyped
        exact ⟨.nil, rfl⟩
    | cons headMatched tailMatched merged =>
        cases schemasTyped with
        | cons represented expected headSchema tailSchemas =>
            simp only [allNoExplicitSubst, Bool.and_eq_true] at noSubst
            simp only [isDataList, Bool.and_eq_true] at data
            obtain ⟨head, headObject⟩ := matchRel_typed headMatched headSchema
              (fun name value found => captured name value (mergeBindings_subsumed_left merged found))
              noSubst.1 data.1
            obtain ⟨tail, tailObject⟩ := matchArgs_typed tailMatched tailSchemas
              (fun name value found => captured name value (mergeBindings_subsumed_right merged found))
              noSubst.2 data.2
            exact ⟨.cons (representation_of_match represented headMatched data.1) expected head tail,
              by simp [isObjectPatternList, headObject, tailObject]⟩
  termination_by sizeOf schemas

  theorem matchElements_typed {schemas targets : List Pattern} {bindings : Bindings}
      (matched : MatchArgsRel schemas targets bindings) {schemaBound : List TypeExpr} {elementType : TypeExpr}
      (schemasTyped : ScopedElementsHaveType language (captureContext scope typeContext) schemaBound schemas
        elementType)
      (captured : ∀ name value, bindings.find? (fun entry => entry.1 == name) = some (name, value) →
        ∃ expected, FreeTypeContext.ofList typeContext name = some expected ∧
          OpenPatternWellSorted language free (scope name ++ bound) expected value)
      (noSubst : allNoExplicitSubst schemas = true) (data : isDataList targets = true) :
      ∀ element ∈ targets,
        HasType language free (schemaBound ++ bound) element elementType ∧ isObjectPattern element = true := by
    cases matched with
    | nil => exact fun _ member => absurd member List.not_mem_nil
    | cons headMatched tailMatched merged =>
        cases schemasTyped with
        | cons headSchema tailSchemas =>
            simp only [allNoExplicitSubst, Bool.and_eq_true] at noSubst
            simp only [isDataList, Bool.and_eq_true] at data
            have head := matchRel_typed headMatched headSchema
              (fun name value found => captured name value (mergeBindings_subsumed_left merged found))
              noSubst.1 data.1
            have tail := matchElements_typed tailMatched tailSchemas
              (fun name value found => captured name value (mergeBindings_subsumed_right merged found))
              noSubst.2 data.2
            intro element member
            rcases List.mem_cons.mp member with rfl | later
            · exact head
            · exact tail element later
  termination_by sizeOf schemas

  theorem matchBag_typed {schemas : List Pattern} {rest : Option String} {kind : CollType}
      {targets : List Pattern} {bindings : Bindings} (matched : MatchBagRel schemas rest kind targets bindings)
      {schemaBound : List TypeExpr} {elementType : TypeExpr}
      (schemasTyped : ScopedElementsHaveType language (captureContext scope typeContext) schemaBound schemas
        elementType)
      (restTyped : ScopedRestHasType (captureContext scope typeContext) schemaBound kind elementType rest)
      (captured : ∀ name value, bindings.find? (fun entry => entry.1 == name) = some (name, value) →
        ∃ expected, FreeTypeContext.ofList typeContext name = some expected ∧
          OpenPatternWellSorted language free (scope name ++ bound) expected value)
      (noSubst : allNoExplicitSubst schemas = true) (data : isDataList targets = true) :
      ∀ element ∈ targets,
        HasType language free (schemaBound ++ bound) element elementType ∧ isObjectPattern element = true := by
    cases matched with
    | nilNoRest => exact fun _ member => absurd member List.not_mem_nil
    | @nilRest restName _ _ =>
        intro element member
        obtain ⟨scopeEq, declared⟩ := captureContext_eq_some restTyped
        obtain ⟨expected, expectedLookup, value⟩ := captured restName (.collection kind targets none) (by simp)
        rw [declared, Option.some.injEq] at expectedLookup
        subst expectedLookup
        rw [← scopeEq] at value
        have carrier := collection_element_carrier value member
        exact ⟨carrier.1, carrier.2.2.1⟩
    | cons index inBounds headMatched tailMatched merged =>
        cases schemasTyped with
        | cons headSchema tailSchemas =>
            simp only [allNoExplicitSubst, Bool.and_eq_true] at noSubst
            have elementsData := OrderedMatching.isDataList_iff.mp data
            have head := matchRel_typed headMatched headSchema
              (fun name value found => captured name value (mergeBindings_subsumed_left merged found))
              noSubst.1 (elementsData _ (List.getElem_mem inBounds))
            have tail := matchBag_typed tailMatched tailSchemas restTyped
              (fun name value found => captured name value (mergeBindings_subsumed_right merged found))
              noSubst.2 (OrderedMatching.isDataList_iff.mpr fun element member =>
                elementsData element (List.mem_of_mem_eraseIdx member))
            intro element member
            rcases mem_eraseIdx_or inBounds member with rfl | later
            · exact head
            · exact tail element later
  termination_by sizeOf schemas
end

end ReadBack

/-! ## Instances of data -/

section DataInstances

open OrderedMatching (Settled)

mutual
  /-- Data carries no binder display names. -/
  theorem canonical_of_isData : ∀ {pattern : Pattern}, isData pattern = true →
      pattern.hasCanonicalBinderMetadata = true
    | .fvar _, _ => rfl
    | .bvar _, _ => rfl
    | .apply _ _, data => by
        simp only [isData] at data
        simpa only [Pattern.hasCanonicalBinderMetadata] using canonicalList_of_isDataList data
    | .collection _ _ _, data => by
        simp only [isData, Bool.and_eq_true] at data
        simpa only [Pattern.hasCanonicalBinderMetadata] using canonicalList_of_isDataList data.2
    | .lambda _ _, data => by
        simp only [isData, Bool.and_eq_true] at data
        simp only [Pattern.hasCanonicalBinderMetadata, data.1, canonical_of_isData data.2, Bool.and_self]
    | .multiLambda _ _ _, data => by
        simp only [isData, Bool.and_eq_true] at data
        simp only [Pattern.hasCanonicalBinderMetadata, data.1, canonical_of_isData data.2, Bool.and_self]
    | .subst _ _, data => by
        simp only [isData, Bool.and_eq_true] at data
        simp only [Pattern.hasCanonicalBinderMetadata, canonical_of_isData data.1, canonical_of_isData data.2,
          Bool.and_self]

  theorem canonicalList_of_isDataList : ∀ {patterns : List Pattern}, isDataList patterns = true →
      Pattern.hasCanonicalBinderMetadataList patterns = true
    | [], _ => rfl
    | _ :: _, data => by
        simp only [isDataList, Bool.and_eq_true] at data
        simp only [Pattern.hasCanonicalBinderMetadataList, canonical_of_isData data.1,
          canonicalList_of_isDataList data.2, Bool.and_self]
end

/-- A data object term of a type is an object term of it. -/
theorem object_of_data {language : LanguageDef} {free : FreeTypeContext} {bound : List TypeExpr}
    {type : TypeExpr} {pattern : Pattern} (typed : HasType language free bound pattern type)
    (object : isObjectPattern pattern = true) (data : isData pattern = true) :
    OpenPatternWellSorted language free bound type pattern :=
  ⟨typed, canonical_of_isData data, object, typed.isWellScopedAt⟩

mutual
  /-- **A data instance settles its pattern's rests**: where a rest is not bound to a closed collection of its kind,
  the instance keeps an open tail, which is no datum. -/
  theorem settled_of_instance {bindings : Bindings} : ∀ {pattern : Pattern}, noExplicitSubst pattern = true →
      isData (applyBindings bindings pattern) = true →
      Settled bindings (vectorRests pattern) ∧ BagSettled bindings (bagRests pattern)
    | .fvar _, _, _ => ⟨by simp [vectorRests, Settled], by simp [bagRests, BagSettled]⟩
    | .bvar _, _, _ => ⟨by simp [vectorRests, Settled], by simp [bagRests, BagSettled]⟩
    | .apply _ arguments, noSubst, data => by
        simp only [noExplicitSubst] at noSubst
        simp only [applyBindings, isData] at data
        simpa only [vectorRests, bagRests] using settledList_of_instance noSubst data
    | .lambda _ body, noSubst, data => by
        simp only [noExplicitSubst] at noSubst
        simp only [applyBindings, isData, Bool.and_eq_true] at data
        simpa only [vectorRests, bagRests] using settled_of_instance noSubst data.2
    | .multiLambda _ _ body, noSubst, data => by
        simp only [noExplicitSubst] at noSubst
        simp only [applyBindings, isData, Bool.and_eq_true] at data
        simpa only [vectorRests, bagRests] using settled_of_instance noSubst data.2
    | .subst _ _, noSubst, _ => by simp [noExplicitSubst] at noSubst
    | .collection kind elements rest, noSubst, data => by
        simp only [noExplicitSubst] at noSubst
        have elementsData : isDataList (elements.map (applyBindings bindings)) = true ∧
            ∀ name ∈ rest.toList, ∃ tail,
              bindings.find? (·.1 == name) = some (name, .collection kind tail none) := by
          cases rest with
          | none =>
              simp only [applyBindings, isData, Option.isNone_none, Bool.true_and, List.append_nil] at data
              exact ⟨data, by simp⟩
          | some name =>
              cases found : bindings.find? (·.1 == name) with
              | none => simp [applyBindings, found, isData] at data
              | some entry =>
                  obtain ⟨key, value⟩ := entry
                  have keyIs := OrderedMatching.find_named found
                  simp only [Prod.mk.injEq] at keyIs
                  obtain ⟨rfl, -⟩ := keyIs
                  cases value with
                  | collection boundKind tail tailRest =>
                      cases tailRest with
                      | none =>
                          by_cases sameKind : boundKind = kind
                          · subst sameKind
                            simp only [applyBindings, found, beq_self_eq_true, if_true, isData, Option.isNone_none,
                              Bool.true_and] at data
                            exact ⟨(OrderedMatching.isDataList_iff.mpr fun element member =>
                              OrderedMatching.isDataList_iff.mp data element (List.mem_append_left _ member)),
                              fun other member => by
                                simp only [Option.toList_some, List.mem_singleton] at member
                                subst member
                                exact ⟨tail, found⟩⟩
                          · simp [applyBindings, found, sameKind, isData] at data
                      | some _ => simp [applyBindings, found, isData] at data
                  | _ => simp [applyBindings, found, isData] at data
        obtain ⟨settledElements, bagElements⟩ := settledList_of_instance noSubst elementsData.1
        cases kind with
        | vec =>
            refine ⟨fun name member => ?_, by simpa only [bagRests] using bagElements⟩
            simp only [vectorRests, List.mem_append] at member
            rcases member with inElements | inRest
            · exact settledElements name inElements
            · exact elementsData.2 name inRest
        | hashBag =>
            refine ⟨by simpa only [vectorRests] using settledElements, fun pair member => ?_⟩
            simp only [bagRests, List.mem_append] at member
            rcases member with inElements | inRest
            · exact bagElements pair inElements
            · cases rest with
              | none => simp at inRest
              | some name =>
                  simp only [Option.map_some, Option.toList_some, List.mem_singleton] at inRest
                  subst inRest
                  exact elementsData.2 name (by simp)
        | hashSet =>
            refine ⟨by simpa only [vectorRests] using settledElements, fun pair member => ?_⟩
            simp only [bagRests, List.mem_append] at member
            rcases member with inElements | inRest
            · exact bagElements pair inElements
            · cases rest with
              | none => simp at inRest
              | some name =>
                  simp only [Option.map_some, Option.toList_some, List.mem_singleton] at inRest
                  subst inRest
                  exact elementsData.2 name (by simp)

  theorem settledList_of_instance {bindings : Bindings} : ∀ {patterns : List Pattern},
      allNoExplicitSubst patterns = true → isDataList (patterns.map (applyBindings bindings)) = true →
      Settled bindings (MatchesAndInstances.vectorRestsList patterns) ∧
        BagSettled bindings (MatchesAndInstances.bagRestsList patterns)
    | [], _, _ => ⟨by simp [MatchesAndInstances.vectorRestsList, Settled],
        by simp [MatchesAndInstances.bagRestsList, BagSettled]⟩
    | _ :: _, noSubst, data => by
        simp only [allNoExplicitSubst, Bool.and_eq_true] at noSubst
        simp only [List.map_cons, isDataList, Bool.and_eq_true] at data
        obtain ⟨headSettled, headBags⟩ := settled_of_instance noSubst.1 data.1
        obtain ⟨tailSettled, tailBags⟩ := settledList_of_instance noSubst.2 data.2
        refine ⟨fun name member => ?_, fun pair member => ?_⟩
        · simp only [MatchesAndInstances.vectorRestsList, List.mem_append] at member
          exact member.elim (headSettled name) (tailSettled name)
        · simp only [MatchesAndInstances.bagRestsList, List.mem_append] at member
          exact member.elim (headBags pair) (tailBags pair)
end

end DataInstances

/-! ## Labels of object terms -/

mutual
  /-- **An object term holds only the labels of its grammar's constructors**: in the empty free context it has no
  free name. -/
  theorem labels_of_hasType {language : LanguageDef} :
      ∀ {bound : List TypeExpr} {p : Pattern} {type : TypeExpr},
        HasType language FreeTypeContext.empty bound p type →
        ∀ label ∈ DataClauses.labelsOf p, ∃ rule ∈ language.terms, rule.label = label
    | _, _, _, .bvar _, _, inside => by simp [DataClauses.labelsOf] at inside
    | _, _, _, .fvar lookup, _, _ => by simp [FreeTypeContext.empty] at lookup
    | _, _, _, .constructor member _ arguments, label, inside => by
        simp only [DataClauses.labelsOf, List.mem_cons] at inside
        rcases inside with rfl | inArguments
        · exact ⟨_, member, rfl⟩
        · exact labels_of_arguments arguments label inArguments
    | _, _, _, .lambda body, label, inside =>
        labels_of_hasType body label (by simpa [DataClauses.labelsOf] using inside)
    | _, _, _, .multiLambda body, label, inside =>
        labels_of_hasType body label (by simpa [DataClauses.labelsOf] using inside)
    | _, _, _, .subst body replacement, label, inside => by
        simp only [DataClauses.labelsOf, List.mem_append] at inside
        exact inside.elim (labels_of_hasType body label) (labels_of_hasType replacement label)
    | _, _, _, .collection elements, label, inside =>
        labels_of_elements elements label (by simpa [DataClauses.labelsOf] using inside)
    | _, _, _, .collectionConstructor _ _ elements, label, inside =>
        labels_of_elements elements label (by simpa [DataClauses.labelsOf] using inside)

  theorem labels_of_arguments {language : LanguageDef} :
      ∀ {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam},
        ArgumentsHaveTypes language FreeTypeContext.empty bound arguments parameters →
        ∀ label ∈ DataClauses.labelsOfList arguments, ∃ rule ∈ language.terms, rule.label = label
    | _, _, _, .nil, _, inside => by simp [DataClauses.labelsOfList] at inside
    | _, _, _, .cons _ _ head tail, label, inside => by
        simp only [DataClauses.labelsOfList, List.mem_append] at inside
        exact inside.elim (labels_of_hasType head label) (labels_of_arguments tail label)

  theorem labels_of_elements {language : LanguageDef} :
      ∀ {bound : List TypeExpr} {elements : List Pattern} {elementType : TypeExpr},
        ElementsHaveType language FreeTypeContext.empty bound elements elementType →
        ∀ label ∈ DataClauses.labelsOfList elements, ∃ rule ∈ language.terms, rule.label = label
    | _, _, _, .nil _ _, _, inside => by simp [DataClauses.labelsOfList] at inside
    | _, _, _, .cons head tail, label, inside => by
        simp only [DataClauses.labelsOfList, List.mem_append] at inside
        exact inside.elim (labels_of_hasType head label) (labels_of_elements tail label)
end

/-! ## The other side of a law -/

/-- **The source of a law at a place is typed when its target is**: a law of bags and sets keeps the elements, and a
law of an algebra types its source by its own premises. -/
theorem sortedDerivedInstance_source_typed {language : LanguageDef} {bound : List TypeExpr} {type : TypeExpr}
    {source target : Pattern} (derived : SortedDerivedInstance language bound type source target)
    (typed : HasType language FreeTypeContext.empty bound target type) :
    HasType language FreeTypeContext.empty bound source type := by
  have kindLaw : ∀ {kind : CollType} {elements elements' : List Pattern},
      HasType language FreeTypeContext.empty bound (.collection kind elements' none) type →
      (∀ element ∈ elements, element ∈ elements') →
      HasType language FreeTypeContext.empty bound (.collection kind elements none) type := by
    intro kind elements elements' collectionTyped included
    rcases hasType_collection_inversion collectionTyped with
      ⟨elementType, rfl, elementsTyped⟩ |
        ⟨rule, parameterName, elementType, member, shape, rfl, elementsTyped⟩
    · exact .collection (elementsHaveType_iff.mpr fun element inside =>
        elementsHaveType_iff.mp elementsTyped element (included element inside))
    · exact .collectionConstructor member shape (elementsHaveType_iff.mpr fun element inside =>
        elementsHaveType_iff.mp elementsTyped element (included element inside))
  cases derived with
  | bagPerm _ _ permutation => exact kindLaw typed fun _ member => permutation.mem_iff.mp member
  | setPerm _ _ permutation => exact kindLaw typed fun _ member => permutation.mem_iff.mp member
  | setDedup _ _ =>
      refine kindLaw typed fun element member => ?_
      simp only [List.mem_cons] at member ⊢
      rcases member with rfl | rfl | inTail
      · exact .inl rfl
      · exact .inl rfl
      · exact .inr inTail
  | flatten algebraRule _ bare elementsTyped =>
      refine algebraRule.collection_hasType bare (elementsHaveType_iff.mpr fun element member => ?_)
      simp only [List.mem_append, List.mem_cons] at member
      rcases member with inPre | rfl | inPost
      · exact elementsHaveType_iff.mp elementsTyped element (by simp [inPre])
      · exact algebraRule.collection_hasType bare (elementsHaveType_iff.mpr fun inner member =>
          elementsHaveType_iff.mp elementsTyped inner (by simp [member]))
      · exact elementsHaveType_iff.mp elementsTyped element (by simp [inPost])
  | singleton algebraRule _ bare elementTyped =>
      exact algebraRule.collection_hasType bare (.cons elementTyped (.nil _ _))
  | unitElim algebraRule declared bare elementsTyped =>
      refine algebraRule.collection_hasType bare (elementsHaveType_iff.mpr fun element member => ?_)
      simp only [List.mem_append, List.mem_cons] at member
      rcases member with inPre | rfl | inPost
      · exact elementsHaveType_iff.mp elementsTyped element (by simp [inPre])
      · exact algebraRule.unit_hasType declared bound
      · exact elementsHaveType_iff.mp elementsTyped element (by simp [inPost])
  | emptyUnit algebraRule _ bare => exact algebraRule.collection_hasType bare (.nil _ _)

/-- **A law at a place relates object terms of the place.** -/
theorem sortedDerivedInstance_object_iff {language : LanguageDef} {bound : List TypeExpr} {type : TypeExpr}
    {source target : Pattern} (derived : SortedDerivedInstance language bound type source target) :
    OpenPatternWellSorted language FreeTypeContext.empty bound type source ↔
      OpenPatternWellSorted language FreeTypeContext.empty bound type target := by
  have raw := derivedInstance_of_sorted derived
  constructor
  · rintro ⟨typed, canonical, object, -⟩
    have targetTyped := derived.target_typed typed
    exact ⟨targetTyped, (raw.hasCanonicalBinderMetadata_iff).mp canonical, (raw.isObjectPattern_iff).mp object,
      targetTyped.isWellScopedAt⟩
  · rintro ⟨typed, canonical, object, -⟩
    have sourceTyped := sortedDerivedInstance_source_typed derived typed
    exact ⟨sourceTyped, (raw.hasCanonicalBinderMetadata_iff).mpr canonical, (raw.isObjectPattern_iff).mpr object,
      sourceTyped.isWellScopedAt⟩

/-! ## Orientations that match sorted at the scopes their sides determine -/

/-- **The orientations of an equation match sorted at the scopes their sides determine** over the contexts `contexts`:
each orientation, read as a rule, that binds the variables of its instances is match-sorted at each of its sorts
(`EquationSorts.orientationSorts`), at the scope its sides give there (`EquationSortInference.orientationScope`). A
variable only a premise holds is under no binder of either side, so its scope there is empty. -/
def OrientationsMatchSorted (signatures : List LogicRelationDecl) (language : LanguageDef)
    (contexts : Set (List TypeExpr)) (equation : Equation) : Prop :=
  ∀ orientation, EquationSorts.bindsDeclared (orientedRule equation orientation) = true →
    ∀ {type : TypeExpr}, type ∈ EquationSorts.orientationSorts language equation orientation →
      MatchSorted signatures language FreeTypeContext.empty contexts (orientedRule equation orientation)
        (orientationScope language equation orientation type) type

/-- The variables of the instances of an orientation of a premise-free equation are its declared ones. -/
theorem instanceContext_premiseFree {equation : Equation} {orientation : Orientation}
    (premiseFree : equation.premises = []) :
    instanceContext (orientedRule equation orientation) = equation.typeContext := by
  unfold instanceContext premiseContext bodyLocalNames
  rw [orientedRule_premises, premiseFree, orientedRule_typeContext]
  simp

/-- **A premise-free equation matches sorted at the scopes its sides determine** when the ordinary matcher reads it,
its declared names are distinct and its sides use the same rests. -/
theorem orientationsMatchSorted_of_premiseFree {signatures : List LogicRelationDecl} {language : LanguageDef}
    {contexts : Set (List TypeExpr)} {equation : Equation} (raw : readsRaw equation = true)
    (premiseFree : equation.premises = []) (distinct : (equation.typeContext.map Prod.fst).Nodup)
    (rests : restNames equation.left = restNames equation.right) :
    OrientationsMatchSorted signatures language contexts equation := by
  intro orientation binds type member
  have typed := EquationSorts.orientationSorts_sound member raw
  have rulePremises : (orientedRule equation orientation).premises = [] := by
    rw [orientedRule_premises]
    exact premiseFree
  have context := instanceContext_premiseFree (orientation := orientation) premiseFree
  refine MatchSorted.of_premiseFree typed rulePremises (by rw [context]; exact distinct) (fun entry member => ?_)
    (fun name inside => .inl ?_)
  · have declared := EquationSorts.bindsDeclared_iff.mp binds entry member
    rw [rulePremises] at declared
    simpa using declared
  · cases orientation with
    | forward =>
        change name ∈ restNames equation.right at inside
        change name ∈ restNames equation.left
        rw [rests]
        exact inside
    | reverse =>
        change name ∈ restNames equation.left at inside
        change name ∈ restNames equation.right
        rw [← rests]
        exact inside

/-- **The step premises of an equation's orientations step at the sorts `sorts`**: at each sort of an orientation that
binds the variables of its instances, at the scope its sides give there, each of its step premises steps at sorts of
`sorts`. -/
def OrientationStepsIn (language : LanguageDef) (sorts : Set TypeExpr) (equation : Equation) : Prop :=
  ∀ orientation, EquationSorts.bindsDeclared (orientedRule equation orientation) = true →
    ∀ {type : TypeExpr}, type ∈ EquationSorts.orientationSorts language equation orientation →
      ∀ premise ∈ (orientedRule equation orientation).premises,
        StepSortsIn language (orientationScope language equation orientation type) sorts
          (premiseContext (orientedRule equation orientation)) premise

/-- The orientations of a premise-free equation take no step. -/
theorem orientationStepsIn_of_premiseFree {language : LanguageDef} {sorts : Set TypeExpr} {equation : Equation}
    (premiseFree : equation.premises = []) : OrientationStepsIn language sorts equation := by
  intro orientation _ _ _ premise inside
  rw [orientedRule_premises, premiseFree] at inside
  cases inside

/-- **A presentation whose equations the compiled clauses read on object terms**, over the contexts `contexts` and at
the sorts `sorts`: the orientations of its equations the ordinary matcher reads are rules the reference relation reads
alike and match sorted at their sorts, an equation with a binding declaration declares distinct names, the step premises
of its orientations step at sorts of `sorts`, and the sides of its equations are free of explicit substitutions. -/
structure EquationsOnObjects (signatures : List LogicRelationDecl) (language : LanguageDef)
    (contexts : Set (List TypeExpr)) (sorts : Set TypeExpr) : Prop where
  aligned : ∀ e ∈ language.equations, readsRaw e = true → ∀ orientation,
    ruleAligned (orientedRule e orientation) = true
  matchSorted : ∀ e ∈ language.equations, readsRaw e = true → OrientationsMatchSorted signatures language contexts e
  distinct : ∀ e ∈ language.equations, readsRaw e = false → (e.typeContext.map Prod.fst).Nodup
  steps : ∀ e ∈ language.equations, OrientationStepsIn language sorts e
  plain : ∀ e ∈ language.equations, noExplicitSubst e.left = true ∧ noExplicitSubst e.right = true

/-- **A supply for the names the converses choose**: where an orientation of an equation has a name its other side
lacks, which its converse chooses over the supply, the supply holds the labels of the grammar's constructors. -/
def SuppliesChoices (language : LanguageDef) (supply : List String) : Prop :=
  ∀ e ∈ language.equations, ∀ orientation,
    freeNames (orientedRule e orientation).left (orientedRule e orientation).right ≠ [] →
      ∀ rule ∈ language.terms, rule.label ∈ supply

/-- A supply holding the labels of the grammar's constructors supplies every choice. -/
theorem suppliesChoices_of_labels {language : LanguageDef} {supply : List String}
    (supplied : ∀ rule ∈ language.terms, rule.label ∈ supply) : SuppliesChoices language supply :=
  fun _ _ _ _ => supplied

/-- **Equations whose sides have the same names choose nothing**, so every supply serves them. -/
theorem suppliesChoices_of_noChoice {language : LanguageDef}
    (noChoice : ∀ e ∈ language.equations, ∀ orientation,
      freeNames (orientedRule e orientation).left (orientedRule e orientation).right = [])
    (supply : List String) : SuppliesChoices language supply :=
  fun e member orientation chooses => absurd (noChoice e member orientation) chooses

/-- **An equation read plainly**: read by the ordinary matcher, both orientations are aligned rules; it is
premise-free, its sides declare distinct names, have the same rests and the same names, and carry no explicit
substitution. A decidable sufficient condition for the equation to be read on object terms, read by the capture
convention or under its binding declaration. -/
def EquationReadPlainly (equation : Equation) : Prop :=
  (readsRaw equation = true →
      ruleAligned (orientedRule equation .forward) = true ∧ ruleAligned (orientedRule equation .reverse) = true) ∧
    equation.premises = [] ∧ (equation.typeContext.map Prod.fst).Nodup ∧
    restNames equation.left = restNames equation.right ∧
    noExplicitSubst equation.left = true ∧ noExplicitSubst equation.right = true ∧
    freeNames (orientedRule equation .forward).left (orientedRule equation .forward).right = [] ∧
    freeNames (orientedRule equation .reverse).left (orientedRule equation .reverse).right = []

instance (equation : Equation) : Decidable (EquationReadPlainly equation) := by
  unfold EquationReadPlainly
  infer_instance

/-- **Equations read plainly are read on object terms**, over every family of contexts and at every set of sorts. -/
theorem onObjects_of_readPlainly {signatures : List LogicRelationDecl} {language : LanguageDef}
    {contexts : Set (List TypeExpr)} {sorts : Set TypeExpr}
    (readPlainly : ∀ e ∈ language.equations, EquationReadPlainly e) :
    EquationsOnObjects signatures language contexts sorts where
  aligned equation member raw orientation := by
    obtain ⟨forward, reverse⟩ := (readPlainly equation member).1 raw
    cases orientation
    · exact forward
    · exact reverse
  matchSorted equation member raw := by
    obtain ⟨-, premiseFree, distinct, rests, -⟩ := readPlainly equation member
    exact orientationsMatchSorted_of_premiseFree raw premiseFree distinct rests
  distinct equation member _ := (readPlainly equation member).2.2.1
  steps equation member := orientationStepsIn_of_premiseFree (readPlainly equation member).2.1
  plain equation member := by
    obtain ⟨-, -, -, -, left, right, -⟩ := readPlainly equation member
    exact ⟨left, right⟩

/-- **Equations read plainly choose no name**, so every supply serves them. -/
theorem suppliesChoices_of_readPlainly {language : LanguageDef}
    (readPlainly : ∀ e ∈ language.equations, EquationReadPlainly e) (supply : List String) :
    SuppliesChoices language supply :=
  suppliesChoices_of_noChoice (fun equation member orientation => by
    obtain ⟨-, -, -, -, -, -, forward, reverse⟩ := readPlainly equation member
    cases orientation
    · exact forward
    · exact reverse) supply

/-- The premises of an aligned orientation are aligned at its binding sites. -/
theorem premisesAligned_of_ruleAligned {equation : Equation} {orientation : Orientation}
    (aligned : ruleAligned (orientedRule equation orientation) = true) :
    ∀ premise ∈ equation.premises,
      premiseAligned (captureSitesOf (orientedRule equation orientation).left equation.premises) premise = true := by
  simpa only [captureSites, orientedRule_premises] using (ruleAligned_parts aligned).2.1

/-- **The reference reduct of an aligned orientation is the rule applier's instance.** -/
theorem instantiate_oriented (language : LanguageDef) {equation : Equation} {orientation : Orientation}
    (aligned : ruleAligned (orientedRule equation orientation) = true) (bindings : Bindings) :
    ruleReduct? (orientedRule equation orientation) bindings =
      some (applyBindingsForRule language (orientedRule equation orientation) bindings) := by
  rw [ruleReduct?_of_readsByCapture (ruleAligned_parts aligned).1, instantiate_right language bindings aligned]

/-- **The reduct of an orientation read by the capture convention** is its produced side instantiated at its binding
sites. -/
theorem orientedReduct_of_readsByCapture {equation : Equation} {orientation : Orientation}
    (reads : readsByCapture (orientedRule equation orientation) = true) (bindings : Bindings) :
    ruleReduct? (orientedRule equation orientation) bindings =
      some (applyBindingsScoped (captureSitesOf (orientedRule equation orientation).left equation.premises) bindings 0
        (orientedRule equation orientation).right) := by
  rw [ruleReduct?_of_readsByCapture reads]
  simp only [captureSites, orientedRule_premises]

/-- **The reduct of an orientation under its declaration** is its produced side instantiated under the declaration. -/
theorem orientedReduct_of_declared {equation : Equation} {orientation : Orientation} {spec : RuleBindingSpec}
    (declared : (orientedRule equation orientation).bindings = some spec)
    (premiseFree : (orientedRule equation orientation).premises = []) (bindings : Bindings) :
    ruleReduct? (orientedRule equation orientation) bindings =
      Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation.instantiate? (orientedRule equation orientation) spec
        (captureSitesOf (orientedRule equation orientation).left []) bindings .right [] 0
        (orientedRule equation orientation).right := by
  simp only [ruleReduct?, declared, captureSites, premiseFree]

/-! ## Orientations under binding declarations -/

/-- **A typing against a declaration binds every declared variable on the matched side.** -/
theorem declaredOnLeft_of_typing {language : LanguageDef} {rule : RewriteRule} {spec : RuleBindingSpec}
    {scope : BinderScope} {type : TypeExpr} (typed : DeclaredTyping language rule spec scope type) :
    ∀ entry ∈ instanceContext rule, entry.1 ∈ rule.left.freeFvarNames := by
  intro entry member
  obtain ⟨path, found⟩ := typed.bound entry member
  rw [← Pattern.schemaVariables_eq_freeFvarNames]
  exact Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck.mem_schemaVariables_of_firstOccurrence? entry.1
    rule.left found

/-- An orientation typed against its declaration binds the variables of its instances. -/
theorem bindsDeclared_of_declaredTyping {language : LanguageDef} {rule : RewriteRule} {spec : RuleBindingSpec}
    {scope : BinderScope} {type : TypeExpr} (typed : DeclaredTyping language rule spec scope type) :
    EquationSorts.bindsDeclared rule = true := by
  rw [EquationSorts.bindsDeclared_iff]
  exact fun entry member => List.mem_append_left _ (declaredOnLeft_of_typing typed entry member)

/-- **The bindings matching an object term against a side typed against a declaration are sorted** at the scope of
the typing, when the declared names are distinct. -/
theorem declaredBindings_sorted {language : LanguageDef} (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language) {rule : RewriteRule} {spec : RuleBindingSpec}
    {scope : BinderScope} {type : TypeExpr} (typed : DeclaredTyping language rule spec scope type)
    (distinct : ((instanceContext rule).map Prod.fst).Nodup) {source : Pattern} {initial : Bindings}
    (matched : MatchRel rule.left source initial) {bound : List TypeExpr}
    (sourceObject : OpenPatternWellSorted language FreeTypeContext.empty bound type source) :
    SortedBindings language FreeTypeContext.empty bound scope (instanceContext rule) initial :=
  (PremiseState.of_match valid choice typed.left matched sourceObject).sortedBindings distinct
    (fun _ _ lookup => lookup) (declaredOnLeft_of_typing typed)

/-! ## Sorted instances of the compiled orientations -/

section Instances

variable {signatures : List LogicRelationDecl} {relEnv : RelationEnv} {language : LanguageDef}
  {contexts : Set (List TypeExpr)} {sorts : Set TypeExpr} {program : List Clause}

/-- **On object terms, the reference reduct of an orientation at one of its sorts is a sorted instance at the
source's place**, read by the capture convention or under its binding declaration, and every step its premises take
starts at an object term of a sort of `sorts` in a context of the family. -/
theorem sortedInstance_of_reference (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language) (profile : ReferenceProfile language)
    (evaluator : SortedEvaluator signatures (engineBasePremises relEnv) language FreeTypeContext.empty)
    (presentation : TypesRedexesOn signatures language FreeTypeContext.empty contexts sorts)
    (onObjects : EquationsOnObjects signatures language contexts sorts) {equation : Equation}
    (member : equation ∈ language.equations) {orientation : Orientation}
    (binds : EquationSorts.bindsDeclared (orientedRule equation orientation) = true) {type : TypeExpr}
    (inSorts : type ∈ EquationSorts.orientationSorts language equation orientation)
    (declared : readsRaw equation = false → EquationRules.orientationDeclaredReads equation orientation = true)
    {source : Pattern} {initial final : Bindings} {witnesses : List Witness}
    (matchedRel : MatchRel (orientedRule equation orientation).left source initial)
    (passed : PremisesValid relEnv language (captureSitesOf (orientedRule equation orientation).left equation.premises)
      initial equation.premises witnesses final)
    {target : Pattern} (reduct : ruleReduct? (orientedRule equation orientation) final = some target)
    {bound : List TypeExpr} (inContext : bound ∈ contexts)
    (sourceObject : OpenPatternWellSorted language FreeTypeContext.empty bound type source) :
    SortedEquationInstance (engineBasePremises relEnv) language bound type source target ∧
      ∀ step, (∃ witness ∈ witnesses, StepWithin step witness) →
        FromObject relEnv language FreeTypeContext.empty contexts sorts step := by
  cases raw : readsRaw equation
  · obtain ⟨spec, declaredIs, reads⟩ := EquationRules.orientationDeclaredReads_spec (declared raw)
    obtain ⟨rulePremises, -, rightRests, -⟩ := DeclaredTriples.declaredReads_parts reads
    have premiseFree : equation.premises = [] := by
      rw [← orientedRule_premises equation orientation]
      exact rulePremises
    rw [premiseFree] at passed
    cases passed
    obtain ⟨spec', declaredIs', typed⟩ := EquationSorts.orientationSorts_declared_sound inSorts raw
    rw [declaredIs, Option.some.injEq] at declaredIs'
    subst declaredIs'
    have distinct : ((instanceContext (orientedRule equation orientation)).map Prod.fst).Nodup := by
      rw [instanceContext_premiseFree premiseFree]
      exact onObjects.distinct equation member raw
    exact ⟨⟨0, .declared member raw premiseFree declaredIs sourceObject (matchPattern_iff_matchRel.mpr matchedRel)
      typed (declaredBindings_sorted valid choice typed distinct matchedRel sourceObject)
      (fun name inside => by rw [rightRests] at inside; cases inside) reduct⟩,
      fun _ ⟨_, inside, _⟩ => absurd inside List.not_mem_nil⟩
  · have aligned := onObjects.aligned equation member raw orientation
    have sorted := onObjects.matchSorted equation member raw orientation binds inSorts
    have steps := onObjects.steps equation member orientation binds inSorts
    have premisesAligned := premisesAligned_of_ruleAligned aligned
    have rulePremises := orientedRule_premises equation orientation
    rw [instantiate_oriented language aligned, Option.some.injEq] at reduct
    subst reduct
    rw [← rulePremises] at passed premisesAligned
    obtain ⟨bindingsSorted, spliced, -, nested⟩ := witness_sorted valid choice profile evaluator presentation sorted
      steps premisesAligned matchedRel passed inContext sourceObject
    obtain ⟨fuel, premises⟩ := premisesAt_of_premisesValid relEnv language profile witnesses premisesAligned passed
    rw [rulePremises] at premises
    exact ⟨⟨fuel, .oriented member raw sourceObject (matchPattern_iff_matchRel.mpr matchedRel) premises sorted.typed
      bindingsSorted spliced rfl⟩, nested⟩

/-- The clauses of an orientation under its declaration read a premise-free orientation. -/
theorem premiseFree_of_declaredReads {equation : Equation} {orientation : Orientation} {spec : RuleBindingSpec}
    (reads : DeclaredTriples.declaredReads (orientedRule equation orientation) spec = true) :
    equation.premises = [] := by
  rw [← orientedRule_premises equation orientation]
  exact (DeclaredTriples.declaredReads_parts reads).1

/-- **A triple clause of an equation derives sorted instances on object terms.** An instance of the triple of an
orientation at one of its sorts, read by the capture convention or under its declaration, from the row of an object
term of the sort in a context of the family, its goals derived, is the row of a sorted instance at the term's place,
and of an object term of the place. -/
theorem triple_sorted (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (evaluator : SortedEvaluator signatures (engineBasePremises relEnv) language FreeTypeContext.empty)
    (presentation : TypesRedexesOn signatures language FreeTypeContext.empty contexts sorts)
    (rules : RuleClauses language program) (equations : EquationClauses language program)
    (onObjects : EquationsOnObjects signatures language contexts sorts) {equation : Equation}
    (member : equation ∈ language.equations) {orientation : Orientation}
    (binds : EquationSorts.bindsDeclared (orientedRule equation orientation) = true) {type : TypeExpr}
    (inSorts : type ∈ EquationSorts.orientationSorts language equation orientation) {c : Clause}
    (lowered : EquationRules.orientationTriple equation orientation = some c)
    {depth : ℕ} {θ : ℕ → Expr} {bound : List TypeExpr} {source : Pattern} (inContext : bound ∈ contexts)
    (sourceObject : OpenPatternWellSorted language FreeTypeContext.empty bound type source)
    (input : inst θ c.input = encode source)
    (goals : ∀ g ∈ c.body, goalHolds (premiseRelations relEnv language)
      (DerivesAt (premiseRelations relEnv language) program depth) θ g) :
    ∃ target, inst θ c.output = encode target ∧
      SortedEquationInstance (engineBasePremises relEnv) language bound type source target ∧
      OpenPatternWellSorted language FreeTypeContext.empty bound type target := by
  have emitted := EquationRules.orientationEmitted_of binds inSorts
  have declared := fun notRaw => equations.declared equation member orientation notRaw emitted
  unfold EquationRules.orientationTriple at lowered
  split at lowered
  · rename_i raw
    obtain ⟨target, outputIs, initial, final, witnesses, matchedRel, passed, rfl, -⟩ := triple_sound
      rules.collections rules.build rules.forAlls (equations.shape equation member orientation raw emitted) lowered
      (fun _ _ _ asked => ⟨depth, asked⟩) (derivesAt_unfolds depth)
      (fun _ _ asked => step_of_derivesAt rules depth asked) input goals
    obtain ⟨instance', -⟩ := sortedInstance_of_reference valid choice profile evaluator presentation onObjects member
      binds inSorts declared matchedRel passed
      (orientedReduct_of_readsByCapture (ruleAligned_parts (onObjects.aligned equation member raw orientation)).1
        final) inContext sourceObject
    exact ⟨_, outputIs, instance', sortedEquationInstance_produces instance'⟩
  · rename_i notRaw
    split at lowered
    · rename_i spec declaredIs
      obtain ⟨spec', declaredIs', reads⟩ :=
        EquationRules.orientationDeclaredReads_spec (declared (by simpa using notRaw))
      rw [declaredIs, Option.some.injEq] at declaredIs'
      subst declaredIs'
      have premiseFree := premiseFree_of_declaredReads reads
      obtain ⟨target, outputIs, initial, matchedRel, instantiated⟩ := DeclaredTripleInstances.declaredTriple_sound
        rules.collections rules.build (equations.renames (EquationRules.notFree_of_equation member)) reads lowered
        input fun g inside => DemandTransformation.goalHolds_mono (fun _ _ _ asked => ⟨depth, asked⟩) (goals g inside)
      have passed : PremisesValid relEnv language (captureSitesOf (orientedRule equation orientation).left
          equation.premises) initial equation.premises [] initial := by
        rw [premiseFree]
        exact .nil initial
      obtain ⟨instance', -⟩ := sortedInstance_of_reference valid choice profile evaluator presentation onObjects member
        binds inSorts declared matchedRel passed
        ((orientedReduct_of_declared declaredIs (DeclaredTriples.declaredReads_parts reads).1 initial).trans
          instantiated) inContext sourceObject
      exact ⟨_, outputIs, instance', sortedEquationInstance_produces instance'⟩
    · cases lowered

/-- A step whose witness is taken from an object term of a sort of `sorts` goes to data. -/
theorem fromObject_keeps (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (evaluator : SortedEvaluator signatures (engineBasePremises relEnv) language FreeTypeContext.empty)
    (presentation : TypesRedexesOn signatures language FreeTypeContext.empty contexts sorts) :
    ∀ u v, isData u = true →
      (∃ w, FromObject relEnv language FreeTypeContext.empty contexts sorts w ∧ StepValid relEnv language u w v) →
        isData v = true := by
  rintro _ _ _ ⟨w, ⟨bound', type', source', target', inContext', sort', object', typed'⟩, wValid⟩
  rw [stepValid_target_eq wValid typed']
  exact isData_of_wellSorted (step_preserves valid choice profile evaluator presentation inContext' sort' object'
    ⟨_, typed'⟩)

/-- A step from data whose witness is taken from an object term of a sort of `sorts` is a derivation of the relation of
steps. -/
theorem fromObject_steps (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted language FreeTypeContext.empty argTypes row)
    (builtinRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ builtinRelationTuples language relation asked → RowSorted language FreeTypeContext.empty argTypes row)
    (dataRows : DataRows relEnv language)
    (presentation : TypesRedexesOn signatures language FreeTypeContext.empty contexts sorts)
    (rules : RuleClauses language program) :
    ∀ u v, isData u = true →
      (∃ w, FromObject relEnv language FreeTypeContext.empty contexts sorts w ∧ StepValid relEnv language u w v) →
        Derives (premiseRelations relEnv language) program stepRelation (encode u) (encode v) :=
  fun _ _ uData ⟨w, wFrom, wValid⟩ =>
    derives_of_fromObject valid choice profile envRows builtinRows dataRows presentation rules (sizeOf w + 1)
      (Nat.lt_succ_self _) wFrom uData wValid

/-- **A triple clause of an equation derives every sorted instance of its orientation on object terms.** The
reference reduct of an orientation at one of its sorts, at an object term in a context of the family, is an instance
of the orientation's triple, from the source's row to the reduct's, its goals derived. -/
theorem sorted_triple (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted language FreeTypeContext.empty argTypes row)
    (builtinRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ builtinRelationTuples language relation asked → RowSorted language FreeTypeContext.empty argTypes row)
    (dataRows : DataRows relEnv language)
    (presentation : TypesRedexesOn signatures language FreeTypeContext.empty contexts sorts)
    (rules : RuleClauses language program) (equations : EquationClauses language program)
    (onObjects : EquationsOnObjects signatures language contexts sorts) {equation : Equation}
    (member : equation ∈ language.equations) {orientation : Orientation}
    (binds : EquationSorts.bindsDeclared (orientedRule equation orientation) = true) {type : TypeExpr}
    (inSorts : type ∈ EquationSorts.orientationSorts language equation orientation) {c : Clause}
    (lowered : EquationRules.orientationTriple equation orientation = some c)
    {source : Pattern} {initial final : Bindings} {witnesses : List Witness}
    (matchedRel : MatchRel (orientedRule equation orientation).left source initial)
    (passed : PremisesValid relEnv language (captureSitesOf (orientedRule equation orientation).left equation.premises)
      initial equation.premises witnesses final)
    {target : Pattern} (reduct : ruleReduct? (orientedRule equation orientation) final = some target)
    {bound : List TypeExpr} (inContext : bound ∈ contexts)
    (sourceObject : OpenPatternWellSorted language FreeTypeContext.empty bound type source) :
    ∃ θ : ℕ → Expr, inst θ c.input = encode source ∧ inst θ c.output = encode target ∧
      ∀ g ∈ c.body,
        goalHolds (premiseRelations relEnv language) (Derives (premiseRelations relEnv language) program) θ g := by
  have emitted := EquationRules.orientationEmitted_of binds inSorts
  have declared := fun notRaw => equations.declared equation member orientation notRaw emitted
  unfold EquationRules.orientationTriple at lowered
  split at lowered
  · rename_i raw
    have evaluator := engineBasePremises_sorted envRows builtinRows
    have aligned := onObjects.aligned equation member raw orientation
    have sorted := onObjects.matchSorted equation member raw orientation binds inSorts
    have steps := onObjects.steps equation member orientation binds inSorts
    have premisesAligned := premisesAligned_of_ruleAligned aligned
    have rulePremises := orientedRule_premises equation orientation
    rw [orientedReduct_of_readsByCapture (ruleAligned_parts aligned).1, Option.some.injEq] at reduct
    subst reduct
    have closesHere : BagSettled final (kindedRests (orientedRule equation orientation).right) ∧
        ∀ step, (∃ witness ∈ witnesses, StepWithin step witness) →
          FromObject relEnv language FreeTypeContext.empty contexts sorts step := by
      rw [← rulePremises] at passed premisesAligned
      obtain ⟨-, -, closes, nested⟩ := witness_sorted valid choice profile evaluator presentation sorted steps
        premisesAligned matchedRel passed inContext sourceObject
      exact ⟨closes, nested⟩
    have rows : StepPremises.OpenRows relEnv language (names (orientedRule equation orientation).left)
        equation.premises := by
      have typed := sorted.premisesTyped
      rw [rulePremises] at typed
      exact openRows_of_typed envRows builtinRows fun premise inside =>
        (typed premise inside).imp fun _ typed => typed.1
    exact triple_complete rules.collections rules.build rules.forAlls dataRows
      (equations.shape equation member orientation raw emitted) rows
      (equations.quantified equation member orientation emitted) lowered
      (fromObject_keeps valid choice profile evaluator presentation)
      (fromObject_steps valid choice profile envRows builtinRows dataRows presentation rules)
      (isData_of_wellSorted sourceObject) (fun step inside _ _ valid' => ⟨step, closesHere.2 step inside, valid'⟩)
      matchedRel passed closesHere.1
  · rename_i notRaw
    split at lowered
    · rename_i spec declaredIs
      obtain ⟨spec', declaredIs', reads⟩ :=
        EquationRules.orientationDeclaredReads_spec (declared (by simpa using notRaw))
      rw [declaredIs, Option.some.injEq] at declaredIs'
      subst declaredIs'
      rw [premiseFree_of_declaredReads reads] at passed
      cases passed
      rw [orientedReduct_of_declared declaredIs (DeclaredTriples.declaredReads_parts reads).1] at reduct
      exact DeclaredTripleInstances.declaredTriple_complete rules.collections rules.build
        (equations.renames (EquationRules.notFree_of_equation member)) reads lowered (isData_of_wellSorted sourceObject)
        matchedRel reduct
    · cases lowered

/-- **A converse clause reads an object term back to the source of a sorted instance.** An instance of the converse
of an orientation at one of its sorts, read by the capture convention or under its declaration, from the row of an
object term of the sort in a context of the family, its goals derived, is the row of a term that the orientation's
instance relates to the object term, and, when that term is an object term of the place, the instance is a sorted
instance at the place. -/
theorem converse_sorted (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (evaluator : SortedEvaluator signatures (engineBasePremises relEnv) language FreeTypeContext.empty)
    (presentation : TypesRedexesOn signatures language FreeTypeContext.empty contexts sorts)
    (rules : RuleClauses language program) (equations : EquationClauses language program)
    {supply : List String} (dataClauses : DataClauses.DataProgram supply program)
    (onObjects : EquationsOnObjects signatures language contexts sorts) {equation : Equation}
    (member : equation ∈ language.equations) {orientation : Orientation}
    (binds : EquationSorts.bindsDeclared (orientedRule equation orientation) = true) {type : TypeExpr}
    (inSorts : type ∈ EquationSorts.orientationSorts language equation orientation) {c : Clause}
    (lowered : EquationRules.orientationConverse equation orientation = some c)
    {depth : ℕ} {θ : ℕ → Expr} {bound : List TypeExpr} {source : Pattern}
    (inContext : bound ∈ contexts)
    (sourceObject : OpenPatternWellSorted language FreeTypeContext.empty bound type source)
    (input : inst θ c.input = encode source)
    (goals : ∀ g ∈ c.body, goalHolds (premiseRelations relEnv language)
      (DerivesAt (premiseRelations relEnv language) program depth) θ g) :
    ∃ target, inst θ c.output = encode target ∧
      (OpenPatternWellSorted language FreeTypeContext.empty bound type target →
        SortedEquationInstance (engineBasePremises relEnv) language bound type target source) := by
  have emitted := EquationRules.orientationEmitted_of binds inSorts
  have declared := fun notRaw => equations.declared equation member orientation notRaw emitted
  unfold EquationRules.orientationConverse at lowered
  split at lowered
  · rename_i raw
    obtain ⟨target, outputIs, -, initial, final, witnesses, matchedRel, passed, built, -, -⟩ :=
      converse_sound rules.collections rules.build equations.converses rules.forAlls dataClauses
        (equations.shape equation member orientation raw emitted) lowered
        (fun _ _ _ asked => ⟨depth, asked⟩) (derivesAt_unfolds depth)
        (fun _ _ asked => step_of_derivesAt rules depth asked) (isData_of_wellSorted sourceObject) input goals
    refine ⟨target, outputIs, fun targetObject => ?_⟩
    have reduct := orientedReduct_of_readsByCapture
      (ruleAligned_parts (onObjects.aligned equation member raw orientation)).1 final
    rw [built] at reduct
    exact (sortedInstance_of_reference valid choice profile evaluator presentation onObjects member binds inSorts
      declared matchedRel passed reduct inContext targetObject).1
  · rename_i notRaw
    split at lowered
    · rename_i spec declaredIs
      obtain ⟨spec', declaredIs', reads⟩ :=
        EquationRules.orientationDeclaredReads_spec (declared (by simpa using notRaw))
      rw [declaredIs, Option.some.injEq] at declaredIs'
      subst declaredIs'
      have premiseFree := premiseFree_of_declaredReads reads
      obtain ⟨target, outputIs, initial, matchedRel, instantiated⟩ := DeclaredTripleInstances.declaredConverse_sound
        rules.collections rules.build equations.converses
        (equations.renames (EquationRules.notFree_of_equation member)) reads lowered input
        fun g inside => DemandTransformation.goalHolds_mono (fun _ _ _ asked => ⟨depth, asked⟩) (goals g inside)
      refine ⟨target, outputIs, fun targetObject => ?_⟩
      have passed : PremisesValid relEnv language (captureSitesOf (orientedRule equation orientation).left
          equation.premises) initial equation.premises [] initial := by
        rw [premiseFree]
        exact .nil initial
      exact (sortedInstance_of_reference valid choice profile evaluator presentation onObjects member binds inSorts
        declared matchedRel passed
        ((orientedReduct_of_declared declaredIs (DeclaredTriples.declaredReads_parts reads).1 initial).trans
          instantiated) inContext targetObject).1
    · cases lowered
end Instances

/-! ## Generators at places -/

mutual
  /-- A pattern without explicit substitutions substitutes no value. -/
  theorem substValues_eq_nil (sites : Pattern) (witness : Bindings) : ∀ (depth : ℕ) {pattern : Pattern},
      noExplicitSubst pattern = true → Instantiation.substValues sites witness depth pattern = []
    | _, .fvar _, _ => rfl
    | _, .bvar _, _ => rfl
    | depth, .apply _ _, plain => by
        simp only [noExplicitSubst] at plain
        simpa only [Instantiation.substValues] using substValuesList_eq_nil sites witness depth plain
    | depth, .lambda _ _, plain => by
        simp only [noExplicitSubst] at plain
        simpa only [Instantiation.substValues] using substValues_eq_nil sites witness (depth + 1) plain
    | depth, .multiLambda arity _ _, plain => by
        simp only [noExplicitSubst] at plain
        simpa only [Instantiation.substValues] using substValues_eq_nil sites witness (depth + arity) plain
    | _, .subst _ _, plain => by simp [noExplicitSubst] at plain
    | depth, .collection _ _ _, plain => by
        simp only [noExplicitSubst] at plain
        simpa only [Instantiation.substValues] using substValuesList_eq_nil sites witness depth plain

  theorem substValuesList_eq_nil (sites : Pattern) (witness : Bindings) (depth : ℕ) : ∀ {patterns : List Pattern},
      allNoExplicitSubst patterns = true → Instantiation.substValuesList sites witness depth patterns = []
    | [], _ => rfl
    | _ :: _, plain => by
        simp only [allNoExplicitSubst, Bool.and_eq_true] at plain
        simp only [Instantiation.substValuesList, substValues_eq_nil sites witness depth plain.1,
          substValuesList_eq_nil sites witness depth plain.2, List.append_nil]
end

/-- A sorted generator is generated by an equation of the presentation or by one of its laws. -/
theorem notFree_of_sortedGenerator {relEnv : RelationEnv} {language : LanguageDef} {bound : List TypeExpr}
    {type : TypeExpr} {redex contractum : Pattern}
    (generator : SortedEquationGenerator (engineBasePremises relEnv) language bound type redex contractum) :
    language.isEquationFree = false := by
  rcases generator with ⟨_, instance'⟩ | derived
  · cases instance' with
    | oriented member => exact EquationRules.notFree_of_equation member
    | declared member => exact EquationRules.notFree_of_equation member
  · exact EquationRules.notFree_of_derived (derivedInstance_of_sorted derived)

section Generators

variable {signatures : List LogicRelationDecl} {relEnv : RelationEnv} {language : LanguageDef}
  {contexts : Set (List TypeExpr)} {sorts : Set TypeExpr} {program : List Clause}

/-- **A converse clause of an equation derives every sorted instance of its orientation backwards on object terms.**
The reference reduct of an orientation at one of its sorts, at an object term in a context of the family, is an
instance of the orientation's converse, from the reduct's row to the source's, its goals derived, over a supply for
the names the converse chooses. -/
theorem sorted_converse (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted language FreeTypeContext.empty argTypes row)
    (builtinRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ builtinRelationTuples language relation asked → RowSorted language FreeTypeContext.empty argTypes row)
    (dataRows : DataRows relEnv language)
    (presentation : TypesRedexesOn signatures language FreeTypeContext.empty contexts sorts)
    (rules : RuleClauses language program) (equations : EquationClauses language program)
    {supply : List String} (dataClauses : DataClauses.DataProgram supply program)
    (supplied : SuppliesChoices language supply)
    (onObjects : EquationsOnObjects signatures language contexts sorts) {equation : Equation}
    (member : equation ∈ language.equations) {orientation : Orientation}
    (binds : EquationSorts.bindsDeclared (orientedRule equation orientation) = true) {type : TypeExpr}
    (inSorts : type ∈ EquationSorts.orientationSorts language equation orientation) {c : Clause}
    (lowered : EquationRules.orientationConverse equation orientation = some c)
    {source : Pattern} {initial final : Bindings} {witnesses : List Witness}
    (matchedRel : MatchRel (orientedRule equation orientation).left source initial)
    (passed : PremisesValid relEnv language (captureSitesOf (orientedRule equation orientation).left equation.premises)
      initial equation.premises witnesses final)
    {target : Pattern} (reduct : ruleReduct? (orientedRule equation orientation) final = some target)
    {bound : List TypeExpr} (inContext : bound ∈ contexts)
    (sourceObject : OpenPatternWellSorted language FreeTypeContext.empty bound type source) :
    ∃ θ : ℕ → Expr, inst θ c.input = encode target ∧ inst θ c.output = encode source ∧
      ∀ g ∈ c.body,
        goalHolds (premiseRelations relEnv language) (Derives (premiseRelations relEnv language) program) θ g := by
  have emitted := EquationRules.orientationEmitted_of binds inSorts
  have declared := fun notRaw => equations.declared equation member orientation notRaw emitted
  unfold EquationRules.orientationConverse at lowered
  split at lowered
  · rename_i raw
    have evaluator := engineBasePremises_sorted envRows builtinRows
    have aligned := onObjects.aligned equation member raw orientation
    have sorted := onObjects.matchSorted equation member raw orientation binds inSorts
    have steps := onObjects.steps equation member orientation binds inSorts
    have premisesAligned := premisesAligned_of_ruleAligned aligned
    have producedPlain : noExplicitSubst (orientedRule equation orientation).right = true := by
      cases orientation
      · exact (onObjects.plain equation member).2
      · exact (onObjects.plain equation member).1
    have rulePremises := orientedRule_premises equation orientation
    rw [orientedReduct_of_readsByCapture (ruleAligned_parts aligned).1, Option.some.injEq] at reduct
    subst reduct
    have closesHere : BagSettled final (kindedRests (orientedRule equation orientation).right) ∧
        ∀ step, (∃ witness ∈ witnesses, StepWithin step witness) →
          FromObject relEnv language FreeTypeContext.empty contexts sorts step := by
      have passed' := passed
      have premisesAligned' := premisesAligned
      rw [← rulePremises] at passed' premisesAligned'
      obtain ⟨-, -, closes, nested⟩ := witness_sorted valid choice profile evaluator presentation sorted steps
        premisesAligned' matchedRel passed' inContext sourceObject
      exact ⟨closes, nested⟩
    have rows : StepPremises.OpenRows relEnv language (names (orientedRule equation orientation).left)
        equation.premises := by
      have typed := sorted.premisesTyped
      rw [rulePremises] at typed
      exact openRows_of_typed envRows builtinRows fun premise inside =>
        (typed premise inside).imp fun _ typed => typed.1
    have captures := matchRel_capturesScoped valid choice matchedRel sorted.typed.left
      (by simpa using sourceObject.1) sourceObject.2.1 sourceObject.2.2.1
    exact converse_complete rules.collections rules.build equations.converses rules.forAlls dataClauses dataRows
      (equations.shape equation member orientation raw emitted) rows
      (equations.quantified equation member orientation emitted) lowered
      (fromObject_keeps valid choice profile evaluator presentation)
      (fromObject_steps valid choice profile envRows builtinRows dataRows presentation rules)
      (isData_of_wellSorted sourceObject) (fun step inside _ _ valid' => ⟨step, closesHere.2 step inside, valid'⟩)
      matchedRel passed closesHere.1
      (fun name free label inside => by
        obtain ⟨value, valueFound⟩ :=
          (MatchesAndInstances.match_binds (orientedRule equation orientation).left matchedRel).1 name
          (mem_freeNames.mp free).1
        obtain ⟨expected, -, carrier⟩ := captures (name, value) (List.mem_of_find?_eq_some valueFound)
        have valueIs : Mettapedia.OSLF.Framework.PredFiniteSufficient.lookupOrFvar initial name = value := by
          simp [Mettapedia.OSLF.Framework.PredFiniteSufficient.lookupOrFvar, applyBindings, valueFound]
        rw [valueIs] at inside
        obtain ⟨rule, ruleIn, rfl⟩ := labels_of_hasType carrier.1 label inside
        exact supplied equation member orientation (List.ne_nil_of_mem free) rule ruleIn)
      (fun v inside => by
        rw [substValues_eq_nil _ _ 0 producedPlain] at inside
        exact absurd inside List.not_mem_nil)
  · rename_i notRaw
    split at lowered
    · rename_i spec declaredIs
      obtain ⟨spec', declaredIs', reads⟩ :=
        EquationRules.orientationDeclaredReads_spec (declared (by simpa using notRaw))
      rw [declaredIs, Option.some.injEq] at declaredIs'
      subst declaredIs'
      rw [premiseFree_of_declaredReads reads] at passed
      cases passed
      rw [orientedReduct_of_declared declaredIs (DeclaredTriples.declaredReads_parts reads).1] at reduct
      exact DeclaredTripleInstances.declaredConverse_complete rules.collections rules.build equations.converses
        (equations.renames (EquationRules.notFree_of_equation member)) reads lowered
        (isData_of_wellSorted sourceObject) matchedRel reduct
    · cases lowered

/-- **Every instance of a generator clause at the place of an object term is a sorted generator either way at the
place**, to an object term of the place, that keeps the binder representation of what it replaces. -/
theorem generator_typed (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (evaluator : SortedEvaluator signatures (engineBasePremises relEnv) language FreeTypeContext.empty)
    (presentation : TypesRedexesOn signatures language FreeTypeContext.empty contexts sorts)
    (rules : RuleClauses language program) (equations : EquationClauses language program)
    {supply : List String} (dataClauses : DataClauses.DataProgram supply program)
    (onObjects : EquationsOnObjects signatures language contexts sorts) {depth : ℕ} {c : Clause} {θ : ℕ → Expr}
    {bound : List TypeExpr} {type : TypeExpr} {redex : Pattern} (generator : GeneratorClause language c)
    (input : inst θ c.input = EquationRules.placeRow bound type redex)
    (goals : ∀ g ∈ c.body, goalHolds (premiseRelations relEnv language)
      (DerivesAt (premiseRelations relEnv language) program depth) θ g)
    (inContext : bound ∈ contexts)
    (redexObject : OpenPatternWellSorted language FreeTypeContext.empty bound type redex) :
    ∃ contractum, inst θ c.output = encode contractum ∧
      OpenPatternWellSorted language FreeTypeContext.empty bound type contractum ∧
      ((SortedEquationGenerator (engineBasePremises relEnv) language bound type redex contractum ∧
          RepresentationCompatible redex contractum) ∨
        (SortedEquationGenerator (engineBasePremises relEnv) language bound type contractum redex ∧
          RepresentationCompatible contractum redex)) := by
  rcases generator with ⟨e, eIn, orientation, binds, sort, inSorts,
    ⟨triple, lowered, rfl⟩ | ⟨converse, lowered, rfl⟩⟩ | ⟨rfl, notFree⟩
  · -- a triple at a sort of its orientation
    have notFree := EquationRules.notFree_of_equation eIn
    obtain ⟨rfl, -, tripleInput⟩ := EquationRules.atSort_input input
    obtain ⟨contractum, outputIs, instance', contractumObject⟩ := triple_sorted valid choice profile evaluator
      presentation rules equations onObjects eIn binds inSorts lowered inContext redexObject tripleInput
      (fun g inside => goals g (List.mem_append_left _ inside))
    have guard := goals _ (List.mem_append_right _ List.mem_cons_self)
    simp only [EquationRules.compatibleGoal, goalHolds, RootRewritesOnTheStep.inst_appTerm,
      RootRewritesOnTheStep.inst_symTerm, tripleInput, outputIs] at guard
    have compatible := (ObjectClauses.compatible_iff (equations.objects notFree) redexObject.2.1 contractum).mp
      ⟨depth, guard⟩
    exact ⟨contractum, outputIs, contractumObject, .inl ⟨.inl instance', compatible⟩⟩
  · -- a converse at a sort of its orientation
    have notFree := EquationRules.notFree_of_equation eIn
    obtain ⟨rfl, contextIs, converseInput⟩ := EquationRules.atSort_input input
    obtain ⟨contractum, outputIs, makeSorted⟩ := converse_sorted valid choice profile evaluator presentation rules
      equations dataClauses onObjects eIn binds inSorts lowered inContext redexObject converseInput
      (fun g inside => goals g (List.mem_append_left _ inside))
    have compatibleGuard := goals _ (List.mem_append_right _ List.mem_cons_self)
    have objectGuard := goals _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have typedGuard := goals _ (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    simp only [EquationRules.compatibleGoal, goalHolds, RootRewritesOnTheStep.inst_appTerm,
      RootRewritesOnTheStep.inst_symTerm, DemandTransformation.inst_unknown, EquationRules.inst_typeRowTerm_eq,
      converseInput, outputIs, contextIs] at compatibleGuard objectGuard typedGuard
    have laws := equations.laws notFree _ (EquationRules.premiseRelations_names relEnv language)
    have contractumObject := (ObjectClauses.placedObject_iff laws.typed (equations.objects notFree) bound type
      contractum).mp ⟨⟨depth, objectGuard⟩, ⟨depth, typedGuard⟩⟩
    have compatible := (ObjectClauses.compatible_iff (equations.objects notFree) contractumObject.2.1 redex).mp
      ⟨depth, compatibleGuard⟩
    exact ⟨contractum, outputIs, contractumObject, .inr ⟨.inl (makeSorted contractumObject), compatible⟩⟩
  · -- a law at the type of the place
    have asked := goals _ List.mem_cons_self
    simp only [EquationRules.lawStepClause, EquationRules.inst_placeTerm, EquationRules.placeRow,
      DemandTransformation.inst_unknown, Expr.app.injEq] at input
    obtain ⟨-, typeIs, termIs⟩ := input
    simp only [goalHolds, RootRewritesOnTheStep.inst_appTerm,
      DemandTransformation.inst_unknown, typeIs, termIs] at asked
    obtain ⟨contractum, contractumIs, related⟩ := CollectionLaws.law_sound
      (equations.laws notFree _ (EquationRules.premiseRelations_names relEnv language)) choice redexObject.1
      ⟨depth, asked⟩
    refine ⟨contractum, contractumIs, ?_, ?_⟩
    · rcases related with forward | backward
      · exact (sortedDerivedInstance_object_iff forward).mp redexObject
      · exact (sortedDerivedInstance_object_iff backward).mpr redexObject
    · rcases related with forward | backward
      · exact .inl ⟨.inr forward, forward.representationCompatible⟩
      · exact .inr ⟨.inr backward, backward.representationCompatible⟩

/-- **Every sorted generator either way at the place of an object term, keeping the binder representation, is a
derivation of the equation relation at the place**, over a supply for the names the converses choose. -/
theorem generator_derives (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted language FreeTypeContext.empty argTypes row)
    (builtinRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ builtinRelationTuples language relation asked → RowSorted language FreeTypeContext.empty argTypes row)
    (dataRows : DataRows relEnv language)
    (presentation : TypesRedexesOn signatures language FreeTypeContext.empty contexts sorts)
    (rules : RuleClauses language program) (equations : EquationClauses language program)
    {supply : List String} (dataClauses : DataClauses.DataProgram supply program)
    (supplied : SuppliesChoices language supply)
    (onObjects : EquationsOnObjects signatures language contexts sorts) {bound : List TypeExpr} {type : TypeExpr}
    {redex contractum : Pattern} (inContext : bound ∈ contexts)
    (redexObject : OpenPatternWellSorted language FreeTypeContext.empty bound type redex)
    (generator : (SortedEquationGenerator (engineBasePremises relEnv) language bound type redex contractum ∧
        RepresentationCompatible redex contractum) ∨
      (SortedEquationGenerator (engineBasePremises relEnv) language bound type contractum redex ∧
        RepresentationCompatible contractum redex)) :
    Derives (premiseRelations relEnv language) program equationRelation (EquationRules.placeRow bound type redex)
      (encode contractum) := by
  have binding := EquationSorts.engineBasePremises_bindsPremiseNames relEnv language
  -- the clauses of an orientation at one of its sorts are in the program
  have present : ∀ {e : Equation} {orientation : Orientation}, e ∈ language.equations →
      EquationSorts.bindsDeclared (orientedRule e orientation) = true →
      type ∈ EquationSorts.orientationSorts language e orientation →
      (∃ triple, EquationRules.orientationTriple e orientation = some triple ∧
          EquationRules.sortedTriple type triple ∈ program) ∧
        (∃ converse, EquationRules.orientationConverse e orientation = some converse ∧
          EquationRules.sortedConverse type converse ∈ program) :=
    fun member binds inSorts => (equations.sorted _ member).2 _ binds type inSorts
  -- the reference data of a sorted instance: an orientation at one of its sorts, matched, and its reduct
  have ofInstance : ∀ {fuel : ℕ} {source target : Pattern},
      SortedEquationInstanceAt (engineBasePremises relEnv) language bound type fuel source target →
      ∃ (e : Equation) (orientation : Orientation) (initial final : Bindings) (witnesses : List Witness),
        e ∈ language.equations ∧ EquationSorts.bindsDeclared (orientedRule e orientation) = true ∧
        type ∈ EquationSorts.orientationSorts language e orientation ∧
        OpenPatternWellSorted language FreeTypeContext.empty bound type source ∧
        MatchRel (orientedRule e orientation).left source initial ∧
        PremisesValid relEnv language (captureSitesOf (orientedRule e orientation).left e.premises) initial
          e.premises witnesses final ∧
        ruleReduct? (orientedRule e orientation) final = some target := by
    intro fuel source target instance'
    cases instance' with
    | @oriented e orientation _ _ _ initial final member raw sourceObject found premises typed sortedBindings _
        applied =>
        have aligned := onObjects.aligned e member raw orientation
        have premisesAligned := premisesAligned_of_ruleAligned aligned
        obtain ⟨witnesses, passed⟩ := premisesValid_of_premisesAt relEnv language profile premisesAligned premises
        have binds := EquationSorts.bindsDeclared_of_sorted (rule := orientedRule e orientation) binding found
          (by rw [orientedRule_premises]; exact premises) sortedBindings
        have inSorts := EquationSorts.orientationSorts_complete valid choice (onObjects.plain e member).1
          (onObjects.plain e member).2 (equations.sorted e member).1 typed raw
        exact ⟨e, orientation, initial, final, witnesses, member, binds, inSorts, sourceObject,
          matchPattern_sound found, passed, by rw [instantiate_oriented language aligned, applied]⟩
    | @declared e orientation _ _ _ _ bindings member notRaw premiseFree declaredIs sourceObject found typed _ _
        reduct =>
        have inSorts := EquationSorts.orientationSorts_declared_complete valid choice (onObjects.plain e member).1
          (onObjects.plain e member).2 (equations.sorted e member).1 notRaw declaredIs typed
        have passed : PremisesValid relEnv language (captureSitesOf (orientedRule e orientation).left e.premises)
            bindings e.premises [] bindings := by
          rw [premiseFree]
          exact .nil bindings
        exact ⟨e, orientation, bindings, bindings, [], member, bindsDeclared_of_declaredTyping typed, inSorts,
          sourceObject, matchPattern_sound found, passed, reduct⟩
  -- a triple of a sorted instance from the redex
  have viaTriple : ∀ {e : Equation} {orientation : Orientation} {initial final : Bindings}
      {witnesses : List Witness}, e ∈ language.equations →
      EquationSorts.bindsDeclared (orientedRule e orientation) = true →
      type ∈ EquationSorts.orientationSorts language e orientation →
      MatchRel (orientedRule e orientation).left redex initial →
      PremisesValid relEnv language (captureSitesOf (orientedRule e orientation).left e.premises) initial e.premises
        witnesses final →
      ruleReduct? (orientedRule e orientation) final = some contractum →
      RepresentationCompatible redex contractum →
      Derives (premiseRelations relEnv language) program equationRelation (EquationRules.placeRow bound type redex)
        (encode contractum) := by
    intro e orientation initial final witnesses member binds inSorts matchedRel passed reduct compatible
    obtain ⟨⟨triple, lowered, tripleIn⟩, -⟩ := present member binds inSorts
    obtain ⟨θ, tripleInput, tripleOutput, tripleGoals⟩ := sorted_triple valid choice profile envRows builtinRows
      dataRows presentation rules equations onObjects member binds inSorts lowered matchedRel passed reduct inContext
      redexObject
    obtain ⟨placed, sameInput, sameOutput, -, transported⟩ :=
      EquationRules.atSort_instance (relEnv := relEnv) (language := language) (type := type)
        (guards := fun _ => [EquationRules.compatibleGoal triple.input triple.output]) θ bound redex tripleInput
    have clause := DemandTransformation.derives_of_clause tripleIn _ (fun g inside => by
      rcases List.mem_append.mp inside with inBody | inGuards
      · exact transported _ g inBody (tripleGoals g inBody)
      · simp only [List.mem_singleton] at inGuards
        subst inGuards
        simp only [EquationRules.compatibleGoal, goalHolds, RootRewritesOnTheStep.inst_appTerm,
          RootRewritesOnTheStep.inst_symTerm, sameInput, sameOutput, tripleInput, tripleOutput]
        exact (ObjectClauses.compatible_iff (equations.objects (EquationRules.notFree_of_equation member))
          redexObject.2.1 contractum).mpr compatible)
    have relationIs : (EquationRules.sortedTriple type triple).relation = equationRelation :=
      (EquationRules.orientationTriple_relation lowered : triple.relation = _)
    have placed' : inst _ (EquationRules.sortedTriple type triple).input = EquationRules.placeRow bound type redex :=
      placed
    have output' : inst _ (EquationRules.sortedTriple type triple).output = encode contractum :=
      sameOutput.trans tripleOutput
    rw [relationIs, placed', output'] at clause
    exact clause
  -- a converse of a sorted instance into the redex
  have viaConverse : ∀ {e : Equation} {orientation : Orientation} {initial final : Bindings}
      {witnesses : List Witness}, e ∈ language.equations →
      EquationSorts.bindsDeclared (orientedRule e orientation) = true →
      type ∈ EquationSorts.orientationSorts language e orientation →
      OpenPatternWellSorted language FreeTypeContext.empty bound type contractum →
      MatchRel (orientedRule e orientation).left contractum initial →
      PremisesValid relEnv language (captureSitesOf (orientedRule e orientation).left e.premises) initial e.premises
        witnesses final →
      ruleReduct? (orientedRule e orientation) final = some redex →
      RepresentationCompatible contractum redex →
      Derives (premiseRelations relEnv language) program equationRelation (EquationRules.placeRow bound type redex)
        (encode contractum) := by
    intro e orientation initial final witnesses member binds inSorts contractumObject matchedRel passed reduct
      compatible
    have notFree := EquationRules.notFree_of_equation member
    obtain ⟨-, ⟨converse, lowered, converseIn⟩⟩ := present member binds inSorts
    obtain ⟨θ, converseInput, converseOutput, converseGoals⟩ := sorted_converse valid choice profile envRows
      builtinRows dataRows presentation rules equations dataClauses supplied onObjects member binds inSorts lowered
      matchedRel passed reduct inContext contractumObject
    obtain ⟨placed, sameInput, sameOutput, contextIs, transported⟩ :=
      EquationRules.atSort_instance (relEnv := relEnv) (language := language) (type := type)
        (guards := fun context => [EquationRules.compatibleGoal converse.output converse.input,
          .ask ObjectClauses.objectRelation (appTerm (.var context) converse.output) (symTerm 0),
          .ask TypingClauses.typedRelation
            (appTerm (.var context) (appTerm converse.output (TypingClauses.typeRowTerm type))) (symTerm 0)])
        θ bound redex converseInput
    have laws := equations.laws notFree _ (EquationRules.premiseRelations_names relEnv language)
    obtain ⟨objectDerived, typedDerived⟩ := (ObjectClauses.placedObject_iff laws.typed (equations.objects notFree)
      bound type contractum).mpr contractumObject
    have clause := DemandTransformation.derives_of_clause converseIn _ (fun g inside => by
      rcases List.mem_append.mp inside with inBody | inGuards
      · exact transported _ g inBody (converseGoals g inBody)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at inGuards
        rcases inGuards with rfl | rfl | rfl
        · simp only [EquationRules.compatibleGoal, goalHolds, RootRewritesOnTheStep.inst_appTerm,
            RootRewritesOnTheStep.inst_symTerm, sameInput, sameOutput, converseInput, converseOutput]
          exact (ObjectClauses.compatible_iff (equations.objects notFree) contractumObject.2.1 redex).mpr compatible
        · simp only [goalHolds, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
            DemandTransformation.inst_unknown, contextIs, sameOutput, converseOutput]
          exact objectDerived
        · simp only [goalHolds, RootRewritesOnTheStep.inst_appTerm, RootRewritesOnTheStep.inst_symTerm,
            DemandTransformation.inst_unknown, EquationRules.inst_typeRowTerm_eq, contextIs, sameOutput,
            converseOutput]
          exact typedDerived)
    have relationIs : (EquationRules.sortedConverse type converse).relation = equationRelation :=
      (EquationRules.orientationConverse_relation lowered : converse.relation = _)
    have placed' : inst _ (EquationRules.sortedConverse type converse).input =
        EquationRules.placeRow bound type redex := placed
    have output' : inst _ (EquationRules.sortedConverse type converse).output = encode contractum :=
      sameOutput.trans converseOutput
    rw [relationIs, placed', output'] at clause
    exact clause
  rcases generator with ⟨(⟨_, instance'⟩ | derived), compatible⟩ | ⟨(⟨_, instance'⟩ | derived), compatible⟩
  · obtain ⟨e, orientation, initial, final, witnesses, member, binds, inSorts, -, matchedRel, passed, reduct⟩ :=
      ofInstance instance'
    exact viaTriple member binds inSorts matchedRel passed reduct compatible
  · have raw := derivedInstance_of_sorted derived
    exact EquationRules.lawStep_complete equations (EquationRules.notFree_of_derived raw)
      (CollectionLaws.law_complete (equations.laws (EquationRules.notFree_of_derived raw) _
        (EquationRules.premiseRelations_names relEnv language)) (.inl derived))
  · obtain ⟨e, orientation, initial, final, witnesses, member, binds, inSorts, contractumObject, matchedRel, passed,
      reduct⟩ := ofInstance instance'
    exact viaConverse member binds inSorts contractumObject matchedRel passed reduct compatible
  · have raw := derivedInstance_of_sorted derived
    exact EquationRules.lawStep_complete equations (EquationRules.notFree_of_derived raw)
      (CollectionLaws.law_complete (equations.laws (EquationRules.notFree_of_derived raw) _
        (EquationRules.premiseRelations_names relEnv language)) (.inr derived))

end Generators

/-! ## The equation relation on object terms -/

/-- The focus of an object-pattern filling is an object pattern. -/
theorem isObjectPattern_fill_inner : ∀ (context : OneHoleContext) {pattern : Pattern},
    isObjectPattern (context.fill pattern) = true → isObjectPattern pattern = true
  | .hole, _, object => object
  | .apply _ before inner _, _, object => by
      simp only [OneHoleContext.fill, isObjectPattern] at object
      exact isObjectPattern_fill_inner inner
        ((Mettapedia.OSLF.MeTTaIL.GeneralPremise.objectList_iff _).mp object _ (by simp))
  | .lambda _ inner, _, object => by
      simp only [OneHoleContext.fill, isObjectPattern] at object
      exact isObjectPattern_fill_inner inner object
  | .multiLambda _ _ inner, _, object => by
      simp only [OneHoleContext.fill, isObjectPattern] at object
      exact isObjectPattern_fill_inner inner object
  | .substBody _ _, _, object => by simp [OneHoleContext.fill, isObjectPattern] at object
  | .substReplacement _ _, _, object => by simp [OneHoleContext.fill, isObjectPattern] at object
  | .collection _ before inner _ _, _, object => by
      simp only [OneHoleContext.fill, isObjectPattern, Bool.and_eq_true] at object
      exact isObjectPattern_fill_inner inner
        ((Mettapedia.OSLF.MeTTaIL.GeneralPremise.objectList_iff _).mp object.2 _ (by simp))

/-- **The focus of an object term is an object term of its place.** -/
theorem focus_object {language : LanguageDef} {context : OneHoleContext} {bound focusBound : List TypeExpr}
    {type result : TypeExpr} {focus : Pattern}
    (selected : TypedAt language FreeTypeContext.empty focus context bound type focusBound result)
    (object : OpenPatternWellSorted language FreeTypeContext.empty bound type (context.fill focus)) :
    OpenPatternWellSorted language FreeTypeContext.empty focusBound result focus :=
  ⟨selected.focus_typed,
    canonical_of_isData (EquationRules.fill_data_inner context (isData_of_wellSorted object)),
    isObjectPattern_fill_inner context object.2.2.1, selected.focus_typed.isWellScopedAt⟩

/-! ## The binder contexts of places -/

/-- The domain a multi-binder repeats. -/
def repeatedDomain : TypeExpr → List TypeExpr
  | .multiBinder domain => [domain]
  | _ => []

/-- **The binder types a type declares**: the domain of each of its arrows, along its codomains and its collections'
element types, and the domain a multi-binder arrow repeats. An abstraction at an arrow binds its domain; an
abstraction of several names at a multi-binder arrow binds the repeated domain. -/
def binderTypes : TypeExpr → List TypeExpr
  | .base _ => []
  | .arrow domain codomain => domain :: (repeatedDomain domain ++ binderTypes codomain)
  | .multiBinder _ => []
  | .collection _ element => binderTypes element

/-- **The binder types the grammar declares**: those of the types of its constructors' parameters. -/
def grammarBinderTypes (language : LanguageDef) : List TypeExpr :=
  language.terms.flatMap fun rule => rule.params.flatMap fun parameter =>
    ((parameterType? parameter).map binderTypes).getD []

theorem mem_grammarBinderTypes {language : LanguageDef} {rule : GrammarRule} {parameter : TermParam}
    {type binder : TypeExpr} (member : rule ∈ language.terms) (parameterMember : parameter ∈ rule.params)
    (typed : parameterType? parameter = some type) (inside : binder ∈ binderTypes type) :
    binder ∈ grammarBinderTypes language :=
  List.mem_flatMap.mpr ⟨rule, member,
    List.mem_flatMap.mpr ⟨parameter, parameterMember, by simpa [typed] using inside⟩⟩

/-- **A family of contexts closed under the binders of the places of a type**: a context of the family extended by a
binder that the type or a constructor of the grammar declares is in the family. -/
def BindersClosed (language : LanguageDef) (type : TypeExpr) (contexts : Set (List TypeExpr)) : Prop :=
  ∀ ambient ∈ contexts, ∀ binder ∈ binderTypes type ++ grammarBinderTypes language,
    binder :: ambient ∈ contexts

/-- The family of all contexts is closed under binders. -/
theorem bindersClosed_univ (language : LanguageDef) (type : TypeExpr) : BindersClosed language type Set.univ :=
  fun _ _ _ _ => Set.mem_univ _

/-- **The contexts with no variable of a collection type are closed under binders of no collection type.** -/
theorem bindersClosed_collectionFree {language : LanguageDef} {type : TypeExpr} {free : FreeTypeContext}
    (declared : ∀ binder ∈ binderTypes type ++ grammarBinderTypes language, isCollectionType binder = false) :
    BindersClosed language type (collectionFreeContexts free) :=
  fun ambient closed binder member =>
    collectionFreeContexts_append (binders := [binder])
      (fun _ inside => by rw [List.mem_singleton.mp inside]; exact declared binder member) ambient closed

/-- **The binders above a place inside an object term are declared**, by the term's type or by a constructor of the
grammar: a place is reached through constructor arguments, abstractions and collection elements, and each binder on
the way is the domain of an arrow along the type of the term or of a constructor parameter. -/
theorem binderPrefix_declared {language : LanguageDef} {free : FreeTypeContext} {focus : Pattern}
    {context : OneHoleContext} {bound focusBound : List TypeExpr} {type result : TypeExpr}
    (selected : TypedAt language free focus context bound type focusBound result)
    (object : isObjectPattern (context.fill focus) = true) :
    ∃ binderPrefix, focusBound = binderPrefix ++ bound ∧
      ∀ binder ∈ binderPrefix, binder ∈ binderTypes type ++ grammarBinderTypes language := by
  revert object
  induction selected with
  | here _ => exact fun _ => ⟨[], rfl, fun _ inside => absurd inside List.not_mem_nil⟩
  | @application rule before after inner bound focusBound expected result beforeParams afterParams parameter
      member _ _ shape _ parameterType _ inductionHypothesis =>
      intro object
      simp only [OneHoleContext.fill, isObjectPattern] at object
      obtain ⟨binderPrefix, rfl, declared⟩ := inductionHypothesis
        ((Mettapedia.OSLF.MeTTaIL.GeneralPremise.objectList_iff _).mp object _ (by simp))
      refine ⟨binderPrefix, rfl, fun binder inside => List.mem_append_right _ ?_⟩
      rcases List.mem_append.mp (declared binder inside) with fromParameter | fromGrammar
      · exact mem_grammarBinderTypes member (by rw [shape]; simp) parameterType fromParameter
      · exact fromGrammar
  | @lambda binder inner bound focusBound domain codomain result _ inductionHypothesis =>
      intro object
      simp only [OneHoleContext.fill, isObjectPattern] at object
      obtain ⟨binderPrefix, rfl, declared⟩ := inductionHypothesis object
      refine ⟨binderPrefix ++ [domain], by simp, fun other inside => ?_⟩
      rcases List.mem_append.mp inside with early | last
      · rcases List.mem_append.mp (declared other early) with fromCodomain | fromGrammar
        · exact List.mem_append_left _ (by simp [binderTypes, fromCodomain])
        · exact List.mem_append_right _ fromGrammar
      · rw [List.mem_singleton.mp last]
        exact List.mem_append_left _ (by simp [binderTypes])
  | @multiLambda arity binders inner bound focusBound domain codomain result _ inductionHypothesis =>
      intro object
      simp only [OneHoleContext.fill, isObjectPattern] at object
      obtain ⟨binderPrefix, rfl, declared⟩ := inductionHypothesis object
      refine ⟨binderPrefix ++ List.replicate arity domain, by simp, fun other inside => ?_⟩
      rcases List.mem_append.mp inside with early | repeated
      · rcases List.mem_append.mp (declared other early) with fromCodomain | fromGrammar
        · exact List.mem_append_left _ (by simp [binderTypes, fromCodomain])
        · exact List.mem_append_right _ fromGrammar
      · rw [(List.mem_replicate.mp repeated).2]
        exact List.mem_append_left _ (by simp [binderTypes, repeatedDomain])
  | substBody => intro object; simp [OneHoleContext.fill, isObjectPattern] at object
  | substReplacement => intro object; simp [OneHoleContext.fill, isObjectPattern] at object
  | collection _ _ inductionHypothesis =>
      intro object
      simp only [OneHoleContext.fill, isObjectPattern, Bool.and_eq_true] at object
      exact inductionHypothesis ((Mettapedia.OSLF.MeTTaIL.GeneralPremise.objectList_iff _).mp object.2 _ (by simp))
  | @collectionConstructor rule parameter kind before after inner rest bound focusBound element result member shape
      _ _ inductionHypothesis =>
      intro object
      simp only [OneHoleContext.fill, isObjectPattern, Bool.and_eq_true] at object
      obtain ⟨binderPrefix, rfl, declared⟩ := inductionHypothesis
        ((Mettapedia.OSLF.MeTTaIL.GeneralPremise.objectList_iff _).mp object.2 _ (by simp))
      refine ⟨binderPrefix, rfl, fun binder inside => List.mem_append_right _ ?_⟩
      rcases List.mem_append.mp (declared binder inside) with fromElement | fromGrammar
      · have params := ((GrammarRule.bareParams_cons_iff rule _ _).mp shape).2
        exact mem_grammarBinderTypes (parameter := .simple parameter (.collection kind element))
          (type := .collection kind element) member (by rw [params]; simp) rfl fromElement
      · exact fromGrammar

/-- **A family closed under the binders of a type holds the context of every place of its object terms.** -/
theorem focus_inContext {language : LanguageDef} {contexts : Set (List TypeExpr)} {type : TypeExpr}
    (closed : BindersClosed language type contexts) {context : OneHoleContext} {bound focusBound : List TypeExpr}
    {result : TypeExpr} {focus : Pattern}
    (selected : TypedAt language FreeTypeContext.empty focus context bound type focusBound result)
    (object : isObjectPattern (context.fill focus) = true) (inContext : bound ∈ contexts) :
    focusBound ∈ contexts := by
  obtain ⟨binderPrefix, rfl, declared⟩ := binderPrefix_declared selected object
  clear selected object
  induction binderPrefix with
  | nil => exact inContext
  | cons binder rest inductionHypothesis =>
      exact closed _ (inductionHypothesis fun other inside => declared other (List.mem_cons_of_mem _ inside)) binder
        (declared binder List.mem_cons_self)

section Relation

variable {signatures : List LogicRelationDecl} {relEnv : RelationEnv} {language : LanguageDef}
  {contexts : Set (List TypeExpr)} {sorts : Set TypeExpr} {program : List Clause}

/-- **On object terms the compiled equation relation at a place is the typed-place sorted equation step either way**,
to object terms of the place, in a context of a family closed under the binders of the place, over a supply for the
names the converses choose. -/
theorem derives_equation_typed (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted language FreeTypeContext.empty argTypes row)
    (builtinRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ builtinRelationTuples language relation asked → RowSorted language FreeTypeContext.empty argTypes row)
    (dataRows : DataRows relEnv language)
    (presentation : TypesRedexesOn signatures language FreeTypeContext.empty contexts sorts)
    (rules : RuleClauses language program) (equations : EquationClauses language program)
    {supply : List String} (dataClauses : DataClauses.DataProgram supply program)
    (supplied : SuppliesChoices language supply)
    (onObjects : EquationsOnObjects signatures language contexts sorts) {bound : List TypeExpr} {type : TypeExpr}
    {s : Pattern} (inContext : bound ∈ contexts) (closed : BindersClosed language type contexts)
    (sourceObject : OpenPatternWellSorted language FreeTypeContext.empty bound type s) {w : Expr} :
    Derives (premiseRelations relEnv language) program equationRelation (EquationRules.placeRow bound type s) w ↔
      ∃ t, w = encode t ∧ OpenPatternWellSorted language FreeTypeContext.empty bound type t ∧
        (SortedEquationContextStep (engineBasePremises relEnv) language bound type s t ∨
          SortedEquationContextStep (engineBasePremises relEnv) language bound type t s) := by
  have evaluator := engineBasePremises_sorted envRows builtinRows
  constructor
  · rintro ⟨depth, derivedAt⟩
    obtain ⟨context, redex, contractum, holeBound, holeType, selected, replaced, rfl, rfl, holds⟩ :=
      (EquationRules.derivesAt_inContext valid choice equations
        (P := fun holeBound holeType redex => holeBound ∈ contexts ∧
          OpenPatternWellSorted language FreeTypeContext.empty holeBound holeType redex)
        (Q := fun holeBound holeType redex contractum =>
          (SortedEquationGenerator (engineBasePremises relEnv) language holeBound holeType redex contractum ∧
              RepresentationCompatible redex contractum) ∨
            (SortedEquationGenerator (engineBasePremises relEnv) language holeBound holeType contractum redex ∧
              RepresentationCompatible contractum redex))
        (fun _ _ _ _ _ _ ⟨inHole, redexObject⟩ _ generator input goals => by
          obtain ⟨contractum, outputIs, contractumObject, holds⟩ := generator_typed valid choice profile evaluator
            presentation rules equations dataClauses onObjects generator input goals inHole redexObject
          exact ⟨contractum, outputIs, contractumObject.1, holds⟩) depth).1 bound type s w sourceObject.1
        (fun context redex holeBound holeType selected shape => by
          subst shape
          exact ⟨focus_inContext closed selected sourceObject.2.2.1 inContext, focus_object selected sourceObject⟩)
        derivedAt
    rcases holds with ⟨generator, compatible⟩ | ⟨generator, compatible⟩
    · have step := SortedEquationContextStep.inContext context selected compatible generator
      exact ⟨_, rfl, (sortedEquationContextStep_carrier_iff step).mp sourceObject, .inl step⟩
    · have step := SortedEquationContextStep.inContext context replaced compatible generator
      exact ⟨_, rfl, (sortedEquationContextStep_carrier_iff step).mpr sourceObject, .inr step⟩
  · rintro ⟨t, rfl, -, forward | backward⟩
    · cases forward with
      | inContext context selected compatible generator =>
          have replaced := TypedAt.replaceAt selected compatible
            (sortedEquationGenerator_target_typed generator selected.focus_typed)
          exact EquationRules.complete_inContext valid choice equations (notFree_of_sortedGenerator generator)
            (generator_derives valid choice profile envRows builtinRows dataRows presentation rules equations
              dataClauses supplied onObjects (focus_inContext closed selected sourceObject.2.2.1 inContext)
              (focus_object selected sourceObject) (.inl ⟨generator, compatible⟩)) selected replaced
            sourceObject.2.2.1
    · cases backward with
      | inContext context selected compatible generator =>
          have replaced := TypedAt.replaceAt selected compatible
            (sortedEquationGenerator_target_typed generator selected.focus_typed)
          exact EquationRules.complete_inContext valid choice equations (notFree_of_sortedGenerator generator)
            (generator_derives valid choice profile envRows builtinRows dataRows presentation rules equations
              dataClauses supplied onObjects (focus_inContext closed replaced sourceObject.2.2.1 inContext)
              (focus_object replaced sourceObject) (.inr ⟨generator, compatible⟩)) replaced selected
            sourceObject.2.2.1

end Relation

/-! ## The run on object terms -/

/-- **One move of the sorted GSLT on the object terms of one place**: a sorted step at the place, or one typed-place
sorted equation step either way. -/
def ObjectMove (relEnv : RelationEnv) (language : LanguageDef) (bound : List TypeExpr) (type : TypeExpr)
    (s t : ObjectTerm language bound type) : Prop :=
  SortedStep (engineBasePremises relEnv) language FreeTypeContext.empty bound type s.1 t.1 ∨
    SortedEquationContextStep (engineBasePremises relEnv) language bound type s.1 t.1 ∨
      SortedEquationContextStep (engineBasePremises relEnv) language bound type t.1 s.1

/-- **The moves of the sorted GSLT are its rewrites modulo its equations**: a path of moves from an object term reaches
exactly what rewrites of `objectGSLT` reach, followed by an equivalence of `objectEquations`. -/
theorem objectMoves_iff {relEnv : RelationEnv} {language : LanguageDef} {bound : List TypeExpr} {type : TypeExpr}
    {s t : ObjectTerm language bound type} :
    Relation.ReflTransGen (ObjectMove relEnv language bound type) s t ↔
      ∃ u, Relation.ReflTransGen (objectGSLT (engineBasePremises relEnv) language bound type).Step s u ∧
        (objectEquations (engineBasePremises relEnv) language bound type).r u t := by
  have equations : ∀ {a b : ObjectTerm language bound type},
      (objectEquations (engineBasePremises relEnv) language bound type).r a b →
        Relation.ReflTransGen (ObjectMove relEnv language bound type) a b := by
    intro a b related
    have both : Relation.ReflTransGen (fun x y : ObjectTerm language bound type =>
        SortedEquationContextStep (engineBasePremises relEnv) language bound type x.1 y.1 ∨
          SortedEquationContextStep (engineBasePremises relEnv) language bound type y.1 x.1) a b := by
      induction related with
      | rel _ _ step => exact .single (.inl step)
      | refl => exact .refl
      | symm _ _ _ inductionHypothesis =>
          clear * - inductionHypothesis
          induction inductionHypothesis with
          | refl => exact .refl
          | tail _ moved reversed => exact Relation.ReflTransGen.head moved.symm reversed
      | trans _ _ _ _ _ first second => exact first.trans second
    clear * - both
    induction both with
    | refl => exact .refl
    | tail _ moved inductionHypothesis => exact inductionHypothesis.tail (Or.inr moved)
  constructor
  · intro path
    induction path with
    | refl => exact ⟨s, .refl, Relation.EqvGen.refl _⟩
    | tail _ moved inductionHypothesis =>
        obtain ⟨u, steps, equivalent⟩ := inductionHypothesis
        rcases moved with stepped | forward | backward
        · exact ⟨_, steps.tail ⟨_, _, equivalent, stepped, Relation.EqvGen.refl _⟩, Relation.EqvGen.refl _⟩
        · exact ⟨u, steps, Relation.EqvGen.trans _ _ _ equivalent (Relation.EqvGen.rel _ _ forward)⟩
        · exact ⟨u, steps, Relation.EqvGen.trans _ _ _ equivalent
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ backward))⟩
  · rintro ⟨u, steps, equivalent⟩
    have toRewritten : Relation.ReflTransGen (ObjectMove relEnv language bound type) s u := by
      clear equivalent
      induction steps with
      | refl => exact .refl
      | tail _ stepped inductionHypothesis =>
          obtain ⟨redex, contractum, before, sortedStep, after⟩ := stepped
          exact ((inductionHypothesis.trans (equations before)).tail (.inl sortedStep)).trans (equations after)
    exact toRewritten.trans (equations equivalent)

section Run

variable {signatures : List LogicRelationDecl} {relEnv : RelationEnv} {language : LanguageDef}
  {contexts : Set (List TypeExpr)} {sorts : Set TypeExpr} {program : List Clause}

/-- **On object terms, a move of the compiled run at a place is a move of the sorted GSLT**, and every move of the
sorted GSLT is one of the run. The place's sort is one at which the presentation types its redexes, its context is in a
family closed under the binders of the place, and the moves from the row of an object term are to rows of object
terms of the place. -/
theorem compiledMove_iff (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted language FreeTypeContext.empty argTypes row)
    (builtinRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ builtinRelationTuples language relation asked → RowSorted language FreeTypeContext.empty argTypes row)
    (dataRows : DataRows relEnv language)
    (presentation : TypesRedexesOn signatures language FreeTypeContext.empty contexts sorts)
    (onObjects : EquationsOnObjects signatures language contexts sorts) {supply : List String}
    (supplied : SuppliesChoices language supply)
    (computed : EquationRules.clausesOf language supply = .ok program) {bound : List TypeExpr} {type : TypeExpr}
    (inContext : bound ∈ contexts) (sort : type ∈ sorts) (closed : BindersClosed language type contexts)
    {s : ObjectTerm language bound type} {w : Expr} :
    Moves (premiseRelations relEnv language) program EquationRules.moves (EquationRules.placeRow bound type s.1) w ↔
      ∃ t : ObjectTerm language bound type, w = EquationRules.placeRow bound type t.1 ∧
        ObjectMove relEnv language bound type s t := by
  obtain ⟨rules, equations, dataClauses, -⟩ := EquationRules.clausesOf_spec computed
  have atSort : TypesRedexesAt signatures language FreeTypeContext.empty contexts type :=
    ⟨sorts, sort, presentation⟩
  have sorted : ∀ t, Step relEnv language s.1 t ↔
      SortedStep (engineBasePremises relEnv) language FreeTypeContext.empty bound type s.1 t := fun t =>
    (contextualStep_iff_step relEnv language profile).symm.trans
      (atSort.step_iff_sortedStep valid choice (engineBasePremises_sorted envRows builtinRows) inContext s.2)
  have moved : Moves (premiseRelations relEnv language) program EquationRules.moves
      (EquationRules.placeRow bound type s.1) w ↔
      Derives (premiseRelations relEnv language) program EquationRules.moveRelation
        (EquationRules.placeRow bound type s.1) w := by
    simp [Moves, EquationRules.moves]
  rw [moved, EquationRules.derives_move_iff equations]
  constructor
  · rintro ⟨x, rfl, stepped | equated⟩
    · obtain ⟨t, rfl, step, object⟩ := (derives_step_iff_typed valid choice profile envRows builtinRows dataRows
        atSort rules inContext s.2).mp stepped
      exact ⟨⟨t, object⟩, rfl, .inl ((sorted t).mp step)⟩
    · obtain ⟨t, rfl, object, equated⟩ := (derives_equation_typed valid choice profile envRows builtinRows dataRows
        presentation rules equations dataClauses supplied onObjects inContext closed s.2).mp equated
      exact ⟨⟨t, object⟩, rfl, .inr equated⟩
  · rintro ⟨t, rfl, stepped | equated⟩
    · exact ⟨encode t.1, rfl, .inl ((derives_step_iff_typed valid choice profile envRows builtinRows dataRows
        atSort rules inContext s.2).mpr ⟨t.1, rfl, (sorted t.1).mpr stepped, t.2⟩)⟩
    · exact ⟨encode t.1, rfl, .inr ((derives_equation_typed valid choice profile envRows builtinRows dataRows
        presentation rules equations dataClauses supplied onObjects inContext closed s.2).mpr
          ⟨t.1, rfl, t.2, equated⟩)⟩

/-- **The sorted GSLT of a presentation on the object terms of one place is the run of its compiled clauses.**
For a validated, aligned presentation the compiler accepts over a supply for the names its converses choose, that types
its redexes at the sorts `sorts` and reads its equations on object terms there over a family of contexts, with a
relation environment that answers requests of data with data and offers rows of object terms of the declared argument
types: the object terms of a sort of `sorts` in a context of the family closed under the binders of the place, moving by
sorted steps and typed-place sorted equation steps either way, correspond to the run of the compiled clauses on the
transform step. A term is related to the states of the run at its row at the place. -/
def objectMoveCorrespondence {O : Type} [DecidableEq O] [Infinite O]
    (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted language FreeTypeContext.empty argTypes row)
    (builtinRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ builtinRelationTuples language relation asked → RowSorted language FreeTypeContext.empty argTypes row)
    (dataRows : DataRows relEnv language)
    (presentation : TypesRedexesOn signatures language FreeTypeContext.empty contexts sorts)
    (onObjects : EquationsOnObjects signatures language contexts sorts) {supply : List String}
    (supplied : SuppliesChoices language supply)
    (computed : EquationRules.clausesOf language supply = .ok program) {bound : List TypeExpr} {type : TypeExpr}
    (inContext : bound ∈ contexts) (sort : type ∈ sorts) (closed : BindersClosed language type contexts) :
    OperationalCorrespondence
      (equalityGSLT (ObjectTerm language bound type) (ObjectMove relEnv language bound type))
      (programSystem O (specialized rows (relationGraph (premiseRelations relEnv language))
        {ρ | ρ ∈ runRules program EquationRules.moves})) :=
  let moves := fun (s : ObjectTerm language bound type) {w : Expr} =>
    compiledMove_iff valid choice profile envRows builtinRows dataRows presentation onObjects supplied computed
      inContext sort closed (s := s) (w := w)
  OperationalCorrespondence.comp
    (middle := equalityGSLT Expr (Moves (premiseRelations relEnv language) program EquationRules.moves))
    { related := fun s x => x = EquationRules.placeRow bound type s.1
      readStep := by
        rintro s x y rfl move
        obtain ⟨t, rfl, moved⟩ := (moves s).mp move
        exact .inr ⟨t, moved, rfl⟩
      forward := by
        rintro s t x rfl moved
        exact ⟨EquationRules.placeRow bound type t.1, (executionPath_nonempty_iff_multiStep _ _ _).mpr
          (.step ((moves s).mpr ⟨t, rfl, moved⟩) (.refl _)), rfl⟩ }
    (DemandTransformation.stepCorrespondence (premiseRelations relEnv language) program
      (EquationRules.clausesOf_spec computed).2.2.2 EquationRules.moves)

/-- **The run from the row of an object term passes only through rows of object terms of the place**, under the
hypotheses of `compiledMove_iff`: every row it reaches is the row of an object term that a path of moves of the sorted
GSLT reaches. -/
theorem compiledReach_rows (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted language FreeTypeContext.empty argTypes row)
    (builtinRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ builtinRelationTuples language relation asked → RowSorted language FreeTypeContext.empty argTypes row)
    (dataRows : DataRows relEnv language)
    (presentation : TypesRedexesOn signatures language FreeTypeContext.empty contexts sorts)
    (onObjects : EquationsOnObjects signatures language contexts sorts) {supply : List String}
    (supplied : SuppliesChoices language supply)
    (computed : EquationRules.clausesOf language supply = .ok program) {bound : List TypeExpr} {type : TypeExpr}
    (inContext : bound ∈ contexts) (sort : type ∈ sorts) (closed : BindersClosed language type contexts)
    {s : ObjectTerm language bound type} {w : Expr}
    (reached : Relation.ReflTransGen (Moves (premiseRelations relEnv language) program EquationRules.moves)
      (EquationRules.placeRow bound type s.1) w) :
    ∃ u : ObjectTerm language bound type, w = EquationRules.placeRow bound type u.1 ∧
      Relation.ReflTransGen (ObjectMove relEnv language bound type) s u := by
  induction reached with
  | refl => exact ⟨s, rfl, .refl⟩
  | tail _ moved inductionHypothesis =>
      obtain ⟨u, rfl, path⟩ := inductionHypothesis
      obtain ⟨v, rfl, step⟩ := (compiledMove_iff valid choice profile envRows builtinRows dataRows presentation
        onObjects supplied computed inContext sort closed (s := u)).mp moved
      exact ⟨v, rfl, path.tail step⟩

/-- **Reachability by the compiled run is reachability in the sorted GSLT modulo its equations**, on the object terms
of a place, under the hypotheses of `compiledMove_iff`: the run of the compiled clauses reaches the row of an object
term `t` at the place from the row of an object term `s` exactly when rewrites of `objectGSLT` reach from `s` a term
equivalent to `t` under `objectEquations`. -/
theorem compiledReach_iff (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (profile : ReferenceProfile language)
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted language FreeTypeContext.empty argTypes row)
    (builtinRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ builtinRelationTuples language relation asked → RowSorted language FreeTypeContext.empty argTypes row)
    (dataRows : DataRows relEnv language)
    (presentation : TypesRedexesOn signatures language FreeTypeContext.empty contexts sorts)
    (onObjects : EquationsOnObjects signatures language contexts sorts) {supply : List String}
    (supplied : SuppliesChoices language supply)
    (computed : EquationRules.clausesOf language supply = .ok program) {bound : List TypeExpr} {type : TypeExpr}
    (inContext : bound ∈ contexts) (sort : type ∈ sorts) (closed : BindersClosed language type contexts)
    {s t : ObjectTerm language bound type} :
    Relation.ReflTransGen (Moves (premiseRelations relEnv language) program EquationRules.moves)
        (EquationRules.placeRow bound type s.1) (EquationRules.placeRow bound type t.1) ↔
      ∃ u, Relation.ReflTransGen (objectGSLT (engineBasePremises relEnv) language bound type).Step s u ∧
        (objectEquations (engineBasePremises relEnv) language bound type).r u t := by
  rw [← objectMoves_iff]
  constructor
  · intro path
    obtain ⟨u, same, reached⟩ := compiledReach_rows valid choice profile envRows builtinRows dataRows presentation
      onObjects supplied computed inContext sort closed path
    obtain rfl : t = u := Subtype.ext (EquationRules.placeRow_inj same).2.2
    exact reached
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ moved inductionHypothesis =>
        exact inductionHypothesis.tail ((compiledMove_iff valid choice profile envRows builtinRows dataRows
          presentation onObjects supplied computed inContext sort closed).mpr ⟨_, rfl, moved⟩)

end Run

end Mettapedia.GSLT.Compilation.Uniform.TypedEquations
