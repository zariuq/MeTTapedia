module

public import Mettapedia.GSLT.LanguageDef.CostInteractive

/-!
# The Cost image is again wrappable

The funded interaction is factored through the ordered cut retained by the
source theory.  Its inner contact and introductions are the tagged
base copies of the source declarations; the signed term and funding stack are
ordinary signature-derived envelopes around that core.  Their exposed fields
have the source-process and token-stack sorts, respectively, so they are not
misclassified as continuation-bearing introductions of the wrapped carrier.
-/


@[expose] public section

namespace Mettapedia.GSLT.LanguageDef

open Mettapedia.OSLF.Framework.ConstructorCategory
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.DerivedContexts
open StructuralMorphism
open WellSorted

/-- Transport a schema pattern into the collision-free Cost base namespace. -/
def costBaseSchemaPattern (pattern : Pattern) : Pattern :=
  mapPatternSchemaNames costSourceSchemaName
    (mapPattern costBaseLanguageDefSymbolMap pattern)

/-- The designated continuation metavariable survives constructor transport
and receives the same collision-free schema-name action as its term. -/
def ContinuationSchemaVariable.costBase
    {pattern : Pattern} (witness : ContinuationSchemaVariable pattern) :
    ContinuationSchemaVariable (costBaseSchemaPattern pattern) := by
  cases witness with
  | plain name =>
      simpa [costBaseSchemaPattern, mapPatternSchemaNames, mapPattern,
        costBaseLanguageDefSymbolMap] using
        (ContinuationSchemaVariable.plain (costSourceSchemaName name))
  | abstraction binder name =>
      simpa [costBaseSchemaPattern, mapPatternSchemaNames, mapPattern,
        costBaseLanguageDefSymbolMap] using
        (ContinuationSchemaVariable.abstraction
          (binder.map costSourceSchemaName) (costSourceSchemaName name))
  | multiAbstraction arity binders name =>
      simpa [costBaseSchemaPattern, mapPatternSchemaNames, mapPattern,
        costBaseLanguageDefSymbolMap] using
        (ContinuationSchemaVariable.multiAbstraction arity
          (binders.map costSourceSchemaName) (costSourceSchemaName name))

/-- Base transport changes the designated schema name by exactly the
collision-free source-name embedding. -/
@[simp]
theorem ContinuationSchemaVariable.costBase_name
    {pattern : Pattern} (witness : ContinuationSchemaVariable pattern) :
    witness.costBase.name = costSourceSchemaName witness.name := by
  cases witness <;> rfl

/-- Selecting an argument commutes with the constructor/schema transport. -/
theorem costBaseSchemaPattern_selected
    (schemaTerm continuationPattern : Pattern) (index : Nat)
    (selected : match schemaTerm with
      | .apply _ arguments =>
          arguments[index]? = some continuationPattern
      | _ => False) :
    match costBaseSchemaPattern schemaTerm with
    | .apply _ arguments =>
        arguments[index]? = some (costBaseSchemaPattern continuationPattern)
    | _ => False := by
  cases schemaTerm <;>
    simp_all [costBaseSchemaPattern, mapPattern,
      mapPatternSchemaNames, mapPatternListSchemaNames_eq_map,
      List.getElem?_map]

namespace WrappableIGSLT

/-- A source sort selected from the exact generated Cost presentation. -/
def costBaseDeclaredSort (source : WrappableIGSLT)
    (sort : DeclaredSort source.theory.presentation.presentation) :
    DeclaredSort source.costIGSLT.presentation.presentation :=
  ⟨{ sort.1 with name := costBaseSortName sort.1.name }, by
    change List.Mem { sort.1 with name := costBaseSortName sort.1.name }
      source.costCoreLanguage.types
    apply List.mem_append_left
    change List.Mem { sort.1 with name := costBaseSortName sort.1.name }
      source.continuationRetyping.generatedLanguage.types
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨sort.1, sort.2, rfl⟩⟩

/-- A source constructor selected from the exact generated Cost presentation. -/
def costBaseDeclaredConstructor (source : WrappableIGSLT)
    (constructor :
      DeclaredConstructor source.theory.presentation.presentation) :
    DeclaredConstructor source.costIGSLT.presentation.presentation :=
  ⟨costBaseConstructor source.cut constructor.1, by
    change List.Mem (costBaseConstructor source.cut constructor.1)
      source.costCoreLanguage.terms
    apply List.mem_append_left
    exact source.continuationRetyping.costBaseConstructor_mem_generated
      constructor.1 constructor.2⟩

/-- Constructor representation is stable under the Cost base translation.
Only labels and sort annotations change; arity and bare-collection shape do
not. -/
theorem representedBy_costBase
    (source : WrappableIGSLT) (constructor : GrammarRule) (pattern : Pattern)
    (represented : RepresentedBy constructor pattern) :
    RepresentedBy (costBaseConstructor source.cut constructor)
      (costBaseSchemaPattern pattern) := by
  cases pattern with
  | apply label arguments =>
      rcases represented with ⟨notBare, labelEquality, arityEquality⟩
      simp only [costBaseSchemaPattern, mapPattern, mapPatternSchemaNames]
      refine ⟨?_, ?_, ?_⟩
      · exact (usesBareCollection_costBaseConstructor_iff
          source.cut constructor).not.mpr notBare
      · simpa [costBaseSchemaPattern, mapPatternSchemaNames,
          costBaseConstructor_def, costBaseLanguageDefSymbolMap] using
            congrArg costBaseConstructorName labelEquality
      · simpa [costBaseSchemaPattern, mapPatternSchemaNames,
          costBaseConstructor_def] using arityEquality
  | collection collectionType elements rest =>
      rcases represented with ⟨parameterName, elementType, parameterShape⟩
      simp only [costBaseSchemaPattern, mapPattern, mapPatternSchemaNames]
      refine ⟨parameterName,
        if isSelectedContinuation source.cut constructor 0 then
          costWrappedTypeExpr
            source.theory.presentation.interactingSort.1.name elementType
        else costBaseTypeExpr elementType, ?_⟩
      by_cases selected :
        isSelectedContinuation source.cut constructor 0 = true <;>
        simp [costBaseConstructor_def, parameterShape, costBaseParameter_def,
          selected, mapParameterType, costWrappedTypeExpr, costBaseTypeExpr]
  | bvar index => simp [RepresentedBy] at represented
  | fvar name => simp [RepresentedBy] at represented
  | lambda binder body => simp [RepresentedBy] at represented
  | multiLambda arity binders body =>
      simp [RepresentedBy] at represented
  | subst body replacement => simp [RepresentedBy] at represented

/-- One selected operand transported into the generated Cost cut.  Genuine
introductions retain their constructor representation; a direct operand
remains exactly its continuation while its owning contact position is
re-sorted by the same declaration-level constructor translation. -/
def costBaseOperand (source : WrappableIGSLT)
    (operand : InteractionOperandProfile source.theory.presentation)
    (selected : isSelectedContinuation source.cut
      operand.constructor.1 operand.continuation.index = true) :
    InteractionOperandProfile source.costIGSLT.presentation := by
  rcases operand with
    ⟨constructor, schemaTerm, continuation, continuationPattern,
      continuationWitness, subject, form⟩
  have selectedContinuation :
      isSelectedContinuation source.cut constructor.1
        continuation.index = true := by
    simpa using selected
  let targetConstructor : DeclaredConstructor
      source.costIGSLT.presentation.presentation :=
    source.costBaseDeclaredConstructor constructor
  let targetContinuation : ContinuationPosition
      source.costIGSLT.presentation targetConstructor :=
    { index := continuation.index
      inBounds := by
        change continuation.index <
          (costBaseConstructor source.cut constructor.1).params.length
        rw [costBaseConstructor_params_length]
        exact continuation.inBounds
      hasInteractingResult := by
        change continuationResult?
          ((costBaseConstructor source.cut constructor.1).params[
            continuation.index]'(by simpa using continuation.inBounds)) =
          some (.base costWrappedSortName)
        rw [costBaseConstructor_parameter source.cut constructor.1
          continuation.index continuation.inBounds]
        simp only [costBaseParameter_def, selectedContinuation, ite_true]
        exact continuationResult?_mapParameterType_costWrapped
          source.theory.presentation.interactingSort.1.name
          continuation.toConstructorParameter.parameter
          continuation.hasInteractingResult }
  cases form with
  | introduced represented selectedArgument =>
      cases schemaTerm with
      | apply label arguments =>
          exact
            { constructor := targetConstructor
              schemaTerm :=
                .apply (costBaseConstructorName label)
                  (mapPatternListSchemaNames costSourceSchemaName
                    (arguments.map
                      (mapPattern costBaseLanguageDefSymbolMap)))
              continuation := targetContinuation
              continuationPattern := costBaseSchemaPattern continuationPattern
              continuationVariable := continuationWitness.costBase
              subject := .absent
              form := .introduced (by
                  dsimp [targetConstructor, costBaseDeclaredConstructor]
                  simpa [costBaseSchemaPattern, costBaseLanguageDefSymbolMap,
                    mapPattern, mapPatternSchemaNames, List.map_map] using
                    (representedBy_costBase source constructor.1
                      (.apply label arguments) represented)) (by
                  dsimp [targetContinuation]
                  rw [mapPatternListSchemaNames_eq_map,
                    List.getElem?_map, List.getElem?_map, selectedArgument]
                  rfl) }
      | bvar index => exact False.elim selectedArgument
      | fvar name => exact False.elim selectedArgument
      | lambda binder body => exact False.elim selectedArgument
      | multiLambda arity binders body => exact False.elim selectedArgument
      | subst body replacement => exact False.elim selectedArgument
      | collection collectionType elements rest =>
          exact False.elim selectedArgument
  | direct same =>
      exact
        { constructor := targetConstructor
          schemaTerm := costBaseSchemaPattern schemaTerm
          continuation := targetContinuation
          continuationPattern := costBaseSchemaPattern continuationPattern
          continuationVariable := continuationWitness.costBase
          subject := .absent
          form := .direct (congrArg costBaseSchemaPattern same) }

/-- The transported program introduction retains the exact continuation
selected by the source cut. -/
def costProgramOperand (source : WrappableIGSLT) :
    InteractionOperandProfile source.costIGSLT.presentation :=
  source.costBaseOperand source.cut.program (by
    simp [isSelectedContinuation])

/-- The transported environment introduction retains the exact continuation
selected by the source cut. -/
def costEnvironmentOperand (source : WrappableIGSLT) :
    InteractionOperandProfile source.costIGSLT.presentation :=
  source.costBaseOperand source.cut.environment (by
    simp [isSelectedContinuation])

@[simp]
theorem costBaseOperand_schemaTerm (source : WrappableIGSLT)
    (operand : InteractionOperandProfile source.theory.presentation)
    (selected : isSelectedContinuation source.cut
      operand.constructor.1 operand.continuation.index = true) :
    (source.costBaseOperand operand selected).schemaTerm =
      costBaseSchemaPattern operand.schemaTerm := by
  rcases operand with
    ⟨constructor, schemaTerm, continuation, continuationPattern,
      continuationWitness, subject, form⟩
  cases form with
  | introduced represented selectedArgument =>
      cases schemaTerm with
      | apply label arguments =>
          simp [costBaseOperand, costBaseSchemaPattern,
            costBaseLanguageDefSymbolMap, mapPattern, mapPatternSchemaNames]
      | bvar index => exact False.elim selectedArgument
      | fvar name => exact False.elim selectedArgument
      | lambda binder body => exact False.elim selectedArgument
      | multiLambda arity binders body => exact False.elim selectedArgument
      | subst body replacement => exact False.elim selectedArgument
      | collection collectionType elements rest =>
          exact False.elim selectedArgument
  | direct same => simp [costBaseOperand]

@[simp]
theorem costBaseOperand_continuationPattern (source : WrappableIGSLT)
    (operand : InteractionOperandProfile source.theory.presentation)
    (selected : isSelectedContinuation source.cut
      operand.constructor.1 operand.continuation.index = true) :
    (source.costBaseOperand operand selected).continuationPattern =
      costBaseSchemaPattern operand.continuationPattern := by
  rcases operand with
    ⟨constructor, schemaTerm, continuation, continuationPattern,
      continuationWitness, subject, form⟩
  cases form with
  | introduced represented selectedArgument =>
      cases schemaTerm <;> try exact False.elim selectedArgument
      simp [costBaseOperand]
  | direct same => simp [costBaseOperand]

@[simp]
theorem costBaseOperand_subject_pattern (source : WrappableIGSLT)
    (operand : InteractionOperandProfile source.theory.presentation)
    (selected : isSelectedContinuation source.cut
      operand.constructor.1 operand.continuation.index = true) :
    (source.costBaseOperand operand selected).subject.pattern = none := by
  rcases operand with
    ⟨constructor, schemaTerm, continuation, continuationPattern,
      continuationWitness, subject, form⟩
  cases form with
  | introduced represented selectedArgument =>
      cases schemaTerm <;> try exact False.elim selectedArgument
      rfl
  | direct same => rfl

@[simp]
theorem costProgramOperand_schemaTerm (source : WrappableIGSLT) :
    source.costProgramOperand.schemaTerm =
      costBaseSchemaPattern source.cut.program.schemaTerm := by
  simp [costProgramOperand]

@[simp]
theorem costEnvironmentOperand_schemaTerm (source : WrappableIGSLT) :
    source.costEnvironmentOperand.schemaTerm =
      costBaseSchemaPattern source.cut.environment.schemaTerm := by
  simp [costEnvironmentOperand]

@[simp]
theorem costProgramOperand_continuationPattern (source : WrappableIGSLT) :
    source.costProgramOperand.continuationPattern =
      costBaseSchemaPattern source.cut.program.continuationPattern := by
  simp [costProgramOperand]

@[simp]
theorem costEnvironmentOperand_continuationPattern (source : WrappableIGSLT) :
    source.costEnvironmentOperand.continuationPattern =
      costBaseSchemaPattern source.cut.environment.continuationPattern := by
  simp [costEnvironmentOperand]

@[simp]
theorem costProgramOperand_subject_pattern (source : WrappableIGSLT) :
    source.costProgramOperand.subject.pattern = none := by
  simp [costProgramOperand]

@[simp]
theorem costEnvironmentOperand_subject_pattern (source : WrappableIGSLT) :
    source.costEnvironmentOperand.subject.pattern = none := by
  simp [costEnvironmentOperand]

@[simp]
theorem costBaseOperand_constructor (source : WrappableIGSLT)
    (operand : InteractionOperandProfile source.theory.presentation)
    (selected : isSelectedContinuation source.cut
      operand.constructor.1 operand.continuation.index = true) :
    (source.costBaseOperand operand selected).constructor =
      source.costBaseDeclaredConstructor operand.constructor := by
  rcases operand with
    ⟨constructor, schemaTerm, continuation, continuationPattern,
      continuationWitness, subject, form⟩
  cases form with
  | introduced represented selectedArgument =>
      cases schemaTerm with
      | apply label arguments => simp [costBaseOperand]
      | bvar index => exact False.elim selectedArgument
      | fvar name => exact False.elim selectedArgument
      | lambda binder body => exact False.elim selectedArgument
      | multiLambda arity binders body => exact False.elim selectedArgument
      | subst body replacement => exact False.elim selectedArgument
      | collection collectionType elements rest =>
          exact False.elim selectedArgument
  | direct same => simp [costBaseOperand]

@[simp]
theorem costBaseOperand_continuation_index (source : WrappableIGSLT)
    (operand : InteractionOperandProfile source.theory.presentation)
    (selected : isSelectedContinuation source.cut
      operand.constructor.1 operand.continuation.index = true) :
    (source.costBaseOperand operand selected).continuation.index =
      operand.continuation.index := by
  rcases operand with
    ⟨constructor, schemaTerm, continuation, continuationPattern,
      continuationWitness, subject, form⟩
  cases form with
  | introduced represented selectedArgument =>
      cases schemaTerm with
      | apply label arguments => simp [costBaseOperand]
      | bvar index => exact False.elim selectedArgument
      | fvar name => exact False.elim selectedArgument
      | lambda binder body => exact False.elim selectedArgument
      | multiLambda arity binders body => exact False.elim selectedArgument
      | subst body replacement => exact False.elim selectedArgument
      | collection collectionType elements rest =>
          exact False.elim selectedArgument
  | direct same => simp [costBaseOperand]

@[simp]
theorem costBaseOperand_continuationVariable_name (source : WrappableIGSLT)
    (operand : InteractionOperandProfile source.theory.presentation)
    (selected : isSelectedContinuation source.cut
      operand.constructor.1 operand.continuation.index = true) :
    (source.costBaseOperand operand selected).continuationVariable.name =
      costSourceSchemaName operand.continuationVariable.name := by
  rcases operand with
    ⟨constructor, schemaTerm, continuation, continuationPattern,
      continuationWitness, subject, form⟩
  cases form with
  | introduced represented selectedArgument =>
      cases schemaTerm with
      | apply label arguments => simp [costBaseOperand]
      | bvar index => exact False.elim selectedArgument
      | fvar name => exact False.elim selectedArgument
      | lambda binder body => exact False.elim selectedArgument
      | multiLambda arity binders body => exact False.elim selectedArgument
      | subst body replacement => exact False.elim selectedArgument
      | collection collectionType elements rest =>
          exact False.elim selectedArgument
  | direct same => simp [costBaseOperand]

@[simp]
theorem costBaseOperand_kind (source : WrappableIGSLT)
    (operand : InteractionOperandProfile source.theory.presentation)
    (selected : isSelectedContinuation source.cut
      operand.constructor.1 operand.continuation.index = true) :
    (source.costBaseOperand operand selected).kind = operand.kind := by
  rcases operand with
    ⟨constructor, schemaTerm, continuation, continuationPattern,
      continuationWitness, subject, form⟩
  cases form with
  | introduced represented selectedArgument =>
      cases schemaTerm with
      | apply label arguments =>
          simp [costBaseOperand, InteractionOperandProfile.kind]
      | bvar index => exact False.elim selectedArgument
      | fvar name => exact False.elim selectedArgument
      | lambda binder body => exact False.elim selectedArgument
      | multiLambda arity binders body => exact False.elim selectedArgument
      | subst body replacement => exact False.elim selectedArgument
      | collection collectionType elements rest =>
          exact False.elim selectedArgument
  | direct same =>
      simp [costBaseOperand, InteractionOperandProfile.kind]

@[simp]
theorem costProgramOperand_kind (source : WrappableIGSLT) :
    source.costProgramOperand.kind = source.cut.program.kind := by
  exact source.costBaseOperand_kind source.cut.program (by
    simp [isSelectedContinuation])

@[simp]
theorem costEnvironmentOperand_kind (source : WrappableIGSLT) :
    source.costEnvironmentOperand.kind = source.cut.environment.kind := by
  exact source.costBaseOperand_kind source.cut.environment (by
    simp [isSelectedContinuation])

/-- Base transport preserves the exact binary/collection representation of
the source interaction core, including when a direct contact argument is
re-sorted to the wrapped carrier. -/
private theorem costBaseParameter_simple_shape
    {theory : IGSLT} (cut : InteractionCutPresentation theory)
    (constructor : GrammarRule) (index : Nat) (name : String)
    (type : TypeExpr) :
    ∃ mappedType,
      costBaseParameter cut constructor (.simple name type, index) =
        .simple name mappedType := by
  simp only [costBaseParameter_def]
  split <;> exact ⟨_, rfl⟩

private theorem costBaseParameter_collection_shape
    {theory : IGSLT} (cut : InteractionCutPresentation theory)
    (constructor : GrammarRule) (index : Nat) (name : String)
    (collectionType : CollType) (elementType : TypeExpr) :
    ∃ mappedElementType,
      costBaseParameter cut constructor
          (.simple name (.collection collectionType elementType), index) =
        .simple name (.collection collectionType mappedElementType) := by
  simp only [costBaseParameter_def]
  split <;> exact ⟨_, rfl⟩

private theorem coreContactRepresentation_costBaseConstructor
    (source : WrappableIGSLT) (sort : TypeDecl) (constructor : GrammarRule)
    (representation : ContactRepresentation)
    (represented : coreContactRepresentation? sort constructor =
      some representation) :
    coreContactRepresentation?
        { sort with name := costBaseSortName sort.name }
        (costBaseConstructor source.cut constructor) =
      some representation := by
  rcases sort with ⟨sortName, carrier⟩
  rcases constructor with ⟨label, category, parameters, syntaxPattern, policy, algebra, collectionMode⟩
  by_cases categoryEquality : category = sortName
  · subst category
    simp only [coreContactRepresentation?] at represented
    simp only [costBaseConstructor_def, coreContactRepresentation?]
    cases parameters with
    | nil => simp at represented
    | cons first rest =>
      cases rest with
      | nil =>
        cases first with
        | simple parameterName type =>
          cases type with
          | base name => simp at represented
          | arrow domain codomain => simp at represented
          | multiBinder body => simp at represented
          | collection collectionType elementType =>
            rcases costBaseParameter_collection_shape source.cut
              { label := label, category := sortName,
                params := [.simple parameterName
                  (.collection collectionType elementType)],
                syntaxPattern := syntaxPattern, evalPolicy? := policy, algebra? := algebra, collectionRepresentation := collectionMode }
              0 parameterName collectionType elementType with
              ⟨mappedElementType, mappedShape⟩
            simp only [List.zipIdx_cons, List.map_cons]
            rw [mappedShape]
            simpa using represented
        | abstractionNamed binder name type => simp at represented
        | multiAbstractionNamed binders name type => simp at represented
      | cons second tail =>
        cases tail with
        | nil =>
          cases first with
          | simple firstName firstType =>
            cases second with
            | simple secondName secondType =>
              rcases costBaseParameter_simple_shape source.cut
                { label := label, category := sortName,
                  params := [.simple firstName firstType,
                    .simple secondName secondType],
                  syntaxPattern := syntaxPattern, evalPolicy? := policy, algebra? := algebra, collectionRepresentation := collectionMode }
                0 firstName firstType with ⟨mappedFirst, firstShape⟩
              rcases costBaseParameter_simple_shape source.cut
                { label := label, category := sortName,
                  params := [.simple firstName firstType,
                    .simple secondName secondType],
                  syntaxPattern := syntaxPattern, evalPolicy? := policy, algebra? := algebra, collectionRepresentation := collectionMode }
                1 secondName secondType with ⟨mappedSecond, secondShape⟩
              simp only [List.zipIdx_cons, List.map_cons]
              rw [firstShape, secondShape]
              simpa using represented
            | abstractionNamed binder name type => simp at represented
            | multiAbstractionNamed binders name type => simp at represented
          | abstractionNamed binder name type => simp at represented
          | multiAbstractionNamed binders name type => simp at represented
        | cons third tail => simp at represented
  · simp [coreContactRepresentation?, categoryEquality] at represented

theorem costBaseCore_representsCore (source : WrappableIGSLT) :
    coreContactRepresentation?
        (source.costBaseDeclaredSort source.cut.coreContact.sort).1
        (source.costBaseDeclaredConstructor
          source.cut.coreContact.constructor).1 =
      some source.cut.coreContact.representation := by
  exact coreContactRepresentation_costBaseConstructor source
    source.cut.coreContact.sort.1 source.cut.coreContact.constructor.1
    source.cut.coreContact.representation source.cut.coreContact.representsCore

/-- The exact base copy of the source contact selected from the generated
Cost presentation. -/
def costBaseCoreContact (source : WrappableIGSLT) :
    CoreContactPresentation source.costIGSLT.presentation.presentation where
  sort := source.costBaseDeclaredSort source.cut.coreContact.sort
  constructor := source.costBaseDeclaredConstructor
    source.cut.coreContact.constructor
  representation := source.cut.coreContact.representation
  representsCore := source.costBaseCore_representsCore

/-- A declared choice stays a choice in the base copy: its one argument is still a multiset of summands, of the
transported sort. -/
private theorem IsChoice.costBase (source : WrappableIGSLT)
    {choice : GrammarRule} (isChoice : IsChoice choice) :
    IsChoice (costBaseConstructor source.cut choice) := by
  obtain ⟨wrapped, parameterName, elementType, params⟩ := isChoice
  refine ⟨by simpa using wrapped, ?_⟩
  rw [costBaseConstructor_def]
  simp only [params, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, costBaseParameter_def]
  split
  · exact ⟨parameterName, costWrappedTypeExpr source.theory.presentation.interactingSort.1.name elementType,
      by simp [mapParameterType, costWrappedTypeExpr]⟩
  · exact ⟨parameterName, costBaseTypeExpr elementType, by simp [mapParameterType, costBaseTypeExpr]⟩

/-- How an operand meets the contact transports: itself stays itself, and a summand of a choice becomes a summand of
the choice's base copy. -/
private theorem OperandOccurrence.costBase (source : WrappableIGSLT) {operand term : Pattern}
    (occurs : OperandOccurrence (presentation := source.theory.presentation.presentation) operand term) :
    OperandOccurrence (presentation := source.costIGSLT.presentation.presentation)
      (costBaseSchemaPattern operand) (costBaseSchemaPattern term) := by
  cases occurs with
  | itself => exact .itself
  | summand choice others isChoice =>
      have mapped : costBaseSchemaPattern (.apply choice.1.label [.collection .hashBag [operand] (some others)]) =
          .apply (source.costBaseDeclaredConstructor choice).1.label
            [.collection .hashBag [costBaseSchemaPattern operand] (some (costSourceSchemaName others))] := by
        simp [costBaseSchemaPattern, costBaseDeclaredConstructor, costBaseConstructor_def,
          costBaseLanguageDefSymbolMap, mapPattern, mapPatternSchemaNames, mapPatternListSchemaNames_eq_map,
          mapPatternList]
      rw [mapped]
      exact .summand _ _ (IsChoice.costBase source isChoice)

/-- The ordered source interaction core transports without changing binary
versus collection contact shape. -/
private theorem CutSourceShape.costBase
    (source : WrappableIGSLT) {program environment core : Pattern}
    (shape : CutSourceShape source.cut.coreContact program environment core) :
    CutSourceShape source.costBaseCoreContact
      (costBaseSchemaPattern program) (costBaseSchemaPattern environment)
      (costBaseSchemaPattern core) := by
  cases shape with
  | @binary programTerm environmentTerm programOccurs environmentOccurs binaryContact =>
      simpa [costBaseCoreContact, costBaseDeclaredConstructor,
        costBaseConstructor_def, costBaseSchemaPattern,
        costBaseLanguageDefSymbolMap, mapPattern, mapPatternSchemaNames,
        mapPatternListSchemaNames_eq_map] using
        (CutSourceShape.binary
          (contact := source.costBaseCoreContact)
          (program := costBaseSchemaPattern program)
          (environment := costBaseSchemaPattern environment)
          (OperandOccurrence.costBase source programOccurs)
          (OperandOccurrence.costBase source environmentOccurs)
          binaryContact)
  | @collection collectionType programTerm environmentTerm context rest programOccurs environmentOccurs
      collectionContact =>
      simpa [costBaseCoreContact, costBaseSchemaPattern,
        costBaseLanguageDefSymbolMap, mapPattern, mapPatternSchemaNames,
        mapPatternListSchemaNames_eq_map, List.map_map] using
        (CutSourceShape.collection
          (contact := source.costBaseCoreContact)
          (program := costBaseSchemaPattern program)
          (environment := costBaseSchemaPattern environment)
          (mapPatternListSchemaNames costSourceSchemaName
            (context.map (mapPattern costBaseLanguageDefSymbolMap)))
          (rest.map costSourceSchemaName)
          (OperandOccurrence.costBase source programOccurs)
          (OperandOccurrence.costBase source environmentOccurs)
          collectionContact)

theorem costBaseCoreShape (source : WrappableIGSLT) :
    CutSourceShape source.costBaseCoreContact
      source.costProgramOperand.schemaTerm
      source.costEnvironmentOperand.schemaTerm
      source.costBaseInteractionCore := by
  simpa [costProgramOperand, costEnvironmentOperand,
    costBaseInteractionCore, costBaseSchemaPattern] using
    (CutSourceShape.costBase source source.cut.sourceShape.coreShape)

/-- The source cut's envelope remains a constructor-derived context in the
complete generated Cost signature.  Schema alpha-renaming changes local names
but neither constructor positions nor sorts. -/
theorem costBaseSourceEnvelopeInSignature (source : WrappableIGSLT) :
    SignatureContext source.costWholeLanguage
      (costBaseSortName source.cut.coreContact.sort.1.name)
      (costBaseSortName source.theory.presentation.interactingSort.1.name)
      source.costBaseSourceEnvelope := by
  apply SignatureContext.mapSchemaNames costSourceSchemaName
  apply SignatureContext.mono (sourceLanguage :=
    source.continuationRetyping.generatedLanguage)
  · intro rule membership
    change rule ∈ source.costCoreLanguage.terms
    exact List.mem_append_left _ membership
  · exact source.sourceEnvelopeRetypable

/-- The signing and funding apparatus is itself generated by two ordinary
constructor slots: first the signed-body slot, then the left operand of the
wrapped contact. -/
theorem costFundingEnvelopeInSignature (source : WrappableIGSLT) :
    SignatureContext source.costWholeLanguage
      (costBaseSortName source.theory.presentation.interactingSort.1.name)
      costWrappedSortName source.costFundingEnvelope := by
  apply SignatureContext.simpleArg
      (source := costBaseSortName
        source.theory.presentation.interactingSort.1.name)
      (parameter := costWrappedSortName)
      (rule := costContactConstructor)
      (parameterName := "left")
      (beforeParams := [])
      (afterParams :=
        [.simple "right" (.base costWrappedSortName)])
      (before := [])
      (after := [.apply costFundingConstructorName
        [.apply costTokenStackConsConstructorName
          [.fvar source.costSignatureVariable,
            .fvar source.costStackTailVariable]]])
  · change costContactConstructor ∈ source.costCoreLanguage.terms
    apply List.mem_append_right
    simp [costCoreConstructors]
  · rfl
  · rfl
  · rfl
  · apply SignatureContext.simpleArg
        (source := costBaseSortName
          source.theory.presentation.interactingSort.1.name)
        (parameter := costBaseSortName
          source.theory.presentation.interactingSort.1.name)
        (rule := costSignedConstructor
          source.theory.presentation.interactingSort.1.name)
        (parameterName := "body")
        (beforeParams := [])
        (afterParams :=
          [.simple "signature" (.base costSignatureSortName)])
        (before := [])
        (after := [.fvar source.costSignatureVariable])
    · change costSignedConstructor
          source.theory.presentation.interactingSort.1.name ∈
        source.costCoreLanguage.terms
      apply List.mem_append_right
      simp [costCoreConstructors]
    · rfl
    · rfl
    · rfl
    · exact SignatureContext.hole _

/-- The complete whole-redex envelope is a signature-derived context from the
transported interaction core to the generated wrapped carrier. -/
theorem costWholeRedexEnvelopeInSignature (source : WrappableIGSLT) :
    SignatureContext source.costWholeLanguage
      (costBaseSortName source.cut.coreContact.sort.1.name)
      costWrappedSortName source.costWholeRedexEnvelope := by
  exact SignatureContext.comp source.costFundingEnvelopeInSignature
    source.costBaseSourceEnvelopeInSignature

/-- Base transport is injective on authored constructors.  Validation makes
source labels unique, and the reserved Cost base prefix is injective. -/
theorem costBaseDeclaredConstructor_injective (source : WrappableIGSLT) :
    Function.Injective source.costBaseDeclaredConstructor := by
  intro left right equality
  apply ContinuationRetypingPlan.authoredConstructorLabel_injective
    source.theory.presentation.presentation
  apply costBaseConstructorName_injective
  simpa [costBaseDeclaredConstructor, costBaseConstructor_def] using
    congrArg
      (fun constructor : DeclaredConstructor source.costWholePresentation =>
        constructor.1.label) equality

/-- The generated rule retains the transported ordered interaction core below
its explicit signing/funding envelope. -/
def costWholeCutSource (source : WrappableIGSLT) :
    EnvelopedCutSource source.costBaseCoreContact
      source.costProgramOperand.schemaTerm
      source.costEnvironmentOperand.schemaTerm
      source.costWholeRedexSource where
  core := source.costBaseInteractionCore
  coreShape := source.costBaseCoreShape
  envelope := source.costWholeRedexEnvelope
  fillsSource := source.costWholeRedexSource_eq_fill.symm

/-- A declaration from the continuation signature cannot be confused with
the administrative contact constructor.  The proof uses the two disjoint
generated constructor namespaces, not a string scan over equation text. -/
theorem generatedTerm_label_ne_costContact (source : WrappableIGSLT)
    (rule : GrammarRule)
    (membership :
      rule ∈ source.continuationRetyping.generatedLanguage.terms) :
    rule.label ≠ costContactConstructorName := by
  change rule ∈
    source.theory.presentation.presentation.language.terms.map
      (costBaseConstructor source.cut) ++
    source.continuationRetyping.wrappedConstructors.map (fun constructor =>
      costWrappedConstructor (theory := source.theory) constructor.1) at membership
  simp only [List.mem_append, List.mem_map] at membership
  rcases membership with
    ⟨authored, _authoredMembership, rfl⟩ |
      ⟨wrapped, _wrappedMembership, rfl⟩
  · exact costBaseConstructorName_ne_apparatus authored.label "contact"
  · exact costWrappedConstructorName_ne_apparatus
      wrapped.1.label "contact"

/-- A pattern sorted in the declaration-derived continuation signature has
no reference to the later administrative contact constructor. -/
theorem generatedPattern_contactConstructor_absent (source : WrappableIGSLT)
    {free : FreeTypeContext} {bound : List TypeExpr}
    {pattern : Pattern} {type : TypeExpr}
    (typed : HasType source.continuationRetyping.generatedLanguage
      free bound pattern type) (arity : Nat) :
    (costContactConstructorName, arity) ∉ pattern.constructorRefs := by
  intro referenceMembership
  rcases typed.constructorReferencesDeclared
      (costContactConstructorName, arity) referenceMembership with
    ⟨rule, ruleMembership, labelEquality, _arityEquality⟩
  exact source.generatedTerm_label_ne_costContact rule ruleMembership
    labelEquality

/-- The transported static equation theory is genuinely free of the new
contact constructor on both subjects.  Equations are retained exactly; their
prior sorting in the generated continuation signature supplies the exclusion
witness required by structural subject matching. -/
theorem costStaticEquation_contactFree (source : WrappableIGSLT)
    (equation : Equation) (membership : equation ∈ source.costStaticEquations) :
    (costContactConstructorName, costContactConstructor.params.length) ∉
        equation.left.constructorRefs ∧
      (costContactConstructorName, costContactConstructor.params.length) ∉
        equation.right.constructorRefs := by
  simp only [costStaticEquations_def, List.mem_append, List.mem_map] at membership
  rcases membership with
    ⟨sourceEquation, sourceMembership, rfl⟩ |
      ⟨sourceEquation, sourceMembership, rfl⟩
  · rcases (source.equationsRetypable sourceEquation sourceMembership).baseWellSorted with
      ⟨type, leftTyped, rightTyped⟩
    constructor
    · simpa [costBaseEquationDecl, mapEquationSchemaNames] using
        source.generatedPattern_contactConstructor_absent leftTyped
          costContactConstructor.params.length
    · simpa [costBaseEquationDecl, mapEquationSchemaNames] using
        source.generatedPattern_contactConstructor_absent rightTyped
          costContactConstructor.params.length
  · rcases (source.equationsRetypable sourceEquation sourceMembership).wrappedWellSorted with
      ⟨type, leftTyped, rightTyped⟩
    constructor
    · simpa [costWrappedEquationDecl, mapEquationSchemaNames] using
        source.generatedPattern_contactConstructor_absent leftTyped
          costContactConstructor.params.length
    · simpa [costWrappedEquationDecl, mapEquationSchemaNames] using
        source.generatedPattern_contactConstructor_absent rightTyped
          costContactConstructor.params.length

/-- The exact funded interaction closes back into the ordered cut interface.
The selected rewrite remains the singleton rewrite of the generated validated
`LanguageDef.Source`; no contraction callback is introduced. -/
def costInteractionCut (source : WrappableIGSLT) :
    InteractionCutPresentation source.costIGSLT where
  program := source.costProgramOperand
  environment := source.costEnvironmentOperand
  coreContact := source.costBaseCoreContact
  programPlacement := by
    cases source.cut.programPlacement with
    | introduced kind different =>
        apply InteractionOperandPlacement.introduced
        · simp only [costProgramOperand]
          rw [costBaseOperand_kind]
          exact kind
        · intro equality
          simp only [costProgramOperand, costBaseCoreContact] at equality
          rw [costBaseOperand_constructor] at equality
          apply different
          apply source.costBaseDeclaredConstructor_injective
          change source.costBaseDeclaredConstructor
              source.cut.program.constructor =
            source.costBaseDeclaredConstructor
              source.cut.coreContact.constructor at equality
          exact equality
    | direct kind binary ownedByContact atSide =>
        apply InteractionOperandPlacement.direct
        · simp only [costProgramOperand]
          rw [costBaseOperand_kind]
          exact kind
        · exact binary
        · simp only [costProgramOperand, costBaseCoreContact]
          rw [costBaseOperand_constructor]
          exact congrArg source.costBaseDeclaredConstructor ownedByContact
        · simp only [costProgramOperand]
          rw [costBaseOperand_continuation_index]
          exact atSide
  environmentPlacement := by
    cases source.cut.environmentPlacement with
    | introduced kind different =>
        apply InteractionOperandPlacement.introduced
        · simp only [costEnvironmentOperand]
          rw [costBaseOperand_kind]
          exact kind
        · intro equality
          simp only [costEnvironmentOperand, costBaseCoreContact] at equality
          rw [costBaseOperand_constructor] at equality
          apply different
          apply source.costBaseDeclaredConstructor_injective
          change source.costBaseDeclaredConstructor
              source.cut.environment.constructor =
            source.costBaseDeclaredConstructor
              source.cut.coreContact.constructor at equality
          exact equality
    | direct kind binary ownedByContact atSide =>
        apply InteractionOperandPlacement.direct
        · simp only [costEnvironmentOperand]
          rw [costBaseOperand_kind]
          exact kind
        · exact binary
        · simp only [costEnvironmentOperand, costBaseCoreContact]
          rw [costBaseOperand_constructor]
          exact congrArg source.costBaseDeclaredConstructor ownedByContact
        · simp only [costEnvironmentOperand]
          rw [costBaseOperand_continuation_index]
          exact atSide
  sourceShape := source.costWholeCutSource
  sourceEnvelopeInSignature := source.costWholeRedexEnvelopeInSignature
  interactionPremisesEmpty := rfl
  residual := .constructor source.costWholeContactConstructor (by
    change RepresentedBy costContactConstructor source.costWholeRedexTarget
    rw [costWholeRedexTarget_funding_tail]
    exact ⟨by simp [UsesBareCollection, costContactConstructor], rfl,
      by simp [costContactConstructor]⟩)
  subjectsAgree := .structural rfl (by
    intro equation membership
    exact source.costStaticEquation_contactFree equation membership)

@[simp]
theorem costInteractionCut_program_constructor (source : WrappableIGSLT) :
    source.costInteractionCut.program.constructor =
      source.costBaseDeclaredConstructor source.cut.program.constructor := by
  simp [costInteractionCut, costProgramOperand]

@[simp]
theorem costInteractionCut_environment_constructor (source : WrappableIGSLT) :
    source.costInteractionCut.environment.constructor =
      source.costBaseDeclaredConstructor source.cut.environment.constructor := by
  simp [costInteractionCut, costEnvironmentOperand]

@[simp]
theorem costInteractionCut_program_continuation_index (source : WrappableIGSLT) :
    source.costInteractionCut.program.continuation.index =
      source.cut.program.continuation.index := by
  simp [costInteractionCut, costProgramOperand]

@[simp]
theorem costInteractionCut_environment_continuation_index (source : WrappableIGSLT) :
    source.costInteractionCut.environment.continuation.index =
      source.cut.environment.continuation.index := by
  simp [costInteractionCut, costEnvironmentOperand]

@[simp]
theorem costInteractionCut_program_continuationVariable_name
    (source : WrappableIGSLT) :
    source.costInteractionCut.program.continuationVariable.name =
      costSourceSchemaName source.cut.program.continuationVariable.name := by
  simp [costInteractionCut, costProgramOperand]

@[simp]
theorem costInteractionCut_environment_continuationVariable_name
    (source : WrappableIGSLT) :
    source.costInteractionCut.environment.continuationVariable.name =
      costSourceSchemaName source.cut.environment.continuationVariable.name := by
  simp [costInteractionCut, costEnvironmentOperand]

theorem costBaseConstructor_eq_program_iff (source : WrappableIGSLT)
    (rule : GrammarRule)
    (membership : rule ∈ source.theory.presentation.presentation.language.terms) :
    costBaseConstructor source.cut rule =
        source.costInteractionCut.program.constructor.1 ↔
      rule = source.cut.program.constructor.1 := by
  constructor
  · intro equality
    rw [costInteractionCut_program_constructor] at equality
    change costBaseConstructor source.cut rule =
      costBaseConstructor source.cut source.cut.program.constructor.1
        at equality
    have mappedEquality :
        source.costBaseDeclaredConstructor ⟨rule, membership⟩ =
          source.costBaseDeclaredConstructor source.cut.program.constructor := by
      exact Subtype.ext equality
    exact congrArg Subtype.val
      (source.costBaseDeclaredConstructor_injective mappedEquality)
  · intro equality
    subst rule
    rw [costInteractionCut_program_constructor]
    rfl

theorem costBaseConstructor_eq_environment_iff (source : WrappableIGSLT)
    (rule : GrammarRule)
    (membership : rule ∈ source.theory.presentation.presentation.language.terms) :
    costBaseConstructor source.cut rule =
        source.costInteractionCut.environment.constructor.1 ↔
      rule = source.cut.environment.constructor.1 := by
  constructor
  · intro equality
    rw [costInteractionCut_environment_constructor] at equality
    change costBaseConstructor source.cut rule =
      costBaseConstructor source.cut source.cut.environment.constructor.1
        at equality
    have mappedEquality :
        source.costBaseDeclaredConstructor ⟨rule, membership⟩ =
          source.costBaseDeclaredConstructor
            source.cut.environment.constructor := by
      exact Subtype.ext equality
    exact congrArg Subtype.val
      (source.costBaseDeclaredConstructor_injective mappedEquality)
  · intro equality
    subst rule
    rw [costInteractionCut_environment_constructor]
    rfl

/-- Base transport preserves exactly which constructor positions are the two
selected continuations of the retained ordered cut. -/
theorem isSelectedContinuation_costBase (source : WrappableIGSLT)
    (rule : GrammarRule)
    (membership : rule ∈ source.theory.presentation.presentation.language.terms)
    (index : Nat) :
    isSelectedContinuation source.costInteractionCut
        (costBaseConstructor source.cut rule) index =
      isSelectedContinuation source.cut rule index := by
  apply Bool.eq_iff_iff.mpr
  simp only [isSelectedContinuation, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq]
  rw [costBaseConstructor_eq_program_iff source rule membership,
    costBaseConstructor_eq_environment_iff source rule membership,
    costInteractionCut_program_continuation_index,
    costInteractionCut_environment_continuation_index]

theorem costContactConstructor_not_selected (source : WrappableIGSLT)
    (index : Nat) :
    isSelectedContinuation source.costInteractionCut costContactConstructor
      index = false := by
  have notProgram : costContactConstructor ≠
      source.costInteractionCut.program.constructor.1 := by
    rw [costInteractionCut_program_constructor]
    intro equality
    have labelEquality := congrArg GrammarRule.label equality
    exact costBaseConstructorName_ne_apparatus
      source.cut.program.constructor.1.label "contact" labelEquality.symm
  have notEnvironment : costContactConstructor ≠
      source.costInteractionCut.environment.constructor.1 := by
    rw [costInteractionCut_environment_constructor]
    intro equality
    have labelEquality := congrArg GrammarRule.label equality
    exact costBaseConstructorName_ne_apparatus
      source.cut.environment.constructor.1.label "contact" labelEquality.symm
  apply Bool.eq_false_iff.mpr
  intro selected
  simp only [isSelectedContinuation, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at selected
  rcases selected with selected | selected
  · exact notProgram selected.1
  · exact notEnvironment selected.1

theorem costSignedConstructor_not_selected (source : WrappableIGSLT)
    (index : Nat) :
    isSelectedContinuation source.costInteractionCut
        (costSignedConstructor
          source.theory.presentation.interactingSort.1.name) index = false := by
  have notProgram :
      costSignedConstructor
          source.theory.presentation.interactingSort.1.name ≠
        source.costInteractionCut.program.constructor.1 := by
    rw [costInteractionCut_program_constructor]
    intro equality
    have labelEquality := congrArg GrammarRule.label equality
    exact costBaseConstructorName_ne_apparatus
      source.cut.program.constructor.1.label "signed" labelEquality.symm
  have notEnvironment :
      costSignedConstructor
          source.theory.presentation.interactingSort.1.name ≠
        source.costInteractionCut.environment.constructor.1 := by
    rw [costInteractionCut_environment_constructor]
    intro equality
    have labelEquality := congrArg GrammarRule.label equality
    exact costBaseConstructorName_ne_apparatus
      source.cut.environment.constructor.1.label "signed" labelEquality.symm
  apply Bool.eq_false_iff.mpr
  intro selected
  simp only [isSelectedContinuation, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at selected
  rcases selected with selected | selected
  · exact notProgram selected.1
  · exact notEnvironment selected.1

/-- The source cut's stable envelope transports into the base fiber of the
generated cut, with schema variables alpha-renamed into the reserved Cost
namespace. -/
theorem costBaseSourceEnvelopeStable (source : WrappableIGSLT) :
    ContinuationStableContext source.costInteractionCut
      (costBaseSortName source.cut.coreContact.sort.1.name)
      (costBaseSortName source.theory.presentation.interactingSort.1.name)
      source.costBaseSourceEnvelope := by
  apply ContinuationStableContext.mapSchemaNames costSourceSchemaName
  refine ContinuationStableContext.mapCostBase
      (sourceCut := source.cut) source.costInteractionCut ?_ ?_
        source.sourceEnvelopeStable
  · intro rule membership
    change costBaseConstructor source.cut rule ∈ source.costWholeLanguage.terms
    rw [costWholeLanguage_terms]
    apply List.mem_append_left
    exact source.continuationRetyping.costBaseConstructor_mem_generated
      rule membership
  · exact source.isSelectedContinuation_costBase

/-- The generated signing/contact envelope stays outside the two retained
source-continuation slots. -/
theorem costFundingEnvelopeStable (source : WrappableIGSLT) :
    ContinuationStableContext source.costInteractionCut
      (costBaseSortName source.theory.presentation.interactingSort.1.name)
      costWrappedSortName source.costFundingEnvelope := by
  apply ContinuationStableContext.simpleArg
      (rule := costContactConstructor)
      (parameterName := "left")
      (beforeParams := [])
      (afterParams :=
        [.simple "right" (.base costWrappedSortName)])
      (before := [])
      (after := [.apply costFundingConstructorName
        [.apply costTokenStackConsConstructorName
          [.fvar source.costSignatureVariable,
            .fvar source.costStackTailVariable]]])
  · change costContactConstructor ∈ source.costCoreLanguage.terms
    apply List.mem_append_right
    simp [costCoreConstructors]
  · rfl
  · rfl
  · rfl
  · exact source.costContactConstructor_not_selected 0
  · apply ContinuationStableContext.simpleArg
        (rule := costSignedConstructor
          source.theory.presentation.interactingSort.1.name)
        (parameterName := "body")
        (beforeParams := [])
        (afterParams :=
          [.simple "signature" (.base costSignatureSortName)])
        (before := [])
        (after := [.fvar source.costSignatureVariable])
    · change costSignedConstructor
          source.theory.presentation.interactingSort.1.name ∈
        source.costCoreLanguage.terms
      apply List.mem_append_right
      simp [costCoreConstructors]
    · rfl
    · rfl
    · rfl
    · exact source.costSignedConstructor_not_selected 0
    · exact ContinuationStableContext.hole _

/-- The complete generated redex envelope is stable under another Cost
application: the original stable envelope is retained below two generated
apparatus frames, and all three parts avoid the selected continuations. -/
theorem costWholeRedexEnvelopeStable (source : WrappableIGSLT) :
    ContinuationStableContext source.costInteractionCut
      (costBaseSortName source.cut.coreContact.sort.1.name)
      costWrappedSortName source.costWholeRedexEnvelope := by
  exact ContinuationStableContext.comp source.costFundingEnvelopeStable
    source.costBaseSourceEnvelopeStable

/-! ## Closure data for another Cost application -/

@[simp]
theorem costProgramOperand_category (source : WrappableIGSLT) :
    source.costProgramOperand.constructor.1.category =
      costBaseSortName source.cut.program.constructor.1.category := by
  rw [costProgramOperand, costBaseOperand_constructor]
  rfl

@[simp]
theorem costEnvironmentOperand_category (source : WrappableIGSLT) :
    source.costEnvironmentOperand.constructor.1.category =
      costBaseSortName source.cut.environment.constructor.1.category := by
  rw [costEnvironmentOperand, costBaseOperand_constructor]
  rfl

/-- The generated interaction has the canonical hereditary continuation plan:
every constructor except the retained program and environment introductions
receives a wrapped copy at the next Cost layer. -/
theorem costContinuationRetyping (source : WrappableIGSLT) :
    ContinuationRetypingPlan source.costInteractionCut where
  residualCovered := by
    change (show DeclaredConstructor
        source.costIGSLT.presentation.presentation from
      source.costWholeContactConstructor) ∈
        continuationConstructors source.costInteractionCut
    rw [ContinuationRetypingPlan.mem_continuationConstructors_iff]
    constructor
    · intro equality
      have valueEquality := congrArg Subtype.val equality
      have labelEquality := congrArg GrammarRule.label valueEquality
      rw [costInteractionCut_program_constructor] at labelEquality
      apply costBaseConstructorName_ne_apparatus
        source.cut.program.constructor.1.label "contact"
      simpa [costBaseDeclaredConstructor, costBaseConstructor_def,
        costWholeContactConstructor, costContactConstructor,
        costContactConstructorName] using labelEquality.symm
    · intro equality
      have valueEquality := congrArg Subtype.val equality
      have labelEquality := congrArg GrammarRule.label valueEquality
      rw [costInteractionCut_environment_constructor] at labelEquality
      apply costBaseConstructorName_ne_apparatus
        source.cut.environment.constructor.1.label "contact"
      simpa [costBaseDeclaredConstructor, costBaseConstructor_def,
        costWholeContactConstructor, costContactConstructor,
        costContactConstructorName] using labelEquality.symm

end WrappableIGSLT

end Mettapedia.GSLT.LanguageDef
