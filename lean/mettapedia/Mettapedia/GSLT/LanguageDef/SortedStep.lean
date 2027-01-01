module

public import Mettapedia.GSLT.LanguageDef.SortedEquationInstance
public import Mettapedia.GSLT.LanguageDef.RestAwareChecker
public import Mettapedia.GSLT.LanguageDef.ContextSupport
public import Mettapedia.GSLT.LanguageDef.ClosedSchemaInstantiation
public import Mettapedia.GSLT.LanguageDef.Continued.ContinuationDecorationBinding
public import Mettapedia.OSLF.MeTTaIL.GeneralPremiseSchemaInstantiationObjects
public import Mettapedia.OSLF.MeTTaIL.GeneralPremiseCanonicalProjection
public import Mettapedia.OSLF.MeTTaIL.BindingAgreement

/-!
# Sorted rewriting: rule instances that respect the rule's own typing

The executable reference step (`ContextualStep.Step`) matches a rule's left side
with the raw matcher and builds the result with the scope-correct applier
`applyBindingsForRule`.  Nothing in it reads the rule's type context, so a rule
fires with values of any sort, and a rule whose rest is declared as a bag but
spliced into a vector rewrites an object term into a pattern with an open tail.

The sorted step beside it (`SortedStepAt`) is the same derivation with one more
premise at the rule case: the final bindings respect the rule's type context
(`EquationSemantics.SortedBindings`), read in the binder scope of each variable
and the ambient context of the instance.  The variables of an instance are the
declared ones less the parameters of universal premises and the variables only
quantified bodies bind (`instanceContext`): a universal premise passes its
bindings on, so those take their values inside their premise, once per element.
It is contained in the raw step (`step_of_sortedStep`).

**Second-order reading.**  A variable matched under binders of the left side
is matched to an open body.  The scope-correct applier keeps the outermost binders of its
capture path aligned with the outermost binders of each use and lifts the value
across the binders the right side adds.  A typing of the rule
(`RuleTyping`) therefore gives every variable a binder scope, and types the
right side in the metavariable context that convention induces
(`ruleUseContext`): a use of a captured variable sits under binders that extend
its scope, the scope having the capture depth; a variable the left side does not
capture (a premise output) is used exactly at its scope.

**Preservation.**  The target of a sorted step at an ambient binder context and
a type is an object term of that type in that context
(`sortedStepAt_preserves`).  No hypothesis on the base premise evaluator is
needed: premise outputs, relation-query rows included, reach the target only
through the final bindings, and those are checked.  A step's type is its index;
it is the type of the source where constructor labels decide sorts
(`sortedStepAt_preserves_source_type`).

**Rests.**  A collection rest is a splice, so a rest of the right side must be
bound to a collection value (`RestsSpliced`).  The matcher binds each rest it captures to a collection value;
a premise answer or, in an open context, a free atom of collection type need
not.

**Equations and the sorted theory.**  A sorted equation instance at a typed
place is the sorted firing of one orientation of its equation read as a rule,
by the same applier and typing, so it produces an object term of the place in
either direction (`sortedEquationInstance_produces`); a typed step keeps the carrier of its
place in both directions (`sortedEquationContextStep_carrier_iff`).  The
carrier of the sorted theory is the object terms of one type under one binder
context (`ObjectTerm`); its equations are the typed steps between carrier terms
(`objectEquations`), which lose no path of the disciplined theory at that place
(`objectEquations_iff`); its rewrites are the sorted step modulo those equations
(`objectGSLT`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SortedRewriting

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Substitution
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (bindParameter)
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule matchPatternForRule_eq_syntactic)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule applyBindingsForRule_eq_syntactic)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics (SortedBindings BinderScope)
open Mettapedia.OSLF.MeTTaIL.GeneralPremise (objectList_iff instantiateBVarAt_canonical
  instantiateBVarAt_objects)

/-! ## Typings of premises

A rule's premises are typed beside its sides, in the same binder scope, over
the declared variables less the quantified parameters (`premiseContext`), which
hold the variables of the instances and those local to quantified bodies.  A
step premise's source is instantiated by the plain applier,
which never lifts a value across binders: a variable of the source is used
exactly in its scope, which is the capture context.  The target is matched
against the inner step's result, as a left side is matched against a redex.
A relation query is matched against rows at the declared argument types of its
relation, outside every binder.  A freshness premise is a test.  A universal
premise quantifies over a variable declared at a collection type: its body is
typed with the parameter at the element type, in the collection's scope, and
what the body binds stays inside it, once per element. -/

/-- The declared argument types of a relation at an arity: those of its one
signature of that name and arity, and none when the relation is undeclared or
ambiguous there. -/
def relationArgTypes? (signatures : List LogicRelationDecl) (relation : String) (arity : Nat) :
    Option (List TypeExpr) :=
  match signatures.filter fun signature =>
      signature.name == relation && signature.argTypes.length == arity with
  | [signature] => some signature.argTypes
  | _ => none

/-- **A typing of a step premise** `source ~> target` at the binders `bound`
above both endpoints and at one type. -/
structure StepPremiseTyping (language : LanguageDef.Source) (scope : BinderScope)
    (typeContext : List (String × TypeExpr)) (bound : List TypeExpr) (type : TypeExpr)
    (source target : Pattern) : Prop where
  sourceTyped : ScopedHasType language (captureContext scope typeContext) bound source type
  sourceCanonical : source.hasCanonicalBinderMetadata = true
  targetTyped : ScopedHasType language (captureContext scope typeContext) bound target type

/-- **A typing of one premise** of a rule with type context `typeContext` and
binder scope `scope`, against the relation signatures `signatures`; a step
premise is typed at the binders `bound` above its endpoints, which the other
premises do not read. An explicit scoped step premise is typed at its declared
result sort. The root-only sorted judgment below runs it when its local binder
list is empty.  A universal premise over a
collection declared at `.collection kind elementType` types its body with the
parameter declared at `elementType`, its scope that of the collection. -/
inductive PremiseTyping (language : LanguageDef.Source) (signatures : List LogicRelationDecl)
    (scope : BinderScope) :
    List (String × TypeExpr) → List TypeExpr → Premise → Prop where
  | congruence {typeContext : List (String × TypeExpr)} {bound : List TypeExpr}
      {source target : Pattern} {type : TypeExpr} :
      StepPremiseTyping language scope typeContext bound type source target →
      PremiseTyping language signatures scope typeContext bound (.congruence source target)
  | scopedStep {typeContext : List (String × TypeExpr)} {bound : List TypeExpr}
      {step : ScopedStepPremise} :
      StepPremiseTyping language scope typeContext bound step.resultType step.source step.target →
      PremiseTyping language signatures scope typeContext bound (.scopedStep step)
  | relationQuery {typeContext : List (String × TypeExpr)} {bound : List TypeExpr}
      {relation : String} {arguments : List Pattern} {argTypes : List TypeExpr} :
      relationArgTypes? signatures relation arguments.length = some argTypes →
      List.Forall₂ (ScopedHasType language (captureContext scope typeContext) []) arguments
        argTypes →
      PremiseTyping language signatures scope typeContext bound
        (.relationQuery relation arguments)
  | freshness {typeContext : List (String × TypeExpr)} {bound : List TypeExpr}
      {condition : FreshnessCondition} :
      PremiseTyping language signatures scope typeContext bound (.freshness condition)
  | forAll {typeContext : List (String × TypeExpr)} {bound : List TypeExpr}
      {collection parameter : String} {body : Premise} {kind : CollType}
      {elementType : TypeExpr} :
      FreeTypeContext.ofList typeContext collection = some (.collection kind elementType) →
      scope parameter = scope collection →
      PremiseTyping language signatures scope ((parameter, elementType) :: typeContext) bound
        body →
      PremiseTyping language signatures scope typeContext bound
        (.forAll collection parameter body)


/-! ## Contexts in which collection values splice

A rest is spliced when its value is a collection value.  An object term of a
collection type is one unless it is a variable of that type, a free atom or a
binder; in a context with no variable of a collection type it is one. -/

/-- A collection type. -/
def isCollectionType : TypeExpr → Bool
  | .collection _ _ => true
  | _ => false

/-- **No variable of a collection type**: neither a free atom nor a binder of
the context has a collection type. -/
def CollectionFree (free : FreeTypeContext) (bound : List TypeExpr) : Prop :=
  (∀ name type, free name = some type → isCollectionType type = false) ∧
    ∀ type ∈ bound, isCollectionType type = false

/-- In the context, every object term of a collection type is a collection
value. -/
def SplicesIn (language : LanguageDef.Source) (free : FreeTypeContext) (bound : List TypeExpr) :
    Prop :=
  ∀ {kind : CollType} {elementType : TypeExpr} {value : Pattern},
    OpenPatternWellSorted language free bound (.collection kind elementType) value →
      ∃ elements, value = .collection kind elements none

/-- **Without variables of a collection type, collection values splice.** -/
theorem splicesIn_of_collectionFree {language : LanguageDef.Source} {free : FreeTypeContext}
    {bound : List TypeExpr} (closed : CollectionFree free bound) :
    SplicesIn language free bound := by
  intro kind elementType value carrier
  obtain ⟨typed, _, object, _⟩ := carrier
  cases typed with
  | bvar lookup =>
      have notCollection := closed.2 _ (List.mem_of_getElem? lookup)
      simp [isCollectionType] at notCollection
  | fvar lookup =>
      have notCollection := closed.1 _ _ lookup
      simp [isCollectionType] at notCollection
  | @collection _ _ elements rest _ _ =>
      cases rest with
      | none => exact ⟨elements, rfl⟩
      | some _ => simp [isObjectPattern] at object
  | subst => simp [isObjectPattern] at object

theorem collectionFree_append {free : FreeTypeContext} {binders bound : List TypeExpr}
    (binderTypes : ∀ type ∈ binders, isCollectionType type = false)
    (closed : CollectionFree free bound) : CollectionFree free (binders ++ bound) :=
  ⟨closed.1, fun type member =>
    (List.mem_append.mp member).elim (binderTypes type) (closed.2 type)⟩

/-- The contexts over `free` with no variable of a collection type. -/
def collectionFreeContexts (free : FreeTypeContext) : Set (List TypeExpr) :=
  {bound | CollectionFree free bound}

/-- A context of free atoms none of which has a collection type. -/
theorem collectionFree_ofList {atoms : List (String × TypeExpr)}
    (closed : atoms.all (fun atom => !isCollectionType atom.2) = true) :
    CollectionFree (FreeTypeContext.ofList atoms) [] :=
  ⟨fun _ _ lookup => by
      simpa using List.all_eq_true.mp closed _ (mem_of_ofList_eq_some lookup),
    fun _ member => by cases member⟩

/-- The closed context has no variable at all. -/
theorem nil_mem_collectionFreeContexts_empty :
    [] ∈ collectionFreeContexts FreeTypeContext.empty :=
  ⟨fun _ _ lookup => by simp [FreeTypeContext.empty] at lookup, fun _ member => by cases member⟩

/-- Binders of no collection type keep a context collection-free. -/
theorem collectionFreeContexts_append {free : FreeTypeContext} {binders : List TypeExpr}
    (binderTypes : ∀ type ∈ binders, isCollectionType type = false) :
    ∀ ambient ∈ collectionFreeContexts free, binders ++ ambient ∈ collectionFreeContexts free :=
  fun _ closed => collectionFree_append binderTypes closed

/-- Collection values splice under binders of no collection type over a
collection-free context. -/
theorem collectionFreeContexts_splices {language : LanguageDef.Source} {free : FreeTypeContext}
    {binders : List TypeExpr} (binderTypes : ∀ type ∈ binders, isCollectionType type = false) :
    ∀ ambient ∈ collectionFreeContexts free, SplicesIn language free (binders ++ ambient) :=
  fun _ closed => splicesIn_of_collectionFree (collectionFree_append binderTypes closed)

/-- A variable captured under no binder splices over every collection-free
context. -/
theorem emptyScope_splices {language : LanguageDef.Source} {free : FreeTypeContext} (name : String) :
    ∀ ambient ∈ collectionFreeContexts free,
      SplicesIn language free (BinderScope.empty name ++ ambient) :=
  collectionFreeContexts_splices fun _ inside => by simp [BinderScope.empty] at inside

/-- Whether a pattern is headed by a constructor. -/
def constructorHeaded : Pattern → Bool
  | .apply _ _ => true
  | _ => false

theorem exists_apply_of_constructorHeaded {pattern : Pattern}
    (headed : constructorHeaded pattern = true) :
    ∃ label arguments, pattern = .apply label arguments := by
  cases pattern <;> simp_all [constructorHeaded]

/-- **A rest bound to a sorted value is spliced** when the rest is declared at a
collection type and its scope over the ambient context has no variable of a
collection type.  A variable bound as a whole value, not matched as a rest,
splices so. -/
theorem restsSpliced_of_collectionFree {language : LanguageDef.Source} {free : FreeTypeContext}
    {bound : List TypeExpr} {scope : BinderScope} {typeContext : List (String × TypeExpr)}
    {bindings : Bindings} {pattern : Pattern}
    (sorted : SortedBindings language free bound scope typeContext bindings)
    (declared : ∀ name ∈ restNames pattern, ∃ kind elementType,
      (name, .collection kind elementType) ∈ typeContext)
    (closed : ∀ name ∈ restNames pattern, CollectionFree free (scope name ++ bound)) :
    RestsSpliced pattern bindings := by
  intro name member
  obtain ⟨kind, elementType, declaredMember⟩ := declared name member
  obtain ⟨elements, literal⟩ := splicesIn_of_collectionFree (language := language)
    (closed name member) (sorted name _ declaredMember)
  exact ⟨kind, elements, literal⟩

/-! ## Instantiating a typed right side -/

section Instantiation

variable {language : LanguageDef.Source} {free : FreeTypeContext} {ambient : List TypeExpr}
  {lhs : Pattern} {scope : BinderScope} {typeContext : List (String × TypeExpr)}
  {bindings : Bindings}

private theorem carrier_of {bound : List TypeExpr} {type : TypeExpr} {pattern : Pattern}
    (typed : HasType language free bound pattern type)
    (canonical : pattern.hasCanonicalBinderMetadata = true)
    (object : isObjectPattern pattern = true) :
    OpenPatternWellSorted language free bound type pattern :=
  ⟨typed, canonical, object, typed.isWellScopedAt⟩

private theorem canonicalList_iff (patterns : List Pattern) :
    Pattern.hasCanonicalBinderMetadataList patterns = true ↔
      ∀ pattern ∈ patterns, pattern.hasCanonicalBinderMetadata = true := by
  induction patterns with
  | nil => simp [Pattern.hasCanonicalBinderMetadataList]
  | cons head tail ih => simp [Pattern.hasCanonicalBinderMetadataList, ih]

private theorem elements_append {bound : List TypeExpr} {elementType : TypeExpr} :
    ∀ {front back : List Pattern},
      ElementsHaveType language free bound front elementType →
      ElementsHaveType language free bound back elementType →
      ElementsHaveType language free bound (front ++ back) elementType
  | [], _, _, back => back
  | _ :: _, _, .cons head tail, back => .cons head (elements_append tail back)

/-- Lifting an object term across inserted binders keeps it in the carrier. -/
private theorem carrier_lift {inserted outer : List TypeExpr} {type : TypeExpr}
    {value : Pattern} (carrier : OpenPatternWellSorted language free outer type value) :
    OpenPatternWellSorted language free (inserted ++ outer) type
      (liftBVars 0 inserted.length value) := by
  have typed := carrier.1.liftBVars_insert (inner := []) (outer := outer) (inserted := inserted)
  simp only [List.nil_append, List.length_nil] at typed
  exact carrier_of typed
    (by simpa only [hasCanonicalBinderMetadata_liftBVars] using carrier.2.1)
    (by simpa only [isObjectPattern_liftBVars] using carrier.2.2.1)

/-- The same for the elements of a spliced collection. -/
private theorem elements_lift {inserted outer : List TypeExpr} {elementType : TypeExpr}
    {elements : List Pattern}
    (typed : ElementsHaveType language free outer elements elementType)
    (canonical : Pattern.hasCanonicalBinderMetadataList elements = true)
    (object : isObjectPatternList elements = true) :
    ElementsHaveType language free (inserted ++ outer)
        (elements.map (liftBVars 0 inserted.length)) elementType ∧
      Pattern.hasCanonicalBinderMetadataList
        (elements.map (liftBVars 0 inserted.length)) = true ∧
      isObjectPatternList (elements.map (liftBVars 0 inserted.length)) = true := by
  have lifted := typed.liftBVars_insert (inner := []) (outer := outer) (inserted := inserted)
  simp only [List.nil_append, List.length_nil] at lifted
  refine ⟨lifted, ?_, ?_⟩
  · rw [canonicalList_iff] at canonical ⊢
    intro pattern member
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    simpa only [hasCanonicalBinderMetadata_liftBVars] using canonical original originalMember
  · rw [objectList_iff] at object ⊢
    intro pattern member
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    simpa only [isObjectPattern_liftBVars] using object original originalMember

/-- The scope-correct applier keeps a parameter's binder representation. -/
private theorem representation_applyBindingsScoped (depth : Nat) :
    ∀ (parameter : TermParam) (pattern : Pattern),
      MatchesParameterRepresentation parameter pattern →
        MatchesParameterRepresentation parameter
          (applyBindingsScoped lhs bindings depth pattern)
  | .simple _ _, _, _ => trivial
  | .abstractionNamed binderName bodyName type, pattern, represented => by
      obtain ⟨_, body, rfl⟩ :=
        (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp represented
      simp [applyBindingsScoped, MatchesParameterRepresentation]
  | .multiAbstractionNamed binderNames bodyName type, pattern, represented => by
      obtain ⟨arity, _, body, rfl⟩ :=
        (matchesParameterRepresentation_multiAbstractionNamed_iff _ _ _ _).mp represented
      simp [applyBindingsScoped, MatchesParameterRepresentation]

/-- **One use of a variable.**  The applier's value for `name` at an occurrence
its scope permits is an object term of the declared type there. -/
private theorem placed_typed
    (sorted : SortedBindings language free ambient scope typeContext bindings)
    {bound : List TypeExpr} {name : String} {type : TypeExpr}
    (lookup : ruleUseContext lhs scope typeContext bound name = some type) :
    OpenPatternWellSorted language free (bound ++ ambient) type
      (applyBindingsScoped lhs bindings bound.length (.fvar name)) := by
  obtain ⟨use, member⟩ := ruleUseContext_eq_some lookup
  have value := sorted name type member
  rw [applyBindings] at value
  simp only [applyBindingsScoped]
  cases found : bindings.find? (fun entry => entry.1 == name) with
  | none =>
      simp only [found] at value
      have freeTyped : free name = some type := by
        cases value.1 with
        | fvar declared => exact declared
      exact carrier_of (.fvar freeTyped) rfl rfl
  | some entry =>
      obtain ⟨key, assigned⟩ := entry
      simp only [found] at value
      cases captured : captureDepth name 0 lhs with
      | none =>
          rw [scopedUse_uncaptured captured use]
          exact value
      | some depth =>
          obtain ⟨inserted, shape, shift⟩ := scopedUse_captured captured use
          simp only
          rw [shift, shape, List.append_assoc]
          exact carrier_lift value

/-- **One splice.**  A rest the scope permits, bound to a collection value, is
spliced as elements of the declared element type, and resolves. -/
private theorem splice_typed
    (sorted : SortedBindings language free ambient scope typeContext bindings)
    {bound : List TypeExpr} {name : String} {kind : CollType} {elementType : TypeExpr}
    (lookup : ruleUseContext lhs scope typeContext bound name =
      some (.collection kind elementType))
    (spliced : ∃ kind' elements,
      applyBindings bindings (.fvar name) = .collection kind' elements none) :
    (restSplice lhs bindings bound.length kind (some name)).2 = none ∧
      ElementsHaveType language free (bound ++ ambient)
        (restSplice lhs bindings bound.length kind (some name)).1 elementType ∧
      Pattern.hasCanonicalBinderMetadataList
        (restSplice lhs bindings bound.length kind (some name)).1 = true ∧
      isObjectPatternList (restSplice lhs bindings bound.length kind (some name)).1 = true := by
  obtain ⟨use, member⟩ := ruleUseContext_eq_some lookup
  obtain ⟨kind', elements, valueEq⟩ := spliced
  have value := sorted name _ member
  rw [valueEq] at value
  obtain ⟨typed, canonical, object, _⟩ := value
  have elementsTyped : ElementsHaveType language free (scope name ++ ambient) elements
      elementType ∧ kind' = kind := by
    cases typed with
    | collection elementsTyped => exact ⟨elementsTyped, rfl⟩
  obtain ⟨elementsTyped, rfl⟩ := elementsTyped
  simp only [Pattern.hasCanonicalBinderMetadata] at canonical
  simp only [isObjectPattern, Bool.and_eq_true] at object
  rw [applyBindings] at valueEq
  cases found : bindings.find? (fun entry => entry.1 == name) with
  | none => simp [found] at valueEq
  | some entry =>
      obtain ⟨key, assigned⟩ := entry
      simp only [found] at valueEq
      subst assigned
      simp only [restSplice, found, beq_self_eq_true, ite_true]
      cases captured : captureDepth name 0 lhs with
      | none =>
          rw [scopedUse_uncaptured captured use]
          exact ⟨trivial, elementsTyped, canonical, object.2⟩
      | some depth =>
          obtain ⟨inserted, shape, shift⟩ := scopedUse_captured captured use
          simp only
          rw [shift, shape, List.append_assoc]
          exact ⟨trivial, elements_lift elementsTyped canonical object.2⟩

mutual
  /-- **The substitution lemma of the raw applier.**  A right side typed in the
  metavariable context the applier induces, instantiated by sorted bindings
  whose rests are collection values, is an object term of its type, under the
  right side's own binders and then the ambient binders of the instance. -/
  theorem instantiate_typed
      (sorted : SortedBindings language free ambient scope typeContext bindings) :
      ∀ {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr},
        ScopedHasType language (ruleUseContext lhs scope typeContext) bound pattern type →
        pattern.hasCanonicalBinderMetadata = true →
        RestsSpliced pattern bindings →
        OpenPatternWellSorted language free (bound ++ ambient) type
          (applyBindingsScoped lhs bindings bound.length pattern)
    | _, _, _, .bvar lookup, _, _ => by
        simp only [applyBindingsScoped]
        refine carrier_of (.bvar ?_) rfl rfl
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp lookup).1]
        exact lookup
    | _, _, _, .fvar lookup, _, _ => placed_typed sorted lookup
    | bound, _, _, @ScopedHasType.constructor _ _ _ rule arguments membership shape typedArguments,
        canonical, spliced => by
        simp only [Pattern.hasCanonicalBinderMetadata] at canonical
        obtain ⟨argumentsTyped, argumentsCanonical, argumentsObject⟩ :=
          instantiate_arguments sorted typedArguments canonical
            (fun name member => spliced name (by simpa [restNames] using member))
        simp only [applyBindingsScoped_apply]
        exact carrier_of (.constructor membership shape argumentsTyped)
          (by simpa only [Pattern.hasCanonicalBinderMetadata] using argumentsCanonical)
          (by simpa only [isObjectPattern] using argumentsObject)
    | bound, _, _, @ScopedHasType.lambda _ _ _ binder body domain codomain bodyTyped,
        canonical, spliced => by
        simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at canonical
        have inner := instantiate_typed sorted bodyTyped canonical.2
          (fun name member => spliced name (by simpa [restNames] using member))
        simp only [List.length_cons, List.cons_append] at inner
        simp only [applyBindingsScoped]
        exact carrier_of (.lambda inner.1)
          (by simp only [Pattern.hasCanonicalBinderMetadata, canonical.1, inner.2.1,
            Bool.and_self])
          (by simpa only [isObjectPattern] using inner.2.2.1)
    | bound, _, _, @ScopedHasType.multiLambda _ _ _ arity binders body domain codomain bodyTyped,
        canonical, spliced => by
        simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at canonical
        have inner := instantiate_typed sorted bodyTyped canonical.2
          (fun name member => spliced name (by simpa [restNames] using member))
        simp only [List.length_append, List.length_replicate, List.append_assoc] at inner
        simp only [applyBindingsScoped]
        rw [Nat.add_comm]
        exact carrier_of (.multiLambda inner.1)
          (by simp only [Pattern.hasCanonicalBinderMetadata, canonical.1, inner.2.1,
            Bool.and_self])
          (by simpa only [isObjectPattern] using inner.2.2.1)
    | bound, _, _, @ScopedHasType.subst _ _ _ body replacement domain codomain bodyTyped
        replacementTyped, canonical, spliced => by
        simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at canonical
        have bodyInner := instantiate_typed sorted bodyTyped canonical.1
          (fun name member => spliced name (by simp [restNames, member]))
        have replacementInner := instantiate_typed sorted replacementTyped canonical.2
          (fun name member => spliced name (by simp [restNames, member]))
        simp only [List.length_cons, List.cons_append] at bodyInner
        simp only [applyBindingsScoped]
        exact carrier_of (HasType.instantiateBVar bodyInner.1 replacementInner.1)
          (instantiateBVarAt_canonical 0 bodyInner.2.1 replacementInner.2.1)
          (instantiateBVarAt_objects 0 bodyInner.2.2.1 replacementInner.2.2.1)
    | bound, _, _, @ScopedHasType.collection _ _ _ kind elements rest elementType
        typedElements typedRest, canonical, spliced => by
        simp only [Pattern.hasCanonicalBinderMetadata] at canonical
        obtain ⟨elementsTyped, elementsCanonical, elementsObject⟩ :=
          instantiate_elements sorted typedElements canonical
            (fun name member => spliced name (by simp [restNames, member]))
        simp only [applyBindingsScoped, applyBindingsScopedList_eq_map]
        cases rest with
        | none =>
            simp only [restSplice, List.append_nil]
            exact carrier_of (.collection elementsTyped)
              (by simpa only [Pattern.hasCanonicalBinderMetadata] using elementsCanonical)
              (by simp only [isObjectPattern, Option.isNone_none, elementsObject,
                Bool.and_self])
        | some name =>
            obtain ⟨resolved, splicedTyped, splicedCanonical, splicedObject⟩ :=
              splice_typed sorted typedRest (spliced name (by simp [restNames]))
            rw [resolved]
            refine carrier_of (.collection (elements_append elementsTyped splicedTyped)) ?_ ?_
            · simp only [Pattern.hasCanonicalBinderMetadata]
              rw [canonicalList_iff] at elementsCanonical splicedCanonical ⊢
              intro pattern member
              rcases List.mem_append.mp member with left | right
              · exact elementsCanonical pattern left
              · exact splicedCanonical pattern right
            · simp only [isObjectPattern, Option.isNone_none, Bool.true_and]
              rw [objectList_iff] at elementsObject splicedObject ⊢
              intro pattern member
              rcases List.mem_append.mp member with left | right
              · exact elementsObject pattern left
              · exact splicedObject pattern right
    | bound, _, _, @ScopedHasType.collectionConstructor _ _ _ rule parameterName kind elements
        rest elementType membership parameterShape typedElements typedRest, canonical,
        spliced => by
        simp only [Pattern.hasCanonicalBinderMetadata] at canonical
        obtain ⟨elementsTyped, elementsCanonical, elementsObject⟩ :=
          instantiate_elements sorted typedElements canonical
            (fun name member => spliced name (by simp [restNames, member]))
        simp only [applyBindingsScoped, applyBindingsScopedList_eq_map]
        cases rest with
        | none =>
            simp only [restSplice, List.append_nil]
            exact carrier_of (.collectionConstructor membership parameterShape elementsTyped)
              (by simpa only [Pattern.hasCanonicalBinderMetadata] using elementsCanonical)
              (by simp only [isObjectPattern, Option.isNone_none, elementsObject,
                Bool.and_self])
        | some name =>
            obtain ⟨resolved, splicedTyped, splicedCanonical, splicedObject⟩ :=
              splice_typed sorted typedRest (spliced name (by simp [restNames]))
            rw [resolved]
            refine carrier_of (.collectionConstructor membership parameterShape
              (elements_append elementsTyped splicedTyped)) ?_ ?_
            · simp only [Pattern.hasCanonicalBinderMetadata]
              rw [canonicalList_iff] at elementsCanonical splicedCanonical ⊢
              intro pattern member
              rcases List.mem_append.mp member with left | right
              · exact elementsCanonical pattern left
              · exact splicedCanonical pattern right
            · simp only [isObjectPattern, Option.isNone_none, Bool.true_and]
              rw [objectList_iff] at elementsObject splicedObject ⊢
              intro pattern member
              rcases List.mem_append.mp member with left | right
              · exact elementsObject pattern left
              · exact splicedObject pattern right

  theorem instantiate_arguments
      (sorted : SortedBindings language free ambient scope typeContext bindings) :
      ∀ {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam},
        ScopedArgumentsHaveTypes language (ruleUseContext lhs scope typeContext) bound
          arguments parameters →
        Pattern.hasCanonicalBinderMetadataList arguments = true →
        (∀ name ∈ restNamesList arguments, ∃ kind elements,
          applyBindings bindings (.fvar name) = .collection kind elements none) →
        ArgumentsHaveTypes language free (bound ++ ambient)
            (arguments.map (applyBindingsScoped lhs bindings bound.length)) parameters ∧
          Pattern.hasCanonicalBinderMetadataList
            (arguments.map (applyBindingsScoped lhs bindings bound.length)) = true ∧
          isObjectPatternList
            (arguments.map (applyBindingsScoped lhs bindings bound.length)) = true
    | _, _, _, .nil, _, _ => ⟨.nil, rfl, rfl⟩
    | _, _, _, .cons representation expected typedArgument typedArguments, canonical,
        spliced => by
        simp only [Pattern.hasCanonicalBinderMetadataList, Bool.and_eq_true] at canonical
        have head := instantiate_typed sorted typedArgument canonical.1
          (fun name member => spliced name (by simp [restNamesList, member]))
        have tail := instantiate_arguments sorted typedArguments canonical.2
          (fun name member => spliced name (by simp [restNamesList, member]))
        refine ⟨.cons (representation_applyBindingsScoped _ _ _ representation) expected
          head.1 tail.1, ?_, ?_⟩
        · simp only [List.map_cons, Pattern.hasCanonicalBinderMetadataList, head.2.1,
            tail.2.1, Bool.and_self]
        · simp only [List.map_cons, isObjectPatternList, head.2.2.1, tail.2.2, Bool.and_self]

  theorem instantiate_elements
      (sorted : SortedBindings language free ambient scope typeContext bindings) :
      ∀ {bound : List TypeExpr} {elements : List Pattern} {elementType : TypeExpr},
        ScopedElementsHaveType language (ruleUseContext lhs scope typeContext) bound
          elements elementType →
        Pattern.hasCanonicalBinderMetadataList elements = true →
        (∀ name ∈ restNamesList elements, ∃ kind values,
          applyBindings bindings (.fvar name) = .collection kind values none) →
        ElementsHaveType language free (bound ++ ambient)
            (elements.map (applyBindingsScoped lhs bindings bound.length)) elementType ∧
          Pattern.hasCanonicalBinderMetadataList
            (elements.map (applyBindingsScoped lhs bindings bound.length)) = true ∧
          isObjectPatternList
            (elements.map (applyBindingsScoped lhs bindings bound.length)) = true
    | _, _, _, .nil _ _, _, _ => ⟨.nil _ _, rfl, rfl⟩
    | _, _, _, .cons typedElement typedElements, canonical, spliced => by
        simp only [Pattern.hasCanonicalBinderMetadataList, Bool.and_eq_true] at canonical
        have head := instantiate_typed sorted typedElement canonical.1
          (fun name member => spliced name (by simp [restNamesList, member]))
        have tail := instantiate_elements sorted typedElements canonical.2
          (fun name member => spliced name (by simp [restNamesList, member]))
        refine ⟨.cons head.1 tail.1, ?_, ?_⟩
        · simp only [List.map_cons, Pattern.hasCanonicalBinderMetadataList, head.2.1,
            tail.2.1, Bool.and_self]
        · simp only [List.map_cons, isObjectPatternList, head.2.2.1, tail.2.2, Bool.and_self]
end

end Instantiation

/-- **Preservation for one instance.**  The scope-correct reduct of a typed rule,
under sorted bindings whose rests are collection values, is an object term of
the rule's type in the ambient context of the instance. -/
theorem applyBindingsForRule_typed {language : LanguageDef.Source} {free : FreeTypeContext}
    {ambient : List TypeExpr} {rule : RewriteRule} {scope : BinderScope} {type : TypeExpr}
    {bindings : Bindings} (typed : RuleTyping language rule scope type)
    (sorted : SortedBindings language free ambient scope (instanceContext rule) bindings)
    (spliced : RestsSpliced rule.right bindings) :
    OpenPatternWellSorted language free ambient type
      (applyBindingsForRule language rule bindings) := by
  rw [applyBindingsForRule_eq_syntactic]
  exact instantiate_typed sorted typed.right typed.canonical spliced

/-! ## The sorted step -/

mutual
  /-- Evidence for one premise of a sorted step.  Freshness and relation-query
  premises are read from the base evaluator exactly as in the raw step; a step
  premise recurses into the sorted step, at the binders and type of its own
  instance; a universal premise holds when its body does at each element of the
  collection, as in the raw step. -/
  inductive SortedPremiseAt (base : BasePremiseEvaluator) (language : LanguageDef.Source)
      (free : FreeTypeContext) : Nat → Bindings → Premise → Bindings → Prop where
    | freshness {fuel : Nat} {bindings result : Bindings} {condition : FreshnessCondition} :
        result ∈ base language bindings (.freshness condition) →
        SortedPremiseAt base language free fuel bindings (.freshness condition) result
    | relationQuery {fuel : Nat} {bindings result : Bindings} {relation : String}
        {arguments : List Pattern} :
        result ∈ base language bindings (.relationQuery relation arguments) →
        SortedPremiseAt base language free fuel bindings
          (.relationQuery relation arguments) result
    | forAll {fuel : Nat} {bindings : Bindings} {collection parameter : String}
        {body : Premise} {kind : CollType} {elements : List Pattern} :
        bindings.lookup collection = some (.collection kind elements none) →
        SortedForAllAt base language free fuel bindings parameter body elements →
        SortedPremiseAt base language free fuel bindings
          (.forAll collection parameter body) bindings
    | congruence {fuel : Nat} {bindings premiseBindings result : Bindings}
        {source target candidate : Pattern} {bound : List TypeExpr} {type : TypeExpr} :
        SortedStepAt base language free fuel bound type
          (applyBindings bindings source) candidate →
        premiseBindings ∈ matchPattern target candidate →
        mergeBindings bindings premiseBindings = some result →
        SortedPremiseAt base language free fuel bindings (.congruence source target) result
    | scopedRoot {fuel : Nat} {bindings premiseBindings result : Bindings}
        {step : ScopedStepPremise} {candidate : Pattern} {bound : List TypeExpr} :
        step.binders = [] →
        OpenPatternWellSorted language free bound step.resultType (applyBindings bindings step.source) →
        SortedStepAt base language free fuel bound step.resultType
          (applyBindings bindings step.source) candidate →
        premiseBindings ∈ matchPattern step.target candidate →
        mergeBindings bindings premiseBindings = some result →
        SortedPremiseAt base language free fuel bindings (.scopedStep step) result

  /-- Evidence for the body of a universal premise of a sorted step at each
  element of the collection, in order, with the parameter bound to the element. -/
  inductive SortedForAllAt (base : BasePremiseEvaluator) (language : LanguageDef.Source)
      (free : FreeTypeContext) : Nat → Bindings → String → Premise → List Pattern → Prop where
    | nil {fuel : Nat} {bindings : Bindings} {parameter : String} {body : Premise} :
        SortedForAllAt base language free fuel bindings parameter body []
    | cons {fuel : Nat} {bindings result : Bindings} {parameter : String} {body : Premise}
        {element : Pattern} {elements : List Pattern} :
        SortedPremiseAt base language free fuel
          (bindParameter bindings parameter element)
          body result →
        SortedForAllAt base language free fuel bindings parameter body elements →
        SortedForAllAt base language free fuel bindings parameter body (element :: elements)

  /-- Evidence for an ordered list of premises of a sorted step. -/
  inductive SortedPremisesAt (base : BasePremiseEvaluator) (language : LanguageDef.Source)
      (free : FreeTypeContext) : Nat → Bindings → List Premise → Bindings → Prop where
    | nil {fuel : Nat} (bindings : Bindings) :
        SortedPremisesAt base language free fuel bindings [] bindings
    | cons {fuel : Nat} {initial middle final : Bindings} {premise : Premise}
        {premises : List Premise} :
        SortedPremiseAt base language free fuel initial premise middle →
        SortedPremisesAt base language free fuel middle premises final →
        SortedPremisesAt base language free fuel initial (premise :: premises) final

  /-- **One sorted rewrite** at a bounded contextual depth, in the free context
  `free`, under the ambient binders `bound`, at the type `type`.  The raw rule
  case, read at a typing of the rule, with final bindings that respect the
  rule's instance variables in their scopes and bind its rests to collection
  values. -/
  inductive SortedStepAt (base : BasePremiseEvaluator) (language : LanguageDef.Source)
      (free : FreeTypeContext) : Nat → List TypeExpr → TypeExpr → Pattern → Pattern → Prop where
    | rule {fuel : Nat} {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
        {rule : RewriteRule} {scope : BinderScope} {initialBindings finalBindings : Bindings} :
        rule ∈ language.rewrites →
        initialBindings ∈ matchPatternForRule language rule source →
        SortedPremisesAt base language free fuel initialBindings rule.premises finalBindings →
        RuleTyping language rule scope type →
        SortedBindings language free bound scope (instanceContext rule) finalBindings →
        RestsSpliced rule.right finalBindings →
        applyBindingsForRule language rule finalBindings = target →
        SortedStepAt base language free (fuel + 1) bound type source target
end

/-- A sorted step has some finite contextual depth. -/
def SortedStep (base : BasePremiseEvaluator) (language : LanguageDef.Source) (free : FreeTypeContext)
    (bound : List TypeExpr) (type : TypeExpr) (source target : Pattern) : Prop :=
  ∃ fuel, SortedStepAt base language free fuel bound type source target

/-- **Evidence for a sorted universal body** is sorted evidence at each element. -/
theorem sortedForAllAt_iff {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {free : FreeTypeContext} {fuel : Nat} {bindings : Bindings} {parameter : String}
    {body : Premise} :
    ∀ {elements : List Pattern},
      SortedForAllAt base language free fuel bindings parameter body elements ↔
        ∀ element ∈ elements, ∃ result, SortedPremiseAt base language free fuel
          (bindParameter bindings parameter element)
          body result
  | [] => ⟨fun _ _ inside => absurd inside List.not_mem_nil, fun _ => .nil⟩
  | element :: elements => by
      constructor
      · intro evidence
        cases evidence with
        | cons head tail =>
            intro other inside
            rcases List.mem_cons.mp inside with rfl | later
            · exact ⟨_, head⟩
            · exact sortedForAllAt_iff.mp tail other later
      · intro holds
        obtain ⟨_, head⟩ := holds element List.mem_cons_self
        exact .cons head (sortedForAllAt_iff.mpr fun other inside =>
          holds other (List.mem_cons_of_mem _ inside))

/-- **The discipline only removes steps.** -/
theorem SortedStepAt.stepAt {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {free : FreeTypeContext} {fuel : Nat} {bound : List TypeExpr} {type : TypeExpr}
    {source target : Pattern}
    (step : SortedStepAt base language free fuel bound type source target) :
    StepAt base language fuel source target := by
  induction fuel generalizing bound type source target with
  | zero => cases step
  | succ fuel inductionHypothesis =>
      have premise : ∀ {premise : Premise} {initial final : Bindings},
          SortedPremiseAt base language free fuel initial premise final →
            PremiseAt base language fuel initial premise final := by
        intro premise
        induction premise with
        | freshness _ =>
            intro _ _ evidence
            cases evidence with
            | freshness member => exact .freshness member
        | relationQuery _ _ =>
            intro _ _ evidence
            cases evidence with
            | relationQuery member => exact .relationQuery member
        | congruence _ _ =>
            intro _ _ evidence
            cases evidence with
            | congruence inner matched merged =>
                exact .congruence (inductionHypothesis inner) matched merged
        | scopedStep _ =>
            intro _ _ evidence
            cases evidence with
            | scopedRoot root _ inner matched merged =>
                exact .scopedRoot root (inductionHypothesis inner) matched merged
        | forAll _ _ _ bodyHypothesis =>
            intro _ _ evidence
            cases evidence with
            | forAll found bodies =>
                exact .forAll found (forAllAt_iff.mpr fun element inside =>
                  (sortedForAllAt_iff.mp bodies element inside).imp fun _ => bodyHypothesis)
      have premises : ∀ {initial final : Bindings} {premises : List Premise},
          SortedPremisesAt base language free fuel initial premises final →
            PremisesAt base language fuel initial premises final := by
        intro initial final premises evidence
        induction premises generalizing initial final with
        | nil =>
            cases evidence
            exact .nil _
        | cons head tail tailHypothesis =>
            cases evidence with
            | cons first rest => exact .cons (premise first) (tailHypothesis rest)
      cases step with
      | rule member matched evidence _ _ _ applied =>
          exact .rule member matched (premises evidence) applied

/-- **Containment in the raw step.** -/
theorem step_of_sortedStep {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {free : FreeTypeContext} {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
    (step : SortedStep base language free bound type source target) :
    Step base language source target :=
  let ⟨fuel, step⟩ := step
  ⟨fuel, step.stepAt⟩

/-- **Preservation.**  The target of a sorted step is an object term of the
step's type under the step's binders.  No hypothesis on the source or on the
base premise evaluator is needed: premise outputs reach the target only through
the final bindings, and the step checks those. -/
theorem sortedStepAt_preserves {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {free : FreeTypeContext} {fuel : Nat} {bound : List TypeExpr} {type : TypeExpr}
    {source target : Pattern}
    (step : SortedStepAt base language free fuel bound type source target) :
    OpenPatternWellSorted language free bound type target := by
  cases step with
  | rule _ _ _ typed sorted spliced applied =>
      rw [← applied]
      exact applyBindingsForRule_typed typed sorted spliced

theorem sortedStep_preserves {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {free : FreeTypeContext} {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
    (step : SortedStep base language free bound type source target) :
    OpenPatternWellSorted language free bound type target :=
  let ⟨_, step⟩ := step
  sortedStepAt_preserves step

/-- **Every rule that fires sortedly passes the static check**: the rule of a
sorted step has the rest-aware schema typing of both sides at the step's type. -/
theorem sortedStepAt_rule_rewriteHasType {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {free : FreeTypeContext} {fuel : Nat} {bound : List TypeExpr} {type : TypeExpr}
    {source target : Pattern}
    (step : SortedStepAt base language free fuel bound type source target) :
    ∃ rule ∈ language.rewrites, RestAwareTyping.RewriteHasType language rule ∧
      ∃ bindings, bindings ∈ matchPattern rule.left source := by
  cases step with
  | @rule _ _ _ _ _ rule _ initial _ member matched _ typed _ _ _ =>
      rw [matchPatternForRule_eq_syntactic] at matched
      exact ⟨rule, member, typed.rewriteHasType, initial, matched⟩

/-- **A premise answer has the sort of its step.**  A congruence premise whose
target is a variable binds that variable to the target of its sorted step, which
is an object term of the step's type under the step's binders. -/
theorem SortedPremiseAt.congruence_answer {base : BasePremiseEvaluator}
    {language : LanguageDef.Source} {free : FreeTypeContext} {fuel : Nat} {bindings result : Bindings}
    {source : Pattern} {name : String}
    (evidence : SortedPremiseAt base language free fuel bindings
      (.congruence source (.fvar name)) result) :
    ∃ bound type, OpenPatternWellSorted language free bound type
      (applyBindings result (.fvar name)) := by
  cases evidence with
  | @congruence _ _ premiseBindings _ _ _ candidate bound type step matched merged =>
      refine ⟨bound, type, ?_⟩
      have answer : applyBindings result (.fvar name) = candidate := by
        simp only [matchPattern, List.mem_singleton] at matched
        subst matched
        simp only [mergeBindings, List.foldlM_cons, List.foldlM_nil] at merged
        rw [applyBindings]
        cases found : bindings.find? (fun entry => entry.1 == name) with
        | none =>
            simp only [found, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
              Option.some.injEq] at merged
            subst merged
            simp
        | some entry =>
            obtain ⟨key, existing⟩ := entry
            simp only [found] at merged
            by_cases same : existing = candidate
            · subst same
              simp only [beq_self_eq_true, ite_true, Option.bind_eq_bind, Option.bind_some,
                Option.pure_def, Option.some.injEq] at merged
              subst merged
              simp [found]
            · simp [same] at merged
      rw [answer]
      exact sortedStepAt_preserves step

/-! ## The sort of the source -/

/-- A constructor-headed pattern matches only a term with the same head. -/
theorem apply_head_of_matchPattern {label : String} {arguments : List Pattern}
    {term : Pattern} {bindings : Bindings}
    (matched : bindings ∈ matchPattern (.apply label arguments) term) :
    ∃ termArguments, term = .apply label termArguments := by
  cases term with
  | apply termLabel termArguments =>
      simp only [matchPattern] at matched
      split at matched
      · rename_i heads
        simp only [Bool.and_eq_true, beq_iff_eq] at heads
        exact ⟨termArguments, by rw [heads.1]⟩
      · simp at matched
  | bvar _ => simp [matchPattern] at matched
  | fvar _ => simp [matchPattern] at matched
  | lambda _ _ => simp [matchPattern] at matched
  | multiLambda _ _ _ => simp [matchPattern] at matched
  | subst _ _ => simp [matchPattern] at matched
  | collection _ _ _ => simp [matchPattern] at matched

/-- **The sort equality, where constructor labels decide it.**  In a validated
presentation, a sorted step of a constructor-headed rule from a source of type
`sourceType` is a step at `sourceType`: labels are unique, so the head decides
the sort.  Bare collections and binders carry several types, and there the
index of the step is the only sort a step can promise (see the controls). -/
theorem sortedStepAt_type_eq_of_headed {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    (valid : language.validate = []) {free : FreeTypeContext} {fuel : Nat}
    {bound : List TypeExpr} {type sourceType : TypeExpr} {source target : Pattern}
    (headed : ∀ rule ∈ language.rewrites, ∃ label arguments, rule.left = .apply label arguments)
    (step : SortedStepAt base language free fuel bound type source target)
    (sourceTyped : HasType language free bound source sourceType) :
    sourceType = type := by
  cases step with
  | @rule _ _ _ _ _ rule _ initial _ member matched _ typed _ _ _ =>
      obtain ⟨label, arguments, leftShape⟩ := headed rule member
      rw [matchPatternForRule_eq_syntactic, leftShape] at matched
      obtain ⟨termArguments, rfl⟩ := apply_head_of_matchPattern matched
      have leftTyped := (typed.left.forget captureContext_sound).forget
      rw [leftShape] at leftTyped
      obtain ⟨leftRule, leftMember, leftLabel, leftType⟩ :=
        declared_constructor_of_hasType_apply leftTyped
      obtain ⟨sourceRule, sourceMember, sourceLabel, sourceTypeEq⟩ :=
        declared_constructor_of_hasType_apply sourceTyped
      have same : sourceRule = leftRule :=
        List.inj_on_of_nodup_map
          (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil language valid)
          sourceMember leftMember (sourceLabel.trans leftLabel.symm)
      rw [sourceTypeEq, leftType, same]

/-- With every rule constructor-headed, a source of type `T` steps only to
object terms of type `T`. -/
theorem sortedStepAt_preserves_source_type {base : BasePremiseEvaluator}
    {language : LanguageDef.Source} (valid : language.validate = []) {free : FreeTypeContext}
    {fuel : Nat} {bound : List TypeExpr} {type sourceType : TypeExpr} {source target : Pattern}
    (headed : ∀ rule ∈ language.rewrites, ∃ label arguments, rule.left = .apply label arguments)
    (step : SortedStepAt base language free fuel bound type source target)
    (sourceTyped : HasType language free bound source sourceType) :
    OpenPatternWellSorted language free bound sourceType target := by
  rw [sortedStepAt_type_eq_of_headed valid headed step sourceTyped]
  exact sortedStepAt_preserves step

/-! ## Executable checks

The static side of the discipline (`RuleTyping`) and its dynamic side
(`SortedBindings`, `RestsSpliced`) are decidable for a supplied scope; these
checks are sound for them.  The scoped schema check differs from the
rest-aware one only at variable and rest occurrences, which read the binders
above them. -/

/-- Executable form of a scoped rest premise. -/
def checkScopedRestHasType (metaContext : MetaContext) (bound : List TypeExpr) (kind : CollType)
    (elementType : TypeExpr) : Option String → Bool
  | none => true
  | some name => metaContext bound name == some (.collection kind elementType)

theorem checkScopedRestHasType_sound {metaContext : MetaContext} {bound : List TypeExpr}
    {kind : CollType} {elementType : TypeExpr} {rest : Option String}
    (checked : checkScopedRestHasType metaContext bound kind elementType rest = true) :
    ScopedRestHasType metaContext bound kind elementType rest := by
  cases rest with
  | none => trivial
  | some name =>
      simpa [checkScopedRestHasType, ScopedRestHasType] using checked

mutual
  /-- Check a schema against one expected type in a metavariable context.  The
  search for an explicit substitution's domain is the rest-aware checker's. -/
  def checkScopedHasType (language : LanguageDef.Source) (metaContext : MetaContext)
      (bound : List TypeExpr) (pattern : Pattern) (expected : TypeExpr) : Bool :=
    match pattern with
    | .bvar index => bound[index]? == some expected
    | .fvar name => metaContext bound name == some expected
    | .apply constructor arguments =>
        language.terms.any fun rule =>
          rule.label == constructor && expected == .base rule.category &&
            !usesBareCollection? rule &&
            checkScopedArguments language metaContext bound arguments rule.params
    | .lambda _ body =>
        match expected with
        | .arrow domain codomain =>
            checkScopedHasType language metaContext (domain :: bound) body codomain
        | _ => false
    | .multiLambda arity _ body =>
        match expected with
        | .arrow (.multiBinder domain) codomain =>
            checkScopedHasType language metaContext
              (List.replicate arity domain ++ bound) body codomain
        | _ => false
    | .subst body replacement =>
        language.types.any fun declaration =>
          checkScopedHasType language metaContext
              (.base declaration.name :: bound) body expected &&
            checkScopedHasType language metaContext bound replacement
              (.base declaration.name)
    | .collection kind elements rest =>
        let direct :=
          match expected with
          | .collection actual elementType =>
              actual == kind &&
                checkScopedElements language metaContext bound elements elementType &&
                checkScopedRestHasType metaContext bound kind elementType rest
          | _ => false
        let authored := language.terms.any fun rule =>
          match bareCollectionElementType? rule kind expected with
          | some elementType =>
              checkScopedElements language metaContext bound elements elementType &&
                checkScopedRestHasType metaContext bound kind elementType rest
          | none => false
        direct || authored

  /-- Check an ordered constructor argument spine. -/
  def checkScopedArguments (language : LanguageDef.Source) (metaContext : MetaContext)
      (bound : List TypeExpr) : List Pattern → List TermParam → Bool
    | [], [] => true
    | argument :: arguments, parameter :: parameters =>
        match parameterType? parameter with
        | some expected =>
            matchesParameterRepresentation? parameter argument &&
              checkScopedHasType language metaContext bound argument expected &&
              checkScopedArguments language metaContext bound arguments parameters
        | none => false
    | _, _ => false

  /-- Check every element at the same declared element type. -/
  def checkScopedElements (language : LanguageDef.Source) (metaContext : MetaContext)
      (bound : List TypeExpr) : List Pattern → TypeExpr → Bool
    | [], _ => true
    | element :: elements, elementType =>
        checkScopedHasType language metaContext bound element elementType &&
          checkScopedElements language metaContext bound elements elementType
end

theorem checkScopedArguments_sound_of
    {language : LanguageDef.Source} {metaContext : MetaContext}
    {bound : List TypeExpr} {arguments : List Pattern}
    {parameters : List TermParam}
    (argumentSound : ∀ argument ∈ arguments, ∀ expected,
      checkScopedHasType language metaContext bound argument expected = true →
        ScopedHasType language metaContext bound argument expected)
    (checked : checkScopedArguments language metaContext bound arguments parameters = true) :
    ScopedArgumentsHaveTypes language metaContext bound arguments parameters := by
  induction arguments generalizing parameters with
  | nil =>
      cases parameters with
      | nil => exact .nil
      | cons parameter parameters => simp [checkScopedArguments] at checked
  | cons argument arguments inductionHypothesis =>
      cases parameters with
      | nil => simp [checkScopedArguments] at checked
      | cons parameter parameters =>
          cases parameterTypeEquation : parameterType? parameter with
          | none => simp [checkScopedArguments, parameterTypeEquation] at checked
          | some expected =>
              simp only [checkScopedArguments, parameterTypeEquation,
                Bool.and_eq_true] at checked
              rcases checked with
                ⟨⟨representationChecked, argumentChecked⟩, argumentsChecked⟩
              exact .cons
                ((matchesParameterRepresentation?_eq_true_iff
                  parameter argument).mp representationChecked)
                parameterTypeEquation
                (argumentSound argument (by simp) expected argumentChecked)
                (inductionHypothesis
                  (fun other membership otherExpected otherChecked =>
                    argumentSound other (by simp [membership])
                      otherExpected otherChecked)
                  argumentsChecked)

theorem checkScopedElements_sound_of
    {language : LanguageDef.Source} {metaContext : MetaContext}
    {bound : List TypeExpr} {elements : List Pattern}
    {elementType : TypeExpr}
    (elementSound : ∀ element ∈ elements,
      checkScopedHasType language metaContext bound element elementType = true →
        ScopedHasType language metaContext bound element elementType)
    (checked : checkScopedElements language metaContext bound elements elementType = true) :
    ScopedElementsHaveType language metaContext bound elements elementType := by
  induction elements with
  | nil => exact .nil bound elementType
  | cons element elements inductionHypothesis =>
      simp only [checkScopedElements, Bool.and_eq_true] at checked
      exact .cons
        (elementSound element (by simp) checked.1)
        (inductionHypothesis
          (fun other membership otherChecked =>
            elementSound other (by simp [membership]) otherChecked)
          checked.2)

/-- A successful scoped check produces the scoped derivation. -/
theorem checkScopedHasType_sound
    {language : LanguageDef.Source} {metaContext : MetaContext}
    {bound : List TypeExpr} {pattern : Pattern} {expected : TypeExpr}
    (checked : checkScopedHasType language metaContext bound pattern expected = true) :
    ScopedHasType language metaContext bound pattern expected := by
  induction pattern using Pattern.inductionOn generalizing bound expected with
  | hbvar index =>
      simp only [checkScopedHasType, beq_iff_eq] at checked
      exact .bvar checked
  | hfvar name =>
      simp only [checkScopedHasType, beq_iff_eq] at checked
      exact .fvar checked
  | happly constructor arguments inductionHypothesis =>
      simp only [checkScopedHasType, List.any_eq_true, Bool.and_eq_true,
        beq_iff_eq, Bool.not_eq_true'] at checked
      obtain ⟨rule, ruleMember,
        ⟨⟨⟨labelEquality, expectedEquality⟩, notBare⟩,
          argumentsChecked⟩⟩ := checked
      subst constructor
      subst expected
      exact .constructor ruleMember
        (by
          intro bare
          have bareChecked := (usesBareCollection?_eq_true_iff rule).mpr bare
          rw [bareChecked] at notBare
          contradiction)
        (checkScopedArguments_sound_of
          (fun argument membership argumentExpected argumentChecked =>
            inductionHypothesis argument membership argumentChecked)
          argumentsChecked)
  | hlambda binder body inductionHypothesis =>
      cases expected with
      | arrow domain codomain => exact .lambda (inductionHypothesis checked)
      | base sort => simp [checkScopedHasType] at checked
      | multiBinder type => simp [checkScopedHasType] at checked
      | collection kind elementType => simp [checkScopedHasType] at checked
  | hmultiLambda arity binders body inductionHypothesis =>
      cases expected with
      | arrow domain codomain =>
          cases domain with
          | multiBinder binderType =>
              exact .multiLambda (inductionHypothesis checked)
          | base sort => simp [checkScopedHasType] at checked
          | arrow first second => simp [checkScopedHasType] at checked
          | collection kind elementType => simp [checkScopedHasType] at checked
      | base sort => simp [checkScopedHasType] at checked
      | multiBinder type => simp [checkScopedHasType] at checked
      | collection kind elementType => simp [checkScopedHasType] at checked
  | hsubst body replacement bodyHypothesis replacementHypothesis =>
      simp only [checkScopedHasType, List.any_eq_true,
        Bool.and_eq_true] at checked
      obtain ⟨declaration, _, bodyChecked, replacementChecked⟩ := checked
      exact .subst (bodyHypothesis bodyChecked)
        (replacementHypothesis replacementChecked)
  | hcollection kind elements rest inductionHypothesis =>
      simp only [checkScopedHasType, Bool.or_eq_true, List.any_eq_true] at checked
      rcases checked with direct | authored
      · cases expected with
        | collection actual elementType =>
            simp only [Bool.and_eq_true, beq_iff_eq] at direct
            rcases direct with ⟨⟨actualEquality, elementsChecked⟩, restChecked⟩
            subst actual
            exact .collection
              (checkScopedElements_sound_of
                (fun element membership elementChecked =>
                  inductionHypothesis element membership elementChecked)
                elementsChecked)
              (checkScopedRestHasType_sound restChecked)
        | base sort => simp at direct
        | arrow domain codomain => simp at direct
        | multiBinder type => simp at direct
      · obtain ⟨rule, ruleMember, ruleChecked⟩ := authored
        generalize elementTypeEquation :
          bareCollectionElementType? rule kind expected = result at ruleChecked
        cases result with
        | none => simp at ruleChecked
        | some elementType =>
            rw [bareCollectionElementType?_eq_some_iff] at elementTypeEquation
            rcases elementTypeEquation with
              ⟨expectedEquality, parameterName, parameterShape⟩
            subst expected
            simp only [Bool.and_eq_true] at ruleChecked
            exact .collectionConstructor ruleMember parameterShape
              (checkScopedElements_sound_of
                (fun element membership elementChecked =>
                  inductionHypothesis element membership elementChecked)
                ruleChecked.1)
              (checkScopedRestHasType_sound ruleChecked.2)


/-- Check a typing of a rule at a type and a scope. -/
def checkRuleTyping (language : LanguageDef.Source) (rule : RewriteRule) (scope : BinderScope)
    (type : TypeExpr) : Bool :=
  checkScopedHasType language (captureContext scope (instanceContext rule)) [] rule.left type &&
    checkScopedHasType language (ruleUseContext rule.left scope (instanceContext rule)) []
      rule.right type &&
    rule.right.hasCanonicalBinderMetadata

theorem ruleTyping_of_check {language : LanguageDef.Source} {rule : RewriteRule}
    {scope : BinderScope} {type : TypeExpr}
    (checked : checkRuleTyping language rule scope type = true) :
    RuleTyping language rule scope type := by
  simp only [checkRuleTyping, Bool.and_eq_true] at checked
  exact ⟨checkScopedHasType_sound checked.1.1,
    checkScopedHasType_sound checked.1.2, checked.2⟩

/-- Check a typing of an equation at one type and binder scope: both sides in
the weakening context, both canonical. -/
def checkEquationTyping (language : LanguageDef.Source) (equation : Equation) (scope : BinderScope)
    (type : TypeExpr) : Bool :=
  checkScopedHasType language (weakeningContext scope equation.typeContext) [] equation.left type &&
    checkScopedHasType language (weakeningContext scope equation.typeContext) [] equation.right
      type &&
    equation.left.hasCanonicalBinderMetadata && equation.right.hasCanonicalBinderMetadata

theorem equationTyping_of_check {language : LanguageDef.Source} {equation : Equation}
    {scope : BinderScope} {type : TypeExpr}
    (checked : checkEquationTyping language equation scope type = true) :
    EquationSemantics.EquationTyping language equation scope type := by
  simp only [checkEquationTyping, Bool.and_eq_true] at checked
  exact ⟨checkScopedHasType_sound checked.1.1.1, checkScopedHasType_sound checked.1.1.2,
    checked.1.2, checked.2⟩

/-- Check a relation query's arguments, outside every binder, against the
declared argument types in order. -/
def checkRelationArguments (language : LanguageDef.Source) (metaContext : MetaContext) :
    List Pattern → List TypeExpr → Bool
  | [], [] => true
  | argument :: arguments, type :: types =>
      checkScopedHasType language metaContext [] argument type &&
        checkRelationArguments language metaContext arguments types
  | _, _ => false

theorem relationArguments_of_check {language : LanguageDef.Source} {metaContext : MetaContext} :
    ∀ {arguments : List Pattern} {types : List TypeExpr},
      checkRelationArguments language metaContext arguments types = true →
        List.Forall₂ (ScopedHasType language metaContext []) arguments types
  | [], [], _ => .nil
  | [], _ :: _, checked => by simp [checkRelationArguments] at checked
  | _ :: _, [], checked => by simp [checkRelationArguments] at checked
  | _ :: _, _ :: _, checked => by
      simp only [checkRelationArguments, Bool.and_eq_true] at checked
      exact .cons (checkScopedHasType_sound checked.1) (relationArguments_of_check checked.2)

/-- Check a typing of a premise.  A step premise is checked at the supplied
binders and type; the other premises do not read them. -/
def checkPremiseTyping (language : LanguageDef.Source) (signatures : List LogicRelationDecl)
    (scope : BinderScope) (typeContext : List (String × TypeExpr)) (bound : List TypeExpr)
    (type : TypeExpr) : Premise → Bool
  | .congruence source target =>
      checkScopedHasType language (captureContext scope typeContext) bound source type &&
        source.hasCanonicalBinderMetadata &&
        checkScopedHasType language (captureContext scope typeContext) bound target type
  | .scopedStep step =>
      (type == step.resultType) &&
        checkScopedHasType language (captureContext scope typeContext) bound step.source type &&
        step.source.hasCanonicalBinderMetadata &&
        checkScopedHasType language (captureContext scope typeContext) bound step.target type
  | .relationQuery relation arguments =>
      match relationArgTypes? signatures relation arguments.length with
      | some argTypes =>
          checkRelationArguments language (captureContext scope typeContext) arguments argTypes
      | none => false
  | .freshness _ => true
  | .forAll collection parameter body =>
      match FreeTypeContext.ofList typeContext collection with
      | some (.collection _ elementType) =>
          decide (scope parameter = scope collection) &&
            checkPremiseTyping language signatures scope ((parameter, elementType) :: typeContext)
              bound type body
      | _ => false

theorem premiseTyping_of_check {language : LanguageDef.Source} {signatures : List LogicRelationDecl}
    {scope : BinderScope} {typeContext : List (String × TypeExpr)} {bound : List TypeExpr}
    {type : TypeExpr} {premise : Premise}
    (checked : checkPremiseTyping language signatures scope typeContext bound type premise =
      true) :
    PremiseTyping language signatures scope typeContext bound premise := by
  induction premise generalizing typeContext with
  | congruence source target =>
      simp only [checkPremiseTyping, Bool.and_eq_true] at checked
      exact .congruence ⟨checkScopedHasType_sound checked.1.1, checked.1.2,
        checkScopedHasType_sound checked.2⟩
  | scopedStep step =>
      simp only [checkPremiseTyping, Bool.and_eq_true, beq_iff_eq] at checked
      obtain ⟨⟨⟨same, sourceTyped⟩, canonical⟩, targetTyped⟩ := checked
      subst type
      exact .scopedStep ⟨checkScopedHasType_sound sourceTyped, canonical,
        checkScopedHasType_sound targetTyped⟩
  | relationQuery relation arguments =>
      simp only [checkPremiseTyping] at checked
      split at checked
      · exact .relationQuery ‹_› (relationArguments_of_check checked)
      · cases checked
  | freshness condition => exact .freshness
  | forAll collection parameter body bodyTyped =>
      simp only [checkPremiseTyping] at checked
      split at checked
      · rename_i kind elementType declared
        simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
        exact .forAll declared checked.1 (bodyTyped checked.2)
      · cases checked

/-- **A premise's typing survives a context with more lookups.** -/
theorem PremiseTyping.mono {language : LanguageDef.Source} {signatures : List LogicRelationDecl}
    {scope : BinderScope} :
    ∀ {first : List (String × TypeExpr)} {binders : List TypeExpr} {premise : Premise},
      PremiseTyping language signatures scope first binders premise →
      ∀ {second : List (String × TypeExpr)},
        (∀ name sort, FreeTypeContext.ofList first name = some sort →
          FreeTypeContext.ofList second name = some sort) →
        PremiseTyping language signatures scope second binders premise := by
  intro first binders premise typed
  induction typed with
  | congruence stepTyped =>
      intro second larger
      exact .congruence ⟨stepTyped.sourceTyped.mono (captureContext_mono larger), stepTyped.sourceCanonical,
        stepTyped.targetTyped.mono (captureContext_mono larger)⟩
  | scopedStep stepTyped =>
      intro second larger
      exact .scopedStep ⟨stepTyped.sourceTyped.mono (captureContext_mono larger), stepTyped.sourceCanonical,
        stepTyped.targetTyped.mono (captureContext_mono larger)⟩
  | relationQuery found argumentsTyped =>
      intro second larger
      exact .relationQuery found (argumentsTyped.imp fun _ _ typed => typed.mono (captureContext_mono larger))
  | freshness =>
      intro second _
      exact .freshness
  | @forAll typeContext bound collection parameter body kind elementType declared sameScope _ bodyHypothesis =>
      intro second larger
      refine .forAll (larger _ _ declared) sameScope (bodyHypothesis fun name sort lookup => ?_)
      by_cases isParameter : parameter = name
      · subst isParameter
        simpa [FreeTypeContext.ofList] using lookup
      · simp only [FreeTypeContext.ofList, isParameter, ite_false] at lookup ⊢
        exact larger name sort lookup

/-- Check sorted bindings: each declared value is an object term of its declared
type in its scope and the ambient binders. -/
def checkSortedBindings (language : LanguageDef.Source) (free : FreeTypeContext)
    (bound : List TypeExpr) (scope : BinderScope) (typeContext : List (String × TypeExpr))
    (bindings : Bindings) : Bool :=
  typeContext.all fun entry =>
    checkOpenPatternWellSorted language free (scope entry.1 ++ bound) entry.2
      (applyBindings bindings (.fvar entry.1))

theorem checkSortedBindings_eq_true_iff {language : LanguageDef.Source} {free : FreeTypeContext}
    {bound : List TypeExpr} {scope : BinderScope} {typeContext : List (String × TypeExpr)}
    {bindings : Bindings} :
    checkSortedBindings language free bound scope typeContext bindings = true ↔
      SortedBindings language free bound scope typeContext bindings := by
  rw [checkSortedBindings, List.all_eq_true]
  constructor
  · intro checked name type member
    exact checkOpenPatternWellSorted_sound (checked (name, type) member)
  · intro sorted entry member
    exact checkOpenPatternWellSorted_complete (sorted entry.1 entry.2 member)

theorem sortedBindings_of_check {language : LanguageDef.Source} {free : FreeTypeContext}
    {bound : List TypeExpr} {scope : BinderScope} {typeContext : List (String × TypeExpr)}
    {bindings : Bindings}
    (checked : checkSortedBindings language free bound scope typeContext bindings = true) :
    SortedBindings language free bound scope typeContext bindings :=
  checkSortedBindings_eq_true_iff.mp checked

/-- Check that every rest of a pattern is bound to a collection value. -/
def checkRestsSpliced (pattern : Pattern) (bindings : Bindings) : Bool :=
  (restNames pattern).all fun name =>
    match applyBindings bindings (.fvar name) with
    | .collection _ _ none => true
    | _ => false

theorem restsSpliced_of_check {pattern : Pattern} {bindings : Bindings}
    (checked : checkRestsSpliced pattern bindings = true) :
    RestsSpliced pattern bindings := by
  intro name member
  have entry := List.all_eq_true.mp checked name member
  revert entry
  cases applyBindings bindings (.fvar name) with
  | collection kind elements rest =>
      cases rest with
      | none => exact fun _ => ⟨kind, elements, rfl⟩
      | some _ => simp
  | bvar _ => simp
  | fvar _ => simp
  | apply _ _ => simp
  | lambda _ _ => simp
  | multiLambda _ _ _ => simp
  | subst _ _ => simp

theorem checkRestsSpliced_eq_true_iff {pattern : Pattern} {bindings : Bindings} :
    checkRestsSpliced pattern bindings = true ↔ RestsSpliced pattern bindings := by
  refine ⟨restsSpliced_of_check, fun spliced => List.all_eq_true.mpr ?_⟩
  intro name member
  obtain ⟨kind, elements, value⟩ := spliced name member
  rw [value]

/-! ## Helpers of the plain applier -/

section PlainApplier

variable {bindings : Bindings}

private theorem representation_applyBindings :
    ∀ (parameter : TermParam) (pattern : Pattern),
      MatchesParameterRepresentation parameter pattern →
        MatchesParameterRepresentation parameter (applyBindings bindings pattern)
  | .simple _ _, _, _ => trivial
  | .abstractionNamed binderName bodyName type, pattern, represented => by
      obtain ⟨_, body, rfl⟩ :=
        (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp represented
      rw [applyBindings]
      simp [MatchesParameterRepresentation]
  | .multiAbstractionNamed binderNames bodyName type, pattern, represented => by
      obtain ⟨arity, _, body, rfl⟩ :=
        (matchesParameterRepresentation_multiAbstractionNamed_iff _ _ _ _).mp represented
      rw [applyBindings]
      simp [MatchesParameterRepresentation]

private theorem canonicalList_append {front back : List Pattern} :
    Pattern.hasCanonicalBinderMetadataList (front ++ back) =
      (Pattern.hasCanonicalBinderMetadataList front &&
        Pattern.hasCanonicalBinderMetadataList back) := by
  induction front with
  | nil => simp [Pattern.hasCanonicalBinderMetadataList]
  | cons head tail ih =>
      simp [Pattern.hasCanonicalBinderMetadataList, ih, Bool.and_assoc]

private theorem objectList_append {front back : List Pattern} :
    isObjectPatternList (front ++ back) =
      (isObjectPatternList front && isObjectPatternList back) := by
  induction front with
  | nil => simp [isObjectPatternList]
  | cons head tail ih => simp [isObjectPatternList, ih, Bool.and_assoc]

end PlainApplier

/-! ## The plain applier on scoped values

A step premise's source is instantiated by the plain applier.  It does not
lift, so a value captured in its scope is well placed exactly under the
binders of that scope, and a source typed in the capture context instantiates
to an object term. -/

/-- The values that `bindings` gives `names`: each declared name's value is an
object term of its declared type, in its scope and the ambient binders. -/
def ScopedValues (language : LanguageDef.Source) (free : FreeTypeContext) (ambient : List TypeExpr)
    (scope : BinderScope) (typeContext : List (String × TypeExpr)) (bindings : Bindings)
    (names : List String) : Prop :=
  ∀ name ∈ names, ∀ type, FreeTypeContext.ofList typeContext name = some type →
    OpenPatternWellSorted language free (scope name ++ ambient) type
      (applyBindings bindings (.fvar name))

section ScopedInstantiation

variable {language : LanguageDef.Source} {free : FreeTypeContext} {ambient : List TypeExpr}
  {scope : BinderScope} {typeContext : List (String × TypeExpr)} {bindings : Bindings}

/-- A rest used in its scope and bound to a collection value resolves to the
value's elements, of the declared element type. -/
private theorem scoped_rest {bound : List TypeExpr} {kind : CollType}
    {elementType : TypeExpr} :
    ∀ {rest : Option String},
      ScopedRestHasType (captureContext scope typeContext) bound kind elementType rest →
      ScopedValues language free ambient scope typeContext bindings rest.toList →
      (∀ name ∈ rest.toList, ∃ kind' elements,
        applyBindings bindings (.fvar name) = .collection kind' elements none) →
      (restResolution bindings kind rest).2 = none ∧
        ElementsHaveType language free (bound ++ ambient)
          (restResolution bindings kind rest).1 elementType ∧
        Pattern.hasCanonicalBinderMetadataList (restResolution bindings kind rest).1 = true ∧
        isObjectPatternList (restResolution bindings kind rest).1 = true
  | none, _, _, _ => ⟨rfl, .nil _ _, rfl, rfl⟩
  | some name, declared, values, spliced => by
      obtain ⟨scopeEq, lookup⟩ := captureContext_eq_some declared
      subst scopeEq
      obtain ⟨kind', elements, valueEq⟩ := spliced name (by simp)
      have value := values name (by simp) _ lookup
      rw [valueEq] at value
      obtain ⟨typed, canonical, object, _⟩ := value
      have elementsTyped : ElementsHaveType language free (scope name ++ ambient) elements
          elementType ∧ kind' = kind := by
        cases typed with
        | collection elementsTyped => exact ⟨elementsTyped, rfl⟩
      obtain ⟨elementsTyped, rfl⟩ := elementsTyped
      simp only [Pattern.hasCanonicalBinderMetadata] at canonical
      simp only [isObjectPattern, Bool.and_eq_true] at object
      rw [applyBindings] at valueEq
      cases found : bindings.find? (fun entry => entry.1 == name) with
      | none => simp [found] at valueEq
      | some entry =>
          obtain ⟨key, assigned⟩ := entry
          simp only [found] at valueEq
          subst assigned
          simp only [restResolution, found, beq_self_eq_true, ite_true]
          exact ⟨trivial, elementsTyped, canonical, object.2⟩

mutual
  /-- **The substitution lemma of the plain applier, for scoped values.**  A
  schema typed in the capture context, instantiated by values that are object
  terms of their declared types in their scopes and by collection values at
  its rests, is an object term of its type under its own binders and the
  ambient binders. -/
  theorem applyBindings_scoped_typed :
      ∀ {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr},
        ScopedHasType language (captureContext scope typeContext) bound pattern type →
        pattern.hasCanonicalBinderMetadata = true →
        ScopedValues language free ambient scope typeContext bindings pattern.freeFvarNames →
        RestsSpliced pattern bindings →
        OpenPatternWellSorted language free (bound ++ ambient) type (applyBindings bindings pattern)
    | _, _, _, .bvar lookup, _, _, _ => by
        rw [applyBindings]
        refine carrier_of (.bvar ?_) rfl rfl
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp lookup).1]
        exact lookup
    | bound, _, _, @ScopedHasType.fvar _ _ _ name _ lookup, _, values, _ => by
        obtain ⟨scopeEq, declared⟩ := captureContext_eq_some lookup
        subst scopeEq
        exact values name (by simp [Pattern.freeFvarNames]) _ declared
    | _, _, _, .constructor membership shape typedArguments, canonical, values, spliced => by
        simp only [Pattern.hasCanonicalBinderMetadata] at canonical
        obtain ⟨argumentsTyped, argumentsCanonical, argumentsObject⟩ :=
          applyBindings_scoped_arguments typedArguments canonical
            (fun name member => values name (by simpa only [Pattern.freeFvarNames,
                                                  Pattern.freeFvarNamesList_eq_flatMap] using member))
            (fun name member => spliced name (by simpa only [restNames] using member))
        rw [applyBindings]
        exact carrier_of (.constructor membership shape argumentsTyped)
          (by simpa only [Pattern.hasCanonicalBinderMetadata] using argumentsCanonical)
          (by simpa only [isObjectPattern] using argumentsObject)
    | _, _, _, .lambda bodyTyped, canonical, values, spliced => by
        simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at canonical
        have inner := applyBindings_scoped_typed bodyTyped canonical.2
          (fun name member => values name (by simpa only [Pattern.freeFvarNames] using member))
          (fun name member => spliced name (by simpa only [restNames] using member))
        simp only [List.cons_append] at inner
        rw [applyBindings]
        exact carrier_of (.lambda inner.1)
          (by simp only [Pattern.hasCanonicalBinderMetadata, canonical.1, inner.2.1,
            Bool.and_self])
          (by simpa only [isObjectPattern] using inner.2.2.1)
    | _, _, _, .multiLambda bodyTyped, canonical, values, spliced => by
        simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at canonical
        have inner := applyBindings_scoped_typed bodyTyped canonical.2
          (fun name member => values name (by simpa only [Pattern.freeFvarNames] using member))
          (fun name member => spliced name (by simpa only [restNames] using member))
        simp only [List.append_assoc] at inner
        rw [applyBindings]
        exact carrier_of (.multiLambda inner.1)
          (by simp only [Pattern.hasCanonicalBinderMetadata, canonical.1, inner.2.1,
            Bool.and_self])
          (by simpa only [isObjectPattern] using inner.2.2.1)
    | _, _, _, .subst bodyTyped replacementTyped, canonical, values, spliced => by
        simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at canonical
        have bodyInner := applyBindings_scoped_typed bodyTyped canonical.1
          (fun name member => values name (by simp [Pattern.freeFvarNames, member]))
          (fun name member => spliced name (by simp [restNames, member]))
        have replacementInner := applyBindings_scoped_typed replacementTyped canonical.2
          (fun name member => values name (by simp [Pattern.freeFvarNames, member]))
          (fun name member => spliced name (by simp [restNames, member]))
        simp only [List.cons_append] at bodyInner
        rw [applyBindings]
        exact carrier_of (HasType.instantiateBVar bodyInner.1 replacementInner.1)
          (instantiateBVarAt_canonical 0 bodyInner.2.1 replacementInner.2.1)
          (instantiateBVarAt_objects 0 bodyInner.2.2.1 replacementInner.2.2.1)
    | _, _, _, .collection typedElements typedRest, canonical, values, spliced => by
        simp only [Pattern.hasCanonicalBinderMetadata] at canonical
        obtain ⟨elementsTyped, elementsCanonical, elementsObject⟩ :=
          applyBindings_scoped_elements typedElements canonical
            (fun name member => values name (by simp [Pattern.freeFvarNames, member]))
            (fun name member => spliced name (by simp [restNames, member]))
        obtain ⟨resolved, splicedTyped, splicedCanonical, splicedObject⟩ :=
          scoped_rest typedRest
            (fun name member => values name (by simp [Pattern.freeFvarNames, member]))
            (fun name member => spliced name (by simp [restNames, member]))
        rw [applyBindings_collection, resolved]
        exact carrier_of (.collection (elements_append elementsTyped splicedTyped))
          (by simpa only [Pattern.hasCanonicalBinderMetadata, canonicalList_append,
            Bool.and_eq_true] using And.intro elementsCanonical splicedCanonical)
          (by simpa only [isObjectPattern, Option.isNone_none, Bool.true_and,
            objectList_append, Bool.and_eq_true] using And.intro elementsObject splicedObject)
    | _, _, _, .collectionConstructor membership parameterShape typedElements typedRest,
        canonical, values, spliced => by
        simp only [Pattern.hasCanonicalBinderMetadata] at canonical
        obtain ⟨elementsTyped, elementsCanonical, elementsObject⟩ :=
          applyBindings_scoped_elements typedElements canonical
            (fun name member => values name (by simp [Pattern.freeFvarNames, member]))
            (fun name member => spliced name (by simp [restNames, member]))
        obtain ⟨resolved, splicedTyped, splicedCanonical, splicedObject⟩ :=
          scoped_rest typedRest
            (fun name member => values name (by simp [Pattern.freeFvarNames, member]))
            (fun name member => spliced name (by simp [restNames, member]))
        rw [applyBindings_collection, resolved]
        exact carrier_of (.collectionConstructor membership parameterShape
            (elements_append elementsTyped splicedTyped))
          (by simpa only [Pattern.hasCanonicalBinderMetadata, canonicalList_append,
            Bool.and_eq_true] using And.intro elementsCanonical splicedCanonical)
          (by simpa only [isObjectPattern, Option.isNone_none, Bool.true_and,
            objectList_append, Bool.and_eq_true] using And.intro elementsObject splicedObject)

  theorem applyBindings_scoped_arguments :
      ∀ {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam},
        ScopedArgumentsHaveTypes language (captureContext scope typeContext) bound arguments
          parameters →
        Pattern.hasCanonicalBinderMetadataList arguments = true →
        ScopedValues language free ambient scope typeContext bindings
          (arguments.flatMap Pattern.freeFvarNames) →
        (∀ name ∈ restNamesList arguments, ∃ kind elements,
          applyBindings bindings (.fvar name) = .collection kind elements none) →
        ArgumentsHaveTypes language free (bound ++ ambient)
            (arguments.map (applyBindings bindings)) parameters ∧
          Pattern.hasCanonicalBinderMetadataList (arguments.map (applyBindings bindings)) = true ∧
          isObjectPatternList (arguments.map (applyBindings bindings)) = true
    | _, _, _, .nil, _, _, _ => ⟨.nil, rfl, rfl⟩
    | _, _, _, .cons representation expected typedArgument typedArguments, canonical, values,
        spliced => by
        simp only [Pattern.hasCanonicalBinderMetadataList, Bool.and_eq_true] at canonical
        have head := applyBindings_scoped_typed typedArgument canonical.1
          (fun name member => values name (by simp [member]))
          (fun name member => spliced name (by simp [restNamesList, member]))
        have tail := applyBindings_scoped_arguments typedArguments canonical.2
          (fun name member => values name (by simp [List.flatMap_cons, member]))
          (fun name member => spliced name (by simp [restNamesList, member]))
        refine ⟨.cons (representation_applyBindings _ _ representation) expected head.1 tail.1,
          ?_, ?_⟩
        · simp only [List.map_cons, Pattern.hasCanonicalBinderMetadataList, head.2.1,
            tail.2.1, Bool.and_self]
        · simp only [List.map_cons, isObjectPatternList, head.2.2.1, tail.2.2, Bool.and_self]

  theorem applyBindings_scoped_elements :
      ∀ {bound : List TypeExpr} {elements : List Pattern} {elementType : TypeExpr},
        ScopedElementsHaveType language (captureContext scope typeContext) bound elements
          elementType →
        Pattern.hasCanonicalBinderMetadataList elements = true →
        ScopedValues language free ambient scope typeContext bindings
          (elements.flatMap Pattern.freeFvarNames) →
        (∀ name ∈ restNamesList elements, ∃ kind values,
          applyBindings bindings (.fvar name) = .collection kind values none) →
        ElementsHaveType language free (bound ++ ambient)
            (elements.map (applyBindings bindings)) elementType ∧
          Pattern.hasCanonicalBinderMetadataList (elements.map (applyBindings bindings)) = true ∧
          isObjectPatternList (elements.map (applyBindings bindings)) = true
    | _, _, _, .nil _ _, _, _, _ => ⟨.nil _ _, rfl, rfl⟩
    | _, _, _, .cons typedElement typedElements, canonical, values, spliced => by
        simp only [Pattern.hasCanonicalBinderMetadataList, Bool.and_eq_true] at canonical
        have head := applyBindings_scoped_typed typedElement canonical.1
          (fun name member => values name (by simp [member]))
          (fun name member => spliced name (by simp [restNamesList, member]))
        have tail := applyBindings_scoped_elements typedElements canonical.2
          (fun name member => values name (by simp [List.flatMap_cons, member]))
          (fun name member => spliced name (by simp [restNamesList, member]))
        refine ⟨.cons head.1 tail.1, ?_, ?_⟩
        · simp only [List.map_cons, Pattern.hasCanonicalBinderMetadataList, head.2.1,
            tail.2.1, Bool.and_self]
        · simp only [List.map_cons, isObjectPatternList, head.2.2.1, tail.2.2, Bool.and_self]
end

end ScopedInstantiation


/-! ## Sorted equation instances produce object terms

An instance at a typed place is the sorted firing of one orientation of its
equation, read as a rule: its produced side is typed in the context of the
scope-correct applier, the values are object terms of their declared types in
their scopes over the place's binders, and the rests splice, so the rule
applier's substitution lemma puts the target in the carrier of the place. -/

open EquationSemantics (SortedEquationInstance SortedEquationInstanceAt SortedDerivedInstance
  SortedEquationGenerator SortedEquationContextStep SortedEquationEquiv)

/-- **Preservation for sorted equation instances, in both directions.**  The
target of an instance at a typed place is an object term of the place: a value
captured outside a binder and used under it is lifted across it, and a declared
occurrence renames the binders of its value as its declaration states. -/
theorem sortedEquationInstance_produces {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
    (sorted : SortedEquationInstance base language bound type source target) :
    OpenPatternWellSorted language FreeTypeContext.empty bound type target := by
  obtain ⟨_, instance'⟩ := sorted
  cases instance' with
  | oriented _ _ _ _ _ typed sorted spliced applied =>
      rw [← applied]
      exact applyBindingsForRule_typed typed sorted spliced
  | declared _ _ premiseFree declared _ _ typed sorted spliced reduct =>
      exact typed.reduct_wellSorted
        (by rw [Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution.orientedRule_premises]; exact premiseFree)
        declared sorted spliced reduct

/-- **A generator at a typed place keeps the type of its place.** -/
theorem sortedEquationGenerator_target_typed {base : BasePremiseEvaluator}
    {language : LanguageDef.Source} {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
    (generator : SortedEquationGenerator base language bound type source target)
    (typed : HasType language FreeTypeContext.empty bound source type) :
    HasType language FreeTypeContext.empty bound target type :=
  generator.elim (fun sorted => (sortedEquationInstance_produces sorted).1)
    (fun derived => derived.target_typed typed)

/-- **A generator at a typed place relates object patterns exactly to object
patterns, and canonically bound patterns exactly to canonically bound
patterns.**  An authored instance relates object terms of its place; a derived
law moves elements between collections without changing them. -/
theorem sortedEquationGenerator_profile {base : BasePremiseEvaluator}
    {language : LanguageDef.Source} {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
    (generator : SortedEquationGenerator base language bound type source target) :
    (isObjectPattern source = true ↔ isObjectPattern target = true) ∧
      (source.hasCanonicalBinderMetadata = true ↔ target.hasCanonicalBinderMetadata = true) := by
  rcases generator with sorted | derived
  · obtain ⟨_, sourceCanonical, sourceObject, _⟩ := sorted.source_object
    obtain ⟨_, targetCanonical, targetObject, _⟩ := sortedEquationInstance_produces sorted
    exact ⟨iff_of_true sourceObject targetObject, iff_of_true sourceCanonical targetCanonical⟩
  · have raw := EquationSemantics.derivedInstance_of_sorted derived
    exact ⟨raw.isObjectPattern_iff, raw.hasCanonicalBinderMetadata_iff⟩

/-- **A typed step keeps the carrier of its place, in both directions.**  The
descent types the source, the replacement types the target at the same binder
context and type, and the generator keeps the object form and the binder
metadata of the hole, so of the whole term. -/
theorem sortedEquationContextStep_carrier_iff {base : BasePremiseEvaluator}
    {language : LanguageDef.Source} {bound : List TypeExpr} {type : TypeExpr} {left right : Pattern}
    (step : SortedEquationContextStep base language bound type left right) :
    OpenPatternWellSorted language FreeTypeContext.empty bound type left ↔
      OpenPatternWellSorted language FreeTypeContext.empty bound type right := by
  cases step with
  | inContext context selected compatible generator =>
      have leftTyped := selected.source_typed
      have rightTyped := selected.replace compatible
        (sortedEquationGenerator_target_typed generator selected.focus_typed)
      obtain ⟨objectIff, canonicalIff⟩ := sortedEquationGenerator_profile generator
      constructor
      · rintro ⟨_, canonical, object, _⟩
        exact ⟨rightTyped,
          BagNormalForm.hasCanonicalBinderMetadata_fill_replace context canonical canonicalIff.mp,
          BagNormalForm.isObjectPattern_fill_replace context object objectIff.mp,
          rightTyped.isWellScopedAt⟩
      · rintro ⟨_, canonical, object, _⟩
        exact ⟨leftTyped,
          BagNormalForm.hasCanonicalBinderMetadata_fill_replace context canonical canonicalIff.mpr,
          BagNormalForm.isObjectPattern_fill_replace context object objectIff.mpr,
          leftTyped.isWellScopedAt⟩

/-- **A sorted path from an object term stays among the object terms** of its
binder context and type. -/
theorem sortedPath_carrier_iff {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {bound : List TypeExpr} {type : TypeExpr} {left right : Pattern}
    (path : Relation.EqvGen (SortedEquationContextStep base language bound type) left right) :
    OpenPatternWellSorted language FreeTypeContext.empty bound type left ↔
      OpenPatternWellSorted language FreeTypeContext.empty bound type right := by
  induction path with
  | rel _ _ step => exact sortedEquationContextStep_carrier_iff step
  | refl _ => exact Iff.rfl
  | symm _ _ _ inductionHypothesis => exact inductionHypothesis.symm
  | trans _ _ _ _ _ first second => exact first.trans second

/-! ## The object-term carrier and its equational theory

The disciplined equation theory places a generator only at a hole whose type is
the generator's, through a typing descent of the context, so each of its steps
relates two terms of one binder context and type, and keeps the carrier of that
place in both directions.  The equational theory of the carrier is the closure
of the generator steps between carrier terms, and it loses no path of the
disciplined theory at that place: a path from a carrier term never leaves the
carrier. -/

/-- The object terms of one type under one binder context, closed in free
atoms: the carrier of the sorted theory. -/
abbrev ObjectTerm (language : LanguageDef.Source) (bound : List TypeExpr) (type : TypeExpr) :=
  OpenPattern language FreeTypeContext.empty bound type

/-- One typed step between two carrier terms. -/
def ObjectEquationStep (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (bound : List TypeExpr) (type : TypeExpr) (left right : ObjectTerm language bound type) :
    Prop :=
  SortedEquationContextStep base language bound type left.1 right.1

/-- The equational theory of the carrier. -/
def objectEquations (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (bound : List TypeExpr) (type : TypeExpr) : Setoid (ObjectTerm language bound type) where
  r := Relation.EqvGen (ObjectEquationStep base language bound type)
  iseqv :=
    ⟨Relation.EqvGen.refl,
      fun relation => Relation.EqvGen.symm _ _ relation,
      fun first second => Relation.EqvGen.trans _ _ _ first second⟩

/-- **Restricting the generators to the carrier loses no path.**  A typed path
between two carrier terms runs through carrier terms only, so it is a path of
the carrier's theory. -/
theorem objectEquations_iff {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {bound : List TypeExpr} {type : TypeExpr} (left right : ObjectTerm language bound type) :
    (objectEquations base language bound type).r left right ↔
      Relation.EqvGen (SortedEquationContextStep base language bound type) left.1 right.1 := by
  constructor
  · intro equivalent
    induction equivalent with
    | rel _ _ step => exact Relation.EqvGen.rel _ _ step
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ inductionHypothesis => exact Relation.EqvGen.symm _ _ inductionHypothesis
    | trans _ _ _ _ _ first second => exact Relation.EqvGen.trans _ _ _ first second
  have lifted : ∀ {first second : Pattern},
      Relation.EqvGen (SortedEquationContextStep base language bound type) first second →
      ∀ (firstObject : OpenPatternWellSorted language FreeTypeContext.empty bound type first),
        ∃ secondObject : OpenPatternWellSorted language FreeTypeContext.empty bound type second,
          (objectEquations base language bound type).r ⟨first, firstObject⟩
            ⟨second, secondObject⟩ := by
    intro first second path
    induction path with
    | rel first second step =>
        intro firstObject
        exact ⟨(sortedEquationContextStep_carrier_iff step).mp firstObject,
          Relation.EqvGen.rel _ _ step⟩
    | refl first => exact fun firstObject => ⟨firstObject, Relation.EqvGen.refl _⟩
    | symm first second path inductionHypothesis =>
        intro secondObject
        have firstObject := (sortedPath_carrier_iff path).mpr secondObject
        obtain ⟨_, objectPath⟩ := inductionHypothesis firstObject
        exact ⟨firstObject, Relation.EqvGen.symm _ _ objectPath⟩
    | trans first middle last _ _ firstHypothesis secondHypothesis =>
        intro firstObject
        obtain ⟨middleObject, firstPath⟩ := firstHypothesis firstObject
        obtain ⟨lastObject, secondPath⟩ := secondHypothesis middleObject
        exact ⟨lastObject, Relation.EqvGen.trans _ _ _ firstPath secondPath⟩
  intro path
  obtain ⟨_, objectPath⟩ := lifted path left.2
  exact objectPath

/-- At the empty binder context the carrier's theory is contained in the
disciplined theory of closed terms. -/
theorem sortedEquationEquiv_of_objectEquations {base : BasePremiseEvaluator}
    {language : LanguageDef.Source} {type : TypeExpr} {left right : ObjectTerm language [] type}
    (equivalent : (objectEquations base language [] type).r left right) :
    SortedEquationEquiv base language left.1 right.1 := by
  induction equivalent with
  | rel _ _ step => exact Relation.EqvGen.rel _ _ ⟨type, step⟩
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ inductionHypothesis => exact Relation.EqvGen.symm _ _ inductionHypothesis
  | trans _ _ _ _ _ first second => exact Relation.EqvGen.trans _ _ _ first second

/-! ## The sorted theory of a presentation -/

/-- One sorted rewrite between carrier terms, with changes of representative in
the carrier's equational theory at both ends. -/
def ObjectStep (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (bound : List TypeExpr) (type : TypeExpr) (source target : ObjectTerm language bound type) :
    Prop :=
  ∃ redex contractum : ObjectTerm language bound type,
    (objectEquations base language bound type).r source redex ∧
      SortedStep base language FreeTypeContext.empty bound type redex.1 contractum.1 ∧
      (objectEquations base language bound type).r contractum target

/-- **The sorted GSLT of a presentation** at one type and binder context: the
object terms of the type, the carrier's equational theory, and the sorted step
modulo it. -/
def objectGSLT (base : BasePremiseEvaluator) (language : LanguageDef.Source)
    (bound : List TypeExpr) (type : TypeExpr) : Mettapedia.GSLT.GSLT where
  Term := ObjectTerm language bound type
  equations := objectEquations base language bound type
  rewrites := ObjectStep base language bound type
  rewrites_resp_left := by
    intro source source' target sourceEquivalent
    rintro ⟨redex, contractum, redexEquivalent, step, targetEquivalent⟩
    refine ⟨target, ⟨redex, contractum, ?_, step, targetEquivalent⟩, ?_⟩
    · exact (objectEquations base language bound type).iseqv.trans
        ((objectEquations base language bound type).iseqv.symm sourceEquivalent) redexEquivalent
    · exact (objectEquations base language bound type).iseqv.refl target
  rewrites_resp_right := by
    rintro source target target' ⟨redex, contractum, redexEquivalent, step,
      targetEquivalent⟩ targetsEquivalent
    exact ⟨redex, contractum, redexEquivalent, step,
      (objectEquations base language bound type).iseqv.trans targetEquivalent targetsEquivalent⟩

/-- **The carrier loses no sorted step**: every sorted step from a carrier term
is a rewrite of the sorted GSLT, its target being a carrier term. -/
theorem objectGSLT_step_of_sortedStep {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {bound : List TypeExpr} {type : TypeExpr} (source : ObjectTerm language bound type)
    {target : Pattern}
    (step : SortedStep base language FreeTypeContext.empty bound type source.1 target) :
    (objectGSLT base language bound type).Step source ⟨target, sortedStep_preserves step⟩ :=
  ⟨source, ⟨target, sortedStep_preserves step⟩,
    (objectEquations base language bound type).iseqv.refl source, step,
    (objectEquations base language bound type).iseqv.refl _⟩

/-- **The sorted GSLT of closed terms is a sub-theory of the disciplined one** on
the underlying patterns: its rewrites are rewrites of
`gsltModuloSortedEquations`. -/
theorem stepModuloSortedEquations_of_objectStep {base : BasePremiseEvaluator}
    {language : LanguageDef.Source} {type : TypeExpr} {source target : ObjectTerm language [] type}
    (step : (objectGSLT base language [] type).Step source target) :
    EquationSemantics.StepModuloSortedEquations base language source.1 target.1 := by
  obtain ⟨redex, contractum, redexEquivalent, sortedStep, targetEquivalent⟩ := step
  exact ⟨redex.1, contractum.1, sortedEquationEquiv_of_objectEquations redexEquivalent,
    step_of_sortedStep sortedStep, sortedEquationEquiv_of_objectEquations targetEquivalent⟩

section CaptureKeeping

variable {language : LanguageDef.Source} {lhs : Pattern} {scope : BinderScope} {typeContext : List (String × TypeExpr)}

/-- A use the scope-correct applier's binder convention permits stands under at least the binders its metavariable is
captured under. -/
theorem captureDepth_le_of_ruleUseContext {bound : List TypeExpr} {name : String} {type : TypeExpr}
    (lookup : ruleUseContext lhs scope typeContext bound name = some type) :
    (captureDepth name 0 lhs).all (fun captured => decide (captured ≤ bound.length)) = true := by
  obtain ⟨use, -⟩ := ruleUseContext_eq_some lookup
  cases captured : captureDepth name 0 lhs with
  | none => rfl
  | some depth =>
      simp only [scopedUse, captured, Bool.and_eq_true, beq_iff_eq, List.isSuffixOf_iff_suffix] at use
      simp only [Option.all_some, decide_eq_true_eq]
      rw [← use.1]
      exact use.2.length_le

/-- The rest of a typed collection is used under at least its capture binders. -/
theorem keepsCaptureDepthsRest {bound : List TypeExpr} {kind : CollType} {elementType : TypeExpr}
    {rest : Option String} {path : List Nat} {elements : List Pattern}
    (typed : ScopedRestHasType (ruleUseContext lhs scope typeContext) bound kind elementType rest) :
    ∀ entry ∈ rest.toList.map (fun name => (⟨⟨name, .right, path ++ [elements.length],
        Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.captureSpine 0 bound.length⟩, bound.length, some kind⟩ :
          Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.SpineOccurrence)),
      (captureDepth entry.occurrence.name 0 lhs).all (fun captured => decide (captured ≤ entry.depth)) = true := by
  cases rest with
  | none => simp
  | some name =>
      intro entry inside
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at inside
      subst inside
      exact captureDepth_le_of_ruleUseContext typed

mutual
  /-- **A pattern typed under the applier's binder convention uses each metavariable under at least its capture
  binders.** -/
  theorem keepsCaptureDepths :
      ∀ {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr} {path : List Nat},
        ScopedHasType language (ruleUseContext lhs scope typeContext) bound pattern type →
        ∀ entry ∈ Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrences (fun _ => 0) .right path
            bound.length pattern,
          (captureDepth entry.occurrence.name 0 lhs).all (fun captured => decide (captured ≤ entry.depth)) = true
    | _, _, _, _, .bvar _ => by simp [Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrences]
    | _, _, _, _, .fvar lookup => by
        intro entry inside
        simp only [Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrences, List.mem_singleton] at inside
        subst inside
        exact captureDepth_le_of_ruleUseContext lookup
    | _, _, _, path, .constructor _ _ typedArguments => by
        simp only [Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrences]
        exact keepsCaptureDepthsArguments (path := path) (index := 0) typedArguments
    | _, _, _, path, .lambda bodyTyped => by
        have inner := keepsCaptureDepths (path := path ++ [0]) bodyTyped
        simp only [List.length_cons] at inner
        simpa only [Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrences] using inner
    | _, _, _, path, @ScopedHasType.multiLambda _ _ bound arity _ _ _ _ bodyTyped => by
        have inner := keepsCaptureDepths (path := path ++ [0]) bodyTyped
        rw [List.length_append, List.length_replicate, Nat.add_comm] at inner
        simpa only [Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrences] using inner
    | _, _, _, path, .subst bodyTyped replacementTyped => by
        have inner := keepsCaptureDepths (path := path ++ [0]) bodyTyped
        have outer := keepsCaptureDepths (path := path ++ [1]) replacementTyped
        simp only [List.length_cons] at inner
        intro entry inside
        simp only [Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrences, List.mem_append] at inside
        rcases inside with inside | inside
        · exact inner entry inside
        · exact outer entry inside
    | _, _, _, path, .collection typedElements typedRest => by
        intro entry inside
        simp only [Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrences, List.mem_append] at inside
        rcases inside with inside | inside
        · exact keepsCaptureDepthsElements (path := path) (index := 0) typedElements entry inside
        · exact keepsCaptureDepthsRest typedRest entry inside
    | _, _, _, path, .collectionConstructor _ _ typedElements typedRest => by
        intro entry inside
        simp only [Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrences, List.mem_append] at inside
        rcases inside with inside | inside
        · exact keepsCaptureDepthsElements (path := path) (index := 0) typedElements entry inside
        · exact keepsCaptureDepthsRest typedRest entry inside

  theorem keepsCaptureDepthsArguments :
      ∀ {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam} {path : List Nat}
        {index : Nat},
        ScopedArgumentsHaveTypes language (ruleUseContext lhs scope typeContext) bound arguments parameters →
        ∀ entry ∈ Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrencesList (fun _ => 0) .right path
            bound.length index arguments,
          (captureDepth entry.occurrence.name 0 lhs).all (fun captured => decide (captured ≤ entry.depth)) = true
    | _, _, _, _, _, .nil => by simp [Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrencesList]
    | _, _, _, path, index, .cons _ _ typed typedRest => by
        intro entry inside
        simp only [Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrencesList, List.mem_append] at inside
        rcases inside with inside | inside
        · exact keepsCaptureDepths (path := path ++ [index]) typed entry inside
        · exact keepsCaptureDepthsArguments (path := path) (index := index + 1) typedRest entry inside

  theorem keepsCaptureDepthsElements :
      ∀ {bound : List TypeExpr} {elements : List Pattern} {elementType : TypeExpr} {path : List Nat} {index : Nat},
        ScopedElementsHaveType language (ruleUseContext lhs scope typeContext) bound elements elementType →
        ∀ entry ∈ Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrencesList (fun _ => 0) .right path
            bound.length index elements,
          (captureDepth entry.occurrence.name 0 lhs).all (fun captured => decide (captured ≤ entry.depth)) = true
    | _, _, _, _, _, .nil _ _ => by simp [Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrencesList]
    | _, _, _, path, index, .cons typed typedRest => by
        intro entry inside
        simp only [Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrencesList, List.mem_append] at inside
        rcases inside with inside | inside
        · exact keepsCaptureDepths (path := path ++ [index]) typed entry inside
        · exact keepsCaptureDepthsElements (path := path) (index := index + 1) typedRest entry inside
end

end CaptureKeeping

/-- **A typed rule without premises uses every value under at least its capture binders**, so the scope-correct
applier never needs to lower one. -/
theorem RuleTyping.keepsCaptures {language : LanguageDef.Source} {rule : RewriteRule} {scope : BinderScope} {type : TypeExpr}
    (typed : RuleTyping language rule scope type) (quiet : rule.premises = []) :
    Mettapedia.OSLF.MeTTaIL.ReferenceStep.keepsCaptures (Mettapedia.OSLF.MeTTaIL.ReferenceStep.captureSites rule)
      rule.right = true := by
  have sites : ∀ name, captureDepth name 0 (Mettapedia.OSLF.MeTTaIL.ReferenceStep.captureSites rule) =
      captureDepth name 0 rule.left := by
    intro name
    simp only [Mettapedia.OSLF.MeTTaIL.ReferenceStep.captureSites, Mettapedia.OSLF.MeTTaIL.ReferenceStep.captureSitesOf,
      quiet, List.foldl_nil, captureDepth, captureDepthList]
    cases captureDepth name 0 rule.left <;> rfl
  simp only [Mettapedia.OSLF.MeTTaIL.ReferenceStep.keepsCaptures, List.all_eq_true, sites]
  exact keepsCaptureDepths (path := []) typed.right

end Mettapedia.GSLT.LanguageDef.SortedRewriting
