module

public import Mettapedia.GSLT.LanguageDef.SortedStepControls
public import Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderTyping
public import Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderScopedInstance
public import Mettapedia.OSLF.Framework.GeneralCanonicalQueryAgreement

/-!
# Matching delivers sorted values

The sorted step checks its bindings.  This module shows that the check is not
stricter than the matcher: matching a typed left side against an object term of
the left side's type binds every variable to an object term of its declared
type, in its scope, and every rest to a collection value of its declared
collection type.  Bags, sets, vectors and binders are covered; a variable under
binders of the left side is typed at its capture depth.  The constructor case is
the label-determinism argument of `GeneralFirstOrderProjection.matching_captures_typed`,
whose first-order schemas are the scope-free special case; a bare collection
needs in addition that one collection kind and one result sort select one
element type (`CollectionChoiceDeterministic`).

Premises extend this by matching too.  A step premise's source, typed in the
capture context, instantiates by the plain applier to an object term
(`applyBindings_scoped_typed`); its inner step is sorted by induction on the
contextual depth, so its result is an object term, and matching the typed
target against it delivers sorted values.  A relation query is matched against
a row; a base evaluator is sorted (`SortedEvaluator`) when its rows are object
terms of the relation's declared argument types, as the engine's are whenever
its relation environment's rows are (`engineBasePremises_sorted`).  A universal
premise reads its body at each element of a collection bound before it; the
collection's value is sorted, so each element is an object term of the declared
element type, and the body is sorted with the parameter bound to it.  What the
body binds, a variable local to the body among them, is checked inside the body
at the sort the premises are typed at, once per element; the premise passes the
instance's bindings on unchanged.

A rest of the right side is either matched as a rest, by the left side or a
premise, or is a variable bound as a whole value.  The value of such a variable
is an object term of its collection type, and splices exactly when it is a
collection value: always in a context with no variable of a collection type
(`collectionFreeContexts`), and not over a free atom of that type
(`atom_raw_step_not_sorted`).  The theorem is therefore stated over a family of
contexts closed under the binders of the step premises.

The premises are read along a state of what is bound (`PremiseState`): matching
starts it (`PremiseState.of_match`), each premise extends it (`premise_sorted`),
and a match-sorted rule's final state sorts its instance (`MatchSorted.final_sorted`).

**The step at a sort.**  A step relation lives at a sort, and the step from an
object term of a sort reads only the rules typed there.  A presentation types its
redexes at a sort (`TypesRedexesAt`) when the sort lies in a set of sorts at
which it types its redexes (`TypesRedexesOn`): every rule matching an object term
of a sort of the set has a match-sorted typing at that sort, whose step premises
lie at sorts of the set (`RuleTypesRedexesOn`, `StepSortsIn`).  Consequently, for
a validated presentation that types its redexes at a sort over a family of
contexts, and a sorted base evaluator, the reference step from an object term of
that sort in a context of the family and the sorted step at the sort coincide
(`TypesRedexesAt.step_iff_sortedStep`).  Typing the redexes at every sort is
typing them (`typesRedexesOn_univ`), and a presentation that types its redexes
(`TypesRedexes`) types them at each sort (`TypesRedexes.typesRedexesAt`,
`typesRedexes_iff_forall_typesRedexesAt`), so the reference step from every
object term is the sorted step at its type (`step_iff_sortedStep`).  A sorted
step at a sort fires a rule typed at that sort (`sortedStepAt_rule_typed`): a raw
step from an object term through a rule with no typing at the term's sort is no
step of the relation at that sort.

A rule types its redexes at a set of sorts when its left side is
constructor-headed (`ruleTypesRedexesOn_of_headed`); when it is a collection,
typed at each sort of the set that collection can be read at
(`ruleTypesRedexesOn_of_collection`), so a bag congruence through a variable
element typed at processes types its redexes at the processes; and when it is a
collection with a constructor-headed element, typed at the sorts of the set that
element selects (`ruleTypesRedexesOn_of_collectionHeaded`).  At a base sort, a
typing there suffices for a left side that is constructor-headed or a
collection (`ruleTypesRedexesOn_base`).  A row that is not
an object term of the declared type gives a reference step with no sorted
counterpart (`junk_row_raw_step_not_sorted`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SortedRewriting

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (bindParameter find?_bindParameter captureSites premiseStepDepth?)
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule matchPatternForRule_eq_syntactic)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics (SortedBindings BinderScope)
open Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection (merge_members application_typing Defined
  raw_matching_defined_recursive)
open Mettapedia.OSLF.Framework.GeneralCanonicalAgreement (extends_merge matchRelationArgs_nil_inv
  matchRelationArgs_cons_nil matchRelationArgs_cons_inv matchRelationArgument_cases_recursive)

/-- Matched values typed in their scopes: each binding is an object term of its
variable's declared type, under the variable's scope and the ambient binders. -/
def CapturesScoped (language : LanguageDef.Source) (free : FreeTypeContext) (bound : List TypeExpr)
    (scope : BinderScope) (typeContext : List (String × TypeExpr)) (bindings : Bindings) : Prop :=
  ∀ entry ∈ bindings, ∃ expected, FreeTypeContext.ofList typeContext entry.1 = some expected ∧
    OpenPatternWellSorted language free (scope entry.1 ++ bound) expected entry.2

section Captures

variable {language : LanguageDef.Source} {free : FreeTypeContext} {bound : List TypeExpr}
  {scope : BinderScope} {typeContext : List (String × TypeExpr)}

theorem capturesScoped_merge {first second combined : Bindings}
    (firstTyped : CapturesScoped language free bound scope typeContext first)
    (secondTyped : CapturesScoped language free bound scope typeContext second)
    (merged : mergeBindings first second = some combined) :
    CapturesScoped language free bound scope typeContext combined := by
  intro entry member
  rcases List.mem_append.mp (merge_members merged member) with earlier | later
  · exact firstTyped entry earlier
  · exact secondTyped entry later

private theorem canonicalList_mem {patterns : List Pattern}
    (canonical : Pattern.hasCanonicalBinderMetadataList patterns = true) :
    ∀ pattern ∈ patterns, pattern.hasCanonicalBinderMetadata = true := by
  induction patterns with
  | nil => intro _ member; cases member
  | cons head tail ih =>
      simp only [Pattern.hasCanonicalBinderMetadataList, Bool.and_eq_true] at canonical
      intro pattern member
      rcases List.mem_cons.mp member with rfl | later
      · exact canonical.1
      · exact ih canonical.2 pattern later

private theorem canonicalList_of_mem {patterns : List Pattern}
    (canonical : ∀ pattern ∈ patterns, pattern.hasCanonicalBinderMetadata = true) :
    Pattern.hasCanonicalBinderMetadataList patterns = true := by
  induction patterns with
  | nil => rfl
  | cons head tail ih =>
      simp only [Pattern.hasCanonicalBinderMetadataList, Bool.and_eq_true]
      exact ⟨canonical head (by simp), ih (fun pattern member => canonical pattern (by simp [member]))⟩

/-- The sublist facts the matcher's collection cases need, for a typed object
element list. -/
structure TypedElements (language : LanguageDef.Source) (free : FreeTypeContext)
    (bound : List TypeExpr) (elementType : TypeExpr) (elements : List Pattern) : Prop where
  typed : ∀ element ∈ elements, HasType language free bound element elementType
  canonical : ∀ element ∈ elements, element.hasCanonicalBinderMetadata = true
  object : ∀ element ∈ elements, isObjectPattern element = true

private theorem TypedElements.of {elementType : TypeExpr} {elements : List Pattern}
    (typed : ElementsHaveType language free bound elements elementType)
    (canonical : Pattern.hasCanonicalBinderMetadataList elements = true)
    (object : isObjectPatternList elements = true) :
    TypedElements language free bound elementType elements :=
  ⟨(BagNormalForm.elementsHaveType_iff (language := language)).mp typed, canonicalList_mem canonical,
    (Mettapedia.OSLF.MeTTaIL.GeneralPremise.objectList_iff _).mp object⟩

private theorem TypedElements.sub {elementType : TypeExpr} {elements smaller : List Pattern}
    (typed : TypedElements language free bound elementType elements)
    (subset : ∀ element ∈ smaller, element ∈ elements) :
    TypedElements language free bound elementType smaller :=
  ⟨fun element member => typed.typed element (subset element member),
    fun element member => typed.canonical element (subset element member),
    fun element member => typed.object element (subset element member)⟩

private theorem TypedElements.carrier {elementType : TypeExpr} {element : Pattern}
    {elements : List Pattern} (typed : TypedElements language free bound elementType elements)
    (member : element ∈ elements) :
    OpenPatternWellSorted language free bound elementType element :=
  ⟨typed.typed element member, typed.canonical element member, typed.object element member,
    (typed.typed element member).isWellScopedAt⟩

/-- A collection value of typed object elements is an object term of the
collection type. -/
private theorem TypedElements.collection {kind : CollType} {elementType : TypeExpr}
    {elements : List Pattern} (typed : TypedElements language free bound elementType elements) :
    OpenPatternWellSorted language free bound (.collection kind elementType)
      (.collection kind elements none) :=
  have collectionTyped : HasType language free bound (.collection kind elements none)
      (.collection kind elementType) :=
    .collection ((BagNormalForm.elementsHaveType_iff (language := language)).mpr typed.typed)
  ⟨collectionTyped,
    by simpa only [Pattern.hasCanonicalBinderMetadata] using canonicalList_of_mem typed.canonical,
    by simpa only [isObjectPattern, Option.isNone_none, Bool.true_and] using
      (Mettapedia.OSLF.MeTTaIL.GeneralPremise.objectList_iff _).mpr typed.object,
    collectionTyped.isWellScopedAt⟩

/-- The elements of an object term of a collection type are typed object
elements. -/
private theorem TypedElements.of_collection {kind valueKind : CollType} {elementType : TypeExpr}
    {elements : List Pattern}
    (carrier : OpenPatternWellSorted language free bound (.collection kind elementType)
      (.collection valueKind elements none)) :
    TypedElements language free bound elementType elements := by
  obtain ⟨typed, canonical, object, _⟩ := carrier
  cases typed with
  | collection elementsTyped =>
      exact TypedElements.of elementsTyped
        (by simpa only [Pattern.hasCanonicalBinderMetadata] using canonical)
        (by simpa only [isObjectPattern, Option.isNone_none, Bool.true_and] using object)

/-- **An element of a collection value of a collection type is an object term of
the element type**, in the collection's binder context. -/
theorem collection_element_carrier {kind valueKind : CollType} {elementType : TypeExpr}
    {elements : List Pattern} {element : Pattern}
    (carrier : OpenPatternWellSorted language free bound (.collection kind elementType)
      (.collection valueKind elements none))
    (member : element ∈ elements) :
    OpenPatternWellSorted language free bound elementType element :=
  (TypedElements.of_collection carrier).carrier member

/-- A rest declared at a collection type and captured in its scope, bound to
typed elements, is a sorted capture. -/
private theorem rest_capture {schemaBound : List TypeExpr} {kind : CollType}
    {elementType : TypeExpr} {name : String} {elements : List Pattern}
    (declared : ScopedRestHasType (captureContext scope typeContext) schemaBound kind elementType
      (some name))
    (typed : TypedElements language free (schemaBound ++ bound) elementType elements) :
    CapturesScoped language free bound scope typeContext
      [(name, .collection kind elements none)] := by
  obtain ⟨scopeEq, lookup⟩ := captureContext_eq_some declared
  intro entry member
  rw [List.mem_singleton] at member
  subst member
  refine ⟨_, lookup, ?_⟩
  rw [← scopeEq]
  exact typed.collection

/-- A collection schema and a collection term at one type have one element type,
when one collection kind and one result sort select one element type. -/
private theorem collection_pair (choice : CollectionChoiceDeterministic language)
    {schemaBound : List TypeExpr} {kind : CollType} {schemas targets : List Pattern}
    {rest targetRest : Option String} {type : TypeExpr}
    (schemaTyped : ScopedHasType language (captureContext scope typeContext) schemaBound
      (.collection kind schemas rest) type)
    (targetTyped : HasType language free (schemaBound ++ bound)
      (.collection kind targets targetRest) type) :
    ∃ elementType,
      ScopedElementsHaveType language (captureContext scope typeContext) schemaBound schemas
          elementType ∧
        ScopedRestHasType (captureContext scope typeContext) schemaBound kind elementType rest ∧
        ElementsHaveType language free (schemaBound ++ bound) targets elementType := by
  cases schemaTyped with
  | collection schemaElements schemaRest =>
      rcases hasType_collection_inversion targetTyped with
        ⟨_, typeEq, targetElements⟩ | ⟨_, _, _, _, _, typeEq, _⟩
      · obtain ⟨_, rfl⟩ := TypeExpr.collection.inj typeEq
        exact ⟨_, schemaElements, schemaRest, targetElements⟩
      · cases typeEq
  | collectionConstructor schemaMember schemaShape schemaElements schemaRest =>
      rcases hasType_collection_inversion targetTyped with
        ⟨_, typeEq, _⟩ | ⟨_, _, _, targetMember, targetShape, typeEq, targetElements⟩
      · cases typeEq
      · obtain rfl := choice schemaMember targetMember schemaShape targetShape
          (TypeExpr.base.inj typeEq)
        exact ⟨_, schemaElements, schemaRest, targetElements⟩

mutual
  /-- **Matching delivers sorted values.**  Matching a left side typed with exact
  captures against an object term of the same type, under binders extending the
  schema's own, types every binding in its scope. -/
  theorem matchRel_capturesScoped (valid : language.validate = [])
      (choice : CollectionChoiceDeterministic language) {schema target : Pattern}
      {bindings : Bindings} (matched : MatchRel schema target bindings)
      {schemaBound : List TypeExpr} {type : TypeExpr}
      (schemaTyped : ScopedHasType language (captureContext scope typeContext) schemaBound
        schema type)
      (targetTyped : HasType language free (schemaBound ++ bound) target type)
      (canonical : target.hasCanonicalBinderMetadata = true)
      (object : isObjectPattern target = true) :
      CapturesScoped language free bound scope typeContext bindings := by
    cases matched with
    | fvar =>
        cases schemaTyped with
        | fvar lookup =>
            obtain ⟨scopeEq, declared⟩ := captureContext_eq_some lookup
            intro entry member
            rw [List.mem_singleton] at member
            subst member
            refine ⟨type, declared, ?_⟩
            rw [← scopeEq]
            exact ⟨targetTyped, canonical, object, targetTyped.isWellScopedAt⟩
    | bvar => exact fun _ member => by cases member
    | apply argumentsMatched _ =>
        cases schemaTyped with
        | @constructor _ rule _ member _ schemaArguments =>
            obtain ⟨targetRule, targetMember, targetLabel, targetType, targetArguments⟩ :=
              application_typing targetTyped
            have same : targetRule = rule :=
              List.inj_on_of_nodup_map
                (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil language valid)
                targetMember member targetLabel
            subst same
            exact matchArgs_capturesScoped valid choice argumentsMatched schemaArguments
              targetArguments
              (by simpa only [Pattern.hasCanonicalBinderMetadata] using canonical)
              (by simpa only [isObjectPattern] using object)
    | lambda bodyMatched =>
        cases schemaTyped with
        | lambda schemaBody =>
            cases targetTyped with
            | lambda targetBody =>
                simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at canonical
                exact matchRel_capturesScoped valid choice bodyMatched schemaBody targetBody
                  canonical.2 (by simpa only [isObjectPattern] using object)
    | multiLambda bodyMatched =>
        cases schemaTyped with
        | multiLambda schemaBody =>
            cases targetTyped with
            | multiLambda targetBody =>
                simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at canonical
                exact matchRel_capturesScoped valid choice bodyMatched schemaBody
                  (by simpa only [List.append_assoc] using targetBody) canonical.2
                  (by simpa only [isObjectPattern] using object)
    | collection _ bagMatched =>
        simp only [isObjectPattern, Bool.and_eq_true] at object
        simp only [Pattern.hasCanonicalBinderMetadata] at canonical
        obtain ⟨_, schemaElements, schemaRest, targetElements⟩ :=
          collection_pair choice schemaTyped targetTyped
        exact matchBag_capturesScoped valid choice bagMatched schemaElements schemaRest
          (TypedElements.of targetElements canonical object.2)
    | vector argumentsMatched =>
        simp only [isObjectPattern, Bool.and_eq_true] at object
        simp only [Pattern.hasCanonicalBinderMetadata] at canonical
        obtain ⟨_, schemaElements, _, targetElements⟩ :=
          collection_pair choice schemaTyped targetTyped
        exact matchElements_capturesScoped valid choice argumentsMatched schemaElements
          (TypedElements.of targetElements canonical object.2)
    | vectorRest prefixMatched merged =>
        simp only [isObjectPattern, Bool.and_eq_true] at object
        simp only [Pattern.hasCanonicalBinderMetadata] at canonical
        obtain ⟨_, schemaElements, schemaRest, targetElements⟩ :=
          collection_pair choice schemaTyped targetTyped
        have typedElements := TypedElements.of targetElements canonical object.2
        exact capturesScoped_merge
          (matchElements_capturesScoped valid choice prefixMatched schemaElements
            (typedElements.sub fun _ member => List.mem_of_mem_take member))
          (rest_capture schemaRest
            (typedElements.sub fun _ member => List.mem_of_mem_drop member))
          merged
    | subst => simp [isObjectPattern] at object
  termination_by sizeOf schema

  theorem matchArgs_capturesScoped (valid : language.validate = [])
      (choice : CollectionChoiceDeterministic language) {schemas targets : List Pattern}
      {bindings : Bindings} (matched : MatchArgsRel schemas targets bindings)
      {schemaBound : List TypeExpr} {parameters : List TermParam}
      (schemasTyped : ScopedArgumentsHaveTypes language (captureContext scope typeContext)
        schemaBound schemas parameters)
      (targetsTyped : ArgumentsHaveTypes language free (schemaBound ++ bound) targets parameters)
      (canonical : Pattern.hasCanonicalBinderMetadataList targets = true)
      (object : isObjectPatternList targets = true) :
      CapturesScoped language free bound scope typeContext bindings := by
    cases matched with
    | nil => exact fun _ member => by cases member
    | cons headMatched tailMatched merged =>
        cases schemasTyped with
        | cons _ schemaExpected headSchema tailSchemas =>
            cases targetsTyped with
            | cons _ targetExpected headTarget tailTargets =>
                obtain rfl := Option.some.inj (schemaExpected.symm.trans targetExpected)
                simp only [Pattern.hasCanonicalBinderMetadataList, Bool.and_eq_true] at canonical
                simp only [isObjectPatternList, Bool.and_eq_true] at object
                exact capturesScoped_merge
                  (matchRel_capturesScoped valid choice headMatched headSchema headTarget
                    canonical.1 object.1)
                  (matchArgs_capturesScoped valid choice tailMatched tailSchemas tailTargets
                    canonical.2 object.2)
                  merged
  termination_by sizeOf schemas

  theorem matchElements_capturesScoped (valid : language.validate = [])
      (choice : CollectionChoiceDeterministic language) {schemas targets : List Pattern}
      {bindings : Bindings} (matched : MatchArgsRel schemas targets bindings)
      {schemaBound : List TypeExpr} {elementType : TypeExpr}
      (schemasTyped : ScopedElementsHaveType language (captureContext scope typeContext)
        schemaBound schemas elementType)
      (targetsTyped : TypedElements language free (schemaBound ++ bound) elementType targets) :
      CapturesScoped language free bound scope typeContext bindings := by
    cases matched with
    | nil => exact fun _ member => by cases member
    | cons headMatched tailMatched merged =>
        cases schemasTyped with
        | cons headSchema tailSchemas =>
            have head := targetsTyped.carrier List.mem_cons_self
            exact capturesScoped_merge
              (matchRel_capturesScoped valid choice headMatched headSchema head.1 head.2.1
                head.2.2.1)
              (matchElements_capturesScoped valid choice tailMatched tailSchemas
                (targetsTyped.sub fun _ member => List.mem_cons_of_mem _ member))
              merged
  termination_by sizeOf schemas

  theorem matchBag_capturesScoped (valid : language.validate = [])
      (choice : CollectionChoiceDeterministic language) {schemas : List Pattern}
      {rest : Option String} {kind : CollType} {targets : List Pattern} {bindings : Bindings}
      (matched : MatchBagRel schemas rest kind targets bindings)
      {schemaBound : List TypeExpr} {elementType : TypeExpr}
      (schemasTyped : ScopedElementsHaveType language (captureContext scope typeContext)
        schemaBound schemas elementType)
      (restTyped : ScopedRestHasType (captureContext scope typeContext) schemaBound kind
        elementType rest)
      (targetsTyped : TypedElements language free (schemaBound ++ bound) elementType targets) :
      CapturesScoped language free bound scope typeContext bindings := by
    cases matched with
    | nilNoRest => exact fun _ member => by cases member
    | nilRest => exact rest_capture restTyped targetsTyped
    | cons index inBounds headMatched tailMatched merged =>
        cases schemasTyped with
        | cons headSchema tailSchemas =>
            have head := targetsTyped.carrier (List.getElem_mem inBounds)
            exact capturesScoped_merge
              (matchRel_capturesScoped valid choice headMatched headSchema head.1 head.2.1
                head.2.2.1)
              (matchBag_capturesScoped valid choice tailMatched tailSchemas restTyped
                (targetsTyped.sub fun _ member => List.mem_of_mem_eraseIdx member))
              merged
  termination_by sizeOf schemas
end

end Captures

/-! ## Rests are bound to collection values -/

private theorem find_key :
    ∀ {bindings : Bindings} {name key : String} {value : Pattern},
      bindings.find? (fun entry => entry.1 == name) = some (key, value) → key = name
  | [], _, _, _, found => by cases found
  | (head, assigned) :: rest, name, key, value, found => by
      by_cases same : head = name
      · subst same
        simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at found
        exact found.1.symm
      · have different : (head == name) = false := beq_eq_false_iff_ne.mpr same
        simp only [List.find?_cons, different] at found
        exact find_key found

private theorem find_singleton (name : String) (value : Pattern) :
    [(name, value)].find? (fun entry => entry.1 == name) = some (name, value) := by
  simp

/-- Each of the rests `patterns` is bound to a collection value. -/
def RestsBound (patterns : List String) (bindings : Bindings) : Prop :=
  ∀ name ∈ patterns, ∃ kind elements,
    bindings.find? (fun entry => entry.1 == name) = some (name, .collection kind elements none)

private theorem restsBound_merge {first second : List String} {left right combined : Bindings}
    (merged : mergeBindings left right = some combined)
    (leftBound : RestsBound first left) (rightBound : RestsBound second right) :
    RestsBound (first ++ second) combined := by
  intro name member
  rcases List.mem_append.mp member with earlier | later
  · obtain ⟨kind, elements, found⟩ := leftBound name earlier
    exact ⟨kind, elements, mergeBindings_subsumed_left merged found⟩
  · obtain ⟨kind, elements, found⟩ := rightBound name later
    exact ⟨kind, elements, mergeBindings_subsumed_right merged found⟩

mutual
  /-- **The matcher binds every rest to a collection value.** -/
  theorem matchRel_restsBound {schema target : Pattern} {bindings : Bindings}
      (matched : MatchRel schema target bindings) :
      RestsBound (restNames schema) bindings := by
    cases matched with
    | fvar => intro _ member; simp [restNames] at member
    | bvar => intro _ member; simp [restNames] at member
    | apply argumentsMatched _ =>
        simpa only [restNames] using matchArgs_restsBound argumentsMatched
    | lambda bodyMatched => simpa only [restNames] using matchRel_restsBound bodyMatched
    | multiLambda bodyMatched => simpa only [restNames] using matchRel_restsBound bodyMatched
    | collection _ bagMatched => simpa only [restNames] using matchBag_restsBound bagMatched
    | vector argumentsMatched =>
        simpa only [restNames, Option.toList_none, List.append_nil] using
          matchArgs_restsBound argumentsMatched
    | vectorRest prefixMatched merged =>
        simp only [restNames, Option.toList_some]
        refine restsBound_merge merged (matchArgs_restsBound prefixMatched) ?_
        intro name member
        rw [List.mem_singleton] at member
        subst member
        exact ⟨_, _, find_singleton name _⟩
    | subst bodyMatched replacementMatched merged =>
        simpa only [restNames] using
          restsBound_merge merged (matchRel_restsBound bodyMatched)
            (matchRel_restsBound replacementMatched)
  termination_by sizeOf schema

  theorem matchArgs_restsBound {schemas targets : List Pattern} {bindings : Bindings}
      (matched : MatchArgsRel schemas targets bindings) :
      RestsBound (restNamesList schemas) bindings := by
    cases matched with
    | nil => intro _ member; simp [restNamesList] at member
    | cons headMatched tailMatched merged =>
        simpa only [restNamesList] using
          restsBound_merge merged (matchRel_restsBound headMatched)
            (matchArgs_restsBound tailMatched)
  termination_by sizeOf schemas

  theorem matchBag_restsBound {schemas : List Pattern} {rest : Option String} {kind : CollType}
      {targets : List Pattern} {bindings : Bindings}
      (matched : MatchBagRel schemas rest kind targets bindings) :
      RestsBound (restNamesList schemas ++ rest.toList) bindings := by
    cases matched with
    | nilNoRest => intro _ member; simp [restNamesList] at member
    | nilRest =>
        intro name member
        simp only [restNamesList, Option.toList_some, List.nil_append, List.mem_singleton] at member
        subst member
        exact ⟨_, _, find_singleton name _⟩
    | cons _ _ headMatched tailMatched merged =>
        simpa only [restNamesList, List.append_assoc] using
          restsBound_merge merged (matchRel_restsBound headMatched)
            (matchBag_restsBound tailMatched)
  termination_by sizeOf schemas
end

/-! ## Lookups after matching -/

theorem ofList_eq_some_of_mem :
    ∀ {typeContext : List (String × TypeExpr)} {name : String} {type : TypeExpr},
      (typeContext.map Prod.fst).Nodup → (name, type) ∈ typeContext →
        FreeTypeContext.ofList typeContext name = some type
  | [], _, _, _, member => by cases member
  | (key, value) :: rest, name, type, distinct, member => by
      simp only [List.map_cons, List.nodup_cons] at distinct
      rcases List.mem_cons.mp member with same | later
      · cases same
        simp only [FreeTypeContext.ofList, ite_true]
      · have different : key ≠ name := by
          rintro rfl
          exact distinct.1 (List.mem_map.mpr ⟨(key, type), later, rfl⟩)
        simp only [FreeTypeContext.ofList, different, ite_false]
        exact ofList_eq_some_of_mem distinct.2 later

private theorem find_of_lookup {bindings : Bindings} {name : String} {value : Pattern}
    (found : bindings.lookup name = some value) :
    ∃ key, bindings.find? (fun entry => entry.1 == name) = some (key, value) := by
  simp only [Bindings.lookup, Option.map_eq_some_iff] at found
  obtain ⟨⟨key, assigned⟩, entry, rfl⟩ := found
  exact ⟨key, entry⟩

/-- Names a match defines are found under their own key. -/
private theorem found_of_defined {bindings : Bindings} {names : List String}
    (defined : Defined bindings names) :
    ∀ name ∈ names, ∃ value, bindings.find? (fun entry => entry.1 == name) = some (name, value) := by
  intro name member
  obtain ⟨value, lookup⟩ := defined name member
  obtain ⟨key, found⟩ := find_of_lookup lookup
  have keyEq := find_key found
  subst keyEq
  exact ⟨value, found⟩

/-! ## Premises that read only what is bound -/

/-- The source of a step premise, which the plain applier instantiates before
the premise runs. -/
def stepSource? : Premise → Option Pattern
  | .congruence source _ => some source
  | .scopedStep step => some step.source
  | _ => none

/-- The rests a premise binds, to collection values: the rests of a step
premise's target and of a query's arguments. -/
def premiseRests : Premise → List String
  | .congruence _ target => restNames target
  | .scopedStep step => restNames step.target
  | .relationQuery _ arguments => restNamesList arguments
  | .freshness _ => []
  | .forAll _ _ _ => []

/-- **A premise reads only what is bound**, from the names `names` and the
rests `rests`: every variable of a step premise's source is bound, and every
rest of it is bound to a collection value.  The body of a universal premise
reads so with its parameter bound, and not as a rest. -/
def readsFrom (names rests : List String) : Premise → Bool
  | .forAll _ parameter body =>
      readsFrom (parameter :: names) (rests.filter (· != parameter)) body
  | premise => (stepSource? premise).all fun source =>
      source.freeFvarNames.all (· ∈ names) && (restNames source).all (· ∈ rests)

/-- **Each premise reads only what is bound before it**, starting from the
names `names` and the rests `rests`. -/
def flowsFrom (names rests : List String) : List Premise → Bool
  | [] => true
  | premise :: premises =>
      readsFrom names rests premise &&
        flowsFrom (names ++ (LanguageDef.Source.premiseProducedFvarNames []) premise) (rests ++ premiseRests premise) premises

/-- Binders as many as the depth at which a premise steps, from its computed depth. -/
theorem atStepDepth_of_check {sites : Pattern} {premise : Premise} {binders : List TypeExpr}
    (checked : (premiseStepDepth? sites premise).all (binders.length == ·) = true) :
    ∀ depth ∈ premiseStepDepth? sites premise, binders.length = depth := by
  intro depth found
  rw [Option.mem_def.mp found, Option.all_some, beq_iff_eq] at checked
  exact checked

/-- **The static conditions under which matching sorts the instances of a
rule** over the contexts `contexts`: a typing of its sides, over the variables
of its instances, and of its premises, over the variables they are typed over
(`premiseContext`), each variable of the instances declared once and bound by
the left side or a premise, premises that read only what is bound before
them, step premises whose binders keep the ambient context in the family and
are as many as the depth at which the premise steps at the rule's binding sites
(`ReferenceStep.premiseStepDepth?`), and each rest of the right side either
matched as a rest by the left side or a premise, or a variable whose values
splice in its scope over every context of the family. -/
structure MatchSorted (signatures : List LogicRelationDecl) (language : LanguageDef.Source)
    (free : FreeTypeContext) (contexts : Set (List TypeExpr)) (rule : RewriteRule)
    (scope : BinderScope) (type : TypeExpr) : Prop where
  typed : RuleTyping language rule scope type
  premisesTyped : ∀ premise ∈ rule.premises, ∃ binders,
    PremiseTyping language signatures scope (premiseContext rule) binders premise ∧
      (∀ ambient ∈ contexts, binders ++ ambient ∈ contexts) ∧
      ∀ depth ∈ premiseStepDepth? (captureSites rule) premise, binders.length = depth
  distinct : ((instanceContext rule).map Prod.fst).Nodup
  flows : flowsFrom rule.left.freeFvarNames (restNames rule.left) rule.premises = true
  declaredBound : ∀ entry ∈ instanceContext rule,
    entry.1 ∈ rule.left.freeFvarNames ++ rule.premises.flatMap (LanguageDef.Source.premiseProducedFvarNames [])
  rightRestsSplice : ∀ name ∈ restNames rule.right,
    name ∈ restNames rule.left ++ rule.premises.flatMap premiseRests ∨
      ∀ ambient ∈ contexts, SplicesIn language free (scope name ++ ambient)

/-- A premise-free typed rule whose instance variables occur on its left side
sorts by matching alone. -/
theorem MatchSorted.of_premiseFree {signatures : List LogicRelationDecl}
    {language : LanguageDef.Source} {free : FreeTypeContext} {contexts : Set (List TypeExpr)}
    {rule : RewriteRule} {scope : BinderScope} {type : TypeExpr}
    (typed : RuleTyping language rule scope type) (premiseFree : rule.premises = [])
    (distinct : ((instanceContext rule).map Prod.fst).Nodup)
    (declaredOnLeft : ∀ entry ∈ instanceContext rule, entry.1 ∈ rule.left.freeFvarNames)
    (rests : ∀ name ∈ restNames rule.right, name ∈ restNames rule.left ∨
      ∀ ambient ∈ contexts, SplicesIn language free (scope name ++ ambient)) :
    MatchSorted signatures language free contexts rule scope type where
  typed := typed
  premisesTyped := by
    rw [premiseFree]
    intro _ member
    cases member
  distinct := distinct
  flows := by
    rw [premiseFree]
    rfl
  declaredBound := by
    rw [premiseFree]
    simpa only [List.flatMap_nil, List.append_nil] using declaredOnLeft
  rightRestsSplice := by
    rw [premiseFree]
    simpa only [List.flatMap_nil, List.append_nil] using rests


/-- Premise typings of a rule, checked at one binder context and one type for
every step premise, a context as long as the depth at which each premise steps. -/
theorem premisesTyped_of_check {signatures : List LogicRelationDecl} {language : LanguageDef.Source}
    {contexts : Set (List TypeExpr)} {rule : RewriteRule} {scope : BinderScope}
    {binders : List TypeExpr} {type : TypeExpr}
    (checked : rule.premises.all
      (checkPremiseTyping language signatures scope (premiseContext rule) binders type) = true)
    (closure : ∀ ambient ∈ contexts, binders ++ ambient ∈ contexts)
    (atDepth : rule.premises.all
      (fun premise => (premiseStepDepth? (captureSites rule) premise).all (binders.length == ·)) = true) :
    ∀ premise ∈ rule.premises, ∃ binders,
      PremiseTyping language signatures scope (premiseContext rule) binders premise ∧
        (∀ ambient ∈ contexts, binders ++ ambient ∈ contexts) ∧
        ∀ depth ∈ premiseStepDepth? (captureSites rule) premise, binders.length = depth :=
  fun premise member =>
    ⟨binders, premiseTyping_of_check (List.all_eq_true.mp checked premise member), closure,
      atStepDepth_of_check (List.all_eq_true.mp atDepth premise member)⟩

/-! ## Sorted base evaluators -/

/-- A row of object terms of the declared argument types, outside every
binder. -/
def RowSorted (language : LanguageDef.Source) (free : FreeTypeContext) (argTypes : List TypeExpr)
    (row : List Pattern) : Prop :=
  List.Forall₂ (fun type value => OpenPatternWellSorted language free [] type value) argTypes row

/-- **An answer read against a row.**  `result` keeps every lookup of
`bindings`, each query argument matches its element of the row with captures
whose lookups `result` keeps, and every pair of `result` is a pair of
`bindings` or of such a capture. -/
structure RowAnswer (bindings : Bindings) (arguments row : List Pattern) (result : Bindings) :
    Prop where
  keeps : BindingsExtends bindings result
  matched : List.Forall₂ (fun argument value => ∃ captures,
    MatchRel argument value captures ∧ BindingsExtends captures result) arguments row
  members : ∀ entry ∈ result, entry ∈ bindings ∨ ∃ argument value captures,
    (argument, value) ∈ arguments.zip row ∧ MatchRel argument value captures ∧ entry ∈ captures

/-- **A sorted base evaluator.**  A freshness premise is a test: each answer is
the bindings asked with.  A query of a declared relation is answered against a
row of object terms of the relation's declared argument types, and the answer
extends the bindings by matching the query's arguments against that row.  The
step consults the evaluator on no other premise. -/
structure SortedEvaluator (signatures : List LogicRelationDecl) (base : BasePremiseEvaluator)
    (language : LanguageDef.Source) (free : FreeTypeContext) : Prop where
  freshness : ∀ {bindings result : Bindings} {condition : FreshnessCondition},
    result ∈ base language bindings (.freshness condition) → result = bindings
  relationQuery : ∀ {bindings result : Bindings} {relation : String} {arguments : List Pattern}
      {argTypes : List TypeExpr},
    relationArgTypes? signatures relation arguments.length = some argTypes →
    result ∈ base language bindings (.relationQuery relation arguments) →
    ∃ row, RowSorted language free argTypes row ∧ RowAnswer bindings arguments row result

/-! ## The engine's evaluator is sorted when its rows are -/

/-- Each query argument matches its row value with captures kept above the
seed and the answer; a bound top-level variable is matched by its own value. -/
private theorem relationArgs_matched :
    ∀ {arguments values : List Pattern} {seed extension upper : Bindings},
      extension ∈ matchRelationArgs seed arguments values →
      BindingsExtends seed upper → BindingsExtends extension upper →
      List.Forall₂ (fun argument value => ∃ captures,
        MatchRel argument value captures ∧ BindingsExtends captures upper) arguments values
  | [], values, _, _, _, member, _, _ => by
      obtain ⟨rfl, _⟩ := matchRelationArgs_nil_inv member
      exact .nil
  | _ :: _, [], _, _, _, member, _, _ => by
      rw [matchRelationArgs_cons_nil] at member
      cases member
  | argument :: arguments, value :: values, seed, extension, upper, member, seedExtends,
      extensionExtends => by
      obtain ⟨head, extended, tail, headMember, extendedMerged, tailMember, combined⟩ :=
        matchRelationArgs_cons_inv member
      have headExtends : BindingsExtends head upper := fun name bound found =>
        extensionExtends name bound (mergeBindings_subsumed_left combined found)
      have tailExtends : BindingsExtends tail upper := fun name bound found =>
        extensionExtends name bound (mergeBindings_subsumed_right combined found)
      refine .cons ?_ (relationArgs_matched tailMember
        (extends_merge extendedMerged seedExtends headExtends) tailExtends)
      rcases matchRelationArgument_cases_recursive headMember with matched | ⟨name, rfl, found, _⟩
      · exact ⟨head, matched, headExtends⟩
      · refine ⟨[(name, value)], .fvar, ?_⟩
        intro key bound selected
        have same : key = name ∧ bound = value := by
          by_cases equal : name = key
          · subst equal
            simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq,
              Prod.mk.injEq, true_and] at selected
            exact ⟨rfl, selected.symm⟩
          · simp [equal] at selected
        obtain ⟨rfl, rfl⟩ := same
        obtain ⟨entryKey, entryFound⟩ := find_of_lookup found
        have keyEq := find_key entryFound
        subst keyEq
        exact seedExtends _ _ entryFound

/-- Every pair a relation match adds is a capture of one argument against its
row value. -/
private theorem relationArgs_members :
    ∀ {arguments values : List Pattern} {seed extension : Bindings},
      extension ∈ matchRelationArgs seed arguments values →
      ∀ entry ∈ extension, ∃ argument value captures,
        (argument, value) ∈ arguments.zip values ∧ MatchRel argument value captures ∧
          entry ∈ captures
  | [], values, _, _, member => by
      obtain ⟨_, rfl⟩ := matchRelationArgs_nil_inv member
      intro _ inside
      cases inside
  | _ :: _, [], _, _, member => by
      rw [matchRelationArgs_cons_nil] at member
      cases member
  | argument :: arguments, value :: values, seed, extension, member => by
      obtain ⟨head, extended, tail, headMember, _, tailMember, combined⟩ :=
        matchRelationArgs_cons_inv member
      intro entry inside
      rcases List.mem_append.mp (merge_members combined inside) with fromHead | fromTail
      · rcases matchRelationArgument_cases_recursive headMember with matched | ⟨_, _, _, rfl⟩
        · exact ⟨argument, value, head, by simp, matched, fromHead⟩
        · cases fromHead
      · obtain ⟨other, otherValue, captures, zipped, matched, within⟩ :=
          relationArgs_members tailMember entry fromTail
        exact ⟨other, otherValue, captures, by simp [zipped], matched, within⟩

/-- **The engine's base evaluator is sorted** when every row it offers to a
query of a declared relation, from the relation environment or among the
built-in rows, is a row of object terms of the declared argument types. -/
theorem engineBasePremises_sorted {signatures : List LogicRelationDecl} {relEnv : RelationEnv}
    {language : LanguageDef.Source} {free : FreeTypeContext}
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted language free argTypes row)
    (builtinRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ builtinRelationTuples language relation asked → RowSorted language free argTypes row) :
    SortedEvaluator signatures (engineBasePremises relEnv) language free where
  freshness member :=
    premiseStepWithEnv_freshness_mem (relEnv := relEnv) (lang := language) member
  relationQuery {bindings} {_} {relation} {arguments} {argTypes} declared member := by
    simp only [engineBasePremises, premiseStepWithEnv, relationQueryStep, List.mem_flatMap,
      List.mem_append, List.mem_filterMap] at member
    obtain ⟨row, rowMember, extension, matched, merged⟩ := member
    have asked : relationArgTypes? signatures relation
        (arguments.map (applyBindings bindings)).length = some argTypes := by
      rwa [List.length_map]
    refine ⟨row, ?_, fun _ _ found => mergeBindings_subsumed_left merged found,
      relationArgs_matched matched (fun _ _ found => mergeBindings_subsumed_left merged found)
        (fun _ _ found => mergeBindings_subsumed_right merged found), ?_⟩
    · rcases rowMember with builtin | environment
      · exact builtinRows asked builtin
      · exact envRows asked environment
    · intro entry inside
      rcases List.mem_append.mp (merge_members merged inside) with original | produced
      · exact Or.inl original
      · exact Or.inr (relationArgs_members matched entry produced)

/-- The built-in rows answer only the binary relation `eq`; when it has no
signature, they answer no query of a declared relation. -/
theorem builtinRows_sorted_of_eq_undeclared {signatures : List LogicRelationDecl}
    {language : LanguageDef.Source} {free : FreeTypeContext}
    (undeclared : relationArgTypes? signatures "eq" 2 = none) :
    ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? signatures relation asked.length = some argTypes →
      row ∈ builtinRelationTuples language relation asked → RowSorted language free argTypes row := by
  intro relation asked row argTypes declared member
  unfold builtinRelationTuples at member
  split at member
  · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, undeclared] at declared
    cases declared
  · cases member

/-! ## Presentations that type their redexes -/

/-- **A rule types its redexes** over the contexts `contexts`: it has a
match-sorted typing at the type of every object term its left side matches in a
context of the family. -/
def RuleTypesRedexes (signatures : List LogicRelationDecl) (language : LanguageDef.Source)
    (free : FreeTypeContext) (contexts : Set (List TypeExpr)) (rule : RewriteRule) : Prop :=
  ∀ {bound : List TypeExpr} {type : TypeExpr} {source : Pattern} {bindings : Bindings},
    bound ∈ contexts → OpenPatternWellSorted language free bound type source →
      MatchRel rule.left source bindings →
        ∃ scope, MatchSorted signatures language free contexts rule scope type

/-- **A presentation that types its redexes**: each of its rules does. -/
def TypesRedexes (signatures : List LogicRelationDecl) (language : LanguageDef.Source)
    (free : FreeTypeContext) (contexts : Set (List TypeExpr)) : Prop :=
  ∀ rule ∈ language.rewrites, RuleTypesRedexes signatures language free contexts rule

/-! ## Presentations that type their redexes at a sort

The step relation of a presentation lives at a sort: the step from an object
term of sort `σ` is read by the rules typed at `σ`.  A rule typed at the
processes may match object terms of another sort (a bag congruence matches bags
of names); typing the redexes at the processes asks nothing of it there.  A
rule's step premises read the step relations at the sorts of their sources, so
the sorts a presentation is read at form a set closed under the sorts of those
premises. -/

/-- **The steps of a premise lie at the sorts `sorts`**: every typing of a step
premise's source in the capture context, under any binders, is at a sort of
`sorts`, and the body of a universal premise over a collection declared at
`.collection kind elementType` satisfies this with its parameter declared at
`elementType`. -/
def StepSortsIn (language : LanguageDef.Source) (scope : BinderScope) (sorts : Set TypeExpr) :
    List (String × TypeExpr) → Premise → Prop
  | typeContext, .forAll collection parameter body =>
      ∀ {kind : CollType} {elementType : TypeExpr},
        FreeTypeContext.ofList typeContext collection = some (.collection kind elementType) →
          StepSortsIn language scope sorts ((parameter, elementType) :: typeContext) body
  | typeContext, premise =>
      ∀ {source : Pattern}, stepSource? premise = some source →
        ∀ {bound : List TypeExpr} {type : TypeExpr},
          ScopedHasType language (captureContext scope typeContext) bound source type → type ∈ sorts

/-- Every step lies at some sort. -/
theorem stepSortsIn_univ {language : LanguageDef.Source} {scope : BinderScope} :
    ∀ {premise : Premise} {typeContext : List (String × TypeExpr)},
      StepSortsIn language scope Set.univ typeContext premise := by
  intro premise
  induction premise with
  | forAll _ _ _ body => intro _ _ _ _; exact body
  | freshness => intro _ _ _ _ _ _; exact Set.mem_univ _
  | congruence => intro _ _ _ _ _ _; exact Set.mem_univ _
  | scopedStep => intro _ _ _ _ _ _; exact Set.mem_univ _
  | relationQuery => intro _ _ _ _ _ _; exact Set.mem_univ _

/-- **A step premise from a variable steps at the variable's declared sort.** -/
theorem stepSortsIn_of_fvar {language : LanguageDef.Source} {scope : BinderScope}
    {sorts : Set TypeExpr} {typeContext : List (String × TypeExpr)} {premise : Premise}
    {name : String} {type : TypeExpr} (source : stepSource? premise = some (.fvar name))
    (declared : FreeTypeContext.ofList typeContext name = some type) (member : type ∈ sorts) :
    StepSortsIn language scope sorts typeContext premise := by
  have reads : ∀ {source' : Pattern}, some (Pattern.fvar name) = some source' →
      ∀ {bound : List TypeExpr} {type' : TypeExpr},
        ScopedHasType language (captureContext scope typeContext) bound source' type' →
          type' ∈ sorts := by
    intro source' same bound type' typed
    cases same
    cases typed with
    | fvar lookup =>
        rw [(captureContext_eq_some lookup).2, Option.some.injEq] at declared
        exact declared ▸ member
  cases premise with
  | forAll => simp [stepSource?] at source
  | freshness => simp [stepSource?] at source
  | relationQuery => simp [stepSource?] at source
  | congruence => intro _ found; exact reads (source.symm.trans found)
  | scopedStep => intro _ found; exact reads (source.symm.trans found)

/-- **A rule types its redexes at the sorts `sorts`** over the contexts
`contexts`: at every object term of a sort of `sorts` that its left side matches
in a context of the family, it has a match-sorted typing at that sort whose step
premises lie at sorts of `sorts`. -/
def RuleTypesRedexesOn (signatures : List LogicRelationDecl) (language : LanguageDef.Source)
    (free : FreeTypeContext) (contexts : Set (List TypeExpr)) (sorts : Set TypeExpr)
    (rule : RewriteRule) : Prop :=
  ∀ {bound : List TypeExpr} {type : TypeExpr} {source : Pattern} {bindings : Bindings},
    bound ∈ contexts → type ∈ sorts → OpenPatternWellSorted language free bound type source →
      MatchRel rule.left source bindings →
        ∃ scope, MatchSorted signatures language free contexts rule scope type ∧
          ∀ premise ∈ rule.premises, StepSortsIn language scope sorts (premiseContext rule) premise

/-- **A presentation types its redexes at the sorts `sorts`**: each of its rules
does. -/
def TypesRedexesOn (signatures : List LogicRelationDecl) (language : LanguageDef.Source)
    (free : FreeTypeContext) (contexts : Set (List TypeExpr)) (sorts : Set TypeExpr) : Prop :=
  ∀ rule ∈ language.rewrites, RuleTypesRedexesOn signatures language free contexts sorts rule

/-- **A presentation types its redexes at the sort `type`** over the contexts
`contexts`: the sort lies in a set of sorts at which the presentation types its
redexes.  The set holds the sorts of the step premises of the typings it uses, so
the step relation at `type` reads the step relations at sorts of the set only. -/
def TypesRedexesAt (signatures : List LogicRelationDecl) (language : LanguageDef.Source)
    (free : FreeTypeContext) (contexts : Set (List TypeExpr)) (type : TypeExpr) : Prop :=
  ∃ sorts : Set TypeExpr, type ∈ sorts ∧ TypesRedexesOn signatures language free contexts sorts

section AtSorts

variable {signatures : List LogicRelationDecl} {language : LanguageDef.Source} {free : FreeTypeContext}
  {contexts : Set (List TypeExpr)} {rule : RewriteRule}

/-- **Typing the redexes at every sort is typing them.** -/
theorem ruleTypesRedexesOn_univ :
    RuleTypesRedexesOn signatures language free contexts Set.univ rule ↔
      RuleTypesRedexes signatures language free contexts rule := by
  constructor
  · intro typed _ _ _ _ inContext sourceObject matched
    exact (typed inContext (Set.mem_univ _) sourceObject matched).imp fun _ sorted => sorted.1
  · intro typed _ _ _ _ inContext _ sourceObject matched
    exact (typed inContext sourceObject matched).imp fun _ sorted => ⟨sorted, fun _ _ => stepSortsIn_univ⟩

/-- **A presentation types its redexes at every sort exactly when it types its
redexes.** -/
theorem typesRedexesOn_univ :
    TypesRedexesOn signatures language free contexts Set.univ ↔
      TypesRedexes signatures language free contexts :=
  ⟨fun typed rule member => ruleTypesRedexesOn_univ.mp (typed rule member),
    fun typed rule member => ruleTypesRedexesOn_univ.mpr (typed rule member)⟩

/-- **A presentation that types its redexes types them at each sort.** -/
theorem TypesRedexes.typesRedexesAt (presentation : TypesRedexes signatures language free contexts)
    (type : TypeExpr) : TypesRedexesAt signatures language free contexts type :=
  ⟨Set.univ, Set.mem_univ _, typesRedexesOn_univ.mpr presentation⟩

/-- **Typing the redexes is typing them at each sort.** -/
theorem typesRedexes_iff_forall_typesRedexesAt :
    TypesRedexes signatures language free contexts ↔
      ∀ type, TypesRedexesAt signatures language free contexts type := by
  refine ⟨fun presentation type => presentation.typesRedexesAt type, fun atSorts rule member => ?_⟩
  intro _ type _ _ inContext sourceObject matched
  obtain ⟨sorts, sort, rules⟩ := atSorts type
  exact (rules rule member inContext sort sourceObject matched).imp fun _ sorted => sorted.1

end AtSorts

/-- The constructor of a label in a validated presentation is the only one. -/
private theorem constructor_unique {language : LanguageDef.Source} (valid : language.validate = [])
    {first second : GrammarRule} (firstMember : first ∈ language.terms)
    (secondMember : second ∈ language.terms) (same : first.label = second.label) :
    first = second :=
  List.inj_on_of_nodup_map (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil language valid)
    firstMember secondMember same

/-- **Constructor labels decide the type of a redex.**  A rule whose left side is
constructor-headed types its redexes at the sorts `sorts` with one match-sorted
typing whose step premises lie at sorts of `sorts`. -/
theorem ruleTypesRedexesOn_of_headed {signatures : List LogicRelationDecl}
    {language : LanguageDef.Source} (valid : language.validate = []) {free : FreeTypeContext}
    {contexts : Set (List TypeExpr)} {sorts : Set TypeExpr} {rule : RewriteRule}
    {scope : BinderScope} {ruleType : TypeExpr}
    (sorted : MatchSorted signatures language free contexts rule scope ruleType)
    (steps : ∀ premise ∈ rule.premises, StepSortsIn language scope sorts (premiseContext rule) premise)
    (headed : ∃ label arguments, rule.left = .apply label arguments) :
    RuleTypesRedexesOn signatures language free contexts sorts rule := by
  intro bound sourceType source bindings _ _ sourceObject matched
  obtain ⟨label, arguments, leftShape⟩ := headed
  refine ⟨scope, ?_, steps⟩
  have sameType : ruleType = sourceType := by
    have matched' := matchPattern_iff_matchRel.mpr matched
    rw [leftShape] at matched'
    obtain ⟨termArguments, rfl⟩ := apply_head_of_matchPattern matched'
    have leftTyped := (sorted.typed.left.forget captureContext_sound).forget
    rw [leftShape] at leftTyped
    obtain ⟨leftRule, leftMember, leftLabel, leftType⟩ :=
      declared_constructor_of_hasType_apply leftTyped
    obtain ⟨sourceRule, sourceMember, sourceLabel, sourceTypeEq⟩ :=
      declared_constructor_of_hasType_apply sourceObject.1
    rw [leftType, sourceTypeEq,
      constructor_unique valid sourceMember leftMember (sourceLabel.trans leftLabel.symm)]
  exact sameType ▸ sorted

/-- **Constructor labels decide the type of a redex**, at every sort: a rule whose
left side is constructor-headed types its redexes with one match-sorted typing. -/
theorem ruleTypesRedexes_of_headed {signatures : List LogicRelationDecl}
    {language : LanguageDef.Source} (valid : language.validate = []) {free : FreeTypeContext}
    {contexts : Set (List TypeExpr)} {rule : RewriteRule} {scope : BinderScope}
    {ruleType : TypeExpr} (sorted : MatchSorted signatures language free contexts rule scope ruleType)
    (headed : ∃ label arguments, rule.left = .apply label arguments) :
    RuleTypesRedexes signatures language free contexts rule :=
  ruleTypesRedexesOn_univ.mp (ruleTypesRedexesOn_of_headed valid sorted (fun _ _ => stepSortsIn_univ) headed)

private theorem matchArgs_element {schema : Pattern} :
    ∀ {schemas targets : List Pattern} {bindings : Bindings},
      MatchArgsRel schemas targets bindings → schema ∈ schemas →
        ∃ target ∈ targets, ∃ captures, MatchRel schema target captures
  | [], _, _, _, member => by cases member
  | _ :: _, _, _, matched, member => by
      cases matched with
      | cons headMatched tailMatched _ =>
          rcases List.mem_cons.mp member with rfl | later
          · exact ⟨_, List.mem_cons_self, _, headMatched⟩
          · obtain ⟨target, inside, captures, found⟩ := matchArgs_element tailMatched later
            exact ⟨target, List.mem_cons_of_mem _ inside, captures, found⟩

private theorem matchBag_element {schema : Pattern} :
    ∀ {schemas : List Pattern} {rest : Option String} {kind : CollType} {targets : List Pattern}
      {bindings : Bindings}, MatchBagRel schemas rest kind targets bindings → schema ∈ schemas →
        ∃ target ∈ targets, ∃ captures, MatchRel schema target captures
  | [], _, _, _, _, _, member => by cases member
  | _ :: _, _, _, _, _, matched, member => by
      cases matched with
      | cons index inBounds headMatched tailMatched _ =>
          rcases List.mem_cons.mp member with rfl | later
          · exact ⟨_, List.getElem_mem inBounds, _, headMatched⟩
          · obtain ⟨target, inside, captures, found⟩ := matchBag_element tailMatched later
            exact ⟨target, List.mem_of_mem_eraseIdx inside, captures, found⟩

/-- Every element schema of a collection left side matches an element of the
redex, which is a collection of the same kind. -/
theorem matchRel_collection_element {kind : CollType} {elements : List Pattern}
    {rest : Option String} {target : Pattern} {bindings : Bindings}
    (matched : MatchRel (.collection kind elements rest) target bindings) {schema : Pattern}
    (member : schema ∈ elements) :
    ∃ targetElements targetRest, target = .collection kind targetElements targetRest ∧
      ∃ element ∈ targetElements, ∃ captures, MatchRel schema element captures := by
  cases matched with
  | collection _ bagMatched => exact ⟨_, _, rfl, matchBag_element bagMatched member⟩
  | vector argumentsMatched => exact ⟨_, _, rfl, matchArgs_element argumentsMatched member⟩
  | vectorRest prefixMatched _ =>
      obtain ⟨element, inside, captures, found⟩ := matchArgs_element prefixMatched member
      exact ⟨_, _, rfl, element, List.mem_of_mem_take inside, captures, found⟩

/-- A collection left side matches collections of its kind only. -/
theorem collection_of_matchRel {kind : CollType} {elements : List Pattern} {rest : Option String}
    {target : Pattern} {bindings : Bindings} (matched : MatchRel (.collection kind elements rest) target bindings) :
    ∃ targetElements targetRest, target = .collection kind targetElements targetRest := by
  cases matched <;> exact ⟨_, _, rfl⟩

/-- **The sort of a collection redex is a sort of collections of its kind.**  A
rule whose left side is a collection of kind `kind` types its redexes at the
sorts `sorts` when it has a match-sorted typing, with step premises at sorts of
`sorts`, at each collection type of that kind in `sorts` and at the sort, in
`sorts`, of each authored constructor that reads such a collection bare.  Its
elements are not read: a bag congruence `{S, ...rest}` typed at processes types
its redexes at the processes, though it also matches bags of names. -/
theorem ruleTypesRedexesOn_of_collection {signatures : List LogicRelationDecl}
    {language : LanguageDef.Source} {free : FreeTypeContext} {contexts : Set (List TypeExpr)}
    {sorts : Set TypeExpr} {rule : RewriteRule} {kind : CollType} {elements : List Pattern}
    {rest : Option String} (headed : rule.left = .collection kind elements rest)
    (direct : ∀ {elementType : TypeExpr}, TypeExpr.collection kind elementType ∈ sorts →
      ∃ scope, MatchSorted signatures language free contexts rule scope (.collection kind elementType) ∧
        ∀ premise ∈ rule.premises, StepSortsIn language scope sorts (premiseContext rule) premise)
    (authored : ∀ constructor ∈ language.terms, ∀ {elementType : TypeExpr},
      bareCollectionElementType? constructor kind (.base constructor.category) = some elementType →
        TypeExpr.base constructor.category ∈ sorts →
        ∃ scope, MatchSorted signatures language free contexts rule scope (.base constructor.category) ∧
          ∀ premise ∈ rule.premises, StepSortsIn language scope sorts (premiseContext rule) premise) :
    RuleTypesRedexesOn signatures language free contexts sorts rule := by
  intro bound type source bindings _ sort sourceObject matched
  rw [headed] at matched
  obtain ⟨targetElements, targetRest, rfl⟩ := collection_of_matchRel matched
  rcases hasType_collection_inversion sourceObject.1 with
    ⟨elementType, rfl, _⟩ | ⟨constructor, parameterName, elementType, constructorMember, shape, rfl, _⟩
  · exact direct sort
  · exact authored constructor constructorMember
      ((bareCollectionElementType?_eq_some_iff _ _ _ _).mpr ⟨rfl, parameterName, shape⟩) sort

/-- Whether a pattern is a collection. -/
def isCollectionPattern : Pattern → Bool
  | .collection _ _ _ => true
  | _ => false

theorem exists_collection_of_isCollectionPattern {pattern : Pattern}
    (collection : isCollectionPattern pattern = true) :
    ∃ kind elements rest, pattern = .collection kind elements rest := by
  cases pattern <;> simp_all [isCollectionPattern]

/-- **A rule types its redexes at a base sort** when it has a match-sorted typing
at the sort, with step premises at the sort, and a left side that is
constructor-headed or a collection: a collection that is an object term of a base
sort is read through an authored constructor of the sort, and the typing at the
sort covers it whatever the collection's elements match. -/
theorem ruleTypesRedexesOn_base {signatures : List LogicRelationDecl} {language : LanguageDef.Source}
    (valid : language.validate = []) {free : FreeTypeContext} {contexts : Set (List TypeExpr)}
    {category : String} {rule : RewriteRule} {scope : BinderScope}
    (sorted : MatchSorted signatures language free contexts rule scope (.base category))
    (steps : ∀ premise ∈ rule.premises,
      StepSortsIn language scope {TypeExpr.base category} (premiseContext rule) premise)
    (shaped : (constructorHeaded rule.left || isCollectionPattern rule.left) = true) :
    RuleTypesRedexesOn signatures language free contexts {TypeExpr.base category} rule := by
  rcases Bool.or_eq_true _ _ |>.mp shaped with headed | collection
  · exact ruleTypesRedexesOn_of_headed valid sorted steps (exists_apply_of_constructorHeaded headed)
  · obtain ⟨kind, elements, rest, shape⟩ := exists_collection_of_isCollectionPattern collection
    refine ruleTypesRedexesOn_of_collection shape (fun inside => ?_) (fun constructor _ _ _ sort => ?_)
    · nomatch Set.mem_singleton_iff.mp inside
    · rw [Set.mem_singleton_iff.mp sort]
      exact ⟨scope, sorted, steps⟩

/-- **A constructor-headed element decides the type of a collection redex.**  A
rule whose left side is a collection with an element headed by the constructor
`labelRule` types its redexes at the sorts `sorts` when it has a match-sorted
typing, with step premises at sorts of `sorts`, at the collection of that
constructor's sort and at the sort of each authored constructor that reads such
a collection bare, wherever these are sorts of `sorts`. -/
theorem ruleTypesRedexesOn_of_collectionHeaded {signatures : List LogicRelationDecl}
    {language : LanguageDef.Source} (valid : language.validate = []) {free : FreeTypeContext}
    {contexts : Set (List TypeExpr)} {sorts : Set TypeExpr} {rule : RewriteRule} {kind : CollType}
    {elements : List Pattern} {rest : Option String} {label : String} {arguments : List Pattern}
    {labelRule : GrammarRule}
    (headed : rule.left = .collection kind elements rest)
    (element : .apply label arguments ∈ elements)
    (labelMember : labelRule ∈ language.terms) (labelled : labelRule.label = label)
    (direct : TypeExpr.collection kind (.base labelRule.category) ∈ sorts →
      ∃ scope, MatchSorted signatures language free contexts rule scope
        (.collection kind (.base labelRule.category)) ∧
        ∀ premise ∈ rule.premises, StepSortsIn language scope sorts (premiseContext rule) premise)
    (authored : ∀ constructor ∈ language.terms,
      bareCollectionElementType? constructor kind (.base constructor.category) =
          some (.base labelRule.category) →
        TypeExpr.base constructor.category ∈ sorts →
        ∃ scope, MatchSorted signatures language free contexts rule scope
          (.base constructor.category) ∧
          ∀ premise ∈ rule.premises, StepSortsIn language scope sorts (premiseContext rule) premise) :
    RuleTypesRedexesOn signatures language free contexts sorts rule := by
  intro bound type source bindings _ sort sourceObject matched
  rw [headed] at matched
  obtain ⟨targetElements, targetRest, rfl, target, targetMember, captures, targetMatched⟩ :=
    matchRel_collection_element matched element
  obtain ⟨targetArguments, rfl⟩ : ∃ targetArguments, target = .apply label targetArguments := by
    cases targetMatched
    exact ⟨_, rfl⟩
  have elementSort : ∀ {elementType : TypeExpr},
      ElementsHaveType language free bound targetElements elementType →
        elementType = .base labelRule.category := by
    intro elementType typed
    have targetTyped :=
      (BagNormalForm.elementsHaveType_iff (language := language)).mp typed _ targetMember
    obtain ⟨targetRule, targetRuleMember, targetLabel, targetType⟩ :=
      declared_constructor_of_hasType_apply targetTyped
    rw [targetType,
      constructor_unique valid targetRuleMember labelMember (targetLabel.trans labelled.symm)]
  rcases hasType_collection_inversion sourceObject.1 with
    ⟨elementType, rfl, typed⟩ | ⟨constructor, parameterName, elementType, constructorMember,
      shape, rfl, typed⟩
  · rw [elementSort typed] at sort ⊢
    exact direct sort
  · obtain rfl := elementSort typed
    exact authored constructor constructorMember
      ((bareCollectionElementType?_eq_some_iff _ _ _ _).mpr ⟨rfl, parameterName, shape⟩) sort

/-- **A constructor-headed element decides the type of a collection redex**, at
every sort: a rule whose left side is a collection with an element headed by the
constructor `labelRule` types its redexes when it has a match-sorted typing at
the collection of that constructor's sort, and at the sort of each authored
constructor that reads such a collection bare. -/
theorem ruleTypesRedexes_of_collectionHeaded {signatures : List LogicRelationDecl}
    {language : LanguageDef.Source} (valid : language.validate = []) {free : FreeTypeContext}
    {contexts : Set (List TypeExpr)} {rule : RewriteRule} {kind : CollType}
    {elements : List Pattern} {rest : Option String} {label : String} {arguments : List Pattern}
    {labelRule : GrammarRule}
    (headed : rule.left = .collection kind elements rest)
    (element : .apply label arguments ∈ elements)
    (labelMember : labelRule ∈ language.terms) (labelled : labelRule.label = label)
    (direct : ∃ scope, MatchSorted signatures language free contexts rule scope
      (.collection kind (.base labelRule.category)))
    (authored : ∀ constructor ∈ language.terms,
      bareCollectionElementType? constructor kind (.base constructor.category) =
          some (.base labelRule.category) →
        ∃ scope, MatchSorted signatures language free contexts rule scope
          (.base constructor.category)) :
    RuleTypesRedexes signatures language free contexts rule :=
  ruleTypesRedexesOn_univ.mp (ruleTypesRedexesOn_of_collectionHeaded valid headed element labelMember labelled
    (fun _ => direct.imp fun _ sorted => ⟨sorted, fun _ _ => stepSortsIn_univ⟩)
    (fun constructor member found _ =>
      (authored constructor member found).imp fun _ sorted => ⟨sorted, fun _ _ => stepSortsIn_univ⟩))

/-! ## Reference steps from object terms are sorted -/

/-- **What the premises evaluated so far have bound**: every pair is a sorted
capture, the names `names` are bound, and the rests `rests` are bound to
collection values. -/
structure PremiseState (language : LanguageDef.Source) (free : FreeTypeContext)
    (ambient : List TypeExpr) (scope : BinderScope) (typeContext : List (String × TypeExpr))
    (names rests : List String) (bindings : Bindings) : Prop where
  captured : CapturesScoped language free ambient scope typeContext bindings
  named : ∀ name ∈ names, ∃ value, bindings.find? (fun entry => entry.1 == name) = some (name, value)
  spliced : RestsBound rests bindings

section Premises

variable {language : LanguageDef.Source} {free : FreeTypeContext} {ambient : List TypeExpr}
  {scope : BinderScope} {typeContext : List (String × TypeExpr)}

/-- The names a source reads from a premise state are bound to object terms of
their declared types in their scopes. -/
theorem PremiseState.values {names rests : List String} {bindings : Bindings}
    (state : PremiseState language free ambient scope typeContext names rests bindings)
    {source : Pattern} (reads : ∀ name ∈ source.freeFvarNames, name ∈ names) :
    ScopedValues language free ambient scope typeContext bindings source.freeFvarNames := by
  intro name member type declared
  obtain ⟨value, found⟩ := state.named name (reads name member)
  obtain ⟨expected, expectedLookup, carrier⟩ :=
    state.captured (name, value) (List.mem_of_find?_eq_some found)
  rw [declared, Option.some.injEq] at expectedLookup
  subst expectedLookup
  rw [applyBindings, found]
  exact carrier

/-- The rests a pattern reads from a premise state are bound to collection
values. -/
theorem PremiseState.restsSpliced {names rests : List String} {bindings : Bindings}
    (state : PremiseState language free ambient scope typeContext names rests bindings)
    {pattern : Pattern} (reads : ∀ name ∈ restNames pattern, name ∈ rests) :
    RestsSpliced pattern bindings := by
  intro name member
  obtain ⟨kind, elements, found⟩ := state.spliced name (reads name member)
  exact ⟨kind, elements, by rw [applyBindings, found]⟩

/-- **Matching starts a premise state.**  Matching a schema typed with exact
captures against an object term of its type binds every name of the schema to a
sorted capture and every rest of it to a collection value. -/
theorem PremiseState.of_match (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language) {schema source : Pattern} {type : TypeExpr}
    {bindings : Bindings}
    (schemaTyped : ScopedHasType language (captureContext scope typeContext) [] schema type)
    (matched : MatchRel schema source bindings)
    (sourceObject : OpenPatternWellSorted language free ambient type source) :
    PremiseState language free ambient scope typeContext schema.freeFvarNames (restNames schema)
      bindings :=
  ⟨matchRel_capturesScoped valid choice matched schemaTyped sourceObject.1 sourceObject.2.1
      sourceObject.2.2.1,
    found_of_defined (raw_matching_defined_recursive matched), matchRel_restsBound matched⟩

/-- **A premise state that binds every declared name sorts the bindings**: for
declarations of distinct names, at the sorts the state's context gives them,
each bound by the state, each declared variable holds an object term of its
declared type in its scope. -/
theorem PremiseState.sortedBindings {names rests : List String} {bindings : Bindings}
    {declarations : List (String × TypeExpr)} (distinct : (declarations.map Prod.fst).Nodup)
    (within : ∀ name type, FreeTypeContext.ofList declarations name = some type →
      FreeTypeContext.ofList typeContext name = some type)
    (declared : ∀ entry ∈ declarations, entry.1 ∈ names)
    (state : PremiseState language free ambient scope typeContext names rests bindings) :
    SortedBindings language free ambient scope declarations bindings := by
  intro name declaredType declaredMember
  obtain ⟨value, found⟩ := state.named name (declared _ declaredMember)
  obtain ⟨expected, expectedLookup, carrier⟩ :=
    state.captured (name, value) (List.mem_of_find?_eq_some found)
  rw [within _ _ (ofList_eq_some_of_mem distinct declaredMember), Option.some.injEq] at expectedLookup
  subst expectedLookup
  rw [applyBindings, found]
  exact carrier

private theorem PremiseState.extend {names rests : List String} {bindings result : Bindings}
    (state : PremiseState language free ambient scope typeContext names rests bindings)
    (keeps : BindingsExtends bindings result)
    (captured : CapturesScoped language free ambient scope typeContext result)
    {moreNames moreRests : List String}
    (named : ∀ name ∈ moreNames, ∃ value,
      result.find? (fun entry => entry.1 == name) = some (name, value))
    (spliced : RestsBound moreRests result) :
    PremiseState language free ambient scope typeContext (names ++ moreNames)
      (rests ++ moreRests) result where
  captured := captured
  named name member := by
    rcases List.mem_append.mp member with old | new
    · obtain ⟨value, found⟩ := state.named name old
      exact ⟨value, keeps _ _ found⟩
    · exact named name new
  spliced name member := by
    rcases List.mem_append.mp member with old | new
    · obtain ⟨kind, elements, found⟩ := state.spliced name old
      exact ⟨kind, elements, keeps _ _ found⟩
    · exact spliced name new

/-- **The parameter of a universal premise bound to an element** of a sorted
collection, in the collection's scope, keeps the state, with the parameter
declared at the element type and no longer a rest. -/
theorem PremiseState.bindElement {names rests : List String} {bindings : Bindings}
    (state : PremiseState language free ambient scope typeContext names rests bindings)
    {parameter collection : String} {elementType : TypeExpr} {element : Pattern}
    (sameScope : scope parameter = scope collection)
    (carrier : OpenPatternWellSorted language free (scope collection ++ ambient) elementType
      element) :
    PremiseState language free ambient scope ((parameter, elementType) :: typeContext)
      (parameter :: names) (rests.filter (· != parameter)) (bindParameter bindings parameter element)
    where
  captured entry member := by
    simp only [bindParameter, List.mem_cons, List.mem_filter] at member
    rcases member with rfl | ⟨original, differs⟩
    · refine ⟨elementType, by simp [FreeTypeContext.ofList], ?_⟩
      rw [sameScope]
      exact carrier
    · obtain ⟨expected, lookup, typed⟩ := state.captured entry original
      have other : parameter ≠ entry.1 := fun same => by simp [same] at differs
      exact ⟨expected, by simpa [FreeTypeContext.ofList, other] using lookup, typed⟩
  named name member := by
    rw [find?_bindParameter]
    by_cases same : name = parameter
    · subst same
      exact ⟨element, by simp⟩
    · rw [ite_eq_right same]
      rcases List.mem_cons.mp member with rfl | old
      · exact absurd rfl same
      · exact state.named name old
  spliced name member := by
    simp only [List.mem_filter, bne_iff_ne, ne_eq] at member
    obtain ⟨kind, elements, found⟩ := state.spliced name member.1
    exact ⟨kind, elements, by rw [find?_bindParameter, ite_eq_right member.2]; exact found⟩

private theorem forall₂_left {α β : Type} {relation : α → β → Prop} :
    ∀ {lefts : List α} {rights : List β}, List.Forall₂ relation lefts rights →
      ∀ {left : α}, left ∈ lefts → ∃ right, relation left right
  | _, _, .nil, _, member => by cases member
  | _, _, .cons head tail, left, member => by
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨_, head⟩
      · exact forall₂_left tail later

private theorem forall₂_zip {α β γ : Type} {first : α → β → Prop} {second : β → γ → Prop} :
    ∀ {lefts : List α} {middles : List β} {rights : List γ},
      List.Forall₂ first lefts middles → List.Forall₂ second middles rights →
      ∀ {left : α} {right : γ}, (left, right) ∈ lefts.zip rights →
        ∃ middle, first left middle ∧ second middle right
  | _, _, _, .nil, .nil, _, _, inside => by cases inside
  | _, _, _, .cons head tail, .cons head' tail', _, _, inside => by
      rcases List.mem_cons.mp inside with same | later
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
        exact ⟨_, head, head'⟩
      · exact forall₂_zip tail tail' later

private theorem mem_restNamesList {name : String} :
    ∀ {patterns : List Pattern}, name ∈ restNamesList patterns →
      ∃ pattern ∈ patterns, name ∈ restNames pattern
  | [], member => by simp [restNamesList] at member
  | pattern :: patterns, member => by
      simp only [restNamesList, List.mem_append] at member
      rcases member with here | later
      · exact ⟨pattern, List.mem_cons_self, here⟩
      · obtain ⟨other, otherMember, within⟩ := mem_restNamesList later
        exact ⟨other, List.mem_cons_of_mem _ otherMember, within⟩

/-- **A step premise.**  The source, typed in the capture context and reading
only bound values, instantiates to an object term; the inner step from it is
sorted; its result is an object term, against which the typed target captures
sorted values. -/
private theorem stepPremise_sorted {base : BasePremiseEvaluator}
    (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    {fuel : Nat}
    {contexts : Set (List TypeExpr)}
    {sorts : Set TypeExpr}
    (inner : ∀ {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern},
      bound ∈ contexts → type ∈ sorts → OpenPatternWellSorted language free bound type source →
      StepAt base language fuel source target →
      SortedStepAt base language free fuel bound type source target)
    {names rests : List String} {bound : List TypeExpr} {type : TypeExpr}
    {source target candidate : Pattern} {initial premiseBindings result : Bindings}
    (typed : StepPremiseTyping language scope typeContext bound type source target)
    (innerContext : bound ++ ambient ∈ contexts) (sort : type ∈ sorts)
    (readNames : ∀ name ∈ source.freeFvarNames, name ∈ names)
    (readRests : ∀ name ∈ restNames source, name ∈ rests)
    (state : PremiseState language free ambient scope typeContext names rests initial)
    (step : StepAt base language fuel (applyBindings initial source) candidate)
    (matched : premiseBindings ∈ matchPattern target candidate)
    (merged : mergeBindings initial premiseBindings = some result) :
    OpenPatternWellSorted language free (bound ++ ambient) type (applyBindings initial source) ∧
      SortedStepAt base language free fuel (bound ++ ambient) type
        (applyBindings initial source) candidate ∧
      PremiseState language free ambient scope typeContext (names ++ target.freeFvarNames)
        (rests ++ restNames target) result := by
  have sourceObject := applyBindings_scoped_typed typed.sourceTyped typed.sourceCanonical
    (state.values readNames) (state.restsSpliced readRests)
  have sorted := inner innerContext sort sourceObject step
  have candidateObject := sortedStepAt_preserves sorted
  have relation := matchPattern_sound matched
  have captures := matchRel_capturesScoped (bound := ambient) valid choice relation
    typed.targetTyped candidateObject.1 candidateObject.2.1 candidateObject.2.2.1
  refine ⟨sourceObject, sorted, state.extend (fun _ _ found => mergeBindings_subsumed_left merged found)
    (capturesScoped_merge state.captured captures merged) ?_ ?_⟩
  · intro name member
    obtain ⟨value, found⟩ := found_of_defined (raw_matching_defined_recursive relation) name member
    exact ⟨value, mergeBindings_subsumed_right merged found⟩
  · intro name member
    obtain ⟨kind, elements, found⟩ := matchRel_restsBound relation name member
    exact ⟨kind, elements, mergeBindings_subsumed_right merged found⟩

/-- **A query premise.**  Each pair of the answer is a pair of the bindings or a
capture of a typed argument against an object term of its declared type. -/
private theorem queryPremise_state (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language)
    {names rests : List String} {arguments row : List Pattern} {argTypes : List TypeExpr}
    {initial result : Bindings}
    (argumentsTyped : List.Forall₂ (ScopedHasType language (captureContext scope typeContext) [])
      arguments argTypes)
    (rowSorted : RowSorted language free argTypes row)
    (answer : RowAnswer initial arguments row result)
    (state : PremiseState language free ambient scope typeContext names rests initial) :
    PremiseState language free ambient scope typeContext
      (names ++ arguments.flatMap Pattern.freeFvarNames) (rests ++ restNamesList arguments)
      result := by
  refine state.extend answer.keeps ?_ ?_ ?_
  · intro entry inside
    rcases answer.members entry inside with original | ⟨argument, value, captures, zipped,
        matched, within⟩
    · exact state.captured entry original
    · obtain ⟨type, argumentTyped, valueObject⟩ := forall₂_zip argumentsTyped rowSorted zipped
      exact matchRel_capturesScoped (bound := ambient) valid choice matched argumentTyped
        (valueObject.1.weakenEmptyBound ambient) valueObject.2.1 valueObject.2.2.1 entry within
  · intro name member
    obtain ⟨argument, argumentMember, nameMember⟩ := List.mem_flatMap.mp member
    obtain ⟨value, captures, matched, kept⟩ := forall₂_left answer.matched argumentMember
    obtain ⟨bound, found⟩ := found_of_defined (raw_matching_defined_recursive matched) name
      nameMember
    exact ⟨bound, kept _ _ found⟩
  · intro name member
    obtain ⟨argument, argumentMember, restMember⟩ := mem_restNamesList member
    obtain ⟨value, captures, matched, kept⟩ := forall₂_left answer.matched argumentMember
    obtain ⟨kind, elements, found⟩ := matchRel_restsBound matched name restMember
    exact ⟨kind, elements, kept _ _ found⟩

/-- **One premise read along a premise state.**  When the inner steps from
object terms in the family are sorted, a typed premise that reads only what is
bound is sorted evidence, and it extends the state by what it binds. An
explicit scoped root supplies source formation and a child step at the written
result sort. -/
theorem premise_sorted {signatures : List LogicRelationDecl} {base : BasePremiseEvaluator}
    (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (evaluator : SortedEvaluator signatures base language free) {fuel : Nat}
    {contexts : Set (List TypeExpr)}
    {sorts : Set TypeExpr}
    (inner : ∀ {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern},
      bound ∈ contexts → type ∈ sorts → OpenPatternWellSorted language free bound type source →
      StepAt base language fuel source target →
      SortedStepAt base language free fuel bound type source target)
    (inContext : ambient ∈ contexts) :
    ∀ {premise : Premise} {typeContext : List (String × TypeExpr)} {names rests : List String}
      {initial final : Bindings},
    (∃ binders, PremiseTyping language signatures scope typeContext binders premise ∧
      ∀ ambient ∈ contexts, binders ++ ambient ∈ contexts) →
    StepSortsIn language scope sorts typeContext premise →
    readsFrom names rests premise = true →
    PremiseState language free ambient scope typeContext names rests initial →
    PremiseAt base language fuel initial premise final →
    SortedPremiseAt base language free fuel initial premise final ∧
      PremiseState language free ambient scope typeContext (names ++ (LanguageDef.Source.premiseProducedFvarNames []) premise)
        (rests ++ premiseRests premise) final := by
  intro premise
  induction premise with
  | freshness _ =>
      intro _ _ _ _ _ _ _ _ state evidence
      cases evidence with
      | freshness member =>
          refine ⟨.freshness member, ?_⟩
          rw [evaluator.freshness member]
          simpa only [LanguageDef.Source.premiseProducedFvarNames, premiseRests, List.append_nil] using state
  | relationQuery _ _ =>
      intro _ _ _ _ _ typed _ _ state evidence
      obtain ⟨binders, typed, _⟩ := typed
      cases evidence with
      | relationQuery member =>
          cases typed with
          | relationQuery declared argumentsTyped =>
              obtain ⟨row, rowSorted, answer⟩ := evaluator.relationQuery declared member
              have unbound : LanguageDef.Source.patternFvarNames [] = Pattern.freeFvarNames :=
                funext fun pattern => by simp [LanguageDef.Source.patternFvarNames]
              exact ⟨.relationQuery member, by
                simpa [LanguageDef.Source.premiseProducedFvarNames, unbound, premiseRests] using
                  queryPremise_state valid choice argumentsTyped rowSorted answer state⟩
  | congruence _ _ =>
      intro _ _ _ _ _ typed steps reads state evidence
      obtain ⟨binders, typed, closure⟩ := typed
      cases evidence with
      | congruence step matched merged =>
          cases typed with
          | congruence stepTyped =>
              simp only [readsFrom, stepSource?, Option.all_some, Bool.and_eq_true,
                List.all_eq_true, decide_eq_true_eq] at reads
              obtain ⟨_, sorted, next⟩ := stepPremise_sorted valid choice inner stepTyped
                (closure ambient inContext) (steps rfl stepTyped.sourceTyped) reads.1 reads.2 state
                step matched merged
              exact ⟨.congruence sorted matched merged, by simpa [LanguageDef.Source.premiseProducedFvarNames, LanguageDef.Source.patternFvarNames, premiseRests] using next⟩
  | scopedStep _ =>
      intro _ _ _ _ _ typed steps reads state evidence
      obtain ⟨binders, typed, closure⟩ := typed
      cases evidence with
      | scopedRoot empty step matched merged =>
          cases typed with
          | scopedStep stepTyped =>
              simp only [readsFrom, stepSource?, Option.all_some, Bool.and_eq_true,
                List.all_eq_true, decide_eq_true_eq] at reads
              obtain ⟨sourceObject, sorted, next⟩ := stepPremise_sorted valid choice inner stepTyped
                (closure ambient inContext) (steps rfl stepTyped.sourceTyped) reads.1 reads.2 state
                step matched merged
              exact ⟨.scopedRoot empty sourceObject sorted matched merged, by simpa [LanguageDef.Source.premiseProducedFvarNames, LanguageDef.Source.patternFvarNames, premiseRests] using next⟩
  | forAll collection parameter body bodySorted =>
      intro _ _ _ _ _ typed steps reads state evidence
      obtain ⟨binders, typed, closure⟩ := typed
      cases typed with
      | forAll declared sameScope bodyTyped =>
          cases evidence with
          | forAll found bodies =>
              refine ⟨.forAll found (sortedForAllAt_iff.mpr fun element inside => ?_),
                by simpa only [LanguageDef.Source.premiseProducedFvarNames, premiseRests, List.append_nil] using state⟩
              obtain ⟨result, bodyEvidence⟩ := forAllAt_iff.mp bodies element inside
              obtain ⟨key, keyFound⟩ := find_of_lookup found
              have keyEq := find_key keyFound
              subst keyEq
              obtain ⟨expected, expectedLookup, carrier⟩ :=
                state.captured _ (List.mem_of_find?_eq_some keyFound)
              rw [declared, Option.some.injEq] at expectedLookup
              subst expectedLookup
              have elementCarrier := collection_element_carrier carrier inside
              exact ⟨result, (bodySorted ⟨binders, bodyTyped, closure⟩ (steps declared)
                (by simpa only [readsFrom] using reads)
                (state.bindElement sameScope elementCarrier) bodyEvidence).1⟩

/-- **Premises read along a premise state**, in order, each reading only what the
ones before it bound. -/
theorem premises_sorted {signatures : List LogicRelationDecl}
    {base : BasePremiseEvaluator}
    (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (evaluator : SortedEvaluator signatures base language free) {fuel : Nat}
    {contexts : Set (List TypeExpr)}
    {sorts : Set TypeExpr}
    (inner : ∀ {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern},
      bound ∈ contexts → type ∈ sorts → OpenPatternWellSorted language free bound type source →
      StepAt base language fuel source target →
      SortedStepAt base language free fuel bound type source target)
    (inContext : ambient ∈ contexts) :
    ∀ {premises : List Premise} {names rests : List String} {initial final : Bindings},
      (∀ premise ∈ premises, ∃ binders,
        PremiseTyping language signatures scope typeContext binders premise ∧
          ∀ ambient ∈ contexts, binders ++ ambient ∈ contexts) →
      (∀ premise ∈ premises, StepSortsIn language scope sorts typeContext premise) →
      flowsFrom names rests premises = true →
      PremiseState language free ambient scope typeContext names rests initial →
      PremisesAt base language fuel initial premises final →
      SortedPremisesAt base language free fuel initial premises final ∧
        PremiseState language free ambient scope typeContext
          (names ++ premises.flatMap (LanguageDef.Source.premiseProducedFvarNames [])) (rests ++ premises.flatMap premiseRests) final
  | [], _, _, _, _, _, _, _, state, evidence => by
      cases evidence
      exact ⟨.nil _, by simpa only [List.flatMap_nil, List.append_nil] using state⟩
  | premise :: premises, _, _, _, _, typed, steps, flows, state, evidence => by
      cases evidence with
      | cons first rest =>
          simp only [flowsFrom, Bool.and_eq_true] at flows
          obtain ⟨firstSorted, middle⟩ := premise_sorted valid choice evaluator inner inContext
            (typed premise List.mem_cons_self) (steps premise List.mem_cons_self) flows.1 state first
          obtain ⟨restSorted, finish⟩ := premises_sorted valid choice evaluator inner inContext
            (fun other member => typed other (List.mem_cons_of_mem _ member))
            (fun other member => steps other (List.mem_cons_of_mem _ member)) flows.2 middle rest
          exact ⟨.cons firstSorted restSorted,
            by simpa only [List.flatMap_cons, List.append_assoc] using finish⟩

/-- **A match-sorted instance ends sorted.**  When the premises leave the state of
the left side's names and rests extended by what they bind, the final bindings
respect the instance variables in their scopes and bind every right rest to a
collection value: a rest matched by the left side or a premise is one, and a
variable bound as a whole value splices in the family. -/
theorem MatchSorted.final_sorted {signatures : List LogicRelationDecl}
    {contexts : Set (List TypeExpr)} {rule : RewriteRule} {type : TypeExpr}
    (sorted : MatchSorted signatures language free contexts rule scope type)
    (inContext : ambient ∈ contexts) {final : Bindings}
    (finish : PremiseState language free ambient scope (premiseContext rule)
      (rule.left.freeFvarNames ++ rule.premises.flatMap (LanguageDef.Source.premiseProducedFvarNames []))
      (restNames rule.left ++ rule.premises.flatMap premiseRests) final) :
    SortedBindings language free ambient scope (instanceContext rule) final ∧
      RestsSpliced rule.right final := by
  have bindingsSorted := finish.sortedBindings sorted.distinct (fun _ _ => instanceContext_premiseContext)
    sorted.declaredBound
  refine ⟨bindingsSorted, fun name restMember => ?_⟩
  rcases sorted.rightRestsSplice name restMember with asRest | whole
  · obtain ⟨kind, elements, found⟩ := finish.spliced name asRest
    exact ⟨kind, elements, by rw [applyBindings, found]⟩
  · obtain ⟨_, kind, elementType, lookup⟩ := sorted.typed.right.restDeclared restMember
    obtain ⟨elements, literal⟩ := whole ambient inContext
      (bindingsSorted name _ (ruleUseContext_eq_some lookup).2)
    exact ⟨kind, elements, literal⟩

end Premises

/-- **A reference step from an object term of a sort of `sorts` is a sorted step
at the term's type**, in every context of a family, for a validated presentation
each of whose rules types its redexes at `sorts` over the family, and a sorted
base evaluator.  The proof is by induction on the contextual depth: matching the
left side, matching each step premise's target against the result of its sorted
inner step, at a sort of `sorts`, and matching each query against a sorted row
deliver sorted values; a right rest bound as a whole value splices in the
family. -/
theorem stepAt_sortedStepAt {signatures : List LogicRelationDecl} {base : BasePremiseEvaluator}
    {language : LanguageDef.Source} (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language) {free : FreeTypeContext}
    {contexts : Set (List TypeExpr)} {sorts : Set TypeExpr}
    (evaluator : SortedEvaluator signatures base language free)
    (presentation : TypesRedexesOn signatures language free contexts sorts) :
    ∀ {fuel : Nat} {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern},
      bound ∈ contexts → type ∈ sorts → OpenPatternWellSorted language free bound type source →
      StepAt base language fuel source target →
      SortedStepAt base language free fuel bound type source target := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ step; cases step
  | succ fuel inductionHypothesis =>
      intro bound type source target inContext sort sourceObject step
      cases step with
      | @rule _ _ _ rule initial final member matched premises applied =>
          have relation : MatchRel rule.left source initial := by
            rw [matchPatternForRule_eq_syntactic] at matched
            exact matchPattern_sound matched
          obtain ⟨scope, sorted, steps⟩ := presentation rule member inContext sort sourceObject relation
          obtain ⟨premisesSorted, finish⟩ := premises_sorted valid choice evaluator
            inductionHypothesis inContext
            (fun premise inside => (sorted.premisesTyped premise inside).imp fun _ typed => ⟨typed.1, typed.2.1⟩)
            steps sorted.flows
            (PremiseState.of_match valid choice sorted.typed.left_premiseContext relation sourceObject) premises
          obtain ⟨bindingsSorted, spliced⟩ := sorted.final_sorted inContext finish
          exact .rule member matched premisesSorted sorted.typed bindingsSorted spliced applied

/-- **On object terms of a sort, the reference step and the sorted step at that
sort coincide**, in every context of a family, for a validated presentation that
types its redexes at the sort over the family and a sorted base evaluator.  A
rule that matches the source without a typing at its sort takes no reference
step from it: the presentation types it there. -/
theorem TypesRedexesAt.step_iff_sortedStep {signatures : List LogicRelationDecl}
    {base : BasePremiseEvaluator} {language : LanguageDef.Source} {free : FreeTypeContext}
    {contexts : Set (List TypeExpr)} {type : TypeExpr}
    (presentation : TypesRedexesAt signatures language free contexts type)
    (valid : language.validate = []) (choice : CollectionChoiceDeterministic language)
    (evaluator : SortedEvaluator signatures base language free)
    {bound : List TypeExpr} {source target : Pattern} (inContext : bound ∈ contexts)
    (sourceObject : OpenPatternWellSorted language free bound type source) :
    Step base language source target ↔ SortedStep base language free bound type source target :=
  let ⟨_, sort, rules⟩ := presentation
  ⟨fun ⟨fuel, step⟩ =>
      ⟨fuel, stepAt_sortedStepAt valid choice evaluator rules inContext sort sourceObject step⟩,
    step_of_sortedStep⟩

/-- **On object terms the reference step and the sorted step coincide** in
every context of a family, for a validated presentation that types its redexes
over the family and a sorted base evaluator: the step at each sort
(`TypesRedexesAt.step_iff_sortedStep`), every sort typed. -/
theorem step_iff_sortedStep {signatures : List LogicRelationDecl} {base : BasePremiseEvaluator}
    {language : LanguageDef.Source} (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language) {free : FreeTypeContext}
    {contexts : Set (List TypeExpr)}
    (evaluator : SortedEvaluator signatures base language free)
    (presentation : TypesRedexes signatures language free contexts)
    {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern}
    (inContext : bound ∈ contexts)
    (sourceObject : OpenPatternWellSorted language free bound type source) :
    Step base language source target ↔ SortedStep base language free bound type source target :=
  (presentation.typesRedexesAt type).step_iff_sortedStep valid choice evaluator inContext sourceObject

/-- **A sorted step at a sort fires a rule typed at that sort.**  A rule with no
typing at `type` is no rule of the step relation at `type`: a raw step through it
from any source, at whatever sort the source has, is not a sorted step at
`type`. -/
theorem sortedStepAt_rule_typed {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    {free : FreeTypeContext} {fuel : Nat} {bound : List TypeExpr} {type : TypeExpr}
    {source target : Pattern}
    (step : SortedStepAt base language free fuel bound type source target) :
    ∃ rule ∈ language.rewrites, (∃ scope, RuleTyping language rule scope type) ∧
      ∃ bindings, bindings ∈ matchPattern rule.left source := by
  cases step with
  | @rule _ _ _ _ _ rule _ initial _ member matched _ typed _ _ _ =>
      rw [matchPatternForRule_eq_syntactic] at matched
      exact ⟨rule, member, ⟨_, typed⟩, initial, matched⟩

end Mettapedia.GSLT.LanguageDef.SortedRewriting

namespace Mettapedia.GSLT.LanguageDef.SortedRewritingControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope)
open Mettapedia.GSLT.LanguageDef.SortedRewriting

/-! ## Controls: reference steps that the theorem sorts -/

/-- The empty relation environment's evaluator is sorted for any presentation:
it answers no query, and the built-in rows answer only `eq`. -/
theorem base_sorted (language : LanguageDef.Source) (free : FreeTypeContext) :
    SortedEvaluator [] base language free :=
  engineBasePremises_sorted (fun _ member => by simp [RelationEnv.empty] at member)
    (builtinRows_sorted_of_eq_undeclared rfl)

/-- The junk language with its well-typed bag rule only. -/
def keepLanguage : LanguageDef.Source := { junkLanguage with rewrites := [keepRule] }

theorem keepLanguage_valid : keepLanguage.validate = [] := by decide_cbv

theorem keepLanguage_choice : CollectionChoiceDeterministic keepLanguage :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem keepLanguage_typesRedexes :
    TypesRedexes [] keepLanguage FreeTypeContext.empty Set.univ := by
  intro rule member
  simp only [keepLanguage, List.mem_singleton] at member
  subst member
  exact ruleTypesRedexes_of_headed keepLanguage_valid (scope := BinderScope.empty)
    (ruleType := elementSort) (MatchSorted.of_premiseFree
      (ruleTyping_of_check (by decide +kernel)) rfl (by decide +kernel) (by decide_cbv)
      fun name member => .inl ((by decide +kernel :
        ∀ name ∈ restNames keepRule.right, name ∈ restNames keepRule.left) name member))
    ⟨_, _, rfl⟩

/-- **Positive, bags.**  The raw step of the bag rule from `f({a, b})` is sorted by
the theorem, not by a separate check. -/
theorem keep_raw_step_sorted : SortedStep base keepLanguage FreeTypeContext.empty [] elementSort
    bagSource keptBag := by
  have sourceTyped := (RestAwareTyping.checkSchemaHasType_sound (language := keepLanguage)
    (free := FreeTypeContext.empty) (bound := []) (pattern := bagSource)
    (expected := elementSort) (by decide +kernel)).forget
  exact (step_iff_sortedStep keepLanguage_valid keepLanguage_choice (base_sorted keepLanguage _)
    keepLanguage_typesRedexes (Set.mem_univ _)
    ⟨sourceTyped, by decide +kernel, by decide +kernel, sourceTyped.isWellScopedAt⟩).mp
    ⟨1, .rule (rule := keepRule) (initialBindings := junkBindings) (finalBindings := junkBindings)
      (by simp [keepLanguage]) (by decide +kernel) (.nil _) (by decide +kernel)⟩

theorem binderLanguage_choice : CollectionChoiceDeterministic binderLanguage :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem binderLanguage_typesRedexes :
    TypesRedexes [] binderLanguage FreeTypeContext.empty Set.univ := by
  intro rule member
  simp only [binderLanguage, List.mem_singleton] at member
  subst member
  exact ruleTypesRedexes_of_headed binderLanguage_valid (scope := deepenScope)
    (ruleType := binderSort) (MatchSorted.of_premiseFree
      (ruleTyping_of_check (by decide +kernel)) rfl (by decide +kernel) (by decide_cbv)
      fun name member => .inl ((by decide +kernel :
        ∀ name ∈ restNames deepenRule.right, name ∈ restNames deepenRule.left) name member))
    ⟨_, _, rfl⟩

/-- **Positive, binders.**  The raw step of the binder rule from `L1(^x. x)` is
sorted by the theorem: the captured body is typed at its capture depth. -/
theorem deepen_raw_step_sorted :
    SortedStep base binderLanguage FreeTypeContext.empty [] binderSort identitySource
      liftedTarget := by
  have sourceTyped := (RestAwareTyping.checkSchemaHasType_sound (language := binderLanguage)
    (free := FreeTypeContext.empty) (bound := []) (pattern := identitySource)
    (expected := binderSort) (by decide +kernel)).forget
  exact (step_iff_sortedStep binderLanguage_valid binderLanguage_choice
    (base_sorted binderLanguage _) binderLanguage_typesRedexes (Set.mem_univ _)
    ⟨sourceTyped, by decide +kernel, by decide +kernel, sourceTyped.isWellScopedAt⟩).mp
    ⟨1, .rule (rule := deepenRule) (initialBindings := deepenBindings)
      (finalBindings := deepenBindings) (by simp [binderLanguage]) (by decide +kernel) (.nil _)
      scopeCorrect_application⟩

/-- **The plain applier on a scoped value.**  The body captured under the
binder of `L1(^x. X)` is an object term in the binder's scope, and the plain
applier rebuilds the redex from it. -/
theorem plain_applier_rebuilds_redex :
    applyBindings deepenBindings deepenRule.left = identitySource ∧
      OpenPatternWellSorted binderLanguage FreeTypeContext.empty [] binderSort
        (applyBindings deepenBindings deepenRule.left) := by
  refine ⟨by decide +kernel, ?_⟩
  have typed : RuleTyping binderLanguage deepenRule deepenScope binderSort :=
    ruleTyping_of_check (by decide +kernel)
  refine applyBindings_scoped_typed (ambient := []) typed.left (by decide +kernel) ?_
    (fun name member => by simp [deepenRule, restNames, restNamesList] at member)
  intro name member type declared
  simp only [deepenRule, Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.mem_singleton] at member
  subst member
  have declared := instanceContext_sound declared
  simp [deepenRule, FreeTypeContext.ofList] at declared
  subst declared
  exact checkOpenPatternWellSorted_sound (by decide +kernel)

/-- The box rule alone: its left side is a bare collection. -/
def boxLanguage : LanguageDef.Source := { restoreLanguage with rewrites := [boxRule] }

/-- **Negative: the constructor at the root is necessary.**  `{a}` is an object
term of the bag type with a reference step to `Box(a)`, and no sorted step at the
bag type: a bare collection is also a term of its constructor's sort, and the
rule reads it there. -/
theorem box_raw_step_not_sorted_at_source_sort :
    OpenPatternWellSorted boxLanguage FreeTypeContext.empty [] bagType
        (.collection .hashBag [atomA] none) ∧
      Step base boxLanguage (.collection .hashBag [atomA] none) (.apply "Box" [atomA]) ∧
      ¬ SortedStep base boxLanguage FreeTypeContext.empty [] bagType
        (.collection .hashBag [atomA] none) (.apply "Box" [atomA]) := by
  have sourceTyped := (RestAwareTyping.checkSchemaHasType_sound (language := boxLanguage)
    (free := FreeTypeContext.empty) (bound := []) (pattern := .collection .hashBag [atomA] none)
    (expected := bagType) (by decide +kernel)).forget
  refine ⟨⟨sourceTyped, by decide +kernel, by decide +kernel, sourceTyped.isWellScopedAt⟩,
    ⟨1, .rule (rule := boxRule) (initialBindings := [("r", .collection .hashBag [] none), ("x", atomA)])
      (finalBindings := [("r", .collection .hashBag [] none), ("x", atomA)])
      (by simp [boxLanguage]) (by decide +kernel) (.nil _) (by decide +kernel)⟩, ?_⟩
  intro step
  have typed := (sortedStep_preserves step).1
  obtain ⟨_, _, _, sortEq⟩ := declared_constructor_of_hasType_apply typed
  cases sortEq

/-! ## Controls: a rest bound by a step premise -/

/-- `Wrap({a | r}) ~> Wrap({b | r})`. -/
def swapWrapRule : RewriteRule where
  name := "SwapWrap"
  typeContext := [("r", bagType)]
  premises := []
  left := .apply "Wrap" [.collection .hashBag [atomA] (some "r")]
  right := .apply "Wrap" [.collection .hashBag [atomB] (some "r")]

/-- `Cons(head, tail) ~> Wrap({head | result})` when `tail ~> Wrap({| result})`:
the rest `result` is bound by the premise's target and spliced. -/
def restoreWrapRule : RewriteRule where
  name := "RestoreWrap"
  typeContext := [("head", elementSort), ("tail", elementSort), ("result", bagType)]
  premises := [.congruence (.fvar "tail") (.apply "Wrap" [.collection .hashBag [] (some "result")])]
  left := .apply "Cons" [.fvar "head", .fvar "tail"]
  right := .apply "Wrap" [.collection .hashBag [.fvar "head"] (some "result")]

def wrapLanguage : LanguageDef.Source where
  name := "SortedRewritingWrap"
  types := [{ name := "P" }]
  terms := [
    { label := "a", category := "P", params := [], syntaxPattern := [.terminal "a"] },
    { label := "b", category := "P", params := [], syntaxPattern := [.terminal "b"] },
    { label := "Wrap", category := "P", params := [.simple "ps" bagType],
      syntaxPattern := [.terminal "Wrap", .nonTerminal "ps"],
      collectionRepresentation := .wrapped },
    { label := "Cons", category := "P", params := [.simple "h" elementSort, .simple "t" elementSort],
      syntaxPattern := [.terminal "Cons", .nonTerminal "h", .nonTerminal "t"] }]
  equations := []
  rewrites := [restoreWrapRule, swapWrapRule]

theorem wrapLanguage_valid : wrapLanguage.validate = [] := by decide_cbv

theorem wrapLanguage_choice : CollectionChoiceDeterministic wrapLanguage :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem wrapLanguage_typesRedexes :
    TypesRedexes [] wrapLanguage FreeTypeContext.empty Set.univ := by
  intro rule member
  simp only [wrapLanguage, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · refine ruleTypesRedexes_of_headed wrapLanguage_valid (scope := BinderScope.empty)
      (ruleType := elementSort) ⟨ruleTyping_of_check (by decide +kernel), ?_,
        by decide +kernel, by decide_cbv, by decide_cbv,
        fun name member => .inl ((by decide +kernel :
          ∀ name ∈ restNames restoreWrapRule.right, name ∈ restNames restoreWrapRule.left ++
            restoreWrapRule.premises.flatMap premiseRests) name member)⟩ ⟨_, _, rfl⟩
    intro premise member
    simp only [restoreWrapRule, List.mem_singleton] at member
    subst member
    exact ⟨[], premiseTyping_of_check (type := elementSort) (by decide +kernel),
      fun _ inside => inside, atStepDepth_of_check (by decide +kernel)⟩
  · exact ruleTypesRedexes_of_headed wrapLanguage_valid (scope := BinderScope.empty)
      (ruleType := elementSort) (MatchSorted.of_premiseFree
        (ruleTyping_of_check (by decide +kernel)) rfl (by decide +kernel) (by decide_cbv)
        fun name member => .inl ((by decide +kernel :
          ∀ name ∈ restNames swapWrapRule.right, name ∈ restNames swapWrapRule.left) name member))
      ⟨_, _, rfl⟩

/-- `Cons(a, Wrap({a}))`. -/
def wrapSource : Pattern := .apply "Cons" [atomA, .apply "Wrap" [.collection .hashBag [atomA] none]]

/-- `Wrap({a, b})`. -/
def wrapTarget : Pattern := .apply "Wrap" [.collection .hashBag [atomA, atomB] none]

def wrapInitial : Bindings :=
  [("tail", .apply "Wrap" [.collection .hashBag [atomA] none]), ("head", atomA)]

def wrapFinal : Bindings := ("result", .collection .hashBag [atomB] none) :: wrapInitial

/-- The reference step: the premise steps `Wrap({a})` to `Wrap({b})`, binds the
rest to `{b}`, and the rule splices it. -/
theorem raw_restoreWrap : Step base wrapLanguage wrapSource wrapTarget := by
  have inner : StepAt base wrapLanguage 1 (.apply "Wrap" [.collection .hashBag [atomA] none])
      (.apply "Wrap" [.collection .hashBag [atomB] none]) :=
    .rule (rule := swapWrapRule) (initialBindings := swapBindings) (finalBindings := swapBindings)
      (by simp [wrapLanguage]) (by decide +kernel) (.nil _) (by decide +kernel)
  have tailValue : applyBindings wrapInitial (.fvar "tail") =
      .apply "Wrap" [.collection .hashBag [atomA] none] := by decide +kernel
  exact ⟨2, .rule (rule := restoreWrapRule) (initialBindings := wrapInitial)
    (finalBindings := wrapFinal) (by simp [wrapLanguage]) (by decide +kernel)
    (.cons (.congruence (premiseBindings := [("result", .collection .hashBag [atomB] none)])
      (tailValue ▸ inner) (by decide +kernel) (by decide +kernel)) (.nil _))
    (by decide +kernel)⟩

/-- **Positive, a rest bound by a step premise.**  The reference step of the
RestoreCons-shaped rule from `Cons(a, Wrap({a}))` is sorted by the theorem. -/
theorem restoreWrap_raw_step_sorted :
    SortedStep base wrapLanguage FreeTypeContext.empty [] elementSort wrapSource wrapTarget :=
  (step_iff_sortedStep wrapLanguage_valid wrapLanguage_choice (base_sorted wrapLanguage _)
    wrapLanguage_typesRedexes (Set.mem_univ _)
    (checkOpenPatternWellSorted_sound (by decide +kernel))).mp
    raw_restoreWrap

/-! ## Controls: a relation query -/

def natSort : TypeExpr := .base "N"

/-- `next : P × P`. -/
def nextSignature : LogicRelationDecl := { name := "next", argTypes := [elementSort, elementSort] }

/-- `Q(x) ~> R(y)` when `next(x, y)`. -/
def nextRule : RewriteRule where
  name := "Next"
  typeContext := [("x", elementSort), ("y", elementSort)]
  premises := [.relationQuery "next" [.fvar "x", .fvar "y"]]
  left := .apply "Q" [.fvar "x"]
  right := .apply "R" [.fvar "y"]

def queryLanguage : LanguageDef.Source where
  name := "SortedRewritingQuery"
  types := [{ name := "P" }, { name := "N" }]
  terms := [
    { label := "a", category := "P", params := [], syntaxPattern := [.terminal "a"] },
    { label := "b", category := "P", params := [], syntaxPattern := [.terminal "b"] },
    { label := "zero", category := "N", params := [], syntaxPattern := [.terminal "zero"] },
    { label := "Q", category := "P", params := [.simple "x" elementSort],
      syntaxPattern := [.terminal "Q", .nonTerminal "x"] },
    { label := "R", category := "P", params := [.simple "y" elementSort],
      syntaxPattern := [.terminal "R", .nonTerminal "y"] }]
  equations := []
  rewrites := [nextRule]

theorem queryLanguage_valid : queryLanguage.validate = [] := by decide_cbv

theorem queryLanguage_choice : CollectionChoiceDeterministic queryLanguage :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem queryLanguage_typesRedexes :
    TypesRedexes [nextSignature] queryLanguage FreeTypeContext.empty Set.univ := by
  intro rule member
  simp only [queryLanguage, List.mem_singleton] at member
  subst member
  refine ruleTypesRedexes_of_headed queryLanguage_valid (scope := BinderScope.empty)
    (ruleType := elementSort) ⟨ruleTyping_of_check (by decide +kernel), ?_,
      by decide +kernel, by decide_cbv, by decide_cbv,
      fun name member => by simp [nextRule, restNames, restNamesList] at member⟩ ⟨_, _, rfl⟩
  intro premise member
  simp only [nextRule, List.mem_singleton] at member
  subst member
  exact ⟨[], premiseTyping_of_check (type := elementSort) (by decide +kernel),
    fun _ inside => inside, atStepDepth_of_check (by decide +kernel)⟩

def zeroTerm : Pattern := .apply "zero" []

/-- The one row `next(a, b)`. -/
def nextEnv : RelationEnv where
  tuples := fun relation _ => if relation = "next" then [[atomA, atomB]] else []

/-- The one row `next(a, zero)`: `zero` is an object term of `N`, not of the
declared `P`. -/
def junkNextEnv : RelationEnv where
  tuples := fun relation _ => if relation = "next" then [[atomA, zeroTerm]] else []

/-- The declared signature of `next` is read at arity two only. -/
private theorem next_declared {relation : String} {arity : Nat} {argTypes : List TypeExpr}
    (declared : relationArgTypes? [nextSignature] relation arity = some argTypes) :
    relation = "next" ∧ arity = 2 ∧ argTypes = [elementSort, elementSort] := by
  unfold relationArgTypes? at declared
  by_cases hit : (nextSignature.name == relation && nextSignature.argTypes.length == arity) = true
  · simp only [List.filter_cons, hit, ite_true, List.filter_nil, Option.some.injEq] at declared
    simp only [nextSignature, Bool.and_eq_true, beq_iff_eq, List.length_cons, List.length_nil]
      at hit
    exact ⟨hit.1.symm, by omega, declared.symm⟩
  · simp only [List.filter_cons, hit, List.filter_nil] at declared
    cases declared

theorem nextEnv_sorted :
    SortedEvaluator [nextSignature] (engineBasePremises nextEnv) queryLanguage
      FreeTypeContext.empty := by
  refine engineBasePremises_sorted ?_ (builtinRows_sorted_of_eq_undeclared (by decide +kernel))
  intro relation asked row argTypes declared member
  obtain ⟨rfl, _, rfl⟩ := next_declared declared
  simp only [nextEnv, ite_true, List.mem_singleton] at member
  subst member
  exact .cons (checkOpenPatternWellSorted_sound (by decide +kernel))
    (.cons (checkOpenPatternWellSorted_sound (by decide +kernel)) .nil)

/-- The reference step through the query: `Q(a) ~> R(b)`. -/
theorem raw_next_step : Step (engineBasePremises nextEnv) queryLanguage
    (.apply "Q" [atomA]) (.apply "R" [atomB]) :=
  ⟨1, .rule (rule := nextRule) (initialBindings := [("x", atomA)])
    (finalBindings := [("y", atomB), ("x", atomA)]) (by simp [queryLanguage]) (by decide +kernel)
    (.cons (.relationQuery (by decide +kernel)) (.nil _)) (by decide +kernel)⟩

/-- **Positive, a relation query.**  The reference step through a typed row is
sorted by the theorem. -/
theorem next_raw_step_sorted :
    SortedStep (engineBasePremises nextEnv) queryLanguage FreeTypeContext.empty [] elementSort
      (.apply "Q" [atomA]) (.apply "R" [atomB]) :=
  (step_iff_sortedStep queryLanguage_valid queryLanguage_choice nextEnv_sorted
    queryLanguage_typesRedexes (Set.mem_univ _)
    (checkOpenPatternWellSorted_sound (by decide +kernel))).mp
    raw_next_step

/-- **Negative: the row discipline is necessary.**  The row `next(a, zero)`
holds an object term of `N` where `P` is declared.  The reference step through
it takes the object term `Q(a)` to `R(zero)`, and no sorted step at `P` reaches
that. -/
theorem junk_row_raw_step_not_sorted :
    OpenPatternWellSorted queryLanguage FreeTypeContext.empty [] natSort zeroTerm ∧
      ¬ OpenPatternWellSorted queryLanguage FreeTypeContext.empty [] elementSort zeroTerm ∧
      OpenPatternWellSorted queryLanguage FreeTypeContext.empty [] elementSort
        (.apply "Q" [atomA]) ∧
      Step (engineBasePremises junkNextEnv) queryLanguage (.apply "Q" [atomA])
        (.apply "R" [zeroTerm]) ∧
      ¬ SortedStep (engineBasePremises junkNextEnv) queryLanguage FreeTypeContext.empty []
        elementSort (.apply "Q" [atomA]) (.apply "R" [zeroTerm]) := by
  refine ⟨checkOpenPatternWellSorted_sound (by decide +kernel),
    fun object => absurd (checkOpenPatternWellSorted_complete object) (by decide +kernel),
    checkOpenPatternWellSorted_sound (by decide +kernel),
    ⟨1, .rule (rule := nextRule) (initialBindings := [("x", atomA)])
      (finalBindings := [("y", zeroTerm), ("x", atomA)]) (by simp [queryLanguage])
      (by decide +kernel) (.cons (.relationQuery (by decide +kernel)) (.nil _))
      (by decide +kernel)⟩, ?_⟩
  intro step
  exact absurd (checkOpenPatternWellSorted_complete (sortedStep_preserves step)) (by decide +kernel)

/-- **The evaluator hypothesis is necessary.**  Every other hypothesis of
`step_iff_sortedStep` holds for the query presentation, so the engine over the
junk row is not a sorted evaluator. -/
theorem junkNextEnv_not_sorted :
    ¬ SortedEvaluator [nextSignature] (engineBasePremises junkNextEnv) queryLanguage
      FreeTypeContext.empty := by
  intro sorted
  obtain ⟨_, _, sourceObject, raw, notSorted⟩ := junk_row_raw_step_not_sorted
  exact notSorted ((step_iff_sortedStep queryLanguage_valid queryLanguage_choice sorted
    queryLanguage_typesRedexes (Set.mem_univ _) sourceObject).mp raw)

/-! ## Controls: a bag step premise, its rest bound as a whole value -/

/-- The rule shaped like CHR's RestoreCons, with its bag step. -/
def restoreSwapLanguage : LanguageDef.Source :=
  { restoreLanguage with rewrites := [restoreConsRule, swapRule] }

theorem restoreSwapLanguage_valid : restoreSwapLanguage.validate = [] := by decide_cbv

theorem restoreSwapLanguage_choice : CollectionChoiceDeterministic restoreSwapLanguage :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

/-- The bag rule, typed at each sort of its redexes. -/
private theorem swap_matchSorted (type : TypeExpr)
    (checked : checkRuleTyping restoreSwapLanguage swapRule BinderScope.empty type = true) :
    MatchSorted [] restoreSwapLanguage FreeTypeContext.empty
      (collectionFreeContexts FreeTypeContext.empty) swapRule BinderScope.empty type :=
  MatchSorted.of_premiseFree (ruleTyping_of_check checked) rfl (by decide +kernel)
    (by decide_cbv) fun name member => .inl ((by decide +kernel :
      ∀ name ∈ restNames swapRule.right, name ∈ restNames swapRule.left) name member)

/-- `{a | r}` is a redex at the bag type and, through the bare `Bag`
constructor, at its element sort; the bag rule is typed at both. -/
theorem restoreSwapLanguage_typesRedexes :
    TypesRedexes [] restoreSwapLanguage FreeTypeContext.empty
      (collectionFreeContexts FreeTypeContext.empty) := by
  intro rule member
  simp only [restoreSwapLanguage, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · refine ruleTypesRedexes_of_headed restoreSwapLanguage_valid (scope := BinderScope.empty)
      (ruleType := elementSort) ⟨ruleTyping_of_check (by decide +kernel), ?_,
        by decide +kernel, by decide_cbv, by decide_cbv, ?_⟩ ⟨_, _, rfl⟩
    · intro premise member
      simp only [restoreConsRule, List.mem_singleton] at member
      subst member
      exact ⟨[], premiseTyping_of_check (type := bagType) (by decide +kernel),
        fun _ inside => inside, atStepDepth_of_check (by decide +kernel)⟩
    · exact fun name _ => .inr (emptyScope_splices name)
  · refine ruleTypesRedexes_of_collectionHeaded restoreSwapLanguage_valid rfl
      List.mem_cons_self List.mem_cons_self rfl
      ⟨_, swap_matchSorted _ (by decide +kernel)⟩ ?_
    intro constructor constructorMember shape
    simp only [restoreSwapLanguage, restoreLanguage, List.mem_cons, List.not_mem_nil,
      or_false] at constructorMember
    rcases constructorMember with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd shape (by decide +kernel)
      | exact ⟨_, swap_matchSorted _ (by decide +kernel)⟩

/-- `{a, b}`. -/
def restoredBag : Pattern := .collection .hashBag [atomA, atomB] none

/-- The reference step: the premise steps the bag `{a}` to `{b}`, binds it to
`result` as a whole value, and the rule splices it. -/
theorem raw_restoreCons : Step base restoreSwapLanguage consSource restoredBag := by
  have inner : StepAt base restoreSwapLanguage 1 (.collection .hashBag [atomA] none)
      (.collection .hashBag [atomB] none) :=
    .rule (rule := swapRule) (initialBindings := swapBindings) (finalBindings := swapBindings)
      (by simp [restoreSwapLanguage]) (by decide +kernel) (.nil _) (by decide +kernel)
  have tailValue : applyBindings consInitial (.fvar "tail") =
      .collection .hashBag [atomA] none := by decide +kernel
  exact ⟨2, .rule (rule := restoreConsRule) (initialBindings := consInitial)
    (finalBindings := consFinal) (by simp [restoreSwapLanguage]) (by decide +kernel)
    (.cons (.congruence (premiseBindings := [("result", .collection .hashBag [atomB] none)])
      (tailValue ▸ inner) (by decide +kernel) (by decide +kernel)) (.nil _))
    (by decide +kernel)⟩

/-- **Positive, a bag step premise and a rest bound as a whole value.**  The
reference step of the RestoreCons-shaped rule from `Cons(a, {a})` is sorted by
the theorem, in the closed context. -/
theorem restoreCons_raw_step_sorted :
    SortedStep base restoreSwapLanguage FreeTypeContext.empty [] elementSort consSource
      restoredBag :=
  (step_iff_sortedStep restoreSwapLanguage_valid restoreSwapLanguage_choice
    (base_sorted restoreSwapLanguage _) restoreSwapLanguage_typesRedexes
    nil_mem_collectionFreeContexts_empty
    (checkOpenPatternWellSorted_sound (by decide +kernel))).mp raw_restoreCons

/-! ## Controls: a rest bound as a whole left argument -/

/-- `k(r) ~> k({a | r})`: the bag `r` is matched as a whole argument and
spliced. -/
def growRule : RewriteRule where
  name := "Grow"
  typeContext := [("r", bagType)]
  premises := []
  left := .apply "k" [.fvar "r"]
  right := .apply "k" [.collection .hashBag [atomA] (some "r")]

def growLanguage : LanguageDef.Source := { junkLanguage with rewrites := [growRule] }

theorem growLanguage_valid : growLanguage.validate = [] := by decide_cbv

theorem growLanguage_choice : CollectionChoiceDeterministic growLanguage :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem growLanguage_typesRedexes (free : FreeTypeContext) :
    TypesRedexes [] growLanguage free (collectionFreeContexts free) := by
  intro rule member
  simp only [growLanguage, List.mem_singleton] at member
  subst member
  exact ruleTypesRedexes_of_headed growLanguage_valid (scope := BinderScope.empty)
    (ruleType := elementSort) (MatchSorted.of_premiseFree
      (ruleTyping_of_check (by decide +kernel)) rfl (by decide +kernel) (by decide_cbv)
      fun name _ => .inr (emptyScope_splices name))
    ⟨_, _, rfl⟩

def grownSource : Pattern := .apply "k" [.collection .hashBag [atomB] none]

def grownTarget : Pattern := .apply "k" [.collection .hashBag [atomA, atomB] none]

/-- **Positive.**  In the closed context the reference step `k({b}) ~> k({a, b})`
is sorted by the theorem. -/
theorem grow_raw_step_sorted :
    SortedStep base growLanguage FreeTypeContext.empty [] elementSort grownSource grownTarget :=
  (step_iff_sortedStep growLanguage_valid growLanguage_choice (base_sorted growLanguage _)
    (growLanguage_typesRedexes _) nil_mem_collectionFreeContexts_empty
    (checkOpenPatternWellSorted_sound (by decide +kernel))).mp
    ⟨1, .rule (rule := growRule) (initialBindings := [("r", .collection .hashBag [atomB] none)])
      (finalBindings := [("r", .collection .hashBag [atomB] none)]) (by simp [growLanguage])
      (by decide +kernel) (.nil _) (by decide +kernel)⟩

/-- The splice of the whole value, read off the sorted value in the closed
context. -/
theorem grow_spliced_of_closed :
    RestsSpliced growRule.right [("r", .collection .hashBag [atomB] none)] :=
  restsSpliced_of_collectionFree (language := growLanguage) (free := FreeTypeContext.empty)
    (bound := []) (scope := BinderScope.empty) (typeContext := growRule.typeContext)
    (sortedBindings_of_check (by decide +kernel))
    (fun name member => by
      simp [growRule, atomA, restNames, restNamesList] at member
      subst member
      exact ⟨.hashBag, elementSort, by simp [growRule, bagType]⟩)
    (fun _ _ => nil_mem_collectionFreeContexts_empty)

/-- `k(s)`, the free atom `s` of the bag type at the whole argument. -/
def atomSource : Pattern := .apply "k" [.fvar "s"]

/-- `k({a | r})`: the free atom does not splice, and the tail stays open. -/
def atomTarget : Pattern := .apply "k" [.collection .hashBag [atomA] (some "r")]

/-- **Negative: the context condition is necessary.**  With a free atom of the
bag type the context is not collection-free; `k(s)` is an object term with a
reference step to `k({a | r})`, which no sorted step reaches. -/
theorem atom_raw_step_not_sorted :
    ¬ CollectionFree bagAtomContext [] ∧
      OpenPatternWellSorted growLanguage bagAtomContext [] elementSort atomSource ∧
      Step base growLanguage atomSource atomTarget ∧
      ¬ SortedStep base growLanguage bagAtomContext [] elementSort atomSource atomTarget := by
  refine ⟨fun closed => by
      have notCollection := closed.1 "s" bagType (by simp [bagAtomContext])
      simp [bagType, isCollectionType] at notCollection,
    checkOpenPatternWellSorted_sound (by decide +kernel),
    ⟨1, .rule (rule := growRule) (initialBindings := [("r", .fvar "s")])
      (finalBindings := [("r", .fvar "s")]) (by simp [growLanguage]) (by decide +kernel)
      (.nil _) (by decide +kernel)⟩, ?_⟩
  intro step
  have object := (sortedStep_preserves step).2.2.1
  exact absurd object (by decide +kernel)

end Mettapedia.GSLT.LanguageDef.SortedRewritingControls
