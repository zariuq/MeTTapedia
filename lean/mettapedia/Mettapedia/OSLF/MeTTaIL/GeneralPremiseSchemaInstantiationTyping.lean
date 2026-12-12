module

public import Mettapedia.OSLF.MeTTaIL.GeneralPremiseSchemaProjection
public import Mettapedia.OSLF.MeTTaIL.GeneralPremiseScopedTyping
public import Mettapedia.GSLT.LanguageDef.TypedOccurrenceSubstitution
public import Mettapedia.GSLT.LanguageDef.WellSortedFillInversion
public import Mettapedia.GSLT.LanguageDef.Continued.ContinuationDecorationBinding

/-!
# Sorted structural premise instantiation

Contextual captures instantiate with typed arguments at their authored
occurrence. An empty argument list is an instance. Structural instantiation
of a root projection preserves typing and constructor argument
representations. Object free names and schema metavariables have separate
contexts.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.GeneralPremise

open Syntax RuleBinding ScopedRuleMatching Substitution
open Mettapedia.GSLT.LanguageDef.WellSorted

theorem findType_eq_lookup (entries : List (String × TypeExpr)) (name : String) :
    (entries.find? fun entry => entry.1 == name).map Prod.snd = entries.lookup name := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
      rcases entry with ⟨key, type⟩
      by_cases same : key = name
      · subst key
        simp [List.find?, List.lookup]
      · have forward : (key == name) = false := beq_eq_false_iff_ne.mpr same
        have backward : (name == key) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
        simp only [List.find?, List.lookup, forward, backward, ih]

theorem lookupRuleType?_eq_lookup (rule : RewriteRule) (name : String) :
    lookupRuleType? rule name = rule.typeContext.lookup name :=
  findType_eq_lookup rule.typeContext name

theorem instantiateAt?_preservesRepresentation
    {rule : RewriteRule} {spec : RuleBindingSpec} {ambient depth : Nat}
    {site : RulePatternSite} {path : List Nat} {assignment : Assignment}
    {schema actual : Pattern} {parameter : TermParam}
    (representation : MatchesParameterRepresentation parameter schema)
    (projected : instantiateAt? rule spec ambient site path depth assignment schema = some actual) :
    MatchesParameterRepresentation parameter actual := by
  cases parameter with
  | simple => exact True.intro
  | abstractionNamed binder body type =>
      obtain ⟨_, schemaBody, same⟩ := (matchesParameterRepresentation_abstractionNamed_iff
        binder body type schema).mp representation
      subst schema
      simp only [instantiateAt?, instantiateWith?, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.some.injEq] at projected
      obtain ⟨actualBody, _, same⟩ := projected
      subst actual
      exact True.intro
  | multiAbstractionNamed binders body type =>
      obtain ⟨arity, _, schemaBody, same⟩ := (matchesParameterRepresentation_multiAbstractionNamed_iff
        binders body type schema).mp representation
      subst schema
      simp only [instantiateAt?, instantiateWith?, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.some.injEq] at projected
      obtain ⟨actualBody, _, same⟩ := projected
      subst actual
      exact True.intro

/-- A typed capture applied to typed arguments yields a typed instance in the
original caller context extended by the occurrence's local binders. -/
theorem TypedAssignment.instantiateCapture
    {environment : Environment} {context : Context} {assignment : Assignment}
    {name : String} {value : ContextualValue} {expected : TypeExpr}
    {dependencies locals : List TypeExpr} {arguments : List Pattern}
    (typed : TypedAssignment environment context assignment)
    (found : lookup assignment name = some value)
    (declared : lookupRuleType? context.rule name = some expected)
    (dependencySorts : dependencies? context.spec name = some dependencies)
    (argumentTypes : List.Forall₂
      (HasType environment.language environment.free (locals ++ context.bound))
      arguments dependencies) :
    ∃ actual, instantiateValue? value context.bound.length locals.length arguments = some actual ∧
      HasType environment.language environment.free (locals ++ context.bound) actual expected := by
  obtain ⟨storedDependencies, storedType, storedSorts, storedDeclaration, metadata, ambient, bodyTyped⟩ :=
    typed.1 name value (ConditionalEquationExecution.lookup_assignment_member _ _ _ found)
  have sameDependencies := Option.some.inj (storedSorts.symm.trans dependencySorts)
  have sameType := Option.some.inj (storedDeclaration.symm.trans
    ((lookupRuleType?_eq_lookup context.rule name) ▸ declared))
  have sorting : HasType environment.language environment.free (dependencies ++ context.bound)
      value.body expected := by
    simpa only [sameDependencies, sameType] using bodyTyped
  have asRecord : value = { dependencies, ambient := context.bound.length, body := value.body } := by
    have dependenciesEq := metadata.trans sameDependencies
    cases value
    simp_all only
  rw [asRecord]
  exact ⟨_, instantiateValue?_typedList sorting argumentTypes,
    sorting.substituteOccurrenceList argumentTypes⟩

/-- The static occurrence check supplies the arguments used by instantiation
at that exact site and path. Open the local context inside the caller context
without changing the authored argument terms. -/
theorem TypedAssignment.instantiateOccurrence
    {environment : Environment} {context : Context} {assignment : Assignment}
    {domains locals : List TypeExpr} {site : RulePatternSite} {path : List Nat}
    {name : String} {value : ContextualValue} {expected : TypeExpr}
    (typed : TypedAssignment environment context assignment)
    (found : lookup assignment name = some value)
    (declared : lookupRuleType? context.rule name = some expected)
    (checked : SchemaTyping.dependencyArgumentsChecked environment.language domains
      context.rule context.spec site locals path name = true) :
    ∃ actual,
      instantiateAt? context.rule context.spec context.bound.length site path locals.length
          assignment (.fvar name) = some actual ∧
      HasType environment.language environment.free (locals ++ context.bound) actual expected := by
  obtain ⟨dependencies, arguments, dependencySorts, supplied, argumentTypes⟩ :=
    SchemaTyping.dependencyArgumentsChecked_sound checked
  have opened : List.Forall₂
      (HasType environment.language environment.free (locals ++ context.bound))
      arguments dependencies := by
    apply argumentTypes.imp
    intro argument dependency formed
    have renamed := formed.recontextualizeFree (target := environment.free) (fun _ missing => by
      simp [FreeTypeContext.empty] at missing)
    have prefixed : HasType environment.language environment.free
        (locals ++ []) argument dependency := by simpa only [List.append_nil] using renamed
    have lifted := prefixed.liftBVars_insert (inserted := context.bound)
    simpa only [liftBVars_eq_self_of_isWellScopedAt (shift := context.bound.length) renamed.isWellScopedAt,
      List.append_nil] using lifted
  obtain ⟨actual, read, formed⟩ := typed.instantiateCapture found declared dependencySorts opened
  exact ⟨actual, by simp only [instantiateAt?, instantiateWith?, Option.bind_eq_bind,
    found, supplied, read, Option.bind_some], formed⟩

mutual
  theorem instantiateAt?_typed
      {environment : Environment} {context : Context} {assignment : Assignment}
      {locals : List TypeExpr} {site : RulePatternSite} {path : List Nat}
      {schema actual : Pattern} {expected : TypeExpr}
      (typed : TypedAssignment environment context assignment)
      (checked : checkRootProjectionSchema context.rule context.spec site path schema = true)
      (schemaTyped : HasType environment.language (lookupRuleType? context.rule) locals schema expected)
      (projected : instantiateAt? context.rule context.spec context.bound.length site path
        locals.length assignment schema = some actual) :
      HasType environment.language environment.free (locals ++ context.bound) actual expected := by
    cases schemaTyped with
    | bvar found =>
        simp only [instantiateAt?, instantiateWith?, Option.some.injEq] at projected
        subst actual
        exact .bvar (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]; exact found)
    | fvar found =>
        have arguments : arguments? context.rule context.spec _ site path = some [] :=
          beq_iff_eq.mp checked
        simp only [instantiateAt?, instantiateWith?, arguments, Option.bind_eq_bind,
          Option.bind_some, Option.bind_eq_some_iff] at projected
        obtain ⟨value, stored, read⟩ := projected
        obtain ⟨dependencies, dependencySorts, arity⟩ := arguments?_length arguments
        have empty : dependencies = [] := by simpa using arity.symm
        subst dependencies
        obtain ⟨result, instantiated, formed⟩ :=
          typed.instantiateCapture stored found dependencySorts List.Forall₂.nil
        exact Option.some.inj (instantiated.symm.trans read) ▸ formed
    | constructor member ordinary argumentsTyped =>
        simp only [instantiateAt?, instantiateWith?, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.some.injEq] at projected
        obtain ⟨actualArguments, read, same⟩ := projected
        subst actual
        exact .constructor member ordinary (instantiateArgsAt?_typed typed checked argumentsTyped read)
    | @lambda _ binder schemaBody domain codomain bodyTyped =>
        have bodyChecked : checkRootProjectionSchema context.rule context.spec site (path ++ [0]) schemaBody = true := checked
        simp only [instantiateAt?, instantiateWith?, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.some.injEq] at projected
        obtain ⟨actualBody, read, same⟩ := projected
        subst actual
        apply HasType.lambda
        exact instantiateAt?_typed (locals := domain :: locals) typed bodyChecked bodyTyped read
    | @multiLambda _ arity binders schemaBody domain codomain bodyTyped =>
        have bodyChecked : checkRootProjectionSchema context.rule context.spec site (path ++ [0]) schemaBody = true := checked
        simp only [instantiateAt?, instantiateWith?, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.some.injEq] at projected
        obtain ⟨actualBody, read, same⟩ := projected
        subst actual
        apply HasType.multiLambda
        have bodyRead : instantiateAt? context.rule context.spec context.bound.length site (path ++ [0])
            (List.replicate arity domain ++ locals).length assignment schemaBody = some actualBody := by
          simpa only [instantiateAt?, List.length_append, List.length_replicate, Nat.add_comm] using read
        simpa only [List.append_assoc] using
          instantiateAt?_typed (locals := List.replicate arity domain ++ locals) typed bodyChecked bodyTyped bodyRead
    | subst bodyTyped replacementTyped =>
        simp only [checkRootProjectionSchema, Bool.and_eq_true] at checked
        simp only [instantiateAt?, instantiateWith?, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.some.injEq] at projected
        obtain ⟨actualBody, bodyRead, actualReplacement, replacementRead, same⟩ := projected
        subst actual
        have body := instantiateAt?_typed (locals := _ :: locals) typed checked.1 bodyTyped bodyRead
        have replacement := instantiateAt?_typed typed checked.2 replacementTyped replacementRead
        exact body.instantiateBVar replacement
    | collection elementsTyped =>
        simp only [checkRootProjectionSchema, Bool.and_eq_true, Option.isNone_iff_eq_none] at checked
        rcases checked with ⟨restNone, checked⟩
        subst restNone
        simp only [instantiateAt?, instantiateWith?, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.some.injEq] at projected
        obtain ⟨actualElements, read, same⟩ := projected
        subst actual
        exact .collection (instantiateElementsAt?_typed typed checked elementsTyped read)
    | collectionConstructor member shape elementsTyped =>
        simp only [checkRootProjectionSchema, Bool.and_eq_true, Option.isNone_iff_eq_none] at checked
        rcases checked with ⟨restNone, checked⟩
        subst restNone
        simp only [instantiateAt?, instantiateWith?, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.some.injEq] at projected
        obtain ⟨actualElements, read, same⟩ := projected
        subst actual
        exact .collectionConstructor member shape
          (instantiateElementsAt?_typed typed checked elementsTyped read)
  termination_by sizeOf schema
  decreasing_by
    all_goals subst_vars
    all_goals simp_wf
    all_goals omega

  theorem instantiateArgsAt?_typed
      {environment : Environment} {context : Context} {assignment : Assignment}
      {locals : List TypeExpr} {site : RulePatternSite} {path : List Nat} {index : Nat}
      {schemas actuals : List Pattern} {parameters : List TermParam}
      (typed : TypedAssignment environment context assignment)
      (checked : checkRootProjectionArguments context.rule context.spec site path index schemas = true)
      (schemaTyped : ArgumentsHaveTypes environment.language (lookupRuleType? context.rule) locals schemas parameters)
      (projected : instantiateArgsWith? instantiateBVar context.rule context.spec context.bound.length
        site path locals.length assignment index schemas = some actuals) :
      ArgumentsHaveTypes environment.language environment.free (locals ++ context.bound) actuals parameters := by
    cases schemaTyped with
    | nil =>
        simp only [instantiateArgsWith?, Option.some.injEq] at projected
        subst actuals
        exact .nil
    | cons representation expected headTyped tailTyped =>
        simp only [checkRootProjectionArguments, Bool.and_eq_true] at checked
        simp only [instantiateArgsWith?, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.some.injEq] at projected
        obtain ⟨head, headRead, tail, tailRead, same⟩ := projected
        subst actuals
        exact .cons (instantiateAt?_preservesRepresentation representation headRead) expected
          (instantiateAt?_typed typed checked.1 headTyped headRead)
          (instantiateArgsAt?_typed typed checked.2 tailTyped tailRead)
  termination_by sizeOf schemas
  decreasing_by
    all_goals subst_vars
    all_goals simp_wf
    omega

  theorem instantiateElementsAt?_typed
      {environment : Environment} {context : Context} {assignment : Assignment}
      {locals : List TypeExpr} {site : RulePatternSite} {path : List Nat} {index : Nat}
      {schemas actuals : List Pattern} {elementType : TypeExpr}
      (typed : TypedAssignment environment context assignment)
      (checked : checkRootProjectionArguments context.rule context.spec site path index schemas = true)
      (schemaTyped : ElementsHaveType environment.language (lookupRuleType? context.rule) locals schemas elementType)
      (projected : instantiateArgsWith? instantiateBVar context.rule context.spec context.bound.length
        site path locals.length assignment index schemas = some actuals) :
      ElementsHaveType environment.language environment.free (locals ++ context.bound) actuals elementType := by
    cases schemaTyped with
    | nil =>
        simp only [instantiateArgsWith?, Option.some.injEq] at projected
        subst actuals
        exact .nil _ _
    | cons headTyped tailTyped =>
        simp only [checkRootProjectionArguments, Bool.and_eq_true] at checked
        simp only [instantiateArgsWith?, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.some.injEq] at projected
        obtain ⟨head, headRead, tail, tailRead, same⟩ := projected
        subst actuals
        exact .cons (instantiateAt?_typed typed checked.1 headTyped headRead)
          (instantiateElementsAt?_typed typed checked.2 tailTyped tailRead)
  termination_by sizeOf schemas
  decreasing_by
    all_goals subst_vars
    all_goals simp_wf
    omega
end

open SchemaTyping (OccurrenceCheck checkSchemaType checkSchemaArguments checkSchemaElements
  checkRestAt dependencyArgumentsChecked)

@[simp] private theorem occurrenceAtChild (check : OccurrenceCheck) (path : List Nat) (child : Nat) :
    OccurrenceCheck.atChild (fun bound address name => check bound (path ++ address) name) child =
      (fun bound address name => check bound ((path ++ [child]) ++ address) name) := by
  funext bound address name
  simp [OccurrenceCheck.atChild, List.append_assoc]

/-- Read children after the initial entries of one ordered argument list. -/
private def argumentOccurrences (check : OccurrenceCheck) (parent : List Nat)
    (index : Nat) : OccurrenceCheck :=
  fun bound address name => check bound (parent ++ match address with
    | [] => []
    | child :: rest => (index + child) :: rest) name

@[simp] private theorem argumentOccurrences_zero (check : OccurrenceCheck) (parent : List Nat) :
    argumentOccurrences check parent 0 = (fun bound address name => check bound (parent ++ address) name) := by
  funext bound address name
  cases address <;> simp [argumentOccurrences]

@[simp] private theorem argumentOccurrences_atChild (check : OccurrenceCheck)
    (parent : List Nat) (index : Nat) :
    (argumentOccurrences check parent index).atChild 0 =
      (fun bound address name => check bound ((parent ++ [index]) ++ address) name) := by
  funext bound address name
  simp [argumentOccurrences, OccurrenceCheck.atChild, List.append_assoc]

@[simp] private theorem argumentOccurrences_nextChild (check : OccurrenceCheck)
    (parent : List Nat) (index : Nat) :
    (argumentOccurrences check parent index).nextChild = argumentOccurrences check parent (index + 1) := by
  funext bound address name
  cases address with
  | nil => rfl
  | cons child rest =>
    have same : index + (child + 1) = index + 1 + child := by omega
    simp only [argumentOccurrences, OccurrenceCheck.nextChild, same]

private theorem checkedArguments_instantiate
    {environment : Environment} {context : Context} {assignment : Assignment}
    {domains locals : List TypeExpr} {site : RulePatternSite} {path : List Nat}
    {check : OccurrenceCheck} {schemas : List Pattern}
    (readTyped : ∀ schema ∈ schemas, ∀ {index expected actual},
      checkSchemaType domains environment.language (lookupRuleType? context.rule) locals schema expected
        (fun bound address name => check bound ((path ++ [index]) ++ address) name) = true →
      instantiateAt? context.rule context.spec context.bound.length site (path ++ [index])
        locals.length assignment schema = some actual →
      HasType environment.language environment.free (locals ++ context.bound) actual expected) :
    ∀ {index : Nat} {parameters : List TermParam} {actuals : List Pattern},
      checkSchemaArguments domains environment.language (lookupRuleType? context.rule) locals schemas
        parameters (argumentOccurrences check path index) = true →
      instantiateArgsWith? instantiateBVar context.rule context.spec context.bound.length site path
        locals.length assignment index schemas = some actuals →
      ArgumentsHaveTypes environment.language environment.free (locals ++ context.bound) actuals parameters := by
  induction schemas with
  | nil =>
    intro index parameters actuals checked projected
    cases parameters with
    | nil =>
      cases Option.some.inj projected
      exact .nil
    | cons => simp [checkSchemaArguments] at checked
  | cons schema schemas ih =>
    intro index parameters actuals checked projected
    cases parameters with
    | nil => simp [checkSchemaArguments] at checked
    | cons parameter parameters =>
      cases sort : parameterType? parameter with
      | none => simp [checkSchemaArguments, sort] at checked
      | some expected =>
        simp only [checkSchemaArguments, sort, argumentOccurrences_atChild,
          argumentOccurrences_nextChild, Bool.and_eq_true] at checked
        simp only [instantiateArgsWith?, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.some.injEq] at projected
        obtain ⟨head, headRead, tail, tailRead, rfl⟩ := projected
        exact .cons (instantiateAt?_preservesRepresentation
          ((matchesParameterRepresentation?_eq_true_iff ..).mp checked.1.1) headRead) sort
          (readTyped schema List.mem_cons_self checked.1.2 headRead)
          (ih (fun arg member => readTyped arg (List.mem_cons_of_mem _ member)) checked.2 tailRead)

private theorem checkedElements_instantiate
    {environment : Environment} {context : Context} {assignment : Assignment}
    {domains locals : List TypeExpr} {site : RulePatternSite} {path : List Nat}
    {check : OccurrenceCheck} {schemas : List Pattern} {element : TypeExpr}
    (readTyped : ∀ schema ∈ schemas, ∀ {index actual},
      checkSchemaType domains environment.language (lookupRuleType? context.rule) locals schema element
        (fun bound address name => check bound ((path ++ [index]) ++ address) name) = true →
      instantiateAt? context.rule context.spec context.bound.length site (path ++ [index])
        locals.length assignment schema = some actual →
      HasType environment.language environment.free (locals ++ context.bound) actual element) :
    ∀ {index : Nat} {actuals : List Pattern},
      checkSchemaElements domains environment.language (lookupRuleType? context.rule) locals schemas
        element (argumentOccurrences check path index) = true →
      instantiateArgsWith? instantiateBVar context.rule context.spec context.bound.length site path
        locals.length assignment index schemas = some actuals →
      ElementsHaveType environment.language environment.free (locals ++ context.bound) actuals element := by
  induction schemas with
  | nil =>
    intro index actuals _ projected
    cases Option.some.inj projected
    exact .nil _ _
  | cons schema schemas ih =>
    intro index actuals checked projected
    simp only [checkSchemaElements, argumentOccurrences_atChild,
      argumentOccurrences_nextChild, Bool.and_eq_true] at checked
    simp only [instantiateArgsWith?, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at projected
    obtain ⟨head, headRead, tail, tailRead, rfl⟩ := projected
    exact .cons (readTyped schema List.mem_cons_self checked.1 headRead)
      (ih (fun arg member => readTyped arg (List.mem_cons_of_mem _ member)) checked.2 tailRead)

private theorem instantiatedOccurrence_typed
    {environment : Environment} {context : Context} {assignment : Assignment}
    {domains locals : List TypeExpr} {site : RulePatternSite} {path : List Nat}
    {name : String} {actual : Pattern} {expected : TypeExpr}
    (typed : TypedAssignment environment context assignment)
    (declared : lookupRuleType? context.rule name = some expected)
    (checked : dependencyArgumentsChecked environment.language domains context.rule context.spec
      site locals path name = true)
    (projected : instantiateAt? context.rule context.spec context.bound.length site path
      locals.length assignment (.fvar name) = some actual) :
    HasType environment.language environment.free (locals ++ context.bound) actual expected := by
  have found : ∃ value, lookup assignment name = some value := by
    simp only [instantiateAt?, instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
    obtain ⟨value, read, _⟩ := projected
    exact ⟨value, read⟩
  obtain ⟨value, read⟩ := found
  obtain ⟨result, instantiates, formed⟩ := typed.instantiateOccurrence read declared checked
  exact Option.some.inj (instantiates.symm.trans projected) ▸ formed

private theorem instantiateCollection_typed
    {environment : Environment} {context : Context} {assignment : Assignment}
    {domains locals : List TypeExpr} {site : RulePatternSite} {path : List Nat}
    {schemas : List Pattern} {rest : Option String} {kind : CollType} {actual : Pattern}
    {element : TypeExpr}
    (typed : TypedAssignment environment context assignment)
    (readTyped : ∀ {explicit : List Pattern},
      instantiateArgsWith? instantiateBVar context.rule context.spec context.bound.length site path
        locals.length assignment 0 schemas = some explicit →
      ElementsHaveType environment.language environment.free (locals ++ context.bound) explicit element)
    (tailChecked : checkRestAt (lookupRuleType? context.rule)
      (fun bound address name => dependencyArgumentsChecked environment.language domains context.rule
        context.spec site bound ((path ++ [schemas.length]) ++ address) name)
      locals kind element rest = true)
    (projected : instantiateAt? context.rule context.spec context.bound.length site path
      locals.length assignment (.collection kind schemas rest) = some actual) :
    ∃ items, actual = .collection kind items none ∧
      ElementsHaveType environment.language environment.free (locals ++ context.bound) items element := by
  simp only [instantiateAt?, instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
  obtain ⟨explicit, explicitRead, filled⟩ := projected
  have explicitTyped := readTyped explicitRead
  cases rest with
  | none => exact ⟨explicit, (Option.some.inj filled).symm, explicitTyped⟩
  | some name =>
    simp only [checkRestAt, Bool.and_eq_true, List.append_nil, beq_iff_eq] at tailChecked
    dsimp only at filled
    simp only [Option.bind_eq_some_iff] at filled
    obtain ⟨entry, found, arguments, supplied, value, read, filled⟩ := filled
    have valueRead : instantiateAt? context.rule context.spec context.bound.length site
        (path ++ [schemas.length]) locals.length assignment (.fvar name) = some value := by
      simp only [instantiateAt?, instantiateWith?, Option.bind_eq_bind, found, supplied, read, Option.bind_some]
    have valueTyped := instantiatedOccurrence_typed typed tailChecked.1 tailChecked.2 valueRead
    cases value <;> try contradiction
    case collection actualKind residual ending =>
      cases ending <;> try contradiction
      cases valueTyped with
      | collection residualTyped =>
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at filled
        exact ⟨_, filled.symm, explicitTyped.append residualTyped⟩

/-- Instantiation of an admitted schema preserves its sort. The checked
occurrence context, the authored argument list and the instantiated term are
related by the same occurrence addresses used by the interpreter. -/
theorem instantiateAt?_typed_of_checked
    {environment : Environment} {context : Context} {assignment : Assignment}
    {domains locals : List TypeExpr} {site : RulePatternSite} {path : List Nat}
    {schema actual : Pattern} {expected : TypeExpr}
    (typed : TypedAssignment environment context assignment)
    (checked : checkSchemaType domains environment.language (lookupRuleType? context.rule) locals schema expected
      (fun bound address name => dependencyArgumentsChecked environment.language domains context.rule
        context.spec site bound (path ++ address) name) = true)
    (projected : instantiateAt? context.rule context.spec context.bound.length site path
      locals.length assignment schema = some actual) :
    HasType environment.language environment.free (locals ++ context.bound) actual expected := by
  induction schema using Pattern.inductionOn generalizing locals path expected actual with
  | hbvar index =>
    simp only [checkSchemaType, beq_iff_eq] at checked
    cases Option.some.inj projected
    exact .bvar (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp checked).1]; exact checked)
  | hfvar name =>
    simp only [checkSchemaType, Bool.and_eq_true, beq_iff_eq, List.append_nil] at checked
    exact instantiatedOccurrence_typed typed checked.1 checked.2 projected
  | happly label arguments ih =>
    simp only [checkSchemaType, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at checked
    obtain ⟨rule, member, ⟨⟨⟨rfl, rfl⟩, ordinary⟩, checked⟩⟩ := checked
    simp only [instantiateAt?, instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at projected
    obtain ⟨actuals, read, rfl⟩ := projected
    exact .constructor member (fun bare => by
      rw [(usesBareCollection?_eq_true_iff rule).mpr bare] at ordinary
      contradiction)
      (checkedArguments_instantiate (check := dependencyArgumentsChecked environment.language domains
        context.rule context.spec site) (fun schema member {_index _expected _actual} checked read => ih schema member checked read)
        (by simpa only [argumentOccurrences_zero] using checked) read)
  | hlambda binder body ih =>
    cases expected <;> simp only [checkSchemaType, Bool.false_eq_true] at checked
    case arrow domain codomain =>
      simp only [instantiateAt?, instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at projected
      obtain ⟨result, bodyRead, rfl⟩ := projected
      exact .lambda (ih (locals := domain :: locals) (path := path ++ [0]) (expected := codomain)
        (by simpa only [occurrenceAtChild] using checked) bodyRead)
  | hmultiLambda arity binders body ih =>
    cases expected <;> simp only [checkSchemaType, Bool.false_eq_true] at checked
    case arrow domain codomain =>
      cases domain <;> simp only [Bool.false_eq_true] at checked
      case multiBinder domain =>
        simp only [instantiateAt?, instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.some.injEq] at projected
        obtain ⟨result, bodyRead, rfl⟩ := projected
        have formed := ih (locals := List.replicate arity domain ++ locals) (path := path ++ [0]) (expected := codomain)
          (by simpa only [occurrenceAtChild] using checked)
          (by simpa only [instantiateAt?, List.length_append, List.length_replicate, Nat.add_comm] using bodyRead)
        exact .multiLambda (by simpa only [List.append_assoc] using formed)
  | hsubst body replacement bodyIH replacementIH =>
    simp only [checkSchemaType, List.any_eq_true, Bool.and_eq_true] at checked
    obtain ⟨domain, _, bodyChecked, replacementChecked⟩ := checked
    simp only [instantiateAt?, instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at projected
    obtain ⟨actualBody, bodyRead, actualReplacement, replacementRead, rfl⟩ := projected
    have formedBody := bodyIH (locals := domain :: locals) (path := path ++ [0]) (expected := expected)
      (by simpa only [occurrenceAtChild] using bodyChecked) bodyRead
    have formedReplacement := replacementIH (path := path ++ [1]) (expected := domain)
      (by simpa only [occurrenceAtChild] using replacementChecked) replacementRead
    exact formedBody.instantiateBVar formedReplacement
  | hcollection kind elements rest ih =>
    have materialize (element : TypeExpr)
        (elementsChecked : checkSchemaElements domains environment.language (lookupRuleType? context.rule)
          locals elements element (fun bound address name => dependencyArgumentsChecked environment.language
            domains context.rule context.spec site bound (path ++ address) name) = true)
        (restChecked : checkRestAt (lookupRuleType? context.rule)
          (fun bound address name => dependencyArgumentsChecked environment.language domains context.rule
            context.spec site bound ((path ++ [elements.length]) ++ address) name) locals kind element rest = true) :
        ∃ items, actual = .collection kind items none ∧
          ElementsHaveType environment.language environment.free (locals ++ context.bound) items element :=
      instantiateCollection_typed typed (fun read =>
        checkedElements_instantiate (check := dependencyArgumentsChecked environment.language domains
          context.rule context.spec site) (fun schema member {_index _actual} checked read => ih schema member checked read)
          (by simpa only [argumentOccurrences_zero] using elementsChecked) read)
        restChecked projected
    simp only [checkSchemaType, Bool.or_eq_true, List.any_eq_true, occurrenceAtChild] at checked
    rcases checked with direct | ⟨rule, member, authored⟩
    · cases expected <;> simp only [Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at direct
      case collection actualKind element =>
        obtain ⟨⟨rfl, elementsChecked⟩, restChecked⟩ := direct
        obtain ⟨items, rfl, formed⟩ := materialize element elementsChecked
          (by simpa only [List.append_assoc] using restChecked)
        exact .collection formed
    · cases carrier : bareCollectionElementType? rule kind expected with
      | none => simp [carrier] at authored
      | some element =>
        simp only [carrier, Bool.and_eq_true] at authored
        obtain ⟨items, rfl, formed⟩ := materialize element authored.1
          (by simpa only [List.append_assoc] using authored.2)
        obtain ⟨rfl, parameter, shape⟩ := (bareCollectionElementType?_eq_some_iff ..).mp carrier
        exact .collectionConstructor member shape formed

/-- The declared endpoint check types either endpoint that is successfully
instantiated in the current premise context. -/
theorem TypedAssignment.instantiateScopedEndpoints
    {environment : Environment} {context : Context} {assignment : Assignment}
    {domains : List TypeExpr} {step : ScopedStepPremise}
    (typed : TypedAssignment environment context assignment)
    (checked : SchemaTyping.checkScopedEndpoints environment.language domains context.rule context.spec
      context.premiseIndex context.quantifierDepth step = true) :
    (∀ {actual}, instantiateAt? context.rule context.spec context.bound.length (context.site 0) []
      step.binders.length assignment step.source = some actual →
        HasType environment.language environment.free (step.binders ++ context.bound) actual step.resultType) ∧
    (∀ {actual}, instantiateAt? context.rule context.spec context.bound.length (context.site 1) []
      step.binders.length assignment step.target = some actual →
        HasType environment.language environment.free (step.binders ++ context.bound) actual step.resultType) := by
  have types : FreeTypeContext.ofList context.rule.typeContext = lookupRuleType? context.rule := by
    funext name
    rw [FreeTypeContext.ofList_lookup, lookupRuleType?_eq_lookup]
  simp only [SchemaTyping.checkScopedEndpoints, types, Bool.and_eq_true] at checked
  have atEndpoint (argument : Nat) :
      (fun bound address name => dependencyArgumentsChecked environment.language domains context.rule
        context.spec (context.site argument) bound ([] ++ address) name) =
      dependencyArgumentsChecked environment.language domains context.rule context.spec
        (.premise context.premiseIndex context.quantifierDepth argument) := rfl
  constructor
  · intro actual projected
    exact instantiateAt?_typed_of_checked (domains := domains) typed
      (by rw [atEndpoint]; exact checked.1) projected
  · intro actual projected
    exact instantiateAt?_typed_of_checked (domains := domains) typed
      (by rw [atEndpoint]; exact checked.2) projected

#print axioms TypedAssignment.instantiateScopedEndpoints
#print axioms instantiateAt?_typed_of_checked

#print axioms TypedAssignment.instantiateCapture
#print axioms TypedAssignment.instantiateOccurrence
#print axioms instantiateAt?_typed
#print axioms instantiateArgsAt?_typed

end Mettapedia.OSLF.MeTTaIL.GeneralPremise
