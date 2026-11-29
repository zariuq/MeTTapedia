import Mettapedia.GSLT.LanguageDef.DeclaredOccurrences
import Mettapedia.GSLT.LanguageDef.ScopedSchemaTyping
import Mettapedia.GSLT.LanguageDef.BagNormalFormTyping
import Mettapedia.OSLF.MeTTaIL.ReferenceStep

/-!
# Rules typed against their binding declarations

Second-order equational logic types an equation over a metavariable context: each metavariable has a sort and the sorts
of the binders its value may depend on, and an occurrence supplies one argument per dependency, of that dependency's
sort. A binding declaration (`RuleBindingSpec`) states the dependencies and, by address, the arguments of each
occurrence. This module types a rule against its declaration.

* **The produced side** (`DeclaredHasType`) is typed at the declared sorts of its metavariables, every occurrence
  supplying, for each dependency of its metavariable, a bound variable of the dependency's sort among the binders above
  it (`ArgumentsTyped`). The judgment follows child addresses, as a declaration names its occurrences by address.
* **A typing of a rule against its declaration** (`DeclaredTyping`): the matched side captures every metavariable
  exactly in its scope, as a capture-convention typing's does; every metavariable has a binding occurrence there, which
  names each capture binder once, as a dependency of the binder's sort; and the produced side is typed as above.
* **The reduct is an object term of the place** (`DeclaredTyping.reduct_wellSorted`): instantiating the produced side
  under the declaration (`ReferenceStep.ruleReduct?`), at values that are object terms of their sorts in their scopes,
  renames each value's binders as its occurrence states (`DeclaredOccurrences.valueAt?_renaming`), and a renaming that
  keeps the binders' sorts keeps an object term's sort.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.RuleBinding (dependencies? arguments?)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation (instantiate? instantiateList? occurrenceValue? bindingArguments?
  firstOccurrence? splice? spliceMembers? valueAt?)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ruleReduct? captureSites captureSitesOf captureDepth_captureSitesOf)
open Mettapedia.GSLT.LanguageDef.ContextSubstitution (renameAmbientBVarsAt)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope)
open Mettapedia.GSLT.LanguageDef.DeclaredOccurrences
open Mettapedia.GSLT.LanguageDef.BagNormalForm (elementsHaveType_iff isObjectPatternList_iff
  hasCanonicalBinderMetadataList_iff)

/-! ## The arguments of an occurrence -/

/-- **The arguments of an occurrence, typed against its metavariable's dependencies**: one bound variable per
dependency, of the dependency's sort among the binders `binders` above the occurrence. -/
def ArgumentsTyped (binders : List TypeExpr) (arguments : List Pattern) (dependencies : List TypeExpr) : Prop :=
  List.Forall₂ (fun argument dependency => ∃ index, argument = .bvar index ∧ binders[index]? = some dependency)
    arguments dependencies

/-- Typed arguments are bound variables. -/
theorem ArgumentsTyped.spine {binders : List TypeExpr} :
    ∀ {arguments : List Pattern} {dependencies : List TypeExpr}, ArgumentsTyped binders arguments dependencies →
      ∃ indices : List ℕ, arguments = indices.map .bvar ∧
        List.Forall₂ (fun index dependency => binders[index]? = some dependency) indices dependencies
  | [], [], .nil => ⟨[], rfl, .nil⟩
  | _ :: _, _ :: _, .cons ⟨index, rfl, typed⟩ rest => by
      obtain ⟨indices, rfl, restTyped⟩ := ArgumentsTyped.spine rest
      exact ⟨index :: indices, rfl, .cons typed restTyped⟩

/-! ## The produced side -/

/-- **A collection rest typed against a declaration**: no rest, or a metavariable of the collection's type whose
occurrence, at the address after the collection's elements, supplies typed arguments. -/
inductive DeclaredRestHasType (rule : RewriteRule) (spec : RuleBindingSpec) :
    List Nat → List TypeExpr → CollType → TypeExpr → Option String → Prop where
  | none {path : List Nat} {bound : List TypeExpr} {kind : CollType} {elementType : TypeExpr} :
      DeclaredRestHasType rule spec path bound kind elementType none
  | some {path : List Nat} {bound : List TypeExpr} {kind : CollType} {elementType : TypeExpr} {name : String}
      {dependencies : List TypeExpr} {arguments : List Pattern} :
      FreeTypeContext.ofList (instanceContext rule) name = some (.collection kind elementType) →
      dependencies? spec name = some dependencies →
      arguments? rule spec name .right path = some arguments →
      ArgumentsTyped bound arguments dependencies →
      DeclaredRestHasType rule spec path bound kind elementType (some name)

mutual
  /-- **The produced side of a rule typed against its declaration**, at the child address `path` and the binders
  `bound` above it: a metavariable at its declared sort, its occurrence supplying typed arguments; every other former
  as the schema typing reads it. An explicit substitution is not a former of a declared produced side. -/
  inductive DeclaredHasType (language : LanguageDef) (rule : RewriteRule) (spec : RuleBindingSpec) :
      List Nat → List TypeExpr → Pattern → TypeExpr → Prop where
    | bvar {path : List Nat} {bound : List TypeExpr} {index : Nat} {type : TypeExpr} :
        bound[index]? = some type →
        DeclaredHasType language rule spec path bound (.bvar index) type
    | fvar {path : List Nat} {bound : List TypeExpr} {name : String} {type : TypeExpr}
        {dependencies : List TypeExpr} {arguments : List Pattern} :
        FreeTypeContext.ofList (instanceContext rule) name = some type →
        dependencies? spec name = some dependencies →
        arguments? rule spec name .right path = some arguments →
        ArgumentsTyped bound arguments dependencies →
        DeclaredHasType language rule spec path bound (.fvar name) type
    | constructor {path : List Nat} {bound : List TypeExpr} {grammarRule : GrammarRule}
        {arguments : List Pattern} :
        grammarRule ∈ language.terms →
        ¬ UsesBareCollection grammarRule →
        DeclaredArgumentsHaveTypes language rule spec path bound 0 arguments grammarRule.params →
        DeclaredHasType language rule spec path bound (.apply grammarRule.label arguments)
          (.base grammarRule.category)
    | lambda {path : List Nat} {bound : List TypeExpr} {binder : Option String} {body : Pattern}
        {domain codomain : TypeExpr} :
        DeclaredHasType language rule spec (path ++ [0]) (domain :: bound) body codomain →
        DeclaredHasType language rule spec path bound (.lambda binder body) (.arrow domain codomain)
    | multiLambda {path : List Nat} {bound : List TypeExpr} {arity : Nat} {binders : List String}
        {body : Pattern} {domain codomain : TypeExpr} :
        DeclaredHasType language rule spec (path ++ [0]) (List.replicate arity domain ++ bound) body codomain →
        DeclaredHasType language rule spec path bound (.multiLambda arity binders body)
          (.arrow (.multiBinder domain) codomain)
    | collection {path : List Nat} {bound : List TypeExpr} {kind : CollType} {elements : List Pattern}
        {rest : Option String} {elementType : TypeExpr} :
        DeclaredElementsHaveType language rule spec path bound 0 elements elementType →
        DeclaredRestHasType rule spec (path ++ [elements.length]) bound kind elementType rest →
        DeclaredHasType language rule spec path bound (.collection kind elements rest)
          (.collection kind elementType)
    | collectionConstructor {path : List Nat} {bound : List TypeExpr} {grammarRule : GrammarRule}
        {parameterName : String} {kind : CollType} {elements : List Pattern} {rest : Option String}
        {elementType : TypeExpr} :
        grammarRule ∈ language.terms →
        grammarRule.bareParams = [.simple parameterName (.collection kind elementType)] →
        DeclaredElementsHaveType language rule spec path bound 0 elements elementType →
        DeclaredRestHasType rule spec (path ++ [elements.length]) bound kind elementType rest →
        DeclaredHasType language rule spec path bound (.collection kind elements rest)
          (.base grammarRule.category)

  /-- Ordered constructor arguments, the `index`-th at child address `index`. -/
  inductive DeclaredArgumentsHaveTypes (language : LanguageDef) (rule : RewriteRule) (spec : RuleBindingSpec) :
      List Nat → List TypeExpr → Nat → List Pattern → List TermParam → Prop where
    | nil {path : List Nat} {bound : List TypeExpr} {index : Nat} :
        DeclaredArgumentsHaveTypes language rule spec path bound index [] []
    | cons {path : List Nat} {bound : List TypeExpr} {index : Nat} {argument : Pattern} {arguments : List Pattern}
        {parameter : TermParam} {parameters : List TermParam} {expected : TypeExpr} :
        MatchesParameterRepresentation parameter argument →
        parameterType? parameter = some expected →
        DeclaredHasType language rule spec (path ++ [index]) bound argument expected →
        DeclaredArgumentsHaveTypes language rule spec path bound (index + 1) arguments parameters →
        DeclaredArgumentsHaveTypes language rule spec path bound index (argument :: arguments)
          (parameter :: parameters)

  /-- Collection elements at one element type, the `index`-th at child address `index`. -/
  inductive DeclaredElementsHaveType (language : LanguageDef) (rule : RewriteRule) (spec : RuleBindingSpec) :
      List Nat → List TypeExpr → Nat → List Pattern → TypeExpr → Prop where
    | nil {path : List Nat} {bound : List TypeExpr} {index : Nat} {elementType : TypeExpr} :
        DeclaredElementsHaveType language rule spec path bound index [] elementType
    | cons {path : List Nat} {bound : List TypeExpr} {index : Nat} {element : Pattern} {elements : List Pattern}
        {elementType : TypeExpr} :
        DeclaredHasType language rule spec (path ++ [index]) bound element elementType →
        DeclaredElementsHaveType language rule spec path bound (index + 1) elements elementType →
        DeclaredElementsHaveType language rule spec path bound index (element :: elements) elementType
end

/-! ## Typings of rules against their declarations -/

/-- **The binding occurrence of a metavariable, typed against its declaration**: the metavariable is captured on the
matched side under as many binders as its scope holds, and its first occurrence there names each capture binder once,
as a dependency of the binder's sort. -/
structure BindingTyped (rule : RewriteRule) (spec : RuleBindingSpec) (scope : BinderScope) (name : String)
    (path : List Nat) : Prop where
  captured : captureDepth name 0 rule.left = some (scope name).length
  spine : ∃ (dependencies : List TypeExpr) (binding : List ℕ), dependencies? spec name = some dependencies ∧
    arguments? rule spec name .left path = some (binding.map .bvar) ∧
    binding.Perm (List.range (scope name).length) ∧
    ArgumentsTyped (scope name) (binding.map .bvar) dependencies

/-- **A typing of a rule against its binding declaration**, at one type with one binder scope for its metavariables:
the matched side captures every metavariable exactly in its scope; every metavariable of the rule's instances has its
binding occurrence on the matched side, typed against the declaration; the produced side is typed against the
declaration, at canonical binder metadata, as object terms are. -/
structure DeclaredTyping (language : LanguageDef) (rule : RewriteRule) (spec : RuleBindingSpec)
    (scope : BinderScope) (type : TypeExpr) : Prop where
  left : ScopedHasType language (captureContext scope (instanceContext rule)) [] rule.left type
  right : DeclaredHasType language rule spec [] [] rule.right type
  canonical : rule.right.hasCanonicalBinderMetadata = true
  bound : ∀ entry ∈ instanceContext rule, ∃ path, firstOccurrence? entry.1 rule.left = some path
  binding : ∀ name path, firstOccurrence? name rule.left = some path → BindingTyped rule spec scope name path

/-! ## The reduct is an object term -/

section Reduct

variable {language : LanguageDef} {rule : RewriteRule} {spec : RuleBindingSpec} {scope : BinderScope}
  {free : FreeTypeContext} {bound : List TypeExpr} {bindings : Bindings}

/-- The value bindings give a name is its lookup. -/
theorem applyBindings_fvar_of_find {name key : String} {value : Pattern}
    (found : bindings.find? (·.1 == name) = some (key, value)) : applyBindings bindings (.fvar name) = value := by
  simp [applyBindings, found]

theorem applyBindings_fvar_of_find_none {name : String} (absent : bindings.find? (·.1 == name) = none) :
    applyBindings bindings (.fvar name) = .fvar name := by
  simp [applyBindings, absent]

/-- An instance keeps the representation an abstraction parameter asks of its schema. -/
theorem representation_of_instantiate {parameter : TermParam} {schema result : Pattern}
    (represented : MatchesParameterRepresentation parameter schema)
    (instantiated : ∀ binder body, schema = .lambda binder body → ∃ body', result = .lambda binder body')
    (instantiatedMulti : ∀ arity binders body, schema = .multiLambda arity binders body →
      ∃ body', result = .multiLambda arity binders body') :
    MatchesParameterRepresentation parameter result := by
  cases parameter with
  | simple => trivial
  | abstractionNamed binderName bodyName type =>
      obtain ⟨body, rfl⟩ := (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp represented
      obtain ⟨body', rfl⟩ := instantiated none body rfl
      trivial
  | multiAbstractionNamed binderNames bodyName type =>
      obtain ⟨arity, body, rfl⟩ := (matchesParameterRepresentation_multiAbstractionNamed_iff _ _ _ _).mp represented
      obtain ⟨body', rfl⟩ := instantiatedMulti arity [] body rfl
      trivial

/-- **What the reduct reads of each metavariable**: its value an object term of its sort in its scope, its binding
occurrence typed against the declaration, captured in the sites as on the matched side. -/
structure ValuesRead (language : LanguageDef) (rule : RewriteRule) (spec : RuleBindingSpec) (scope : BinderScope)
    (free : FreeTypeContext) (bound : List TypeExpr) (sites : Pattern) (bindings : Bindings) : Prop where
  sorted : ∀ name sort, (name, sort) ∈ instanceContext rule →
    OpenPatternWellSorted language free (scope name ++ bound) sort (applyBindings bindings (.fvar name))
  binding : ∀ name sort, (name, sort) ∈ instanceContext rule → ∃ path,
    firstOccurrence? name rule.left = some path ∧ BindingTyped rule spec scope name path ∧
      captureDepth name 0 sites = some (scope name).length

/-- The renaming an occurrence applies keeps the sorts of the binders it moves. -/
theorem occurrenceIndex_preserves {capturedBinders binders : List TypeExpr} {binding use : List ℕ}
    {dependencies : List TypeExpr} (permutation : binding.Perm (List.range capturedBinders.length))
    (bindingTyped : List.Forall₂ (fun index dependency => capturedBinders[index]? = some dependency) binding
      dependencies)
    (useTyped : List.Forall₂ (fun index dependency => binders[index]? = some dependency) use dependencies) :
    PreservesBoundTypes (capturedBinders ++ bound) (binders ++ bound)
      (occurrenceIndex capturedBinders.length binders.length binding use) := by
  intro index sort lookup
  have bindingLength := bindingTyped.length_eq
  have useLength := useTyped.length_eq
  simp only [occurrenceIndex]
  by_cases below : index < capturedBinders.length
  · rw [if_pos below]
    rw [List.getElem?_append_left below] at lookup
    have position := idxOf_lt_of_perm_range permutation below
    have inBinding : binding.idxOf index < binding.length := by
      rw [length_of_perm_range permutation]; exact position
    have inUse : binding.idxOf index < use.length := by omega
    have inDependencies : binding.idxOf index < dependencies.length := by omega
    have atBinding := (List.forall₂_iff_get.mp bindingTyped).2 _ inBinding inDependencies
    have atUse := (List.forall₂_iff_get.mp useTyped).2 _ inUse inDependencies
    simp only [List.get_eq_getElem, List.getElem_idxOf inBinding] at atBinding atUse
    rw [lookup] at atBinding
    have sortIs := Option.some.inj atBinding
    have useBelow : use[binding.idxOf index] < binders.length :=
      (List.getElem?_eq_some_iff.mp atUse).1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inUse, Option.getD_some,
      List.getElem?_append_left useBelow, atUse, sortIs]
  · rw [if_neg below]
    rw [List.getElem?_append_right (by omega)] at lookup
    rw [List.getElem?_append_right (by omega)]
    simpa using lookup

/-- **A metavariable occurrence of a produced side is a renaming of its value** that keeps the sorts of the binders
it moves, from the value's scope to the binders above the occurrence. -/
theorem occurrence_renames {sites : Pattern} (read : ValuesRead language rule spec scope free bound sites bindings)
    {path : List Nat} {binders : List TypeExpr} {name : String} {sort : TypeExpr} {dependencies : List TypeExpr}
    {arguments : List Pattern} (declaredSort : FreeTypeContext.ofList (instanceContext rule) name = some sort)
    (declaredDependencies : dependencies? spec name = some dependencies)
    (declaredArguments : arguments? rule spec name .right path = some arguments)
    (argumentsTyped : ArgumentsTyped binders arguments dependencies) {value result : Pattern}
    (instantiated : occurrenceValue? rule spec sites .right name path binders.length value = some result) :
    ∃ rename, result = renameAmbientBVarsAt rename 0 value ∧
      PreservesBoundTypes (scope name ++ bound) (binders ++ bound) rename := by
  have member := mem_of_ofList_eq_some declaredSort
  obtain ⟨firstPath, first, bindingTyped, sitesCaptured⟩ := read.binding name sort member
  obtain ⟨bindingDependencies, binding, bindingDeclared, bindingArgs, permutation, bindingArgsTyped⟩ :=
    bindingTyped.spine
  rw [declaredDependencies] at bindingDeclared
  cases bindingDeclared
  obtain ⟨use, rfl, useTyped⟩ := argumentsTyped.spine
  obtain ⟨bindingIndices, bindingIs, bindingIndicesTyped⟩ := bindingArgsTyped.spine
  have sameBinding : binding = bindingIndices :=
    List.map_injective_iff.mpr (fun _ _ same => Pattern.bvar.inj same) bindingIs
  subst sameBinding
  have lengths : use.length = binding.length := by
    rw [useTyped.length_eq, bindingIndicesTyped.length_eq]
  unfold occurrenceValue? at instantiated
  simp only [sitesCaptured, Option.getD_some, bindingArguments?, first, bindingArgs, declaredArguments,
    Option.bind_eq_bind, Option.bind_some] at instantiated
  rw [valueAt?_renaming permutation lengths] at instantiated
  cases instantiated
  exact ⟨_, rfl, occurrenceIndex_preserves permutation bindingIndicesTyped useTyped⟩

/-- A metavariable occurrence of a produced side instantiates to an object term of its sort under the binders above
it. -/
theorem occurrence_wellSorted {sites : Pattern} (read : ValuesRead language rule spec scope free bound sites bindings)
    {path : List Nat} {binders : List TypeExpr} {name : String} {sort : TypeExpr} {dependencies : List TypeExpr}
    {arguments : List Pattern} (declaredSort : FreeTypeContext.ofList (instanceContext rule) name = some sort)
    (declaredDependencies : dependencies? spec name = some dependencies)
    (declaredArguments : arguments? rule spec name .right path = some arguments)
    (argumentsTyped : ArgumentsTyped binders arguments dependencies) {value result : Pattern}
    (valued : applyBindings bindings (.fvar name) = value)
    (instantiated : occurrenceValue? rule spec sites .right name path binders.length value = some result) :
    OpenPatternWellSorted language free (binders ++ bound) sort result := by
  obtain ⟨rename, rfl, preserves⟩ := occurrence_renames read declaredSort declaredDependencies declaredArguments
    argumentsTyped instantiated
  have valueSorted := read.sorted name sort (mem_of_ofList_eq_some declaredSort)
  rw [valued] at valueSorted
  exact renameAmbientBVarsAt_wellSorted valueSorted rename preserves

/-! ### Rests of the produced side -/

theorem restsSpliced_lambda {binder : Option String} {body : Pattern}
    (spliced : RestsSpliced (.lambda binder body) bindings) : RestsSpliced body bindings :=
  fun name inside => spliced name (by simpa only [restNames] using inside)

theorem restsSpliced_multiLambda {arity : Nat} {binders : List String} {body : Pattern}
    (spliced : RestsSpliced (.multiLambda arity binders body) bindings) : RestsSpliced body bindings :=
  fun name inside => spliced name (by simpa only [restNames] using inside)

theorem mem_restNamesList {patterns : List Pattern} {pattern : Pattern} (member : pattern ∈ patterns)
    {name : String} (inside : name ∈ restNames pattern) : name ∈ restNamesList patterns := by
  induction patterns with
  | nil => cases member
  | cons first others recurse =>
      simp only [restNamesList, List.mem_append]
      rcases List.mem_cons.mp member with rfl | later
      · exact .inl inside
      · exact .inr (recurse later)

theorem restsSpliced_arguments {label : String} {arguments : List Pattern}
    (spliced : RestsSpliced (.apply label arguments) bindings) :
    ∀ argument ∈ arguments, RestsSpliced argument bindings :=
  fun _ member name inside => spliced name (by simpa only [restNames] using mem_restNamesList member inside)

theorem restsSpliced_elements {kind : CollType} {elements : List Pattern} {rest : Option String}
    (spliced : RestsSpliced (.collection kind elements rest) bindings) :
    ∀ element ∈ elements, RestsSpliced element bindings :=
  fun _ member name inside => spliced name (by
    simp only [restNames, List.mem_append]
    exact .inl (mem_restNamesList member inside))

theorem restsSpliced_rest {kind : CollType} {elements : List Pattern} {name : String}
    (spliced : RestsSpliced (.collection kind elements (some name)) bindings) :
    ∃ actual values, applyBindings bindings (.fvar name) = .collection actual values none :=
  spliced name (by simp [restNames])

theorem canonical_arguments {label : String} {arguments : List Pattern}
    (canonical : (Pattern.apply label arguments).hasCanonicalBinderMetadata = true) :
    Pattern.hasCanonicalBinderMetadataList arguments = true := by
  simpa only [Pattern.hasCanonicalBinderMetadata] using canonical

/-- **A collection of a produced side instantiates to a closed collection of object terms** of its element type, when
its elements do and its rest is typed against the declaration and bound to a closed collection. -/
theorem collection_instantiate {sites : Pattern}
    (read : ValuesRead language rule spec scope free bound sites bindings)
    {path : List Nat} {binders : List TypeExpr} {kind : CollType} {elements : List Pattern} {rest : Option String}
    {elementType : TypeExpr} {explicit : List Pattern}
    (explicitTyped : ElementsHaveType language free (binders ++ bound) explicit elementType ∧
      Pattern.hasCanonicalBinderMetadataList explicit = true ∧ isObjectPatternList explicit = true)
    (restTyped : DeclaredRestHasType rule spec (path ++ [elements.length]) binders kind elementType rest)
    (spliced : RestsSpliced (.collection kind elements rest) bindings) {result : Pattern}
    (listed : instantiateList? rule spec sites bindings .right path binders.length 0 elements = some explicit)
    (instantiated : instantiate? rule spec sites bindings .right path binders.length (.collection kind elements rest) =
      some result) :
    ∃ items, result = .collection kind items none ∧
      ElementsHaveType language free (binders ++ bound) items elementType ∧
      Pattern.hasCanonicalBinderMetadataList items = true ∧ isObjectPatternList items = true := by
  simp only [instantiate?, listed, Option.bind_eq_bind, Option.bind_some] at instantiated
  cases restTyped with
  | none =>
      cases instantiated
      exact ⟨explicit, rfl, explicitTyped⟩
  | @some name dependencies arguments declaredSort declaredDependencies declaredArguments argumentsTyped =>
      obtain ⟨actual, values, valued⟩ := restsSpliced_rest spliced
      cases found : bindings.find? (·.1 == name) with
      | none =>
          rw [applyBindings_fvar_of_find_none found] at valued
          cases valued
      | some entry =>
          obtain ⟨key, value⟩ := entry
          have valueIs := applyBindings_fvar_of_find found
          rw [valueIs] at valued
          subst valued
          simp only [found] at instantiated
          have valueSorted := read.sorted name _ (mem_of_ofList_eq_some declaredSort)
          rw [valueIs] at valueSorted
          rcases hasType_collection_inversion valueSorted.1 with ⟨_, sameType, _⟩ |
              ⟨_, _, _, _, _, wrongType, _⟩
          · cases sameType
            simp only [splice?, beq_self_eq_true, if_true, Option.bind_eq_some_iff] at instantiated
            obtain ⟨renamed, renamedValue, spliceIs⟩ := instantiated
            obtain ⟨rename, rfl, preserves⟩ := occurrence_renames read declaredSort declaredDependencies
              declaredArguments argumentsTyped renamedValue
            have renamedSorted := renameAmbientBVarsAt_wellSorted valueSorted rename preserves
            simp only [renameAmbientBVarsAt] at spliceIs renamedSorted
            simp only [spliceMembers?, Option.some.injEq] at spliceIs
            subst spliceIs
            obtain ⟨renamedTyped, renamedCanonical, renamedObject, -⟩ := renamedSorted
            rcases hasType_collection_inversion renamedTyped with ⟨_, sameType', renamedElements⟩ |
                ⟨_, _, _, _, _, wrongType', _⟩
            · cases sameType'
              refine ⟨explicit ++ values.map (renameAmbientBVarsAt rename 0), rfl, ?_, ?_, ?_⟩
              · rw [elementsHaveType_iff]
                intro item inside
                rcases List.mem_append.mp inside with fromExplicit | fromRest
                · exact elementsHaveType_iff.mp explicitTyped.1 item fromExplicit
                · exact elementsHaveType_iff.mp renamedElements item fromRest
              · simp only [Pattern.hasCanonicalBinderMetadata] at renamedCanonical
                rw [hasCanonicalBinderMetadataList_iff] at renamedCanonical ⊢
                intro item inside
                rcases List.mem_append.mp inside with fromExplicit | fromRest
                · exact hasCanonicalBinderMetadataList_iff.mp explicitTyped.2.1 item fromExplicit
                · exact renamedCanonical item fromRest
              · simp only [isObjectPattern, Option.isNone_none, Bool.true_and] at renamedObject
                rw [isObjectPatternList_iff] at renamedObject ⊢
                intro item inside
                rcases List.mem_append.mp inside with fromExplicit | fromRest
                · exact isObjectPatternList_iff.mp explicitTyped.2.2 item fromExplicit
                · exact renamedObject item fromRest
            · cases wrongType'
          · cases wrongType

mutual
  /-- **A produced side typed against its declaration instantiates to an object term of its sort**, at values that
  are object terms of their sorts in their scopes, under the binders above it. -/
  theorem DeclaredHasType.instantiate_wellSorted {sites : Pattern}
      (read : ValuesRead language rule spec scope free bound sites bindings) :
      ∀ {path : List Nat} {binders : List TypeExpr} {pattern : Pattern} {type : TypeExpr},
        DeclaredHasType language rule spec path binders pattern type →
        pattern.hasCanonicalBinderMetadata = true → RestsSpliced pattern bindings →
        ∀ {result : Pattern},
          instantiate? rule spec sites bindings .right path binders.length pattern = some result →
          OpenPatternWellSorted language free (binders ++ bound) type result
    | _, binders, _, _, @DeclaredHasType.bvar _ _ _ _ _ index _ lookup, _, _, result, instantiated => by
        simp only [instantiate?, Option.some.injEq] at instantiated
        subst instantiated
        have inside : index < binders.length := (List.getElem?_eq_some_iff.mp lookup).1
        have typed : HasType language free (binders ++ bound) (.bvar index) _ :=
          .bvar (by rw [List.getElem?_append_left inside]; exact lookup)
        exact ⟨typed, rfl, rfl, typed.isWellScopedAt⟩
    | path, binders, _, _, @DeclaredHasType.fvar _ _ _ _ _ name sort dependencies arguments declaredSort
        declaredDependencies declaredArguments argumentsTyped, _, _, result, instantiated => by
        simp only [instantiate?] at instantiated
        cases found : bindings.find? (·.1 == name) with
        | none =>
            rw [found] at instantiated
            cases instantiated
            have valueSorted := read.sorted name sort (mem_of_ofList_eq_some declaredSort)
            rw [applyBindings_fvar_of_find_none found] at valueSorted
            obtain ⟨valueTyped, -, -, -⟩ := valueSorted
            cases valueTyped with
            | fvar lookup =>
                have typed : HasType language free (binders ++ bound) (.fvar name) sort := .fvar lookup
                exact ⟨typed, rfl, rfl, typed.isWellScopedAt⟩
        | some entry =>
            obtain ⟨key, value⟩ := entry
            rw [found] at instantiated
            exact occurrence_wellSorted read declaredSort declaredDependencies declaredArguments argumentsTyped
              (applyBindings_fvar_of_find found) instantiated
    | path, binders, _, _, @DeclaredHasType.constructor _ _ _ _ _ grammarRule arguments member notBare
        argumentsTyped, canonical, spliced, result, instantiated => by
        simp only [instantiate?, Option.map_eq_some_iff] at instantiated
        obtain ⟨results, listed, rfl⟩ := instantiated
        obtain ⟨typed, canonicalResults, objectResults⟩ := DeclaredArgumentsHaveTypes.instantiate_wellSorted read
          argumentsTyped (canonical_arguments canonical) (restsSpliced_arguments spliced) listed
        have resultTyped : HasType language free (binders ++ bound) (.apply grammarRule.label results)
            (.base grammarRule.category) := .constructor member notBare typed
        exact ⟨resultTyped, by simpa only [Pattern.hasCanonicalBinderMetadata] using canonicalResults,
          by simpa only [isObjectPattern] using objectResults, resultTyped.isWellScopedAt⟩
    | path, binders, _, _, @DeclaredHasType.lambda _ _ _ _ _ binder body domain codomain bodyTyped, canonical,
        spliced, result, instantiated => by
        simp only [instantiate?, Option.map_eq_some_iff] at instantiated
        obtain ⟨body', instantiatedBody, rfl⟩ := instantiated
        simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true, Option.isNone_iff_eq_none] at canonical
        obtain ⟨rfl, bodyCanonical⟩ := canonical
        obtain ⟨bodyResultTyped, bodyResultCanonical, bodyResultObject, -⟩ :=
          DeclaredHasType.instantiate_wellSorted read bodyTyped bodyCanonical (restsSpliced_lambda spliced)
            instantiatedBody
        have resultTyped : HasType language free (binders ++ bound) (.lambda none body') (.arrow domain codomain) :=
          .lambda bodyResultTyped
        exact ⟨resultTyped, by simpa [Pattern.hasCanonicalBinderMetadata] using bodyResultCanonical,
          by simpa [isObjectPattern] using bodyResultObject, resultTyped.isWellScopedAt⟩
    | path, binders, _, _, @DeclaredHasType.multiLambda _ _ _ _ _ arity binderNames body domain codomain bodyTyped,
        canonical, spliced, result, instantiated => by
        simp only [instantiate?, Option.map_eq_some_iff] at instantiated
        obtain ⟨body', instantiatedBody, rfl⟩ := instantiated
        simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true, List.isEmpty_iff] at canonical
        obtain ⟨rfl, bodyCanonical⟩ := canonical
        have lengthIs : (List.replicate arity domain ++ binders).length = binders.length + arity := by
          simp only [List.length_append, List.length_replicate]
          omega
        obtain ⟨bodyResultTyped, bodyResultCanonical, bodyResultObject, -⟩ :=
          DeclaredHasType.instantiate_wellSorted read bodyTyped bodyCanonical (restsSpliced_multiLambda spliced)
            (by rw [lengthIs]; exact instantiatedBody)
        have bodyAt : HasType language free (List.replicate arity domain ++ (binders ++ bound)) body' codomain := by
          simpa only [List.append_assoc] using bodyResultTyped
        have resultTyped : HasType language free (binders ++ bound) (.multiLambda arity [] body')
            (.arrow (.multiBinder domain) codomain) := .multiLambda bodyAt
        exact ⟨resultTyped, by simpa [Pattern.hasCanonicalBinderMetadata] using bodyResultCanonical,
          by simpa [isObjectPattern] using bodyResultObject, resultTyped.isWellScopedAt⟩
    | path, binders, _, _, @DeclaredHasType.collection _ _ _ _ _ kind elements rest elementType elementsTyped
        restTyped, canonical, spliced, result, instantiated => by
        have original := instantiated
        simp only [instantiate?, Option.bind_eq_bind, Option.bind_eq_some_iff] at instantiated
        obtain ⟨explicit, listed, -⟩ := instantiated
        have explicitTyped := DeclaredElementsHaveType.instantiate_wellSorted read elementsTyped
          (by simpa only [Pattern.hasCanonicalBinderMetadata] using canonical) (restsSpliced_elements spliced) listed
        obtain ⟨items, rfl, itemsTyped, itemsCanonical, itemsObject⟩ :=
          collection_instantiate read explicitTyped restTyped spliced listed original
        have resultTyped : HasType language free (binders ++ bound) (.collection kind items none)
            (.collection kind elementType) := .collection itemsTyped
        exact ⟨resultTyped, by simpa only [Pattern.hasCanonicalBinderMetadata] using itemsCanonical,
          by simpa [isObjectPattern] using itemsObject, resultTyped.isWellScopedAt⟩
    | path, binders, _, _, @DeclaredHasType.collectionConstructor _ _ _ _ _ grammarRule parameterName kind elements
        rest elementType member shape elementsTyped restTyped, canonical, spliced, result, instantiated => by
        have original := instantiated
        simp only [instantiate?, Option.bind_eq_bind, Option.bind_eq_some_iff] at instantiated
        obtain ⟨explicit, listed, -⟩ := instantiated
        have explicitTyped := DeclaredElementsHaveType.instantiate_wellSorted read elementsTyped
          (by simpa only [Pattern.hasCanonicalBinderMetadata] using canonical) (restsSpliced_elements spliced) listed
        obtain ⟨items, rfl, itemsTyped, itemsCanonical, itemsObject⟩ :=
          collection_instantiate read explicitTyped restTyped spliced listed original
        have resultTyped : HasType language free (binders ++ bound) (.collection kind items none)
            (.base grammarRule.category) := .collectionConstructor member shape itemsTyped
        exact ⟨resultTyped, by simpa only [Pattern.hasCanonicalBinderMetadata] using itemsCanonical,
          by simpa [isObjectPattern] using itemsObject, resultTyped.isWellScopedAt⟩

  /-- The ordered companion: constructor arguments instantiate to object terms of their parameters' sorts. -/
  theorem DeclaredArgumentsHaveTypes.instantiate_wellSorted {sites : Pattern}
      (read : ValuesRead language rule spec scope free bound sites bindings) :
      ∀ {path : List Nat} {binders : List TypeExpr} {index : Nat} {arguments : List Pattern}
        {parameters : List TermParam},
        DeclaredArgumentsHaveTypes language rule spec path binders index arguments parameters →
        Pattern.hasCanonicalBinderMetadataList arguments = true →
        (∀ argument ∈ arguments, RestsSpliced argument bindings) →
        ∀ {results : List Pattern},
          instantiateList? rule spec sites bindings .right path binders.length index arguments = some results →
          ArgumentsHaveTypes language free (binders ++ bound) results parameters ∧
            Pattern.hasCanonicalBinderMetadataList results = true ∧ isObjectPatternList results = true
    | _, _, _, _, _, .nil, _, _, results, instantiated => by
        simp only [instantiateList?, Option.some.injEq] at instantiated
        subst instantiated
        exact ⟨.nil, rfl, rfl⟩
    | path, binders, index, _, _, @DeclaredArgumentsHaveTypes.cons _ _ _ _ _ _ argument arguments parameter
        parameters expected representation parameterTyped argumentTyped argumentsTyped, canonical, spliced,
        results, instantiated => by
        simp only [instantiateList?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at instantiated
        obtain ⟨head, headInstantiated, tail, tailInstantiated, rfl⟩ := instantiated
        simp only [Pattern.hasCanonicalBinderMetadataList, Bool.and_eq_true] at canonical
        obtain ⟨headTyped, headCanonical, headObject, -⟩ := DeclaredHasType.instantiate_wellSorted read
          argumentTyped canonical.1 (spliced argument List.mem_cons_self) headInstantiated
        obtain ⟨tailTyped, tailCanonical, tailObject⟩ := DeclaredArgumentsHaveTypes.instantiate_wellSorted read
          argumentsTyped canonical.2 (fun other member => spliced other (List.mem_cons_of_mem _ member))
          tailInstantiated
        have headRepresented : MatchesParameterRepresentation parameter head := by
          refine representation_of_instantiate representation (fun binder body same => ?_)
            (fun arity binderNames body same => ?_)
          · subst same
            simp only [instantiate?, Option.map_eq_some_iff] at headInstantiated
            obtain ⟨body', -, rfl⟩ := headInstantiated
            exact ⟨body', rfl⟩
          · subst same
            simp only [instantiate?, Option.map_eq_some_iff] at headInstantiated
            obtain ⟨body', -, rfl⟩ := headInstantiated
            exact ⟨body', rfl⟩
        exact ⟨.cons headRepresented parameterTyped headTyped tailTyped,
          by simp [Pattern.hasCanonicalBinderMetadataList, headCanonical, tailCanonical],
          by simp [isObjectPatternList, headObject, tailObject]⟩

  /-- Collection elements instantiate to object terms of the element type. -/
  theorem DeclaredElementsHaveType.instantiate_wellSorted {sites : Pattern}
      (read : ValuesRead language rule spec scope free bound sites bindings) :
      ∀ {path : List Nat} {binders : List TypeExpr} {index : Nat} {elements : List Pattern}
        {elementType : TypeExpr},
        DeclaredElementsHaveType language rule spec path binders index elements elementType →
        Pattern.hasCanonicalBinderMetadataList elements = true →
        (∀ element ∈ elements, RestsSpliced element bindings) →
        ∀ {results : List Pattern},
          instantiateList? rule spec sites bindings .right path binders.length index elements = some results →
          ElementsHaveType language free (binders ++ bound) results elementType ∧
            Pattern.hasCanonicalBinderMetadataList results = true ∧ isObjectPatternList results = true
    | _, _, _, _, _, .nil, _, _, results, instantiated => by
        simp only [instantiateList?, Option.some.injEq] at instantiated
        subst instantiated
        exact ⟨.nil _ _, rfl, rfl⟩
    | path, binders, index, _, _, @DeclaredElementsHaveType.cons _ _ _ _ _ _ element elements elementType
        elementTyped elementsTyped, canonical, spliced, results, instantiated => by
        simp only [instantiateList?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at instantiated
        obtain ⟨head, headInstantiated, tail, tailInstantiated, rfl⟩ := instantiated
        simp only [Pattern.hasCanonicalBinderMetadataList, Bool.and_eq_true] at canonical
        obtain ⟨headTyped, headCanonical, headObject, -⟩ := DeclaredHasType.instantiate_wellSorted read
          elementTyped canonical.1 (spliced element List.mem_cons_self) headInstantiated
        obtain ⟨tailTyped, tailCanonical, tailObject⟩ := DeclaredElementsHaveType.instantiate_wellSorted read
          elementsTyped canonical.2 (fun other member => spliced other (List.mem_cons_of_mem _ member))
          tailInstantiated
        exact ⟨.cons headTyped tailTyped,
          by simp [Pattern.hasCanonicalBinderMetadataList, headCanonical, tailCanonical],
          by simp [isObjectPatternList, headObject, tailObject]⟩
end

/-- **The reduct of a premise-free rule read under its declaration is an object term of the place**, when the rule is
typed against the declaration and its values are object terms of their sorts in their scopes, its rests bound to
closed collections. -/
theorem DeclaredTyping.reduct_wellSorted {type : TypeExpr} (typed : DeclaredTyping language rule spec scope type)
    (premiseFree : rule.premises = []) (declared : rule.bindings = some spec)
    (sorted : ∀ name sort, (name, sort) ∈ instanceContext rule →
      OpenPatternWellSorted language free (scope name ++ bound) sort (applyBindings bindings (.fvar name)))
    (spliced : RestsSpliced rule.right bindings) {target : Pattern}
    (reduct : ruleReduct? rule bindings = some target) :
    OpenPatternWellSorted language free bound type target := by
  have read : ValuesRead language rule spec scope free bound (captureSites rule) bindings := by
    refine ⟨sorted, fun name sort member => ?_⟩
    obtain ⟨path, first⟩ := typed.bound (name, sort) member
    have bindingTyped := typed.binding name path first
    refine ⟨path, first, bindingTyped, ?_⟩
    simp only [captureSites, premiseFree]
    rw [captureDepth_captureSitesOf first]
    exact bindingTyped.captured
  simp only [ruleReduct?, declared] at reduct
  simpa using DeclaredHasType.instantiate_wellSorted read typed.right typed.canonical spliced (binders := [])
    reduct

end Reduct

end Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping
