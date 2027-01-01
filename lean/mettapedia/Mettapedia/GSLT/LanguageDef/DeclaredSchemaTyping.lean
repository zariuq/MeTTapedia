module

public import Mettapedia.GSLT.LanguageDef.DeclaredOccurrences
public import Mettapedia.GSLT.LanguageDef.ScopedSchemaTyping
public import Mettapedia.GSLT.LanguageDef.BagNormalFormTyping
public import Mettapedia.OSLF.MeTTaIL.ReferenceStep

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
  names each capture binder once, as a dependency of the binder's sort; every occurrence there supplies, for each
  dependency, a bound variable of the dependency's sort, as the produced side's occurrences do; and the produced side
  is typed as above. The metavariable addresses of a pattern are exactly its enumerated occurrences
  (`exists_spineOccurrence_of_occurrenceAt?`, with its converse `CaptureBindingSpec.spineOccurrences_address`).
* **The reduct is an object term of the place** (`DeclaredTyping.reduct_wellSorted`): the reduct of the rule
  (`ReferenceStep.ruleReduct?`), at values that are object terms of their sorts in their scopes, renames each value's
  binders as its occurrence states, and a renaming that keeps the binders' sorts keeps an object term's sort. Read as
  the scoped instantiation at the contextual values, an occurrence's instance is the renaming its index map gives
  (`DeclaredOccurrences.instantiateValue?_renaming`); read by capture (`ReadsByCaptureAt`), it is the lift across the
  binders the occurrence adds (`capture_preserves`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Substitution (instantiateBVar liftBVars)
open Mettapedia.OSLF.MeTTaIL.RuleBinding (dependencies? arguments? occurrenceAt? occurrenceDepthAt? ContextualValue
  instantiateValue?)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation (bindingArguments? firstOccurrence? contextualValue? assignment
  declaredReduct? lookup_assignment contextualValue?_fits)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (captureSpine SpineOccurrence spineOccurrences spineOccurrencesList)
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (instantiateWith? instantiateArgsWith?)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ruleReduct? captureSites captureSitesOf captureDepth_captureSitesOf
  captureOf readsByCapture ruleReduct?_of_declared ruleReduct?_of_readsByCapture)
open Mettapedia.GSLT.LanguageDef.ContextSubstitution (renameAmbientBVarsAt renameAmbientBVarsAt_add_eq_liftBVars)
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
  inductive DeclaredHasType (language : LanguageDef.Source) (rule : RewriteRule) (spec : RuleBindingSpec) :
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
  inductive DeclaredArgumentsHaveTypes (language : LanguageDef.Source) (rule : RewriteRule) (spec : RuleBindingSpec) :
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
  inductive DeclaredElementsHaveType (language : LanguageDef.Source) (rule : RewriteRule) (spec : RuleBindingSpec) :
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
binding occurrence on the matched side, typed against the declaration, and every occurrence there supplies, for each
dependency, a bound variable of the dependency's sort among the binders of its scope; the produced side is typed
against the declaration, at canonical binder metadata, as object terms are. -/
structure DeclaredTyping (language : LanguageDef.Source) (rule : RewriteRule) (spec : RuleBindingSpec)
    (scope : BinderScope) (type : TypeExpr) : Prop where
  left : ScopedHasType language (captureContext scope (instanceContext rule)) [] rule.left type
  right : DeclaredHasType language rule spec [] [] rule.right type
  canonical : rule.right.hasCanonicalBinderMetadata = true
  bound : ∀ entry ∈ instanceContext rule, ∃ path, firstOccurrence? entry.1 rule.left = some path
  binding : ∀ name path, firstOccurrence? name rule.left = some path → BindingTyped rule spec scope name path
  occurrences : ∀ name path, occurrenceAt? rule.left path = some name → ∃ dependencies arguments,
    dependencies? spec name = some dependencies ∧ arguments? rule spec name .left path = some arguments ∧
      ArgumentsTyped (scope name) arguments dependencies

/-! ## The occurrences of a pattern, by address -/

mutual
/-- **Every metavariable address of a pattern is one of its enumerated occurrences**
(`CaptureBindingSpec.spineOccurrences`), named by the metavariable there, under the binders the address passes. Its
converse is `CaptureBindingSpec.spineOccurrences_address`. -/
theorem exists_spineOccurrence_of_occurrenceAt? (capture : String → Nat) (site : RulePatternSite)
    (base : List Nat) (depth : Nat) (pattern : Pattern) {path : List Nat} {name : String}
    (found : occurrenceAt? pattern path = some name) :
    ∃ entry ∈ spineOccurrences capture site base depth pattern, entry.occurrence.name = name ∧
      entry.occurrence.path = base ++ path ∧ occurrenceDepthAt? pattern path depth = some entry.depth := by
  cases pattern with
  | bvar => cases path <;> cases found
  | fvar other =>
      cases path with
      | nil =>
          obtain rfl := Option.some.inj found
          exact ⟨_, List.mem_singleton_self _, rfl, by simp, by simp [occurrenceDepthAt?]⟩
      | cons => cases found
  | apply constructor arguments =>
      cases path with
      | nil => cases found
      | cons index path =>
          obtain ⟨argument, selected, inner⟩ := Option.bind_eq_some_iff.mp found
          obtain ⟨entry, inside, named, address, height⟩ :=
            exists_spineOccurrenceList_of_occurrenceAt? capture site base depth 0 arguments selected inner
          exact ⟨entry, inside, named, by simpa using address, by simpa [occurrenceDepthAt?, selected] using height⟩
  | lambda binder body =>
      cases path with
      | nil => cases found
      | cons index path =>
          cases index with
          | succ => cases found
          | zero =>
              obtain ⟨entry, inside, named, address, height⟩ :=
                exists_spineOccurrence_of_occurrenceAt? capture site (base ++ [0]) (depth + 1) body found
              exact ⟨entry, inside, named, by simpa using address, height⟩
  | multiLambda arity binders body =>
      cases path with
      | nil => cases found
      | cons index path =>
          cases index with
          | succ => cases found
          | zero =>
              obtain ⟨entry, inside, named, address, height⟩ :=
                exists_spineOccurrence_of_occurrenceAt? capture site (base ++ [0]) (depth + arity) body found
              exact ⟨entry, inside, named, by simpa using address, height⟩
  | subst body replacement =>
      cases path with
      | nil => cases found
      | cons index path =>
          cases index with
          | zero =>
              obtain ⟨entry, inside, named, address, height⟩ :=
                exists_spineOccurrence_of_occurrenceAt? capture site (base ++ [0]) (depth + 1) body found
              exact ⟨entry, List.mem_append_left _ inside, named, by simpa using address, height⟩
          | succ index =>
              cases index with
              | succ => cases found
              | zero =>
                  obtain ⟨entry, inside, named, address, height⟩ :=
                    exists_spineOccurrence_of_occurrenceAt? capture site (base ++ [1]) depth replacement found
                  exact ⟨entry, List.mem_append_right _ inside, named, by simpa using address, height⟩
  | collection kind elements rest =>
      cases path with
      | nil => cases found
      | cons index path =>
          by_cases within : index < elements.length
          · simp only [occurrenceAt?, within, ↓reduceIte] at found
            obtain ⟨element, selected, inner⟩ := Option.bind_eq_some_iff.mp found
            obtain ⟨entry, inside, named, address, height⟩ :=
              exists_spineOccurrenceList_of_occurrenceAt? capture site base depth 0 elements selected inner
            exact ⟨entry, List.mem_append_left _ inside, named, by simpa using address,
              by simpa only [occurrenceDepthAt?, within, ↓reduceIte, selected, Option.bind_some] using height⟩
          · simp only [occurrenceAt?, within, ↓reduceIte] at found
            split at found
            · rename_i atRest
              obtain ⟨rfl, rfl⟩ := (by simpa only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] using atRest :
                index = elements.length ∧ path = [])
              subst found
              exact ⟨⟨⟨name, site, base ++ [elements.length], _⟩, depth, some kind⟩,
                List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, by simp [occurrenceDepthAt?]⟩
            · cases found
  termination_by structural pattern

/-- The occurrences of a list of patterns, the `index`-th at child address `start + index`. -/
theorem exists_spineOccurrenceList_of_occurrenceAt? (capture : String → Nat) (site : RulePatternSite)
    (base : List Nat) (depth start : Nat) (patterns : List Pattern) {index : Nat} {pattern : Pattern}
    {path : List Nat} {name : String} (selected : patterns[index]? = some pattern)
    (found : occurrenceAt? pattern path = some name) :
    ∃ entry ∈ spineOccurrencesList capture site base depth start patterns, entry.occurrence.name = name ∧
      entry.occurrence.path = base ++ (start + index) :: path ∧
        occurrenceDepthAt? pattern path depth = some entry.depth := by
  cases patterns with
  | nil => cases selected
  | cons first rest =>
      cases index with
      | zero =>
          obtain rfl := Option.some.inj selected
          obtain ⟨entry, inside, named, address, height⟩ :=
            exists_spineOccurrence_of_occurrenceAt? capture site (base ++ [start]) depth first found
          exact ⟨entry, List.mem_append_left _ inside, named, by simpa using address, height⟩
      | succ index =>
          obtain ⟨entry, inside, named, address, height⟩ :=
            exists_spineOccurrenceList_of_occurrenceAt? capture site base depth (start + 1) rest selected found
          exact ⟨entry, List.mem_append_right _ inside, named,
            by simpa [Nat.add_assoc, Nat.add_comm 1] using address, height⟩
  termination_by structural patterns
end

/-! ## The reduct is an object term -/

section Reduct

variable {language : LanguageDef.Source} {rule : RewriteRule} {spec : RuleBindingSpec} {scope : BinderScope}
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
      obtain ⟨label, body, rfl⟩ :=
        (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp represented
      obtain ⟨body', rfl⟩ := instantiated label body rfl
      trivial
  | multiAbstractionNamed binderNames bodyName type =>
      obtain ⟨arity, labels, body, rfl⟩ :=
        (matchesParameterRepresentation_multiAbstractionNamed_iff _ _ _ _).mp represented
      obtain ⟨body', rfl⟩ := instantiatedMulti arity labels body rfl
      trivial

/-- **What the reduct reads of each metavariable**: its value an object term of its sort in its scope, its binding
occurrence typed against the declaration, captured in the sites as on the matched side. -/
structure ValuesRead (language : LanguageDef.Source) (rule : RewriteRule) (spec : RuleBindingSpec) (scope : BinderScope)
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
  · rw [ite_eq_left below]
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
  · rw [ite_eq_right below]
    rw [List.getElem?_append_right (by omega)] at lookup
    rw [List.getElem?_append_right (by omega)]
    simpa using lookup

/-- Typed arguments of an occurrence are bound variables among the binders above it. -/
theorem lt_length_of_forall₂ {binders : List TypeExpr} :
    ∀ {indices : List ℕ} {dependencies : List TypeExpr},
      List.Forall₂ (fun index dependency => binders[index]? = some dependency) indices dependencies →
        ∀ index ∈ indices, index < binders.length
  | [], [], .nil, _, inside => absurd inside List.not_mem_nil
  | _ :: _, _ :: _, .cons typed rest, index, inside => by
      rcases List.mem_cons.mp inside with rfl | later
      · exact (List.getElem?_eq_some_iff.mp typed).1
      · exact lt_length_of_forall₂ rest index later

/-! ### The declared reading -/

/-- **The contextual value the declared reading gives a name** is that of its first binding. -/
theorem lookup_assignment_eq_some {sites : Pattern} {ambient : ℕ} {name : String} {contextual : ContextualValue}
    (found : Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching.lookup (assignment rule spec sites ambient bindings) name =
      some contextual) :
    ∃ key value, bindings.find? (·.1 == name) = some (key, value) ∧
      contextualValue? rule spec sites ambient name value = some contextual := by
  rw [lookup_assignment, Option.bind_eq_some_iff] at found
  obtain ⟨⟨key, value⟩, entryFound, read⟩ := found
  exact ⟨key, value, entryFound, read⟩

/-- **A metavariable occurrence of a produced side is a renaming of its value** that keeps the sorts of the binders
it moves, from the value's scope to the binders above the occurrence: the instance there of the value's contextual
value. -/
theorem occurrence_renames {sites : Pattern} (read : ValuesRead language rule spec scope free bound sites bindings)
    {path : List Nat} {binders : List TypeExpr} {name : String} {sort : TypeExpr} {dependencies : List TypeExpr}
    {arguments : List Pattern} (declaredSort : FreeTypeContext.ofList (instanceContext rule) name = some sort)
    (declaredDependencies : dependencies? spec name = some dependencies)
    (declaredArguments : arguments? rule spec name .right path = some arguments)
    (argumentsTyped : ArgumentsTyped binders arguments dependencies) {ambient : ℕ} {value : Pattern}
    {contextual : ContextualValue}
    (contextualIs : contextualValue? rule spec sites ambient name value = some contextual) {result : Pattern}
    (instantiated : instantiateValue? contextual ambient binders.length arguments = some result) :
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
  have arity : dependencies.length = (scope name).length := by
    rw [← bindingIndicesTyped.length_eq, length_of_perm_range permutation]
  have captureIs : (captureDepth name 0 sites).getD 0 = (scope name).length := by
    rw [sitesCaptured, Option.getD_some]
  have bindingFound : bindingArguments? rule spec (scope name).length name = some (binding.map .bvar) := by
    simp only [bindingArguments?, first, bindingArgs]
  obtain ⟨-, fits, -⟩ := contextualValue?_fits contextualIs
  rw [captureIs] at fits
  rw [contextualValue?_permutation captureIs declaredDependencies bindingFound permutation arity fits,
    Option.some.injEq] at contextualIs
  subst contextualIs
  have inScope : value.isWellScopedAt ((scope name).length + ambient) = true :=
    (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by omega)
  have inContext : ∀ index ∈ use, index < binders.length + ambient := fun index inside => by
    have := lt_length_of_forall₂ useTyped index inside
    omega
  rw [instantiateValue?_renaming permutation lengths arity inContext inScope, Option.some.injEq] at instantiated
  subst instantiated
  exact ⟨_, rfl, occurrenceIndex_preserves permutation bindingIndicesTyped useTyped⟩

/-- A metavariable occurrence of a produced side instantiates to an object term of its sort under the binders above
it. -/
theorem occurrence_wellSorted {sites : Pattern} (read : ValuesRead language rule spec scope free bound sites bindings)
    {path : List Nat} {binders : List TypeExpr} {name : String} {sort : TypeExpr} {dependencies : List TypeExpr}
    {arguments : List Pattern} (declaredSort : FreeTypeContext.ofList (instanceContext rule) name = some sort)
    (declaredDependencies : dependencies? spec name = some dependencies)
    (declaredArguments : arguments? rule spec name .right path = some arguments)
    (argumentsTyped : ArgumentsTyped binders arguments dependencies) {ambient : ℕ} {value : Pattern}
    (valued : applyBindings bindings (.fvar name) = value) {contextual : ContextualValue}
    (contextualIs : contextualValue? rule spec sites ambient name value = some contextual) {result : Pattern}
    (instantiated : instantiateValue? contextual ambient binders.length arguments = some result) :
    OpenPatternWellSorted language free (binders ++ bound) sort result := by
  obtain ⟨rename, rfl, preserves⟩ := occurrence_renames read declaredSort declaredDependencies declaredArguments
    argumentsTyped contextualIs instantiated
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

/-- **The elements of a collection value with more elements appended**, of an element type, are typed, canonical
and object terms when the two parts are. -/
theorem collection_items {binders : List TypeExpr} {kind : CollType} {elementType : TypeExpr}
    {explicit values : List Pattern} {rename : ℕ → ℕ}
    (explicitTyped : ElementsHaveType language free (binders ++ bound) explicit elementType ∧
      Pattern.hasCanonicalBinderMetadataList explicit = true ∧ isObjectPatternList explicit = true)
    (renamedSorted : OpenPatternWellSorted language free (binders ++ bound) (.collection kind elementType)
      (.collection kind (values.map (renameAmbientBVarsAt rename 0)) none)) :
    ElementsHaveType language free (binders ++ bound) (explicit ++ values.map (renameAmbientBVarsAt rename 0))
        elementType ∧
      Pattern.hasCanonicalBinderMetadataList (explicit ++ values.map (renameAmbientBVarsAt rename 0)) = true ∧
      isObjectPatternList (explicit ++ values.map (renameAmbientBVarsAt rename 0)) = true := by
  obtain ⟨renamedTyped, renamedCanonical, renamedObject, -⟩ := renamedSorted
  rcases hasType_collection_inversion renamedTyped with ⟨_, sameType, renamedElements⟩ |
      ⟨_, _, _, _, _, wrongType, _⟩
  · cases sameType
    refine ⟨?_, ?_, ?_⟩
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
  · cases wrongType

/-- **A collection of a produced side instantiates to a closed collection of object terms** of its element type, when
its elements do and its rest is typed against the declaration and bound to a closed collection. -/
theorem collection_instantiate {sites : Pattern} {ambient : ℕ}
    (read : ValuesRead language rule spec scope free bound sites bindings)
    {path : List Nat} {binders : List TypeExpr} {kind : CollType} {elements : List Pattern} {rest : Option String}
    {elementType : TypeExpr} {explicit : List Pattern}
    (explicitTyped : ElementsHaveType language free (binders ++ bound) explicit elementType ∧
      Pattern.hasCanonicalBinderMetadataList explicit = true ∧ isObjectPatternList explicit = true)
    (restTyped : DeclaredRestHasType rule spec (path ++ [elements.length]) binders kind elementType rest)
    (spliced : RestsSpliced (.collection kind elements rest) bindings) {result : Pattern}
    (listed : instantiateArgsWith? instantiateBVar rule spec ambient .right path binders.length
      (assignment rule spec sites ambient bindings) 0 elements = some explicit)
    (instantiated : instantiateWith? instantiateBVar rule spec ambient .right path binders.length
      (assignment rule spec sites ambient bindings) (.collection kind elements rest) = some result) :
    ∃ items, result = .collection kind items none ∧
      ElementsHaveType language free (binders ++ bound) items elementType ∧
      Pattern.hasCanonicalBinderMetadataList items = true ∧ isObjectPatternList items = true := by
  simp only [instantiateWith?, listed, Option.bind_eq_bind, Option.bind_some] at instantiated
  cases restTyped with
  | none =>
      simp only [Option.some.injEq] at instantiated
      subst instantiated
      exact ⟨explicit, rfl, explicitTyped⟩
  | @some name dependencies arguments declaredSort declaredDependencies declaredArguments argumentsTyped =>
      obtain ⟨actual, values, valued⟩ := restsSpliced_rest spliced
      simp only [declaredArguments, Option.bind_some, Option.bind_eq_some_iff] at instantiated
      obtain ⟨contextual, assigned, instance', instanceIs, spliceIs⟩ := instantiated
      obtain ⟨key, value, found, contextualIs⟩ := lookup_assignment_eq_some assigned
      have valueIs := applyBindings_fvar_of_find found
      rw [valueIs] at valued
      subst valued
      have valueSorted := read.sorted name _ (mem_of_ofList_eq_some declaredSort)
      rw [valueIs] at valueSorted
      rcases hasType_collection_inversion valueSorted.1 with ⟨_, sameType, _⟩ |
          ⟨_, _, _, _, _, wrongType, _⟩
      · cases sameType
        obtain ⟨rename, rfl, preserves⟩ := occurrence_renames read declaredSort declaredDependencies
          declaredArguments argumentsTyped contextualIs instanceIs
        have renamedSorted := renameAmbientBVarsAt_wellSorted valueSorted rename preserves
        simp only [renameAmbientBVarsAt] at spliceIs renamedSorted
        simp only [beq_self_eq_true, ite_true, Option.some.injEq] at spliceIs
        subst spliceIs
        exact ⟨_, rfl, collection_items explicitTyped renamedSorted⟩
      · cases wrongType

mutual
  /-- **A produced side typed against its declaration instantiates to an object term of its sort**, at values that
  are object terms of their sorts in their scopes, under the binders above it, in every ambient context. -/
  theorem DeclaredHasType.instantiate_wellSorted {sites : Pattern} {ambient : ℕ}
      (read : ValuesRead language rule spec scope free bound sites bindings) :
      ∀ {path : List Nat} {binders : List TypeExpr} {pattern : Pattern} {type : TypeExpr},
        DeclaredHasType language rule spec path binders pattern type →
        pattern.hasCanonicalBinderMetadata = true → RestsSpliced pattern bindings →
        ∀ {result : Pattern},
          instantiateWith? instantiateBVar rule spec ambient .right path binders.length
              (assignment rule spec sites ambient bindings) pattern = some result →
          OpenPatternWellSorted language free (binders ++ bound) type result
    | _, binders, _, _, @DeclaredHasType.bvar _ _ _ _ _ index _ lookup, _, _, result, instantiated => by
        simp only [instantiateWith?, Option.some.injEq] at instantiated
        subst instantiated
        have inside : index < binders.length := (List.getElem?_eq_some_iff.mp lookup).1
        have typed : HasType language free (binders ++ bound) (.bvar index) _ :=
          .bvar (by rw [List.getElem?_append_left inside]; exact lookup)
        exact ⟨typed, rfl, rfl, typed.isWellScopedAt⟩
    | path, binders, _, _, @DeclaredHasType.fvar _ _ _ _ _ name sort dependencies arguments declaredSort
        declaredDependencies declaredArguments argumentsTyped, _, _, result, instantiated => by
        simp only [instantiateWith?, declaredArguments, Option.bind_eq_bind, Option.bind_some,
          Option.bind_eq_some_iff] at instantiated
        obtain ⟨contextual, assigned, instanceIs⟩ := instantiated
        obtain ⟨key, value, found, contextualIs⟩ := lookup_assignment_eq_some assigned
        exact occurrence_wellSorted read declaredSort declaredDependencies declaredArguments argumentsTyped
          (applyBindings_fvar_of_find found) contextualIs instanceIs
    | path, binders, _, _, @DeclaredHasType.constructor _ _ _ _ _ grammarRule arguments member notBare
        argumentsTyped, canonical, spliced, result, instantiated => by
        simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.some.injEq] at instantiated
        obtain ⟨results, listed, rfl⟩ := instantiated
        obtain ⟨typed, canonicalResults, objectResults⟩ := DeclaredArgumentsHaveTypes.instantiate_wellSorted read
          argumentsTyped (canonical_arguments canonical) (restsSpliced_arguments spliced) listed
        have resultTyped : HasType language free (binders ++ bound) (.apply grammarRule.label results)
            (.base grammarRule.category) := .constructor member notBare typed
        exact ⟨resultTyped, by simpa only [Pattern.hasCanonicalBinderMetadata] using canonicalResults,
          by simpa only [isObjectPattern] using objectResults, resultTyped.isWellScopedAt⟩
    | path, binders, _, _, @DeclaredHasType.lambda _ _ _ _ _ binder body domain codomain bodyTyped, canonical,
        spliced, result, instantiated => by
        simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.some.injEq] at instantiated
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
        simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.some.injEq] at instantiated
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
        simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff] at instantiated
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
        simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff] at instantiated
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
  theorem DeclaredArgumentsHaveTypes.instantiate_wellSorted {sites : Pattern} {ambient : ℕ}
      (read : ValuesRead language rule spec scope free bound sites bindings) :
      ∀ {path : List Nat} {binders : List TypeExpr} {index : Nat} {arguments : List Pattern}
        {parameters : List TermParam},
        DeclaredArgumentsHaveTypes language rule spec path binders index arguments parameters →
        Pattern.hasCanonicalBinderMetadataList arguments = true →
        (∀ argument ∈ arguments, RestsSpliced argument bindings) →
        ∀ {results : List Pattern},
          instantiateArgsWith? instantiateBVar rule spec ambient .right path binders.length
              (assignment rule spec sites ambient bindings) index arguments = some results →
          ArgumentsHaveTypes language free (binders ++ bound) results parameters ∧
            Pattern.hasCanonicalBinderMetadataList results = true ∧ isObjectPatternList results = true
    | _, _, _, _, _, .nil, _, _, results, instantiated => by
        simp only [instantiateArgsWith?, Option.some.injEq] at instantiated
        subst instantiated
        exact ⟨.nil, rfl, rfl⟩
    | path, binders, index, _, _, @DeclaredArgumentsHaveTypes.cons _ _ _ _ _ _ argument arguments parameter
        parameters expected representation parameterTyped argumentTyped argumentsTyped, canonical, spliced,
        results, instantiated => by
        simp only [instantiateArgsWith?, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.some.injEq] at instantiated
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
            simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.some.injEq] at headInstantiated
            obtain ⟨body', -, rfl⟩ := headInstantiated
            exact ⟨body', rfl⟩
          · subst same
            simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.some.injEq] at headInstantiated
            obtain ⟨body', -, rfl⟩ := headInstantiated
            exact ⟨body', rfl⟩
        exact ⟨.cons headRepresented parameterTyped headTyped tailTyped,
          by simp [Pattern.hasCanonicalBinderMetadataList, headCanonical, tailCanonical],
          by simp [isObjectPatternList, headObject, tailObject]⟩

  /-- Collection elements instantiate to object terms of the element type. -/
  theorem DeclaredElementsHaveType.instantiate_wellSorted {sites : Pattern} {ambient : ℕ}
      (read : ValuesRead language rule spec scope free bound sites bindings) :
      ∀ {path : List Nat} {binders : List TypeExpr} {index : Nat} {elements : List Pattern}
        {elementType : TypeExpr},
        DeclaredElementsHaveType language rule spec path binders index elements elementType →
        Pattern.hasCanonicalBinderMetadataList elements = true →
        (∀ element ∈ elements, RestsSpliced element bindings) →
        ∀ {results : List Pattern},
          instantiateArgsWith? instantiateBVar rule spec ambient .right path binders.length
              (assignment rule spec sites ambient bindings) index elements = some results →
          ElementsHaveType language free (binders ++ bound) results elementType ∧
            Pattern.hasCanonicalBinderMetadataList results = true ∧ isObjectPatternList results = true
    | _, _, _, _, _, .nil, _, _, results, instantiated => by
        simp only [instantiateArgsWith?, Option.some.injEq] at instantiated
        subst instantiated
        exact ⟨.nil _ _, rfl, rfl⟩
    | path, binders, index, _, _, @DeclaredElementsHaveType.cons _ _ _ _ _ _ element elements elementType
        elementTyped elementsTyped, canonical, spliced, results, instantiated => by
        simp only [instantiateArgsWith?, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.some.injEq] at instantiated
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

/-! ### The reading by capture -/

/-- **An occurrence of the produced side read by the capture convention**: the declaration gives it the capture spine
of its metavariable's capture, and the metavariable all its capture binders, in order, at its binding occurrence,
used under at least as many binders as it is captured under. -/
def ReadsByCaptureAt (rule : RewriteRule) (spec : RuleBindingSpec) (entry : SpineOccurrence) : Prop :=
  arguments? rule spec entry.occurrence.name .right entry.occurrence.path =
      some (captureSpine (captureOf rule entry.occurrence.name) entry.depth) ∧
    bindingArguments? rule spec (captureOf rule entry.occurrence.name) entry.occurrence.name =
      some (captureSpine (captureOf rule entry.occurrence.name) (captureOf rule entry.occurrence.name)) ∧
    captureOf rule entry.occurrence.name ≤ entry.depth

/-- **A declaration that reads by capture reads every occurrence of the produced side by capture.** -/
theorem readsByCaptureAt_of_readsByCapture (declared : rule.bindings = some spec)
    (reads : readsByCapture rule = true) :
    ∀ entry ∈ spineOccurrences (captureOf rule) .right [] 0 rule.right, ReadsByCaptureAt rule spec entry := by
  simp only [readsByCapture, declared, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at reads
  intro entry inside
  obtain ⟨⟨⟨atUse, atBinding⟩, -⟩, fits⟩ := reads entry inside
  exact ⟨atUse, atBinding, fits⟩

/-- A capture spine is the bound variables after the binders it skips. -/
theorem captureSpine_eq_map (capture depth : ℕ) :
    captureSpine capture depth = ((List.range capture).map (depth - capture + ·)).map Pattern.bvar := by
  simp only [captureSpine, List.map_map]
  rfl

/-- **An occurrence read by capture lifts its value across the binders above it**, keeping the sorts of the binders
it moves: the binding occurrence names the capture binders in order, so each dependency has the sort of its capture
binder, and the occurrence supplies the binders of those sorts just above its capture. -/
theorem capture_preserves (read : ValuesRead language rule spec scope free bound (captureSites rule) bindings)
    {binders : List TypeExpr} {name : String} {sort : TypeExpr} {dependencies : List TypeExpr}
    (declaredSort : FreeTypeContext.ofList (instanceContext rule) name = some sort)
    (declaredDependencies : dependencies? spec name = some dependencies)
    (argumentsTyped : ArgumentsTyped binders (captureSpine (captureOf rule name) binders.length) dependencies)
    (atBinding : bindingArguments? rule spec (captureOf rule name) name =
      some (captureSpine (captureOf rule name) (captureOf rule name)))
    (fits : captureOf rule name ≤ binders.length) :
    captureDepth name 0 (captureSites rule) = some (scope name).length ∧
      PreservesBoundTypes (scope name ++ bound) (binders ++ bound) (· + (binders.length - (scope name).length)) := by
  obtain ⟨firstPath, first, bindingTyped, captured⟩ := read.binding name sort (mem_of_ofList_eq_some declaredSort)
  refine ⟨captured, ?_⟩
  have captureIs : captureOf rule name = (scope name).length := by
    simp only [captureOf, captured, Option.getD_some]
  rw [captureIs] at argumentsTyped atBinding fits
  obtain ⟨bindingDependencies, binding, bindingDeclared, bindingArgs, -, bindingArgsTyped⟩ := bindingTyped.spine
  rw [declaredDependencies] at bindingDeclared
  cases bindingDeclared
  have atFirst : bindingArguments? rule spec (scope name).length name = some (binding.map .bvar) := by
    simp only [bindingArguments?, first, bindingArgs]
  rw [atFirst, Option.some.injEq, captureSpine_eq_map, Nat.sub_self] at atBinding
  have bindingIs : binding = List.range (scope name).length := by
    simpa using List.map_injective_iff.mpr (fun _ _ same => Pattern.bvar.inj same) atBinding
  subst bindingIs
  obtain ⟨bindingIndices, bindingIndicesIs, bindingIndicesTyped⟩ := bindingArgsTyped.spine
  have sameIndices : List.range (scope name).length = bindingIndices :=
    List.map_injective_iff.mpr (fun _ _ same => Pattern.bvar.inj same) bindingIndicesIs
  rw [← sameIndices] at bindingIndicesTyped
  rw [captureSpine_eq_map] at argumentsTyped
  obtain ⟨use, useIs, useTyped⟩ := argumentsTyped.spine
  have sameUse : (List.range (scope name).length).map (binders.length - (scope name).length + ·) = use :=
    List.map_injective_iff.mpr (fun _ _ same => Pattern.bvar.inj same) useIs
  rw [← sameUse] at useTyped
  have preserves : PreservesBoundTypes (scope name ++ bound) (binders ++ bound)
      (occurrenceIndex (scope name).length binders.length (List.range (scope name).length)
        ((List.range (scope name).length).map (binders.length - (scope name).length + ·))) :=
    occurrenceIndex_preserves (List.Perm.refl _) bindingIndicesTyped useTyped
  rwa [occurrenceIndex_captureSpine fits] at preserves

/-- **A collection of a produced side read by capture applies to a closed collection of object terms** of its element
type, when its elements do and its rest is typed against the declaration, read by capture and bound to a closed
collection. -/
theorem collection_applyBindingsScoped
    (read : ValuesRead language rule spec scope free bound (captureSites rule) bindings)
    {path : List Nat} {binders : List TypeExpr} {kind : CollType} {elements : List Pattern} {rest : Option String}
    {elementType : TypeExpr}
    (explicitTyped : ElementsHaveType language free (binders ++ bound)
        (elements.map (applyBindingsScoped (captureSites rule) bindings binders.length)) elementType ∧
      Pattern.hasCanonicalBinderMetadataList
        (elements.map (applyBindingsScoped (captureSites rule) bindings binders.length)) = true ∧
      isObjectPatternList (elements.map (applyBindingsScoped (captureSites rule) bindings binders.length)) = true)
    (restTyped : DeclaredRestHasType rule spec (path ++ [elements.length]) binders kind elementType rest)
    (spliced : RestsSpliced (.collection kind elements rest) bindings)
    (reads : ∀ name ∈ rest.toList, ReadsByCaptureAt rule spec
      ⟨⟨name, .right, path ++ [elements.length], captureSpine (captureOf rule name) binders.length⟩, binders.length,
        some kind⟩) :
    ∃ items, applyBindingsScoped (captureSites rule) bindings binders.length (.collection kind elements rest) =
        .collection kind items none ∧
      ElementsHaveType language free (binders ++ bound) items elementType ∧
      Pattern.hasCanonicalBinderMetadataList items = true ∧ isObjectPatternList items = true := by
  cases restTyped with
  | none =>
      exact ⟨_, by simp [applyBindingsScoped, restSplice], explicitTyped⟩
  | @some name dependencies arguments declaredSort declaredDependencies declaredArguments argumentsTyped =>
      obtain ⟨atUse, atBinding, fits⟩ := reads name (by simp)
      dsimp only at atUse atBinding fits
      rw [declaredArguments, Option.some.injEq] at atUse
      subst atUse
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
          have valueSorted := read.sorted name _ (mem_of_ofList_eq_some declaredSort)
          rw [valueIs] at valueSorted
          rcases hasType_collection_inversion valueSorted.1 with ⟨_, sameType, _⟩ |
              ⟨_, _, _, _, _, wrongType, _⟩
          · cases sameType
            obtain ⟨captured, preserves⟩ := capture_preserves read declaredSort declaredDependencies argumentsTyped
              atBinding fits
            have renamedSorted := renameAmbientBVarsAt_wellSorted valueSorted _ preserves
            simp only [renameAmbientBVarsAt] at renamedSorted
            refine ⟨_, ?_, collection_items explicitTyped renamedSorted⟩
            simp only [applyBindingsScoped, applyBindingsScopedList_eq_map, restSplice, found, beq_self_eq_true,
              ↓reduceIte, captured]
            congr 2
            exact List.map_congr_left fun item _ => (renameAmbientBVarsAt_add_eq_liftBVars 0 _ item).symm
          · cases wrongType

mutual
  /-- **A produced side typed against its declaration, read by capture, applies to an object term of its sort**, at
  values that are object terms of their sorts in their scopes, under the binders above it: each value is lifted
  across the binders its occurrence adds. -/
  theorem DeclaredHasType.applyBindingsScoped_wellSorted
      (read : ValuesRead language rule spec scope free bound (captureSites rule) bindings) :
      ∀ {path : List Nat} {binders : List TypeExpr} {pattern : Pattern} {type : TypeExpr},
        DeclaredHasType language rule spec path binders pattern type →
        pattern.hasCanonicalBinderMetadata = true → RestsSpliced pattern bindings →
        (∀ entry ∈ spineOccurrences (captureOf rule) .right path binders.length pattern,
          ReadsByCaptureAt rule spec entry) →
        OpenPatternWellSorted language free (binders ++ bound) type
          (applyBindingsScoped (captureSites rule) bindings binders.length pattern)
    | _, binders, _, _, @DeclaredHasType.bvar _ _ _ _ _ index _ lookup, _, _, _ => by
        have inside : index < binders.length := (List.getElem?_eq_some_iff.mp lookup).1
        have typed : HasType language free (binders ++ bound) (.bvar index) _ :=
          .bvar (by rw [List.getElem?_append_left inside]; exact lookup)
        exact ⟨typed, rfl, rfl, typed.isWellScopedAt⟩
    | path, binders, _, _, @DeclaredHasType.fvar _ _ _ _ _ name sort dependencies arguments declaredSort
        declaredDependencies declaredArguments argumentsTyped, _, _, reads => by
        obtain ⟨atUse, atBinding, fits⟩ := reads _ (List.mem_singleton_self _)
        dsimp only at atUse atBinding fits
        rw [declaredArguments, Option.some.injEq] at atUse
        subst atUse
        have valueSorted := read.sorted name sort (mem_of_ofList_eq_some declaredSort)
        cases found : bindings.find? (·.1 == name) with
        | none =>
            rw [applyBindings_fvar_of_find_none found] at valueSorted
            obtain ⟨valueTyped, -, -, -⟩ := valueSorted
            simp only [applyBindingsScoped, found]
            cases valueTyped with
            | fvar lookup =>
                have typed : HasType language free (binders ++ bound) (.fvar name) sort := .fvar lookup
                exact ⟨typed, rfl, rfl, typed.isWellScopedAt⟩
        | some entry =>
            obtain ⟨key, value⟩ := entry
            obtain ⟨captured, preserves⟩ := capture_preserves read declaredSort declaredDependencies argumentsTyped
              atBinding fits
            rw [applyBindings_fvar_of_find found] at valueSorted
            simp only [applyBindingsScoped, found, captured]
            rw [← renameAmbientBVarsAt_add_eq_liftBVars]
            exact renameAmbientBVarsAt_wellSorted valueSorted _ preserves
    | path, binders, _, _, @DeclaredHasType.constructor _ _ _ _ _ grammarRule arguments member notBare
        argumentsTyped, canonical, spliced, reads => by
        simp only [spineOccurrences] at reads
        obtain ⟨typed, canonicalResults, objectResults⟩ := DeclaredArgumentsHaveTypes.applyBindingsScoped_wellSorted
          read argumentsTyped (canonical_arguments canonical) (restsSpliced_arguments spliced) reads
        rw [applyBindingsScoped_apply]
        have resultTyped : HasType language free (binders ++ bound)
            (.apply grammarRule.label (arguments.map (applyBindingsScoped (captureSites rule) bindings binders.length)))
            (.base grammarRule.category) := .constructor member notBare typed
        exact ⟨resultTyped, by simpa only [Pattern.hasCanonicalBinderMetadata] using canonicalResults,
          by simpa only [isObjectPattern] using objectResults, resultTyped.isWellScopedAt⟩
    | path, binders, _, _, @DeclaredHasType.lambda _ _ _ _ _ binder body domain codomain bodyTyped, canonical,
        spliced, reads => by
        simp only [spineOccurrences] at reads
        simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true, Option.isNone_iff_eq_none] at canonical
        obtain ⟨rfl, bodyCanonical⟩ := canonical
        obtain ⟨bodyResultTyped, bodyResultCanonical, bodyResultObject, -⟩ :=
          DeclaredHasType.applyBindingsScoped_wellSorted read bodyTyped bodyCanonical (restsSpliced_lambda spliced)
            reads
        simp only [applyBindingsScoped]
        have resultTyped : HasType language free (binders ++ bound)
            (.lambda none (applyBindingsScoped (captureSites rule) bindings (binders.length + 1) body))
            (.arrow domain codomain) := .lambda bodyResultTyped
        exact ⟨resultTyped, by simpa [Pattern.hasCanonicalBinderMetadata] using bodyResultCanonical,
          by simpa [isObjectPattern] using bodyResultObject, resultTyped.isWellScopedAt⟩
    | path, binders, _, _, @DeclaredHasType.multiLambda _ _ _ _ _ arity binderNames body domain codomain bodyTyped,
        canonical, spliced, reads => by
        simp only [spineOccurrences] at reads
        simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true, List.isEmpty_iff] at canonical
        obtain ⟨rfl, bodyCanonical⟩ := canonical
        have lengthIs : (List.replicate arity domain ++ binders).length = binders.length + arity := by
          simp only [List.length_append, List.length_replicate]
          omega
        obtain ⟨bodyResultTyped, bodyResultCanonical, bodyResultObject, -⟩ :=
          DeclaredHasType.applyBindingsScoped_wellSorted read bodyTyped bodyCanonical
            (restsSpliced_multiLambda spliced) (by rw [lengthIs]; exact reads)
        rw [lengthIs] at bodyResultTyped bodyResultCanonical bodyResultObject
        have bodyAt : HasType language free (List.replicate arity domain ++ (binders ++ bound))
            (applyBindingsScoped (captureSites rule) bindings (binders.length + arity) body) codomain := by
          simpa only [List.append_assoc] using bodyResultTyped
        simp only [applyBindingsScoped]
        have resultTyped : HasType language free (binders ++ bound)
            (.multiLambda arity [] (applyBindingsScoped (captureSites rule) bindings (binders.length + arity) body))
            (.arrow (.multiBinder domain) codomain) := .multiLambda bodyAt
        exact ⟨resultTyped, by simpa [Pattern.hasCanonicalBinderMetadata] using bodyResultCanonical,
          by simpa [isObjectPattern] using bodyResultObject, resultTyped.isWellScopedAt⟩
    | path, binders, _, _, @DeclaredHasType.collection _ _ _ _ _ kind elements rest elementType elementsTyped
        restTyped, canonical, spliced, reads => by
        simp only [spineOccurrences, List.mem_append, List.mem_map] at reads
        have explicitTyped := DeclaredElementsHaveType.applyBindingsScoped_wellSorted read elementsTyped
          (by simpa only [Pattern.hasCanonicalBinderMetadata] using canonical) (restsSpliced_elements spliced)
          fun entry inside => reads entry (.inl inside)
        obtain ⟨items, itemsIs, itemsTyped, itemsCanonical, itemsObject⟩ :=
          collection_applyBindingsScoped read explicitTyped restTyped spliced
            fun name inside => reads _ (.inr ⟨name, inside, rfl⟩)
        rw [itemsIs]
        have resultTyped : HasType language free (binders ++ bound) (.collection kind items none)
            (.collection kind elementType) := .collection itemsTyped
        exact ⟨resultTyped, by simpa only [Pattern.hasCanonicalBinderMetadata] using itemsCanonical,
          by simpa [isObjectPattern] using itemsObject, resultTyped.isWellScopedAt⟩
    | path, binders, _, _, @DeclaredHasType.collectionConstructor _ _ _ _ _ grammarRule parameterName kind elements
        rest elementType member shape elementsTyped restTyped, canonical, spliced, reads => by
        simp only [spineOccurrences, List.mem_append, List.mem_map] at reads
        have explicitTyped := DeclaredElementsHaveType.applyBindingsScoped_wellSorted read elementsTyped
          (by simpa only [Pattern.hasCanonicalBinderMetadata] using canonical) (restsSpliced_elements spliced)
          fun entry inside => reads entry (.inl inside)
        obtain ⟨items, itemsIs, itemsTyped, itemsCanonical, itemsObject⟩ :=
          collection_applyBindingsScoped read explicitTyped restTyped spliced
            fun name inside => reads _ (.inr ⟨name, inside, rfl⟩)
        rw [itemsIs]
        have resultTyped : HasType language free (binders ++ bound) (.collection kind items none)
            (.base grammarRule.category) := .collectionConstructor member shape itemsTyped
        exact ⟨resultTyped, by simpa only [Pattern.hasCanonicalBinderMetadata] using itemsCanonical,
          by simpa [isObjectPattern] using itemsObject, resultTyped.isWellScopedAt⟩

  /-- The ordered companion: constructor arguments apply to object terms of their parameters' sorts. -/
  theorem DeclaredArgumentsHaveTypes.applyBindingsScoped_wellSorted
      (read : ValuesRead language rule spec scope free bound (captureSites rule) bindings) :
      ∀ {path : List Nat} {binders : List TypeExpr} {index : Nat} {arguments : List Pattern}
        {parameters : List TermParam},
        DeclaredArgumentsHaveTypes language rule spec path binders index arguments parameters →
        Pattern.hasCanonicalBinderMetadataList arguments = true →
        (∀ argument ∈ arguments, RestsSpliced argument bindings) →
        (∀ entry ∈ spineOccurrencesList (captureOf rule) .right path binders.length index arguments,
          ReadsByCaptureAt rule spec entry) →
        ArgumentsHaveTypes language free (binders ++ bound)
            (arguments.map (applyBindingsScoped (captureSites rule) bindings binders.length)) parameters ∧
          Pattern.hasCanonicalBinderMetadataList
            (arguments.map (applyBindingsScoped (captureSites rule) bindings binders.length)) = true ∧
          isObjectPatternList (arguments.map (applyBindingsScoped (captureSites rule) bindings binders.length)) = true
    | _, _, _, _, _, .nil, _, _, _ => ⟨.nil, rfl, rfl⟩
    | path, binders, index, _, _, @DeclaredArgumentsHaveTypes.cons _ _ _ _ _ _ argument arguments parameter
        parameters expected representation parameterTyped argumentTyped argumentsTyped, canonical, spliced,
        reads => by
        simp only [spineOccurrencesList, List.mem_append] at reads
        simp only [Pattern.hasCanonicalBinderMetadataList, Bool.and_eq_true] at canonical
        obtain ⟨headTyped, headCanonical, headObject, -⟩ := DeclaredHasType.applyBindingsScoped_wellSorted read
          argumentTyped canonical.1 (spliced argument List.mem_cons_self) fun entry inside => reads entry (.inl inside)
        obtain ⟨tailTyped, tailCanonical, tailObject⟩ := DeclaredArgumentsHaveTypes.applyBindingsScoped_wellSorted
          read argumentsTyped canonical.2 (fun other member => spliced other (List.mem_cons_of_mem _ member))
          fun entry inside => reads entry (.inr inside)
        have headRepresented : MatchesParameterRepresentation parameter
            (applyBindingsScoped (captureSites rule) bindings binders.length argument) := by
          refine representation_of_instantiate representation (fun binder body same => ?_)
            (fun arity binderNames body same => ?_)
          · subst same
            exact ⟨applyBindingsScoped (captureSites rule) bindings (binders.length + 1) body,
              by simp only [applyBindingsScoped]⟩
          · subst same
            exact ⟨applyBindingsScoped (captureSites rule) bindings (binders.length + arity) body,
              by simp only [applyBindingsScoped]⟩
        refine ⟨.cons headRepresented parameterTyped headTyped tailTyped, ?_, ?_⟩
        · simp only [List.map_cons, Pattern.hasCanonicalBinderMetadataList, headCanonical, tailCanonical,
            Bool.and_self]
        · simp only [List.map_cons, isObjectPatternList, headObject, tailObject, Bool.and_self]

  /-- Collection elements apply to object terms of the element type. -/
  theorem DeclaredElementsHaveType.applyBindingsScoped_wellSorted
      (read : ValuesRead language rule spec scope free bound (captureSites rule) bindings) :
      ∀ {path : List Nat} {binders : List TypeExpr} {index : Nat} {elements : List Pattern}
        {elementType : TypeExpr},
        DeclaredElementsHaveType language rule spec path binders index elements elementType →
        Pattern.hasCanonicalBinderMetadataList elements = true →
        (∀ element ∈ elements, RestsSpliced element bindings) →
        (∀ entry ∈ spineOccurrencesList (captureOf rule) .right path binders.length index elements,
          ReadsByCaptureAt rule spec entry) →
        ElementsHaveType language free (binders ++ bound)
            (elements.map (applyBindingsScoped (captureSites rule) bindings binders.length)) elementType ∧
          Pattern.hasCanonicalBinderMetadataList
            (elements.map (applyBindingsScoped (captureSites rule) bindings binders.length)) = true ∧
          isObjectPatternList (elements.map (applyBindingsScoped (captureSites rule) bindings binders.length)) = true
    | _, _, _, _, _, .nil, _, _, _ => ⟨.nil _ _, rfl, rfl⟩
    | path, binders, index, _, _, @DeclaredElementsHaveType.cons _ _ _ _ _ _ element elements elementType
        elementTyped elementsTyped, canonical, spliced, reads => by
        simp only [spineOccurrencesList, List.mem_append] at reads
        simp only [Pattern.hasCanonicalBinderMetadataList, Bool.and_eq_true] at canonical
        obtain ⟨headTyped, headCanonical, headObject, -⟩ := DeclaredHasType.applyBindingsScoped_wellSorted read
          elementTyped canonical.1 (spliced element List.mem_cons_self) fun entry inside => reads entry (.inl inside)
        obtain ⟨tailTyped, tailCanonical, tailObject⟩ := DeclaredElementsHaveType.applyBindingsScoped_wellSorted
          read elementsTyped canonical.2 (fun other member => spliced other (List.mem_cons_of_mem _ member))
          fun entry inside => reads entry (.inr inside)
        refine ⟨.cons headTyped tailTyped, ?_, ?_⟩
        · simp only [List.map_cons, Pattern.hasCanonicalBinderMetadataList, headCanonical, tailCanonical,
            Bool.and_self]
        · simp only [List.map_cons, isObjectPatternList, headObject, tailObject, Bool.and_self]
end

/-- **The reduct of a premise-free rule read under its declaration is an object term of the place**, when the rule is
typed against the declaration and its values are object terms of their sorts in their scopes, its rests bound to
closed collections. A declaration that reads by capture lifts each value across the binders its occurrence adds; any
other is read as the scoped instantiation at the contextual values of the bindings. -/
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
  cases reads : readsByCapture rule with
  | false =>
      rw [ruleReduct?_of_declared declared reads] at reduct
      simp only [declaredReduct?, Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching.reduct?,
        Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching.instantiateAt?] at reduct
      simpa using DeclaredHasType.instantiate_wellSorted read typed.right typed.canonical spliced (binders := [])
        reduct
  | true =>
      rw [ruleReduct?_of_readsByCapture reads, Option.some.injEq] at reduct
      subst reduct
      simpa using DeclaredHasType.applyBindingsScoped_wellSorted read typed.right typed.canonical spliced
        (binders := []) (readsByCaptureAt_of_readsByCapture declared reads)

end Reduct

end Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping
