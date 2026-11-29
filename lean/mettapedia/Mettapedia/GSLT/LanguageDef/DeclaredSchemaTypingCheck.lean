import Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping
import Mettapedia.GSLT.LanguageDef.EquationSortInference

/-!
# Deciding typings against binding declarations

The typing of a rule against its binding declaration (`DeclaredSchemaTyping.DeclaredTyping`) is decidable at a given
scope and type: the checker `checkDeclaredTyping` reads the matched side with the scoped checker, the produced side with
`checkDeclaredHasType`, which follows child addresses and checks each occurrence's arguments against its
metavariable's dependencies, and the binding occurrence of every metavariable. It is sound (`declaredTyping_of_check`),
and on the produced side it accepts every typing (`checkDeclaredHasType_complete`). A typing reads its scope only at
the metavariables of its matched side (`declaredTyping_congr`), which the descent of the matched side records.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Substitution (noExplicitSubst)
open Mettapedia.OSLF.MeTTaIL.RuleBinding (dependencies? arguments?)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation (firstOccurrence?)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope)
open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping

/-! ## The arguments of an occurrence -/

/-- Whether the arguments of an occurrence are bound variables of the sorts of its dependencies. -/
def argumentsTypedCheck (binders : List TypeExpr) : List Pattern → List TypeExpr → Bool
  | [], [] => true
  | .bvar index :: arguments, dependency :: dependencies =>
      binders[index]? == some dependency && argumentsTypedCheck binders arguments dependencies
  | _, _ => false

theorem argumentsTyped_iff_check {binders : List TypeExpr} :
    ∀ {arguments : List Pattern} {dependencies : List TypeExpr},
      ArgumentsTyped binders arguments dependencies ↔ argumentsTypedCheck binders arguments dependencies = true
  | [], [] => by simp [ArgumentsTyped, argumentsTypedCheck]
  | [], _ :: _ => by simp [ArgumentsTyped, argumentsTypedCheck]
  | _ :: _, [] => by simp [ArgumentsTyped, argumentsTypedCheck]
  | argument :: arguments, dependency :: dependencies => by
      have rest := argumentsTyped_iff_check (binders := binders) (arguments := arguments)
        (dependencies := dependencies)
      unfold ArgumentsTyped at rest ⊢
      rw [List.forall₂_cons, rest]
      cases argument <;> simp [argumentsTypedCheck]

/-- Whether an occurrence of a metavariable at an address supplies arguments typed against its dependencies. -/
def occurrenceCheck (rule : RewriteRule) (spec : RuleBindingSpec) (site : RulePatternSite) (path : List Nat)
    (bound : List TypeExpr) (name : String) : Bool :=
  match dependencies? spec name, arguments? rule spec name site path with
  | some dependencies, some arguments => argumentsTypedCheck bound arguments dependencies
  | _, _ => false

theorem occurrenceCheck_iff {rule : RewriteRule} {spec : RuleBindingSpec} {site : RulePatternSite}
    {path : List Nat} {bound : List TypeExpr} {name : String} :
    occurrenceCheck rule spec site path bound name = true ↔
      ∃ dependencies arguments, dependencies? spec name = some dependencies ∧
        arguments? rule spec name site path = some arguments ∧ ArgumentsTyped bound arguments dependencies := by
  unfold occurrenceCheck
  cases dependencies? spec name <;> cases arguments? rule spec name site path <;>
    simp [argumentsTyped_iff_check]

/-! ## The produced side -/

/-- Whether a collection rest is typed against a declaration. -/
def checkDeclaredRest (rule : RewriteRule) (spec : RuleBindingSpec) (path : List Nat) (bound : List TypeExpr)
    (kind : CollType) (elementType : TypeExpr) : Option String → Bool
  | none => true
  | some name =>
      FreeTypeContext.ofList (instanceContext rule) name == some (.collection kind elementType) &&
        occurrenceCheck rule spec .right path bound name

theorem checkDeclaredRest_iff {rule : RewriteRule} {spec : RuleBindingSpec} {path : List Nat}
    {bound : List TypeExpr} {kind : CollType} {elementType : TypeExpr} {rest : Option String} :
    checkDeclaredRest rule spec path bound kind elementType rest = true ↔
      DeclaredRestHasType rule spec path bound kind elementType rest := by
  cases rest with
  | none => exact ⟨fun _ => .none, fun _ => rfl⟩
  | some name =>
      simp only [checkDeclaredRest, Bool.and_eq_true, beq_iff_eq, occurrenceCheck_iff]
      constructor
      · rintro ⟨declared, dependencies, arguments, found, given, typed⟩
        exact .some declared found given typed
      · intro typed
        cases typed with
        | some declared found given argumentsTyped => exact ⟨declared, _, _, found, given, argumentsTyped⟩

mutual
  /-- **Check a produced side against a binding declaration** at one expected type, following child addresses. -/
  def checkDeclaredHasType (language : LanguageDef) (rule : RewriteRule) (spec : RuleBindingSpec)
      (path : List Nat) (bound : List TypeExpr) (pattern : Pattern) (expected : TypeExpr) : Bool :=
    match pattern with
    | .bvar index => bound[index]? == some expected
    | .fvar name =>
        FreeTypeContext.ofList (instanceContext rule) name == some expected &&
          occurrenceCheck rule spec .right path bound name
    | .apply constructor arguments =>
        language.terms.any fun grammarRule =>
          grammarRule.label == constructor && expected == .base grammarRule.category &&
            !usesBareCollection? grammarRule &&
            checkDeclaredArguments language rule spec path bound 0 arguments grammarRule.params
    | .lambda _ body =>
        match expected with
        | .arrow domain codomain =>
            checkDeclaredHasType language rule spec (path ++ [0]) (domain :: bound) body codomain
        | _ => false
    | .multiLambda arity _ body =>
        match expected with
        | .arrow (.multiBinder domain) codomain =>
            checkDeclaredHasType language rule spec (path ++ [0]) (List.replicate arity domain ++ bound) body
              codomain
        | _ => false
    | .subst _ _ => false
    | .collection kind elements rest =>
        let direct :=
          match expected with
          | .collection actual elementType =>
              actual == kind && checkDeclaredElements language rule spec path bound 0 elements elementType &&
                checkDeclaredRest rule spec (path ++ [elements.length]) bound kind elementType rest
          | _ => false
        let authored := language.terms.any fun grammarRule =>
          match bareCollectionElementType? grammarRule kind expected with
          | some elementType =>
              checkDeclaredElements language rule spec path bound 0 elements elementType &&
                checkDeclaredRest rule spec (path ++ [elements.length]) bound kind elementType rest
          | none => false
        direct || authored

  /-- Check an ordered constructor argument spine, the `index`-th at child address `index`. -/
  def checkDeclaredArguments (language : LanguageDef) (rule : RewriteRule) (spec : RuleBindingSpec)
      (path : List Nat) (bound : List TypeExpr) : Nat → List Pattern → List TermParam → Bool
    | _, [], [] => true
    | index, argument :: arguments, parameter :: parameters =>
        match parameterType? parameter with
        | some expected =>
            matchesParameterRepresentation? parameter argument &&
              checkDeclaredHasType language rule spec (path ++ [index]) bound argument expected &&
              checkDeclaredArguments language rule spec path bound (index + 1) arguments parameters
        | none => false
    | _, _, _ => false

  /-- Check every element at one element type, the `index`-th at child address `index`. -/
  def checkDeclaredElements (language : LanguageDef) (rule : RewriteRule) (spec : RuleBindingSpec)
      (path : List Nat) (bound : List TypeExpr) : Nat → List Pattern → TypeExpr → Bool
    | _, [], _ => true
    | index, element :: elements, elementType =>
        checkDeclaredHasType language rule spec (path ++ [index]) bound element elementType &&
          checkDeclaredElements language rule spec path bound (index + 1) elements elementType
end

section Soundness

variable {language : LanguageDef} {rule : RewriteRule} {spec : RuleBindingSpec}

theorem checkDeclaredArguments_sound_of {path : List Nat} {bound : List TypeExpr} :
    ∀ {index : Nat} {arguments : List Pattern} {parameters : List TermParam},
      (∀ argument ∈ arguments, ∀ childPath expected,
        checkDeclaredHasType language rule spec childPath bound argument expected = true →
          DeclaredHasType language rule spec childPath bound argument expected) →
      checkDeclaredArguments language rule spec path bound index arguments parameters = true →
      DeclaredArgumentsHaveTypes language rule spec path bound index arguments parameters
  | _, [], [], _, _ => .nil
  | _, [], _ :: _, _, checked => by simp [checkDeclaredArguments] at checked
  | _, _ :: _, [], _, checked => by simp [checkDeclaredArguments] at checked
  | index, argument :: arguments, parameter :: parameters, argumentSound, checked => by
      cases expectedIs : parameterType? parameter with
      | none => simp [checkDeclaredArguments, expectedIs] at checked
      | some expected =>
          simp only [checkDeclaredArguments, expectedIs, Bool.and_eq_true] at checked
          obtain ⟨⟨represented, argumentChecked⟩, argumentsChecked⟩ := checked
          exact .cons ((matchesParameterRepresentation?_eq_true_iff parameter argument).mp represented) expectedIs
            (argumentSound argument List.mem_cons_self _ expected argumentChecked)
            (checkDeclaredArguments_sound_of (fun other inside => argumentSound other (List.mem_cons_of_mem _ inside))
              argumentsChecked)

theorem checkDeclaredElements_sound_of {path : List Nat} {bound : List TypeExpr} :
    ∀ {index : Nat} {elements : List Pattern} {elementType : TypeExpr},
      (∀ element ∈ elements, ∀ childPath,
        checkDeclaredHasType language rule spec childPath bound element elementType = true →
          DeclaredHasType language rule spec childPath bound element elementType) →
      checkDeclaredElements language rule spec path bound index elements elementType = true →
      DeclaredElementsHaveType language rule spec path bound index elements elementType
  | _, [], _, _, _ => .nil
  | index, element :: elements, elementType, elementSound, checked => by
      simp only [checkDeclaredElements, Bool.and_eq_true] at checked
      exact .cons (elementSound element List.mem_cons_self _ checked.1)
        (checkDeclaredElements_sound_of (fun other inside => elementSound other (List.mem_cons_of_mem _ inside))
          checked.2)

/-- **A successful check of a produced side is a typing against the declaration.** -/
theorem checkDeclaredHasType_sound {pattern : Pattern} :
    ∀ {path : List Nat} {bound : List TypeExpr} {expected : TypeExpr},
      checkDeclaredHasType language rule spec path bound pattern expected = true →
        DeclaredHasType language rule spec path bound pattern expected := by
  induction pattern using Pattern.inductionOn with
  | hbvar index =>
      intro path bound expected checked
      simp only [checkDeclaredHasType, beq_iff_eq] at checked
      exact .bvar checked
  | hfvar name =>
      intro path bound expected checked
      simp only [checkDeclaredHasType, Bool.and_eq_true, beq_iff_eq, occurrenceCheck_iff] at checked
      obtain ⟨declared, dependencies, arguments, found, given, typed⟩ := checked
      exact .fvar declared found given typed
  | happly constructor arguments inductionHypothesis =>
      intro path bound expected checked
      simp only [checkDeclaredHasType, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
        Bool.not_eq_true'] at checked
      obtain ⟨grammarRule, member, ⟨⟨⟨labelIs, expectedIs⟩, notBare⟩, argumentsChecked⟩⟩ := checked
      subst constructor
      subst expected
      exact .constructor member
        (fun bare => by
          have bareChecked := (usesBareCollection?_eq_true_iff grammarRule).mpr bare
          rw [bareChecked] at notBare
          contradiction)
        (checkDeclaredArguments_sound_of
          (fun argument inside childPath argumentExpected argumentChecked =>
            inductionHypothesis argument inside argumentChecked)
          argumentsChecked)
  | hlambda binder body inductionHypothesis =>
      intro path bound expected checked
      cases expected with
      | arrow domain codomain => exact .lambda (inductionHypothesis checked)
      | base _ => simp [checkDeclaredHasType] at checked
      | multiBinder _ => simp [checkDeclaredHasType] at checked
      | collection _ _ => simp [checkDeclaredHasType] at checked
  | hmultiLambda arity binders body inductionHypothesis =>
      intro path bound expected checked
      cases expected with
      | arrow domain codomain =>
          cases domain with
          | multiBinder binderType => exact .multiLambda (inductionHypothesis checked)
          | base _ => simp [checkDeclaredHasType] at checked
          | arrow _ _ => simp [checkDeclaredHasType] at checked
          | collection _ _ => simp [checkDeclaredHasType] at checked
      | base _ => simp [checkDeclaredHasType] at checked
      | multiBinder _ => simp [checkDeclaredHasType] at checked
      | collection _ _ => simp [checkDeclaredHasType] at checked
  | hsubst body replacement _ _ =>
      intro path bound expected checked
      simp [checkDeclaredHasType] at checked
  | hcollection kind elements rest inductionHypothesis =>
      intro path bound expected checked
      simp only [checkDeclaredHasType, Bool.or_eq_true, List.any_eq_true] at checked
      rcases checked with direct | authored
      · cases expected with
        | collection actual elementType =>
            simp only [Bool.and_eq_true, beq_iff_eq] at direct
            obtain ⟨⟨rfl, elementsChecked⟩, restChecked⟩ := direct
            exact .collection
              (checkDeclaredElements_sound_of
                (fun element inside childPath elementChecked => inductionHypothesis element inside elementChecked)
                elementsChecked)
              (checkDeclaredRest_iff.mp restChecked)
        | base _ => simp at direct
        | arrow _ _ => simp at direct
        | multiBinder _ => simp at direct
      · obtain ⟨grammarRule, member, ruleChecked⟩ := authored
        generalize elementTypeIs : bareCollectionElementType? grammarRule kind expected = found at ruleChecked
        cases found with
        | none => simp at ruleChecked
        | some elementType =>
            rw [bareCollectionElementType?_eq_some_iff] at elementTypeIs
            obtain ⟨rfl, parameterName, shape⟩ := elementTypeIs
            simp only [Bool.and_eq_true] at ruleChecked
            exact .collectionConstructor member shape
              (checkDeclaredElements_sound_of
                (fun element inside childPath elementChecked => inductionHypothesis element inside elementChecked)
                ruleChecked.1)
              (checkDeclaredRest_iff.mp ruleChecked.2)

end Soundness

section Completeness

variable {language : LanguageDef} {rule : RewriteRule} {spec : RuleBindingSpec}

mutual
  /-- **The checker accepts every typing of a produced side against its declaration.** -/
  theorem checkDeclaredHasType_complete :
      ∀ {path : List Nat} {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr},
        DeclaredHasType language rule spec path bound pattern type →
        checkDeclaredHasType language rule spec path bound pattern type = true
    | _, _, _, _, .bvar lookup => by simp [checkDeclaredHasType, lookup]
    | _, _, _, _, .fvar declared found given typed => by
        simp only [checkDeclaredHasType, Bool.and_eq_true, beq_iff_eq, occurrenceCheck_iff]
        exact ⟨declared, _, _, found, given, typed⟩
    | _, _, _, _, @DeclaredHasType.constructor _ _ _ _ _ grammarRule _ member notBare arguments => by
        have bare : usesBareCollection? grammarRule = false := by
          cases checked : usesBareCollection? grammarRule with
          | false => rfl
          | true => exact absurd ((usesBareCollection?_eq_true_iff grammarRule).mp checked) notBare
        simp only [checkDeclaredHasType]
        refine List.any_eq_true.mpr ⟨grammarRule, member, ?_⟩
        simp [bare, checkDeclaredArguments_complete arguments]
    | _, _, _, _, .lambda body => by
        simpa only [checkDeclaredHasType] using checkDeclaredHasType_complete body
    | _, _, _, _, .multiLambda body => by
        simpa only [checkDeclaredHasType] using checkDeclaredHasType_complete body
    | _, _, _, _, .collection elements rest => by
        simp [checkDeclaredHasType, checkDeclaredElements_complete elements, checkDeclaredRest_iff.mpr rest]
    | _, _, _, _, @DeclaredHasType.collectionConstructor _ _ _ _ _ grammarRule _ kind _ _ element member shape
        elements rest => by
        simp only [checkDeclaredHasType, Bool.or_eq_true, List.any_eq_true]
        refine .inr ⟨grammarRule, member, ?_⟩
        have given : bareCollectionElementType? grammarRule kind (.base grammarRule.category) = some element :=
          (bareCollectionElementType?_eq_some_iff _ _ _ _).mpr ⟨rfl, _, shape⟩
        rw [given]
        simp only [Bool.and_eq_true]
        exact ⟨checkDeclaredElements_complete elements, checkDeclaredRest_iff.mpr rest⟩

  theorem checkDeclaredArguments_complete :
      ∀ {path : List Nat} {bound : List TypeExpr} {index : Nat} {arguments : List Pattern}
        {parameters : List TermParam},
        DeclaredArgumentsHaveTypes language rule spec path bound index arguments parameters →
        checkDeclaredArguments language rule spec path bound index arguments parameters = true
    | _, _, _, _, _, .nil => by simp [checkDeclaredArguments]
    | _, _, _, _, _, @DeclaredArgumentsHaveTypes.cons _ _ _ _ _ _ argument _ parameter _ _ represented expected
        argumentTyped arguments => by
        simp only [checkDeclaredArguments, expected, Bool.and_eq_true]
        exact ⟨⟨(matchesParameterRepresentation?_eq_true_iff parameter argument).mpr represented,
          checkDeclaredHasType_complete argumentTyped⟩, checkDeclaredArguments_complete arguments⟩

  theorem checkDeclaredElements_complete :
      ∀ {path : List Nat} {bound : List TypeExpr} {index : Nat} {elements : List Pattern} {element : TypeExpr},
        DeclaredElementsHaveType language rule spec path bound index elements element →
        checkDeclaredElements language rule spec path bound index elements element = true
    | _, _, _, _, _, .nil => by simp [checkDeclaredElements]
    | _, _, _, _, _, .cons head tail => by
        simp only [checkDeclaredElements, Bool.and_eq_true]
        exact ⟨checkDeclaredHasType_complete head, checkDeclaredElements_complete tail⟩
end

end Completeness

/-! ## Forgetting the arguments -/

/-- The metavariable context that answers a metavariable's declared sort at every binder context. -/
def sortContext (rule : RewriteRule) : MetaContext := fun _ name => FreeTypeContext.ofList (instanceContext rule) name

theorem sortContext_sound {rule : RewriteRule} :
    ∀ bound name type, sortContext rule bound name = some type →
      FreeTypeContext.ofList (instanceContext rule) name = some type :=
  fun _ _ _ lookup => lookup

theorem scoped_of_declaredRest {rule : RewriteRule} {spec : RuleBindingSpec} {path : List Nat}
    {bound : List TypeExpr} {kind : CollType} {elementType : TypeExpr} {rest : Option String}
    (typed : DeclaredRestHasType rule spec path bound kind elementType rest) :
    ScopedRestHasType (sortContext rule) bound kind elementType rest := by
  cases typed with
  | none => trivial
  | some declared => exact declared

mutual
  /-- **Forgetting the arguments of a typing against a declaration** leaves a schema typing at the declared sorts. -/
  theorem scoped_of_declared {language : LanguageDef} {rule : RewriteRule} {spec : RuleBindingSpec} :
      ∀ {path : List Nat} {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr},
        DeclaredHasType language rule spec path bound pattern type →
        ScopedHasType language (sortContext rule) bound pattern type
    | _, _, _, _, .bvar lookup => .bvar lookup
    | _, _, _, _, .fvar declared _ _ _ => .fvar declared
    | _, _, _, _, .constructor member notBare arguments =>
        .constructor member notBare (scopedArguments_of_declared arguments)
    | _, _, _, _, .lambda body => .lambda (scoped_of_declared body)
    | _, _, _, _, .multiLambda body => .multiLambda (scoped_of_declared body)
    | _, _, _, _, .collection elements rest =>
        .collection (scopedElements_of_declared elements) (scoped_of_declaredRest rest)
    | _, _, _, _, .collectionConstructor member shape elements rest =>
        .collectionConstructor member shape (scopedElements_of_declared elements)
          (scoped_of_declaredRest rest)

  theorem scopedArguments_of_declared {language : LanguageDef} {rule : RewriteRule}
      {spec : RuleBindingSpec} :
      ∀ {path : List Nat} {bound : List TypeExpr} {index : Nat} {arguments : List Pattern}
        {parameters : List TermParam},
        DeclaredArgumentsHaveTypes language rule spec path bound index arguments parameters →
        ScopedArgumentsHaveTypes language (sortContext rule) bound arguments parameters
    | _, _, _, _, _, .nil => .nil
    | _, _, _, _, _, .cons represented expected argument arguments =>
        .cons represented expected (scoped_of_declared argument) (scopedArguments_of_declared arguments)

  theorem scopedElements_of_declared {language : LanguageDef} {rule : RewriteRule}
      {spec : RuleBindingSpec} :
      ∀ {path : List Nat} {bound : List TypeExpr} {index : Nat} {elements : List Pattern} {element : TypeExpr},
        DeclaredElementsHaveType language rule spec path bound index elements element →
        ScopedElementsHaveType language (sortContext rule) bound elements element
    | _, _, _, _, _, .nil => .nil _ _
    | _, _, _, _, _, .cons head tail => .cons (scoped_of_declared head) (scopedElements_of_declared tail)
end

/-- A binding occurrence reads its scope only at its own metavariable. -/
theorem bindingTyped_congr {rule : RewriteRule} {spec : RuleBindingSpec} {scope other : BinderScope}
    {name : String} {path : List Nat} (typed : BindingTyped rule spec scope name path)
    (same : other name = scope name) : BindingTyped rule spec other name path := by
  obtain ⟨captured, spine⟩ := typed
  exact ⟨by rw [same]; exact captured, by rw [same]; exact spine⟩

/-! ## The binding occurrences -/

/-- The bound variables a list of arguments names, if every argument is one. -/
def boundSpine? : List Pattern → Option (List ℕ)
  | [] => some []
  | .bvar index :: arguments => (boundSpine? arguments).map (index :: ·)
  | _ :: _ => none

theorem boundSpine?_map_bvar : ∀ spine : List ℕ, boundSpine? (spine.map .bvar) = some spine
  | [] => rfl
  | index :: spine => by simp [boundSpine?, boundSpine?_map_bvar spine]

theorem boundSpine?_eq_some : ∀ {arguments : List Pattern} {spine : List ℕ},
    boundSpine? arguments = some spine → arguments = spine.map .bvar
  | [], spine, found => by
      simp only [boundSpine?, Option.some.injEq] at found
      subst found
      rfl
  | argument :: arguments, spine, found => by
      cases argument with
      | bvar index =>
          simp only [boundSpine?, Option.map_eq_some_iff] at found
          obtain ⟨tail, tailFound, rfl⟩ := found
          rw [boundSpine?_eq_some tailFound]
          rfl
      | _ => simp [boundSpine?] at found

/-- Whether the first occurrence of a metavariable on the matched side is its binding occurrence, typed against the
declaration at the scope. -/
def bindingCheck (rule : RewriteRule) (spec : RuleBindingSpec) (scope : BinderScope) (name : String)
    (path : List Nat) : Bool :=
  captureDepth name 0 rule.left == some (scope name).length &&
    match dependencies? spec name, arguments? rule spec name .left path with
    | some dependencies, some arguments =>
        match boundSpine? arguments with
        | some spine => decide (spine.Perm (List.range (scope name).length)) &&
            argumentsTypedCheck (scope name) arguments dependencies
        | none => false
    | _, _ => false

theorem bindingTyped_of_check {rule : RewriteRule} {spec : RuleBindingSpec} {scope : BinderScope}
    {name : String} {path : List Nat} (checked : bindingCheck rule spec scope name path = true) :
    BindingTyped rule spec scope name path := by
  simp only [bindingCheck, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨captured, spined⟩ := checked
  refine ⟨captured, ?_⟩
  cases found : dependencies? spec name with
  | none => simp [found] at spined
  | some dependencies =>
      cases given : arguments? rule spec name .left path with
      | none => simp [found, given] at spined
      | some arguments =>
          simp only [found, given] at spined
          cases spineIs : boundSpine? arguments with
          | none => simp [spineIs] at spined
          | some spine =>
              simp only [spineIs, Bool.and_eq_true, decide_eq_true_eq] at spined
              have shape := boundSpine?_eq_some spineIs
              subst shape
              exact ⟨dependencies, spine, rfl, rfl, spined.1, argumentsTyped_iff_check.mpr spined.2⟩

theorem bindingCheck_of_typed {rule : RewriteRule} {spec : RuleBindingSpec} {scope : BinderScope}
    {name : String} {path : List Nat} (typed : BindingTyped rule spec scope name path) :
    bindingCheck rule spec scope name path = true := by
  obtain ⟨captured, dependencies, spine, found, given, permutation, argumentsTyped⟩ := typed
  simp [bindingCheck, captured, found, given, boundSpine?_map_bvar, permutation,
    argumentsTyped_iff_check.mp argumentsTyped]

/-! ## Typings of rules -/

/-- **Check a typing of a rule against its binding declaration** at a scope and a type. -/
def checkDeclaredTyping (language : LanguageDef) (rule : RewriteRule) (spec : RuleBindingSpec) (scope : BinderScope)
    (type : TypeExpr) : Bool :=
  checkScopedHasType language (captureContext scope (instanceContext rule)) [] rule.left type &&
    checkDeclaredHasType language rule spec [] [] rule.right type &&
    rule.right.hasCanonicalBinderMetadata &&
    (instanceContext rule).all (fun entry => (firstOccurrence? entry.1 rule.left).isSome) &&
    rule.left.schemaVariables.all fun name =>
      match firstOccurrence? name rule.left with
      | some path => bindingCheck rule spec scope name path
      | none => true

mutual
  /-- A metavariable with a first occurrence is a metavariable of the pattern. -/
  theorem mem_schemaVariables_of_firstOccurrence? (name : String) :
      ∀ (pattern : Pattern) {path : List Nat}, firstOccurrence? name pattern = some path →
        name ∈ pattern.schemaVariables
    | .bvar _, _, found => by simp [firstOccurrence?] at found
    | .fvar other, _, found => by
        simp only [firstOccurrence?] at found
        split at found
        · rename_i same
          simp [Pattern.schemaVariables, beq_iff_eq.mp same]
        · cases found
    | .apply _ arguments, _, found => by
        simp only [firstOccurrence?] at found
        simpa only [Pattern.schemaVariables] using
          mem_schemaVariablesList_of_firstOccurrenceList? name 0 arguments found
    | .lambda _ body, _, found => by
        simp only [firstOccurrence?, Option.map_eq_some_iff] at found
        obtain ⟨inner, innerFound, -⟩ := found
        simpa only [Pattern.schemaVariables] using mem_schemaVariables_of_firstOccurrence? name body innerFound
    | .multiLambda _ _ body, _, found => by
        simp only [firstOccurrence?, Option.map_eq_some_iff] at found
        obtain ⟨inner, innerFound, -⟩ := found
        simpa only [Pattern.schemaVariables] using mem_schemaVariables_of_firstOccurrence? name body innerFound
    | .subst body replacement, _, found => by
        simp only [firstOccurrence?] at found
        simp only [Pattern.schemaVariables, List.mem_append]
        split at found
        · rename_i inner innerFound
          exact .inl (mem_schemaVariables_of_firstOccurrence? name body innerFound)
        · simp only [Option.map_eq_some_iff] at found
          obtain ⟨inner, innerFound, -⟩ := found
          exact .inr (mem_schemaVariables_of_firstOccurrence? name replacement innerFound)
    | .collection _ elements rest, _, found => by
        simp only [firstOccurrence?] at found
        simp only [Pattern.schemaVariables, List.mem_append]
        split at found
        · rename_i inner innerFound
          exact .inl (mem_schemaVariablesList_of_firstOccurrenceList? name 0 elements innerFound)
        · cases rest with
          | none => cases found
          | some other =>
              simp only at found
              split at found
              · rename_i same
                exact .inr (by simp [beq_iff_eq.mp same])
              · cases found

  theorem mem_schemaVariablesList_of_firstOccurrenceList? (name : String) :
      ∀ (start : Nat) (patterns : List Pattern) {path : List Nat},
        Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation.firstOccurrenceList? name start patterns = some path →
          name ∈ Pattern.schemaVariablesList patterns
    | _, [], _, found => by simp [Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation.firstOccurrenceList?] at found
    | start, pattern :: patterns, _, found => by
        simp only [Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation.firstOccurrenceList?] at found
        simp only [Pattern.schemaVariablesList, List.mem_append]
        split at found
        · rename_i inner innerFound
          exact .inl (mem_schemaVariables_of_firstOccurrence? name pattern innerFound)
        · exact .inr (mem_schemaVariablesList_of_firstOccurrenceList? name (start + 1) patterns found)
end

/-- **A successful check is a typing against the declaration.** -/
theorem declaredTyping_of_check {language : LanguageDef} {rule : RewriteRule} {spec : RuleBindingSpec}
    {scope : BinderScope} {type : TypeExpr} (checked : checkDeclaredTyping language rule spec scope type = true) :
    DeclaredTyping language rule spec scope type := by
  simp only [checkDeclaredTyping, Bool.and_eq_true, List.all_eq_true, Option.isSome_iff_exists] at checked
  obtain ⟨⟨⟨⟨leftChecked, rightChecked⟩, canonical⟩, bound⟩, binding⟩ := checked
  refine ⟨checkScopedHasType_sound leftChecked, checkDeclaredHasType_sound rightChecked, canonical,
    fun entry member => bound entry member, fun name path found => ?_⟩
  have checkedHere := binding name (mem_schemaVariables_of_firstOccurrence? name rule.left found)
  rw [found] at checkedHere
  exact bindingTyped_of_check checkedHere

end Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck
