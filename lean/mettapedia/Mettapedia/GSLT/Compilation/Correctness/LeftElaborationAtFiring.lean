module

public import Mettapedia.GSLT.LanguageDef.ScopedBindingElaboration
public import Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck
public import Mettapedia.OSLF.MeTTaIL.DeclaredMatchingConverse

/-!
# The left side's elaboration at a firing

The schema elaborator (`elaborateAuthoredSchema?`) compiles the left side of a rule to an intrinsically sorted schema
term through the input walk of the source compiler (`compileSchemaWithFuel?`). It succeeds wherever the rule fires:
when the rule is typed against its binding declaration (`DeclaredTyping`) and its left side has no collection rest, a
reference match of the rule (`ReferenceStep.matchRule`) on a canonical object elaborates the left side
(`left_elaborates_of_firing`).

The walk follows the matched object down the left side (`walk_complete`):

* a bound variable is a position of its sort in the binders above it, by the typing;
* at a metavariable occurrence the declaration types the arguments as bound variables of the dependency sorts, which
  elaborates them, and the declared reading of the match recovers a value through the arguments, which gives the
  distinct variable spine the input walk checks;
* a constructor is the unique declaration of its label, as the object's constructor is, and each argument is unwrapped
  from the representation binders of its parameter's scope;
* binders and vectors follow the typing and the object;
* a substitution, or a collection other than a vector, has no canonical counterpart to match.

A successful walk reads an object pattern (`compiled_source_object`), on which the source type checker is complete,
so the typing of the side passes the check the elaborator runs.

A collection rest has no input elaboration, and a rule with one can fire on a canonical object:
`Controls.rest_needed` gives such a rule meeting every other hypothesis, whose left side has no elaboration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.LeftElaborationAtFiring

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (declaredReading matchRule ruleReading_of_declared)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation (occurrenceAt?_of_arguments?)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope)
open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping (DeclaredTyping ArgumentsTyped)
open Mettapedia.GSLT.LanguageDef.BindingSyntax (signatureOf erase eraseArguments eraseConstructorArguments
  ParameterScope ParameterScopes Operator)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification.ObjectRoundtrip
  (parameterBody?_wrapped parameterBodyOfScope parameterChildSuffix)

variable {language : LanguageDef.Source}

/-! ## The input walk, one step at a time -/

theorem walk_succ {rule : RewriteRule} {spec : RuleBindingSpec} (site : RulePatternSite) (fuel : Nat)
    (locals : List TypeExpr) (path : List Nat) (source : Pattern) (sort : TypeExpr) :
    compileSchemaWithFuel? language rule spec site (fuel + 1) locals path source sort =
      (inputAssembly language rule spec site).step (compileSchemaWithFuel? language rule spec site fuel)
        locals path source sort := rfl

/-! ## Elaborating the arguments of an occurrence -/

/-- A position of a sort in the binders is found at its index. -/
theorem boundPosition?_isSome :
    ∀ {bound : List TypeExpr} {index : Nat} {sort : TypeExpr}, bound[index]? = some sort →
      (boundPosition? bound index sort).isSome = true
  | [], _, _, lookup => by simp at lookup
  | first :: rest, 0, sort, lookup => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup
      subst lookup
      simp [boundPosition?]
  | _ :: rest, index + 1, sort, lookup => by
      simp only [List.getElem?_cons_succ] at lookup
      simp [boundPosition?, boundPosition?_isSome lookup]

/-- **Arguments typed against the dependencies elaborate**: each is a bound variable of its dependency's sort. -/
theorem elaborateVariableArguments?_isSome (bound : List TypeExpr) {patterns : List Pattern}
    {dependencies : List TypeExpr} (typed : ArgumentsTyped bound patterns dependencies) :
    (elaborateVariableArguments? language bound patterns dependencies).isSome = true := by
  induction typed with
  | nil => rfl
  | cons head _ tail =>
      obtain ⟨index, rfl, lookup⟩ := head
      obtain ⟨position, found⟩ := Option.isSome_iff_exists.mp (boundPosition?_isSome lookup)
      obtain ⟨rest, restFound⟩ := Option.isSome_iff_exists.mp tail
      simp only [elaborateVariableArguments?, found, restFound, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, Option.isSome_some]

/-- **The declared reading reads through a variable spine**: an occurrence that reads a value has declared arguments,
which are distinct bound variables below the binders above it. -/
theorem declaredReading_spine {rule : RewriteRule} {spec : RuleBindingSpec} {name : String} {path : List Nat}
    {depth : Nat} {value read : Pattern} (reads : declaredReading rule spec name path depth value = some read) :
    ∃ arguments indices, arguments? rule spec name .left path = some arguments ∧
      variableSpine? depth arguments = some indices := by
  simp only [declaredReading, Option.bind_eq_bind, Option.bind_eq_some_iff] at reads
  obtain ⟨dependencies, -, arguments, supplied, contextual, recovered, -⟩ := reads
  obtain ⟨-, -, ⟨indices, spine, -⟩, -⟩ := recoverValue?_instance recovered
  exact ⟨arguments, indices, supplied, spine⟩

/-- **A typed occurrence that the match reads elaborates**: the declaration types its arguments, and the reading
gives their spine. -/
theorem free_complete {rule : RewriteRule} {spec : RuleBindingSpec} {scope : BinderScope}
    (attached : rule.bindings = some spec) (admitted : admittedFor rule spec = true)
    (sortsDeclared : dependencySortsDeclared language spec = true)
    (occurrences : ∀ name path, occurrenceAt? rule.left path = some name → ∃ dependencies arguments,
      dependencies? spec name = some dependencies ∧ arguments? rule spec name .left path = some arguments ∧
        ArgumentsTyped (scope name) arguments dependencies)
    {locals : List TypeExpr} {path : List Nat} {name : String} {sort : TypeExpr} {arguments : List Pattern}
    {indices : List Nat} (lookup : captureContext scope (instanceContext rule) locals name = some sort)
    (deep : occurrenceDepthAtSite? rule .left path = some locals.length)
    (supplied : arguments? rule spec name .left path = some arguments)
    (spine : variableSpine? locals.length arguments = some indices) :
    (elaborateInputOccurrence? language rule spec locals .left path name sort).isSome = true := by
  obtain ⟨inScope, declaredSort⟩ := captureContext_eq_some lookup
  obtain ⟨index, entry⟩ := List.get_of_mem (mem_of_ofList_eq_some (instanceContext_sound declaredSort))
  obtain ⟨dependencies, arguments', declaredDependencies, supplied', typedArguments⟩ :=
    occurrences name path (occurrenceAt?_of_arguments? supplied)
  have same : arguments' = arguments := Option.some.inj (supplied'.symm.trans supplied)
  subst same
  rw [← inScope] at typedArguments
  have arities : ((metaArities (language := language) rule spec).get (metaIndex rule spec index)).1 =
      dependencies := by
    rw [metaArities_get, entry]
    simp only [declaredDependencies, Option.getD_some]
  subst arities
  obtain ⟨elaborated, elaboratedFound⟩ :=
    Option.isSome_iff_exists.mp (elaborateVariableArguments?_isSome (language := language) locals typedArguments)
  let compiled : CompiledOccurrence language rule spec locals .left path name sort :=
    { index := index
      named := congrArg Prod.fst entry
      sorted := congrArg Prod.snd entry
      declared := declaredDependencies
      arguments := elaborated
      source := by
        rw [elaborateVariableArguments?_readback locals _ _ elaboratedFound]
        exact supplied' }
  have occurrence := elaborateOccurrence?_complete attached admitted sortsDeclared compiled
    (elaborateVariableArguments?_supported locals _ _ elaboratedFound)
  exact (elaborateInputOccurrence?_isSome_iff rule spec locals .left path name sort).mpr
    ⟨occurrence, deep, arguments', indices, supplied', spine⟩

/-! ## Selecting declarations -/

/-- The selected declaration of a label is every declaration of the language with that label. -/
theorem selected_declaration {label : String} (selected : SelectedConstructor language label)
    {declaration : GrammarRule} (member : declaration ∈ language.terms) (named : declaration.label = label) :
    language.terms.get selected.index = declaration := by
  obtain ⟨index, found⟩ := List.get_of_mem member
  have candidate : index ∈ constructorCandidates language label := by
    simp only [constructorCandidates, List.mem_filter, List.mem_finRange, true_and, found, named,
      beq_self_eq_true]
  rw [selected.unique, List.mem_singleton] at candidate
  subst candidate
  exact found

/-- The selected vector declaration of a category is every vector declaration of the language of that category,
at its element sort. -/
theorem selected_vector_declaration {category : String} (selected : SelectedVectorConstructor language category)
    {declaration : GrammarRule} (member : declaration ∈ language.terms) (categorized : declaration.category = category)
    {parameterName : String} {elementType : TypeExpr}
    (shape : declaration.bareParams = [.simple parameterName (.collection .vec elementType)]) :
    language.terms.get selected.index = declaration ∧ selected.elementSort = elementType := by
  obtain ⟨index, found⟩ := List.get_of_mem member
  have candidate : index ∈ vectorConstructorCandidates language category := by
    simp only [vectorConstructorCandidates, List.mem_filter, List.mem_finRange, true_and, found]
    exact Option.isSome_iff_exists.mpr ⟨elementType,
      (bareCollectionElementType?_eq_some_iff _ _ _ _).mpr ⟨by rw [categorized], parameterName, shape⟩⟩
  rw [selected.unique, List.mem_singleton] at candidate
  subst candidate
  refine ⟨found, ?_⟩
  have shapes := selected.shape
  rw [found, shape] at shapes
  obtain ⟨headEq, -⟩ := List.cons.inj shapes
  obtain ⟨-, typeEq⟩ := TermParam.simple.inj headEq
  obtain ⟨-, sortEq⟩ := TypeExpr.collection.inj typeEq
  exact sortEq.symm

/-! ## Inverting the scoped typing -/

section Typing

variable {metaContext : MetaContext} {locals : List TypeExpr} {type : TypeExpr}

theorem scoped_bvar_inv {index : Nat} (typed : ScopedHasType language metaContext locals (.bvar index) type) :
    locals[index]? = some type := by
  cases typed with
  | bvar lookup => exact lookup

theorem scoped_fvar_inv {name : String} (typed : ScopedHasType language metaContext locals (.fvar name) type) :
    metaContext locals name = some type := by
  cases typed with
  | fvar lookup => exact lookup

theorem scoped_apply_inv {label : String} {sources : List Pattern}
    (typed : ScopedHasType language metaContext locals (.apply label sources) type) :
    ∃ declaration ∈ language.terms, ¬ UsesBareCollection declaration ∧ declaration.label = label ∧
      type = .base declaration.category ∧
        ScopedArgumentsHaveTypes language metaContext locals sources declaration.params := by
  cases typed with
  | constructor member ordinary arguments => exact ⟨_, member, ordinary, rfl, rfl, arguments⟩

theorem scoped_lambda_inv {label : Option String} {body : Pattern}
    (typed : ScopedHasType language metaContext locals (.lambda label body) type) :
    ∃ domain codomain, type = .arrow domain codomain ∧
      ScopedHasType language metaContext (domain :: locals) body codomain := by
  cases typed with
  | lambda bodyTyped => exact ⟨_, _, rfl, bodyTyped⟩

theorem scoped_multiLambda_inv {arity : Nat} {labels : List String} {body : Pattern}
    (typed : ScopedHasType language metaContext locals (.multiLambda arity labels body) type) :
    ∃ domain codomain, type = .arrow (.multiBinder domain) codomain ∧
      ScopedHasType language metaContext (List.replicate arity domain ++ locals) body codomain := by
  cases typed with
  | multiLambda bodyTyped => exact ⟨_, _, rfl, bodyTyped⟩

theorem scoped_collection_inv {kind : CollType} {elements : List Pattern} {rest : Option String}
    (typed : ScopedHasType language metaContext locals (.collection kind elements rest) type) :
    (∃ elementType, type = .collection kind elementType ∧
        ScopedElementsHaveType language metaContext locals elements elementType) ∨
      (∃ declaration ∈ language.terms, ∃ parameterName elementType,
        declaration.bareParams = [.simple parameterName (.collection kind elementType)] ∧
          type = .base declaration.category ∧
            ScopedElementsHaveType language metaContext locals elements elementType) := by
  cases typed with
  | collection elementsTyped _ => exact .inl ⟨_, rfl, elementsTyped⟩
  | collectionConstructor member shape elementsTyped _ => exact .inr ⟨_, member, _, _, shape, rfl, elementsTyped⟩

end Typing

/-! ## Inverting the match -/

section Matching

variable {equivalent : Pattern → Pattern → Bool} {reading : OccurrenceReading} {path : List Nat} {depth : Nat}
  {bindings : Bindings}

theorem read_of_mem_fvar {name : String} {value : Pattern}
    (matched : bindings ∈ matchPatternReading equivalent reading path depth (.fvar name) value) :
    ∃ read, reading name path depth value = some read := by
  simp only [matchPatternReading, readBinding, Option.mem_toList, Option.map_eq_some_iff] at matched
  obtain ⟨read, found, -⟩ := matched
  exact ⟨read, found⟩

theorem mem_match_apply {label : String} {patterns : List Pattern} {term : Pattern}
    (matched : bindings ∈ matchPatternReading equivalent reading path depth (.apply label patterns) term) :
    ∃ terms, term = .apply label terms ∧
      bindings ∈ matchArgsReading equivalent reading path depth 0 patterns terms := by
  cases term with
  | apply label' terms =>
      simp only [matchPatternReading] at matched
      split at matched
      · rename_i same
        simp only [Bool.and_eq_true, beq_iff_eq] at same
        obtain ⟨rfl, -⟩ := same
        exact ⟨terms, rfl, matched⟩
      · cases matched
  | _ => simp [matchPatternReading] at matched

theorem mem_match_lambda {label : Option String} {body term : Pattern}
    (matched : bindings ∈ matchPatternReading equivalent reading path depth (.lambda label body) term) :
    ∃ label' value, term = .lambda label' value ∧
      bindings ∈ matchPatternReading equivalent reading (path ++ [0]) (depth + 1) body value := by
  cases term with
  | lambda label' value =>
      simp only [matchPatternReading] at matched
      exact ⟨label', value, rfl, matched⟩
  | _ => simp [matchPatternReading] at matched

theorem mem_match_multiLambda {arity : Nat} {labels : List String} {body term : Pattern}
    (matched : bindings ∈ matchPatternReading equivalent reading path depth (.multiLambda arity labels body) term) :
    ∃ labels' value, term = .multiLambda arity labels' value ∧
      bindings ∈ matchPatternReading equivalent reading (path ++ [0]) (depth + arity) body value := by
  cases term with
  | multiLambda arity' labels' value =>
      simp only [matchPatternReading] at matched
      split at matched
      · rename_i same
        obtain rfl : arity = arity' := beq_iff_eq.mp same
        exact ⟨labels', value, rfl, matched⟩
      · cases matched
  | _ => simp [matchPatternReading] at matched

theorem subst_of_mem_match {body replacement term : Pattern}
    (matched : bindings ∈ matchPatternReading equivalent reading path depth (.subst body replacement) term) :
    ∃ first second, term = .subst first second := by
  cases term with
  | subst first second => exact ⟨first, second, rfl⟩
  | _ => simp [matchPatternReading] at matched

theorem mem_match_collection {kind : CollType} {elements : List Pattern} {term : Pattern}
    (matched : bindings ∈ matchPatternReading equivalent reading path depth (.collection kind elements none) term) :
    ∃ values rest, term = .collection kind values rest ∧
      (kind = .vec → bindings ∈ matchArgsReading equivalent reading path depth 0 elements values) := by
  cases term with
  | collection kind' values rest =>
      by_cases same : kind = kind'
      · subst same
        refine ⟨values, rest, rfl, fun vector => ?_⟩
        subst vector
        simpa [matchPatternReading] using matched
      · simp [matchPatternReading, same] at matched
  | _ => simp [matchPatternReading] at matched

end Matching

/-! ## Inverting canonical objects -/

/-- An application a canonical object erases to is built by the selected declaration of its label. -/
theorem canonical_apply :
    ∀ {Γ : List TypeExpr} {sort : TypeExpr} {target : Term (signatureOf language) Γ sort},
      CanonicalObject target → ∀ {label : String} {terms : List Pattern}, erase target = .apply label terms →
        ∃ selected : SelectedConstructor language label,
          sort = .base (language.terms.get selected.index).category ∧
            ∃ (arity : List (List TypeExpr × TypeExpr))
              (scopes : ParameterScopes (language.terms.get selected.index).params arity)
              (arguments : Args (signatureOf language) arity Γ),
              canonicalObjectArguments? arguments = true ∧ terms = eraseConstructorArguments scopes arguments
  | _, _, .var _, _, _, _, shape => by simp [erase] at shape
  | _, _, .op (.constructor declaration _ _ scopes) arguments, canonical, _, _, shape => by
      have supported : canonicalConstructor? language declaration = true ∧
          canonicalObjectArguments? arguments = true := by
        simpa only [CanonicalObject, canonicalObject?, Bool.and_eq_true] using canonical
      simp only [erase, Pattern.apply.injEq] at shape
      obtain ⟨labelIs, termsIs⟩ := shape
      subst labelIs
      obtain ⟨⟨index, unique⟩, same⟩ := (canonicalConstructor?_iff declaration).mp supported.1
      have sameIndex : language.terms.get index = declaration := same
      clear same
      subst sameIndex
      exact ⟨⟨index, unique⟩, rfl, _, scopes, arguments, supported.2, termsIs.symm⟩
  | _, _, .op (.collectionConstructor ..) _, _, _, _, shape => by simp [erase] at shape
  | _, _, .op (.lambda _ _) arguments, _, _, _, shape =>
      match arguments with
      | .cons _ .nil => by simp [erase] at shape
  | _, _, .op (.multiLambda _ _ _) arguments, _, _, _, shape =>
      match arguments with
      | .cons _ .nil => by simp [erase] at shape
  | _, _, .op (.subst _ _) arguments, _, _, _, shape =>
      match arguments with
      | .cons _ (.cons _ .nil) => by simp [erase] at shape
  | _, _, .op (.collection ..) _, _, _, _, shape => by simp [erase] at shape

/-- A lambda a canonical object erases to has a canonical body. -/
theorem canonical_lambda :
    ∀ {Γ : List TypeExpr} {sort : TypeExpr} {target : Term (signatureOf language) Γ sort},
      CanonicalObject target → ∀ {label : Option String} {value : Pattern}, erase target = .lambda label value →
        ∃ domain codomain, sort = .arrow domain codomain ∧
          ∃ body : Term (signatureOf language) (domain :: Γ) codomain, CanonicalObject body ∧ erase body = value
  | _, _, .var _, _, _, _, shape => by simp [erase] at shape
  | _, _, .op (.lambda domain codomain) arguments, canonical, _, _, shape =>
      match arguments with
      | .cons body .nil => by
          have supported : CanonicalObject body := by
            simpa only [CanonicalObject, canonicalObject?, canonicalObjectArguments?, Bool.and_true]
              using canonical
          simp only [erase, Pattern.lambda.injEq] at shape
          exact ⟨domain, codomain, rfl, body, supported, shape.2⟩
  | _, _, .op (.constructor ..) _, _, _, _, shape => by simp [erase] at shape
  | _, _, .op (.collectionConstructor ..) _, _, _, _, shape => by simp [erase] at shape
  | _, _, .op (.multiLambda _ _ _) arguments, _, _, _, shape =>
      match arguments with
      | .cons _ .nil => by simp [erase] at shape
  | _, _, .op (.subst _ _) arguments, _, _, _, shape =>
      match arguments with
      | .cons _ (.cons _ .nil) => by simp [erase] at shape
  | _, _, .op (.collection ..) _, _, _, _, shape => by simp [erase] at shape

/-- A multiple-binder lambda a canonical object erases to has a canonical body. -/
theorem canonical_multiLambda :
    ∀ {Γ : List TypeExpr} {sort : TypeExpr} {target : Term (signatureOf language) Γ sort},
      CanonicalObject target → ∀ {arity : Nat} {labels : List String} {value : Pattern},
        erase target = .multiLambda arity labels value →
          ∃ domain codomain, sort = .arrow (.multiBinder domain) codomain ∧
            ∃ body : Term (signatureOf language) (List.replicate arity domain ++ Γ) codomain,
              CanonicalObject body ∧ erase body = value
  | _, _, .var _, _, _, _, _, shape => by simp [erase] at shape
  | _, _, .op (.multiLambda domain codomain _) arguments, canonical, _, _, _, shape =>
      match arguments with
      | .cons body .nil => by
          have supported : CanonicalObject body := by
            simpa only [CanonicalObject, canonicalObject?, canonicalObjectArguments?, Bool.and_true]
              using canonical
          simp only [erase, Pattern.multiLambda.injEq] at shape
          obtain ⟨rfl, -, bodyErase⟩ := shape
          exact ⟨domain, codomain, rfl, body, supported, bodyErase⟩
  | _, _, .op (.constructor ..) _, _, _, _, _, shape => by simp [erase] at shape
  | _, _, .op (.collectionConstructor ..) _, _, _, _, _, shape => by simp [erase] at shape
  | _, _, .op (.lambda _ _) arguments, _, _, _, _, shape =>
      match arguments with
      | .cons _ .nil => by simp [erase] at shape
  | _, _, .op (.subst _ _) arguments, _, _, _, _, shape =>
      match arguments with
      | .cons _ (.cons _ .nil) => by simp [erase] at shape
  | _, _, .op (.collection ..) _, _, _, _, _, shape => by simp [erase] at shape

/-- A canonical object erases to no substitution. -/
theorem canonical_not_subst :
    ∀ {Γ : List TypeExpr} {sort : TypeExpr} {target : Term (signatureOf language) Γ sort},
      CanonicalObject target → ∀ (first second : Pattern), erase target = .subst first second → False
  | _, _, .var _, _, _, _, shape => by simp [erase] at shape
  | _, _, .op (.subst _ _) _, canonical, _, _, _ => by
      simp only [CanonicalObject, canonicalObject?, Bool.false_eq_true] at canonical
  | _, _, .op (.constructor ..) _, _, _, _, shape => by simp [erase] at shape
  | _, _, .op (.collectionConstructor ..) _, _, _, _, shape => by simp [erase] at shape
  | _, _, .op (.lambda _ _) arguments, _, _, _, shape =>
      match arguments with
      | .cons _ .nil => by simp [erase] at shape
  | _, _, .op (.multiLambda _ _ _) arguments, _, _, _, shape =>
      match arguments with
      | .cons _ .nil => by simp [erase] at shape
  | _, _, .op (.collection ..) _, _, _, _, shape => by simp [erase] at shape

/-- A collection a canonical object erases to is a closed vector, of a vector sort or of the category of the selected
vector declaration. -/
theorem canonical_collection :
    ∀ {Γ : List TypeExpr} {sort : TypeExpr} {target : Term (signatureOf language) Γ sort},
      CanonicalObject target → ∀ {kind : CollType} {values : List Pattern} {rest : Option String},
        erase target = .collection kind values rest →
          kind = .vec ∧ rest = none ∧
            ((∃ (elementSort : TypeExpr) (count : Nat)
                (arguments : Args (signatureOf language) (List.replicate count ([], elementSort)) Γ),
                sort = .collection .vec elementSort ∧ canonicalObjectArguments? arguments = true ∧
                  values = eraseArguments arguments) ∨
              (∃ (category : String) (selected : SelectedVectorConstructor language category) (count : Nat)
                  (arguments : Args (signatureOf language) (List.replicate count ([], selected.elementSort)) Γ),
                sort = .base category ∧ canonicalObjectArguments? arguments = true ∧
                  values = eraseArguments arguments))
  | _, _, .var _, _, _, _, _, shape => by simp [erase] at shape
  | _, _, .op (.collectionConstructor declaration _ parameterName kind' elementType _ count) arguments, canonical,
      _, _, _, shape => by
      have supported : (kind' = .vec ∧
          canonicalVectorConstructor? language declaration parameterName elementType = true) ∧
            canonicalObjectArguments? arguments = true := by
        simpa only [CanonicalObject, canonicalObject?, Bool.and_eq_true, decide_eq_true_eq] using canonical
      simp only [erase, Pattern.collection.injEq] at shape
      obtain ⟨kindIs, valuesIs, restIs⟩ := shape
      obtain ⟨⟨kindVec, profile⟩, argumentsCanonical⟩ := supported
      subst kindIs
      subst kindVec
      subst restIs
      obtain ⟨selected, -, -, elementIs⟩ :=
        (canonicalVectorConstructor?_iff declaration parameterName elementType).mp profile
      subst elementIs
      exact ⟨rfl, rfl, .inr ⟨declaration.category, selected, count, arguments, rfl, argumentsCanonical,
        valuesIs.symm⟩⟩
  | _, _, .op (.collection kind' elementType count) arguments, canonical, _, _, _, shape => by
      have supported : kind' = .vec ∧ canonicalObjectArguments? arguments = true := by
        simpa only [CanonicalObject, canonicalObject?, Bool.and_eq_true, decide_eq_true_eq] using canonical
      simp only [erase, Pattern.collection.injEq] at shape
      obtain ⟨kindIs, valuesIs, restIs⟩ := shape
      obtain ⟨kindVec, argumentsCanonical⟩ := supported
      subst kindIs
      subst kindVec
      subst restIs
      exact ⟨rfl, rfl, .inl ⟨elementType, count, arguments, rfl, argumentsCanonical, valuesIs.symm⟩⟩
  | _, _, .op (.constructor ..) _, _, _, _, _, shape => by simp [erase] at shape
  | _, _, .op (.lambda _ _) arguments, _, _, _, _, shape =>
      match arguments with
      | .cons _ .nil => by simp [erase] at shape
  | _, _, .op (.multiLambda _ _ _) arguments, _, _, _, _, shape =>
      match arguments with
      | .cons _ .nil => by simp [erase] at shape
  | _, _, .op (.subst _ _) arguments, _, _, _, _, shape =>
      match arguments with
      | .cons _ (.cons _ .nil) => by simp [erase] at shape

/-! ## Unwrapping an argument from its parameter's scope -/

/-- **An argument matched against a wrapped body unwraps**: the representation binders of the parameter's scope
are the argument's binders, and its body is typed under them, matched below them and no taller. -/
theorem unwrap_argument {metaContext : MetaContext} {equivalent : Pattern → Pattern → Bool}
    {reading : OccurrenceReading} {rule : RewriteRule} {parameter : TermParam} {binders : List TypeExpr}
    {bodySort expected : TypeExpr} (scope : ParameterScope parameter binders bodySort) {locals : List TypeExpr}
    {path : List Nat} {depth : Nat} {source value : Pattern} {bindings : Bindings}
    (representation : MatchesParameterRepresentation parameter source)
    (expectedType : parameterType? parameter = some expected)
    (typed : ScopedHasType language metaContext locals source expected)
    (coherent : DepthCoherent rule .left path depth source)
    (matched : bindings ∈ matchPatternReading equivalent reading path depth source (scope.wrap value)) :
    ∃ body : Pattern, source.eraseBinderMetadata = scope.wrap body.eraseBinderMetadata ∧
      ScopedHasType language metaContext (binders ++ locals) body bodySort ∧
      (∃ inner, inner ∈ matchPatternReading equivalent reading (path ++ parameterChildSuffix scope)
        (depth + binders.length) body value) ∧
      restNames body = restNames source ∧
      sourceHeight body.eraseBinderMetadata ≤ sourceHeight source.eraseBinderMetadata ∧
      DepthCoherent rule .left (path ++ parameterChildSuffix scope) (depth + binders.length) body := by
  cases scope with
  | simple name type =>
      simp only [parameterType?, Option.some.injEq] at expectedType
      subst expectedType
      refine ⟨source, rfl, typed, ⟨bindings, ?_⟩, rfl, le_refl _, ?_⟩
      · simpa only [ParameterScope.wrap, parameterChildSuffix, List.append_nil, List.length_nil, Nat.add_zero]
          using matched
      · simpa only [parameterChildSuffix, List.append_nil, List.length_nil, Nat.add_zero] using coherent
  | abstraction binder name domain codomain =>
      obtain ⟨label, body, rfl⟩ := (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp representation
      simp only [parameterType?, Option.some.injEq] at expectedType
      subst expectedType
      cases typed with
      | lambda bodyTyped =>
          refine ⟨body, rfl, bodyTyped, ⟨bindings, ?_⟩, rfl, ?_, ?_⟩
          · simpa only [ParameterScope.wrap, matchPatternReading, parameterChildSuffix, List.length_singleton]
              using matched
          · simp only [Pattern.eraseBinderMetadata, sourceHeight]
            omega
          · simpa only [parameterChildSuffix, List.length_singleton] using coherent.lambda
  | abstractionBase binder name sort =>
      obtain ⟨label, body, rfl⟩ := (matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp representation
      simp only [parameterType?, Option.some.injEq] at expectedType
      subst expectedType
      cases typed with
      | lambda bodyTyped =>
          refine ⟨body, rfl, bodyTyped, ⟨bindings, ?_⟩, rfl, ?_, ?_⟩
          · simpa only [ParameterScope.wrap, matchPatternReading, parameterChildSuffix, List.length_singleton]
              using matched
          · simp only [Pattern.eraseBinderMetadata, sourceHeight]
            omega
          · simpa only [parameterChildSuffix, List.length_singleton] using coherent.lambda
  | multiAbstraction names name domain codomain count =>
      obtain ⟨arity, labels, body, rfl⟩ :=
        (matchesParameterRepresentation_multiAbstractionNamed_iff _ _ _ _).mp representation
      simp only [parameterType?, Option.some.injEq] at expectedType
      subst expectedType
      simp only [ParameterScope.wrap, matchPatternReading] at matched
      split at matched
      · rename_i same
        obtain rfl : arity = count := beq_iff_eq.mp same
        cases typed with
        | multiLambda bodyTyped =>
            refine ⟨body, rfl, bodyTyped, ⟨bindings, ?_⟩, rfl, ?_, ?_⟩
            · simpa only [parameterChildSuffix, List.length_replicate] using matched
            · simp only [Pattern.eraseBinderMetadata, sourceHeight]
              omega
            · simpa only [parameterChildSuffix, List.length_replicate] using coherent.multiLambda
      · cases matched
  | multiAbstractionBase names name sort count =>
      obtain ⟨arity, labels, body, rfl⟩ :=
        (matchesParameterRepresentation_multiAbstractionNamed_iff _ _ _ _).mp representation
      simp only [parameterType?, Option.some.injEq] at expectedType
      subst expectedType
      simp only [ParameterScope.wrap, matchPatternReading] at matched
      split at matched
      · rename_i same
        obtain rfl : arity = count := beq_iff_eq.mp same
        cases typed with
        | multiLambda bodyTyped =>
            refine ⟨body, rfl, bodyTyped, ⟨bindings, ?_⟩, rfl, ?_, ?_⟩
            · simpa only [parameterChildSuffix, List.length_replicate] using matched
            · simp only [Pattern.eraseBinderMetadata, sourceHeight]
              omega
            · simpa only [parameterChildSuffix, List.length_replicate] using coherent.multiLambda
      · cases matched

/-! ## The walk accepts what fires -/

/-- **What the input walk at `fuel` accepts**: every typed left-side schema without rests, no taller than the fuel,
that matches a canonical object through `reading`, at an address whose depth is the binders above it. -/
def WalkAccepts (rule : RewriteRule) (spec : RuleBindingSpec) (scope : BinderScope)
    (equivalent : Pattern → Pattern → Bool) (reading : OccurrenceReading) (compile : InputCompiler language rule spec)
    (fuel : Nat) : Prop :=
  ∀ (locals : List TypeExpr) (depth : Nat) (path : List Nat) (source : Pattern) {Γ : List TypeExpr}
    {sort : TypeExpr} (target : Term (signatureOf language) Γ sort) (bindings : Bindings),
    depth = locals.length → CanonicalObject target → sourceHeight source.eraseBinderMetadata ≤ fuel →
    ScopedHasType language (captureContext scope (instanceContext rule)) locals source sort →
    restNames source = [] → DepthCoherent rule .left path depth source →
    bindings ∈ matchPatternReading equivalent reading path depth source (erase target) →
    (compile locals path source.eraseBinderMetadata sort).isSome = true

section Walk

variable {rule : RewriteRule} {spec : RuleBindingSpec} {scope : BinderScope}
  {equivalent : Pattern → Pattern → Bool} {reading : OccurrenceReading} {fuel : Nat}

/-- The arguments of a constructor are compiled where the walk accepts each of them. -/
theorem arguments_complete (compile : InputCompiler language rule spec)
    (children : WalkAccepts rule spec scope equivalent reading compile fuel) (locals : List TypeExpr)
    (depth : Nat) (atDepth : depth = locals.length) (path : List Nat) {Γ : List TypeExpr} :
    ∀ {parameters : List TermParam} {arity : List (List TypeExpr × TypeExpr)} (sources : List Pattern)
      (offset : Nat) (scopes : ParameterScopes parameters arity) (arguments : Args (signatureOf language) arity Γ)
      (bindings : Bindings),
      canonicalObjectArguments? arguments = true →
      sourceListHeight (Pattern.eraseBinderMetadataList sources) ≤ fuel →
      ScopedArgumentsHaveTypes language (captureContext scope (instanceContext rule)) locals sources parameters →
      restNamesList sources = [] → ArgumentsDepthCoherent rule .left path depth offset sources →
      bindings ∈ matchArgsReading equivalent reading path depth offset sources
        (eraseConstructorArguments scopes arguments) →
      (compileConstructorArguments? compile locals path offset parameters
        (Pattern.eraseBinderMetadataList sources)).isSome = true
  | _, _, [], _, _, _, _, _, _, typed, _, _, _ => by
      cases typed
      rfl
  | _, _, _ :: _, _, .nil, .nil, _, _, _, typed, _, _, _ => by
      cases typed
  | _, _, source :: sources, offset, @ParameterScopes.cons _ _ binders _ _ scope scopes, .cons head tail, bindings,
      canonical, height, typed, restless, coherent, matched => by
      cases typed with
      | cons representation expectedType argumentTyped rest =>
          have supported : canonicalObject? head = true ∧ canonicalObjectArguments? tail = true := by
            simpa only [canonicalObjectArguments?, Bool.and_eq_true] using canonical
          have headHeight : sourceHeight source.eraseBinderMetadata ≤ fuel := by
            simp only [Pattern.eraseBinderMetadataList, sourceListHeight] at height
            omega
          have tailHeight : sourceListHeight (Pattern.eraseBinderMetadataList sources) ≤ fuel := by
            simp only [Pattern.eraseBinderMetadataList, sourceListHeight] at height
            omega
          have restParts : restNames source = [] ∧ restNamesList sources = [] := by
            simpa only [restNamesList, List.append_eq_nil_iff] using restless
          simp only [eraseConstructorArguments, matchArgsReading, List.mem_flatMap, List.mem_filterMap] at matched
          obtain ⟨first, firstMatched, second, secondMatched, -⟩ := matched
          obtain ⟨body, bodyErase, bodyTyped, ⟨inner, innerMatched⟩, bodyRest, bodyHeight, bodyCoherent⟩ :=
            unwrap_argument scope representation expectedType argumentTyped coherent.head firstMatched
          have headOk := children (binders ++ locals) (depth + binders.length)
            (path ++ [offset] ++ parameterChildSuffix scope) body head inner
            (by rw [List.length_append]; omega) supported.1 (bodyHeight.trans headHeight) bodyTyped
            (bodyRest.trans restParts.1) bodyCoherent innerMatched
          have tailOk := arguments_complete compile children locals depth atDepth path sources (offset + 1) scopes
            tail second supported.2 tailHeight rest restParts.2 coherent.tail secondMatched
          obtain ⟨headCompiled, headIs⟩ := Option.isSome_iff_exists.mp headOk
          obtain ⟨tailCompiled, tailIs⟩ := Option.isSome_iff_exists.mp tailOk
          dsimp only [Pattern.eraseBinderMetadataList]
          rw [bodyErase]
          simp only [compileConstructorArguments?, parameterBody?_wrapped, Option.bind_eq_bind, Option.bind_some,
            parameterBodyOfScope, headIs, tailIs, Option.pure_def, Option.isSome_some]

/-- The elements of a vector are compiled where the walk accepts each of them. -/
theorem elements_complete (compile : InputCompiler language rule spec)
    (children : WalkAccepts rule spec scope equivalent reading compile fuel) (locals : List TypeExpr)
    (depth : Nat) (atDepth : depth = locals.length) (path : List Nat) {Γ : List TypeExpr} (elementSort : TypeExpr) :
    ∀ (sources : List Pattern) (offset count : Nat)
      (arguments : Args (signatureOf language) (List.replicate count ([], elementSort)) Γ) (bindings : Bindings),
      canonicalObjectArguments? arguments = true →
      sourceListHeight (Pattern.eraseBinderMetadataList sources) ≤ fuel →
      ScopedElementsHaveType language (captureContext scope (instanceContext rule)) locals sources elementSort →
      restNamesList sources = [] → ArgumentsDepthCoherent rule .left path depth offset sources →
      bindings ∈ matchArgsReading equivalent reading path depth offset sources (eraseArguments arguments) →
      (compileVectorElements? compile locals path offset elementSort
        (Pattern.eraseBinderMetadataList sources)).isSome = true := by
  intro sources
  induction sources with
  | nil =>
      intro offset count arguments bindings _ _ _ _ _ _
      rfl
  | cons source sources ih =>
      intro offset count arguments bindings canonical height typed restless coherent matched
      cases count with
      | zero =>
          cases arguments
          simp [eraseArguments, matchArgsReading] at matched
      | succ count =>
          cases arguments with
          | cons head tail =>
              cases typed with
              | cons sourceTyped restTyped =>
                  have supported : canonicalObject? head = true ∧ canonicalObjectArguments? tail = true := by
                    simpa only [canonicalObjectArguments?, Bool.and_eq_true] using canonical
                  have headHeight : sourceHeight source.eraseBinderMetadata ≤ fuel := by
                    simp only [Pattern.eraseBinderMetadataList, sourceListHeight] at height
                    omega
                  have tailHeight : sourceListHeight (Pattern.eraseBinderMetadataList sources) ≤ fuel := by
                    simp only [Pattern.eraseBinderMetadataList, sourceListHeight] at height
                    omega
                  have restParts : restNames source = [] ∧ restNamesList sources = [] := by
                    simpa only [restNamesList, List.append_eq_nil_iff] using restless
                  simp only [eraseArguments, matchArgsReading, List.mem_flatMap, List.mem_filterMap] at matched
                  obtain ⟨first, firstMatched, second, secondMatched, -⟩ := matched
                  have headOk := children locals depth (path ++ [offset]) source head first atDepth supported.1
                    headHeight sourceTyped restParts.1 coherent.head firstMatched
                  have tailOk := ih (offset + 1) count tail second supported.2 tailHeight restTyped restParts.2
                    coherent.tail secondMatched
                  obtain ⟨headCompiled, headIs⟩ := Option.isSome_iff_exists.mp headOk
                  obtain ⟨tailCompiled, tailIs⟩ := Option.isSome_iff_exists.mp tailOk
                  simp only [Pattern.eraseBinderMetadataList, compileVectorElements?, Option.bind_eq_bind, headIs,
                    Option.bind_some, tailIs, Option.pure_def, Option.isSome_some]

/-- **The input walk accepts what fires**: with every occurrence of the left side typed against the declaration, the
walk at every fuel accepts every typed schema without rests, no taller than the fuel, that matches a canonical
object through the declared reading. -/
theorem walk_complete (attached : rule.bindings = some spec) (admitted : admittedFor rule spec = true)
    (sortsDeclared : dependencySortsDeclared language spec = true)
    (occurrences : ∀ name path, occurrenceAt? rule.left path = some name → ∃ dependencies arguments,
      dependencies? spec name = some dependencies ∧ arguments? rule spec name .left path = some arguments ∧
        ArgumentsTyped (scope name) arguments dependencies) (fuel : Nat) :
    WalkAccepts rule spec scope equivalent (declaredReading rule spec)
      (compileSchemaWithFuel? language rule spec .left fuel) fuel := by
  induction fuel with
  | zero =>
      intro locals depth path source Γ sort target bindings atDepth canonical height
      exfalso
      have := sourceHeight_positive source.eraseBinderMetadata
      omega
  | succ fuel ih =>
      intro locals depth path source Γ sort target bindings atDepth canonical height typed restless coherent matched
      cases source with
      | bvar index =>
          obtain ⟨position, found⟩ :=
            Option.isSome_iff_exists.mp (boundPosition?_isSome (scoped_bvar_inv typed))
          rw [walk_succ]
          simp only [Pattern.eraseBinderMetadata, Assembly.step, inputAssembly]
          split
          · rename_i missing
            simp [found] at missing
          · rfl
      | fvar name =>
          obtain ⟨read, reads⟩ := read_of_mem_fvar matched
          obtain ⟨arguments, indices, supplied, spine⟩ := declaredReading_spine reads
          subst atDepth
          obtain ⟨input, inputIs⟩ := Option.isSome_iff_exists.mp
            (free_complete attached admitted sortsDeclared occurrences (scoped_fvar_inv typed) coherent.fvar
              supplied spine)
          rw [walk_succ]
          simp only [Pattern.eraseBinderMetadata, Assembly.step, inputAssembly, inputIs, Option.bind_eq_bind,
            Option.bind_some, Option.pure_def, Option.isSome_some]
      | apply label sources =>
          obtain ⟨declaration, member, ordinary, named, sortIs, argumentsTyped⟩ := scoped_apply_inv typed
          obtain ⟨terms, termShape, argumentsMatched⟩ := mem_match_apply matched
          obtain ⟨selected, -, arity, scopes, arguments, argumentsCanonical, termsIs⟩ :=
            canonical_apply canonical termShape
          have same := selected_declaration selected member named
          subst same
          subst sortIs
          subst termsIs
          have notBare : usesBareCollection? (language.terms.get selected.index) = false := by
            cases checked : usesBareCollection? (language.terms.get selected.index) with
            | false => rfl
            | true => exact absurd ((usesBareCollection?_eq_true_iff _).mp checked) ordinary
          obtain ⟨compiledArguments, foundArguments⟩ := Option.isSome_iff_exists.mp
            (arguments_complete (compileSchemaWithFuel? language rule spec .left fuel) ih locals depth atDepth path
              sources 0 scopes arguments bindings argumentsCanonical
              (by simp only [Pattern.eraseBinderMetadata, sourceHeight] at height; omega) argumentsTyped
              (by simpa only [restNames] using restless) coherent.constructorArguments argumentsMatched)
          rw [walk_succ]
          simp only [Pattern.eraseBinderMetadata, Assembly.step, inputAssembly, Option.bind_eq_bind,
            selectConstructor?_complete selected, Option.bind_some, notBare, foundArguments, dite_true,
            Option.pure_def, Option.isSome_some]
      | lambda label body =>
          obtain ⟨domain, codomain, sortIs, bodyTyped⟩ := scoped_lambda_inv typed
          subst sortIs
          obtain ⟨label', value, termShape, bodyMatched⟩ := mem_match_lambda matched
          obtain ⟨domain', codomain', targetSort, bodyTarget, bodyCanonical, bodyErase⟩ :=
            canonical_lambda canonical termShape
          obtain ⟨rfl, rfl⟩ := TypeExpr.arrow.inj targetSort
          subst bodyErase
          obtain ⟨compiledBody, bodyIs⟩ := Option.isSome_iff_exists.mp
            (ih (domain :: locals) (depth + 1) (path ++ [0]) body bodyTarget bindings (by simp [atDepth])
              bodyCanonical (by simp only [Pattern.eraseBinderMetadata, sourceHeight] at height; omega) bodyTyped
              (by simpa only [restNames] using restless) coherent.lambda bodyMatched)
          rw [walk_succ]
          simp only [Pattern.eraseBinderMetadata, Assembly.step, bodyIs, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def, Option.isSome_some]
      | multiLambda arity labels body =>
          obtain ⟨domain, codomain, sortIs, bodyTyped⟩ := scoped_multiLambda_inv typed
          subst sortIs
          obtain ⟨labels', value, termShape, bodyMatched⟩ := mem_match_multiLambda matched
          obtain ⟨domain', codomain', targetSort, bodyTarget, bodyCanonical, bodyErase⟩ :=
            canonical_multiLambda canonical termShape
          obtain ⟨domainIs, rfl⟩ := TypeExpr.arrow.inj targetSort
          obtain rfl := TypeExpr.multiBinder.inj domainIs
          subst bodyErase
          obtain ⟨compiledBody, bodyIs⟩ := Option.isSome_iff_exists.mp
            (ih (List.replicate arity domain ++ locals) (depth + arity) (path ++ [0]) body bodyTarget bindings
              (by rw [List.length_append, List.length_replicate]; omega) bodyCanonical
              (by simp only [Pattern.eraseBinderMetadata, sourceHeight] at height; omega) bodyTyped
              (by simpa only [restNames] using restless) coherent.multiLambda bodyMatched)
          rw [walk_succ]
          simp only [Pattern.eraseBinderMetadata, Assembly.step, bodyIs, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def, Option.isSome_some]
      | subst body replacement =>
          obtain ⟨first, second, termShape⟩ := subst_of_mem_match matched
          exact (canonical_not_subst canonical first second termShape).elim
      | collection kind elements rest =>
          cases rest with
          | some name => simp [restNames] at restless
          | none =>
              have elementsRestless : restNamesList elements = [] := by
                simpa only [restNames, Option.toList_none, List.append_nil] using restless
              have elementsHeight : sourceListHeight (Pattern.eraseBinderMetadataList elements) ≤ fuel := by
                simp only [Pattern.eraseBinderMetadata, sourceHeight] at height
                omega
              obtain ⟨values, targetRest, termShape, elementsMatchedIf⟩ := mem_match_collection matched
              obtain ⟨kindVec, -, targetForm⟩ := canonical_collection canonical termShape
              subst kindVec
              have elementsMatched := elementsMatchedIf rfl
              rcases scoped_collection_inv typed with ⟨elementType, sortIs, elementsTyped⟩ |
                  ⟨declaration, member, parameterName, elementType, shape, sortIs, elementsTyped⟩
              · rcases targetForm with ⟨elementSort, count, arguments, targetSort, argumentsCanonical, valuesIs⟩ |
                    ⟨category, selected, count, arguments, targetSort, argumentsCanonical, valuesIs⟩
                · obtain ⟨-, elementSortIs⟩ := TypeExpr.collection.inj (sortIs.symm.trans targetSort)
                  subst elementSortIs
                  subst sortIs
                  subst valuesIs
                  obtain ⟨compiledElements, foundElements⟩ := Option.isSome_iff_exists.mp
                    (elements_complete (compileSchemaWithFuel? language rule spec .left fuel) ih locals depth
                      atDepth path elementType elements 0 count arguments bindings argumentsCanonical elementsHeight
                      elementsTyped elementsRestless coherent.collectionArguments elementsMatched)
                  rw [walk_succ]
                  simp only [Pattern.eraseBinderMetadata, Assembly.step, inputAssembly, Option.bind_eq_bind,
                    foundElements, Option.bind_some, Option.pure_def, Option.isSome_some]
                · cases sortIs.symm.trans targetSort
              · rcases targetForm with ⟨elementSort, count, arguments, targetSort, argumentsCanonical, valuesIs⟩ |
                    ⟨category, selected, count, arguments, targetSort, argumentsCanonical, valuesIs⟩
                · cases sortIs.symm.trans targetSort
                · obtain ⟨-, elementSortIs⟩ := selected_vector_declaration selected member
                    (TypeExpr.base.inj (sortIs.symm.trans targetSort)) shape
                  rw [← elementSortIs] at elementsTyped
                  subst targetSort
                  subst valuesIs
                  obtain ⟨compiledElements, foundElements⟩ := Option.isSome_iff_exists.mp
                    (elements_complete (compileSchemaWithFuel? language rule spec .left fuel) ih locals depth
                      atDepth path selected.elementSort elements 0 count arguments bindings argumentsCanonical
                      elementsHeight elementsTyped elementsRestless coherent.collectionArguments elementsMatched)
                  rw [walk_succ]
                  simp only [Pattern.eraseBinderMetadata, Assembly.step, inputAssembly, Option.bind_eq_bind,
                    SelectedVectorConstructor.selected selected, foundElements, Option.bind_some, Option.pure_def,
                    Option.isSome_some]

end Walk

/-! ## The walk reads object patterns -/

theorem wrap_isObjectPattern {parameter : TermParam} {binders : List TypeExpr} {sort : TypeExpr}
    (scope : ParameterScope parameter binders sort) (body : Pattern) :
    isObjectPattern (scope.wrap body) = isObjectPattern body := by
  cases scope <;> rfl

section Object

variable {rule : RewriteRule} {spec : RuleBindingSpec}

theorem constructorArguments_object (compile : InputCompiler language rule spec)
    (children : ∀ locals path source sort (compiled : CompiledSchema language rule spec locals source sort),
      compile locals path source sort = some compiled → isObjectPattern source = true)
    (locals : List TypeExpr) (path : List Nat) :
    ∀ (sources : List Pattern) (offset : Nat) (parameters : List TermParam)
      (arguments : CompiledConstructorArguments language rule spec locals parameters sources),
      compileConstructorArguments? compile locals path offset parameters sources = some arguments →
      isObjectPatternList sources = true := by
  intro sources
  induction sources with
  | nil => intro _ _ _ _; rfl
  | cons source sources ih =>
      intro offset parameters arguments found
      cases parameters with
      | nil => simp [compileConstructorArguments?] at found
      | cons parameter parameters =>
          simp only [compileConstructorArguments?, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
          obtain ⟨body, -, head, headFound, tail, tailFound, -⟩ := found
          have object : isObjectPattern source = true := by
            rw [← body.source_readback, wrap_isObjectPattern]
            exact children _ _ _ _ head headFound
          simp only [isObjectPatternList, object, ih (offset + 1) parameters tail tailFound, Bool.and_self]

theorem vectorElements_object (compile : InputCompiler language rule spec)
    (children : ∀ locals path source sort (compiled : CompiledSchema language rule spec locals source sort),
      compile locals path source sort = some compiled → isObjectPattern source = true)
    (locals : List TypeExpr) (path : List Nat) (elementSort : TypeExpr) :
    ∀ (sources : List Pattern) (offset : Nat)
      (elements : CompiledVectorElements language rule spec locals sources elementSort),
      compileVectorElements? compile locals path offset elementSort sources = some elements →
      isObjectPatternList sources = true := by
  intro sources
  induction sources with
  | nil => intro _ _ _; rfl
  | cons source sources ih =>
      intro offset elements found
      simp only [compileVectorElements?, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
      obtain ⟨head, headFound, tail, tailFound, -⟩ := found
      simp only [isObjectPatternList, children _ _ _ _ head headFound, ih (offset + 1) tail tailFound,
        Bool.and_self]

/-- **The input walk reads object patterns**: a compiled schema has no substitution and no rest. -/
theorem compiled_source_object (site : RulePatternSite) (fuel : Nat) :
    ∀ locals path source sort (compiled : CompiledSchema language rule spec locals source sort),
      compileSchemaWithFuel? language rule spec site fuel locals path source sort = some compiled →
      isObjectPattern source = true := by
  refine InputAssemblyInvariant.walk (observe := fun _ _ source _ _ => isObjectPattern source = true) ?_ fuel
  exact {
    bound := fun _ _ _ _ _ _ => rfl
    free := fun _ _ _ _ _ => rfl
    constructor := fun compile children locals path _ sources _ _ arguments found =>
      constructorArguments_object compile children locals path sources 0 _ arguments found
    abstraction := fun _ _ _ _ _ _ object => object
    multiAbstraction := fun _ _ _ _ _ _ _ object => object
    vector := fun compile children locals path sources elementSort elements found =>
      vectorElements_object compile children locals path elementSort sources 0 elements found
    namedVector := fun compile children locals path sources _ selected elements found =>
      vectorElements_object compile children locals path selected.elementSort sources 0 elements found }

end Object

/-! ## The left side's elaboration at a firing -/

/-- **A rule that fires elaborates its left side.** A rule typed against its binding declaration, whose left side has
no collection rest, that fires on a canonical object through its reference match, has an elaborated left side at the
type of the object. -/
theorem left_elaborates_of_firing {n : Fin language.rewrites.length} {spec : RuleBindingSpec}
    {scope : BinderScope} {ty : TypeExpr} (attached : (language.rewrites.get n).bindings = some spec)
    (admitted : admittedFor (language.rewrites.get n) spec = true)
    (sortsDeclared : dependencySortsDeclared language spec = true)
    (typed : DeclaredTyping language (language.rewrites.get n) spec scope ty)
    (restless : restNames (language.rewrites.get n).left = []) {Γ : List TypeExpr}
    {s : Term (signatureOf language) Γ ty} (canonical : CanonicalObject s)
    (fires : matchRule (language.rewrites.get n) (erase s) ≠ []) :
    (elaborateAuthoredSchema? language n .left ty).isSome = true := by
  obtain ⟨bindings, matched⟩ := List.exists_mem_of_ne_nil _ fires
  unfold matchRule at matched
  rw [ruleReading_of_declared attached] at matched
  have accepted := walk_complete attached admitted sortsDeclared typed.occurrences
    (sourceHeight (language.rewrites.get n).left.eraseBinderMetadata) [] 0 [] (language.rewrites.get n).left s
    bindings rfl canonical (le_refl _) typed.left restless (depthCoherent_left _) matched
  obtain ⟨compiled, compiledFound⟩ := Option.isSome_iff_exists.mp accepted
  have object := compiled_source_object .left _ [] [] _ _ compiled compiledFound
  have checked : checkHasType language (FreeTypeContext.ofList (language.rewrites.get n).typeContext) []
      (language.rewrites.get n).left.eraseBinderMetadata ty = true :=
    checkHasType_complete_of_object
      ((typed.left.forget fun bound name type lookup =>
        instanceContext_sound (captureContext_sound bound name type lookup)).forget.eraseBinderMetadata) object
  simp only [elaborateAuthoredSchema?, attached, admitted, sortsDeclared, checked, compiledFound,
    Option.bind_eq_bind, Option.bind_some, sitePattern?, dite_true, Option.pure_def, Option.isSome_some]

/-! ## Controls -/

namespace Controls

open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck (declaredTyping_of_check)

/-- The sort of the terms. -/
def termSort : TypeExpr := .base "T"

/-- The sort of the variable `Box` binds. -/
def binderSort : TypeExpr := .base "U"

/-- Vectors of terms. -/
def vectorSort : TypeExpr := .collection .vec termSort

/-- `Box(^x. body)` binds a variable of sort `U` over a term. -/
def boxDeclaration : GrammarRule :=
  { label := "Box", category := "T", params := [.abstraction "body" (.arrow binderSort termSort)],
    syntaxPattern := [.terminal "box", .nonTerminal "body"] }

/-- `Zero` is a closed term. -/
def zeroDeclaration : GrammarRule :=
  { label := "Zero", category := "T", params := [], syntaxPattern := [.terminal "zero"] }

/-- `X` depends on the variable `Box` binds. -/
def boxSpec : RuleBindingSpec :=
  { dependencies := [("X", [binderSort])], occurrences := [⟨"X", .left, [0, 0], [.bvar 0]⟩] }

/-- `Box(^x. X[x]) ~> Zero` -/
def boxRule : RewriteRule :=
  { name := "unbox", typeContext := [("X", termSort)], premises := [],
    left := .apply "Box" [.lambda none (.fvar "X")], right := .apply "Zero" [], bindings := some boxSpec }

/-- `R` depends on no binder. -/
def restSpec : RuleBindingSpec := { dependencies := [("R", [])] }

/-- `[...R] ~> R`: the left side is a vector given by its rest. -/
def restRule : RewriteRule :=
  { name := "unpack", typeContext := [("R", vectorSort)], premises := [],
    left := .collection .vec [] (some "R"), right := .fvar "R", bindings := some restSpec }

def controlLanguage : LanguageDef.Source :=
  LanguageDef.Source.ofRows "left-elaboration-controls" ["T", "U"] [boxDeclaration, zeroDeclaration] [] [boxRule, restRule]

def boxIndex : Fin controlLanguage.rewrites.length := ⟨0, by decide⟩

def restIndex : Fin controlLanguage.rewrites.length := ⟨1, by decide⟩

/-- `X` is captured under the variable `Box` binds; `R` under no binder. -/
def controlScope : BinderScope := fun name => if name = "X" then [binderSort] else []

def zeroOperator : Operator controlLanguage termSort :=
  .constructor zeroDeclaration (by decide +kernel) (by simp [UsesBareCollection, zeroDeclaration]) .nil

def boxOperator : Operator controlLanguage termSort :=
  .constructor boxDeclaration (by decide +kernel) (by simp [UsesBareCollection, boxDeclaration])
    (.cons (.abstraction none "body" binderSort termSort) .nil)

def vectorOperator : Operator controlLanguage vectorSort := .collection .vec termSort 1

def zeroTerm {locals : List TypeExpr} : Term (signatureOf controlLanguage) locals termSort :=
  .op zeroOperator .nil

/-- `Box(^x. Zero)` -/
def boxTarget : Term (signatureOf controlLanguage) [] termSort :=
  .op boxOperator (.cons zeroTerm .nil)

/-- `[Zero]` -/
def vectorTarget : Term (signatureOf controlLanguage) [] vectorSort :=
  .op vectorOperator (.cons zeroTerm .nil)

theorem boxTarget_canonical : CanonicalObject boxTarget := by decide +kernel

theorem vectorTarget_canonical : CanonicalObject vectorTarget := by decide +kernel

/-- `Box(^x. X[x])` fires on `Box(^x. Zero)`. -/
theorem box_fires : matchRule (controlLanguage.rewrites.get boxIndex) (erase boxTarget) ≠ [] := by
  decide +kernel

theorem box_typed :
    DeclaredTyping controlLanguage (controlLanguage.rewrites.get boxIndex) boxSpec controlScope termSort :=
  declaredTyping_of_check (by decide +kernel)

/-- **Positive control**: the left side of `Box(^x. X[x]) ~> Zero` elaborates, as it fires on `Box(^x. Zero)`. -/
theorem box_left_elaborates : (elaborateAuthoredSchema? controlLanguage boxIndex .left termSort).isSome = true :=
  left_elaborates_of_firing (spec := boxSpec) (scope := controlScope) rfl (by decide +kernel) (by decide +kernel)
    box_typed (by decide +kernel) boxTarget_canonical box_fires

/-- `[...R]` fires on `[Zero]`. -/
theorem rest_fires : matchRule (controlLanguage.rewrites.get restIndex) (erase vectorTarget) ≠ [] := by
  decide +kernel

theorem rest_typed :
    DeclaredTyping controlLanguage (controlLanguage.rewrites.get restIndex) restSpec controlScope vectorSort :=
  declaredTyping_of_check (by decide +kernel)

/-- **Negative control: a rest is not elaborated.** The rule `[...R] ~> R` meets every hypothesis of
`left_elaborates_of_firing` but the absence of rests, firing on `[Zero]`, and its left side has no elaboration. -/
theorem rest_needed :
    (controlLanguage.rewrites.get restIndex).bindings = some restSpec ∧
      admittedFor (controlLanguage.rewrites.get restIndex) restSpec = true ∧
      dependencySortsDeclared controlLanguage restSpec = true ∧
      DeclaredTyping controlLanguage (controlLanguage.rewrites.get restIndex) restSpec controlScope vectorSort ∧
      CanonicalObject vectorTarget ∧ matchRule (controlLanguage.rewrites.get restIndex) (erase vectorTarget) ≠ [] ∧
      restNames (controlLanguage.rewrites.get restIndex).left = ["R"] ∧
      (elaborateAuthoredSchema? controlLanguage restIndex .left vectorSort).isSome = false :=
  ⟨rfl, by decide +kernel, by decide +kernel, rest_typed, vectorTarget_canonical, rest_fires, by decide +kernel,
    by decide +kernel⟩

end Controls

#print axioms left_elaborates_of_firing
#print axioms walk_complete
#print axioms compiled_source_object
#print axioms Controls.box_left_elaborates
#print axioms Controls.rest_needed

end Mettapedia.GSLT.Compilation.Correctness.LeftElaborationAtFiring
