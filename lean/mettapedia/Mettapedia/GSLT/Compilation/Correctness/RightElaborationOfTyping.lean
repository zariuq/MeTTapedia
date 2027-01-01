module

public import Mettapedia.GSLT.Compilation.Correctness.LeftElaborationAtFiring

/-!
# The produced side's elaboration under its declared typing

The output elaborator (`elaborateAuthoredOutput?`) compiles the produced side of a rule through the output walk of
the source compiler (`outputAssembly`). It succeeds wherever the side is typed against the rule's binding declaration
(`DeclaredHasType`), is an object pattern of canonical binder metadata whose collections are vectors, and the
language selects each of its declarations: its labels are distinct and each category has at most one vector carrier
(`right_elaborates_of_typing`).

The walk follows the typing down the side (`walk_complete`):

* a bound variable is a position of its sort in the binders above it;
* at a metavariable occurrence the declaration types the arguments as bound variables of the dependency sorts, which
  the ground walk reads (`groundOutputArguments?_isSome`), so the occurrence elaborates (`free_complete`);
* a constructor is the declaration its label selects, and each argument is unwrapped from the representation binders
  of its parameter (`unwrap_argument`);
* binders follow the typing, and a vector is read at its element type, or as the bare collection of the vector
  carrier its category selects;
* the declared typing has no substitution.

The side's typing then passes the check the elaborator runs, since the source type checker is complete on object
patterns.

`Controls` gives a rule whose produced side elaborates, and, for each of the conditions on collections and on
selection, a rule meeting every other hypothesis whose produced side has no elaboration: a bag, a rest, a repeated
label, two vector carriers of one category.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RightElaborationOfTyping

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping (DeclaredHasType DeclaredArgumentsHaveTypes
  DeclaredElementsHaveType DeclaredTyping ArgumentsTyped)
open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck (scoped_of_declared sortContext_sound)
open Mettapedia.OSLF.MeTTaIL.GeneralPremise.SchemaTyping (checkSchemaType_complete_of_object declaredDomains)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification
open Mettapedia.GSLT.Compilation.Correctness.LeftElaborationAtFiring (boundPosition?_isSome)

variable {language : LanguageDef.Source}

/-! ## Patterns whose collections are vectors -/

mutual
/-- **Every collection of a pattern is a vector**: no bag or set occurs in it. -/
def bagFree : Pattern → Bool
  | .bvar _ => true
  | .fvar _ => true
  | .apply _ arguments => bagFreeList arguments
  | .lambda _ body => bagFree body
  | .multiLambda _ _ body => bagFree body
  | .subst body replacement => bagFree body && bagFree replacement
  | .collection .vec elements _ => bagFreeList elements
  | .collection .hashBag _ _ => false
  | .collection .hashSet _ _ => false

/-- Every collection of every pattern of a list is a vector. -/
def bagFreeList : List Pattern → Bool
  | [] => true
  | pattern :: patterns => bagFree pattern && bagFreeList patterns
end

/-! ## Selecting declarations -/

/-- A filter of the indices that holds at exactly one index is that index. -/
theorem filter_finRange_eq_singleton {count : Nat} {holds : Fin count → Bool} {index : Fin count}
    (atIndex : holds index = true) (only : ∀ other, holds other = true → other = index) :
    (List.finRange count).filter holds = [index] := by
  have same : (List.finRange count).filter holds = (List.finRange count).filter (· == index) := by
    apply List.filter_congr
    intro other _
    by_cases equal : other = index
    · subst equal
      simp [atIndex]
    · have refused : holds other = false := by
        cases checked : holds other with
        | false => rfl
        | true => exact absurd (only other checked) equal
      simp [refused, equal]
  rw [same, List.filter_beq, List.count_eq_one_of_mem (List.nodup_finRange count) (List.mem_finRange index)]
  rfl

/-- **Distinct labels select every declaration by its label.** -/
theorem candidates_of_labels (labels : (language.terms.map (·.label)).Nodup) (index : Fin language.terms.length) :
    constructorCandidates language (language.terms.get index).label = [index] := by
  unfold constructorCandidates
  apply filter_finRange_eq_singleton
  · exact beq_self_eq_true _
  · intro other named
    have sameLabel : (language.terms.get other).label = (language.terms.get index).label := beq_iff_eq.mp named
    apply Fin.ext
    apply (List.Nodup.getElem_inj_iff labels (i := other.val) (j := index.val) (hi := by simp)
      (hj := by simp)).mp
    simpa only [List.getElem_map, List.get_eq_getElem] using sameLabel

/-- **A category with at most one vector carrier selects the carrier.** -/
theorem vectorCandidates_of_carriers
    (carriers : ∀ declaration ∈ language.terms,
      (vectorConstructorCandidates language declaration.category).length ≤ 1)
    (index : Fin language.terms.length) {parameterName : String} {elementType : TypeExpr}
    (shape : (language.terms.get index).bareParams = [.simple parameterName (.collection .vec elementType)]) :
    vectorConstructorCandidates language (language.terms.get index).category = [index] := by
  have candidate : index ∈ vectorConstructorCandidates language (language.terms.get index).category := by
    simp only [vectorConstructorCandidates, List.mem_filter, List.mem_finRange, true_and]
    exact Option.isSome_iff_exists.mpr ⟨elementType,
      (bareCollectionElementType?_eq_some_iff _ _ _ _).mpr ⟨rfl, parameterName, shape⟩⟩
  have short := carriers _ (List.get_mem language.terms index)
  generalize vectorConstructorCandidates language (language.terms.get index).category = candidates at candidate short
  rcases candidates with _ | ⟨first, _ | ⟨second, rest⟩⟩
  · cases candidate
  · rw [List.mem_singleton.mp candidate]
  · simp at short

/-! ## Elaborating the arguments of an occurrence -/

/-- A bound variable of a sort reads as an object term of that sort. -/
theorem groundOutputTerm?_bvar {rule : RewriteRule} {spec : RuleBindingSpec} {site : RulePatternSite}
    {locals : List TypeExpr} {index : Nat} {sort : TypeExpr} (lookup : locals[index]? = some sort) :
    (groundOutputTerm? language rule spec site locals (.bvar index) sort).isSome = true := by
  obtain ⟨position, found⟩ := Option.isSome_iff_exists.mp (boundPosition?_isSome lookup)
  simp only [groundOutputTerm?, sourceHeight, Assembly.walk, Assembly.step, groundOutputAssembly]
  split
  · rename_i missing
    simp [found] at missing
  · simp [OutputSchema.bound, projectObject?]

/-- **Arguments typed against the dependencies read as object terms**: each is a bound variable of its dependency's
sort. -/
theorem groundOutputArguments?_isSome {rule : RewriteRule} {spec : RuleBindingSpec} {site : RulePatternSite}
    {locals : List TypeExpr} {arguments : List Pattern} {dependencies : List TypeExpr}
    (typed : ArgumentsTyped locals arguments dependencies) :
    (groundOutputArguments? language rule spec site locals arguments dependencies).isSome = true := by
  induction typed with
  | nil => rfl
  | cons head _ tail =>
      obtain ⟨index, rfl, lookup⟩ := head
      obtain ⟨term, termIs⟩ := Option.isSome_iff_exists.mp
        (groundOutputTerm?_bvar (language := language) (rule := rule) (spec := spec) (site := site) lookup)
      obtain ⟨rest, restIs⟩ := Option.isSome_iff_exists.mp tail
      simp only [groundOutputArguments?, termIs, restIs, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.isSome_some]

/-- **A typed metavariable occurrence of an output site elaborates**: the declaration types its arguments as
bound variables of the dependency sorts. -/
theorem free_complete {rule : RewriteRule} {spec : RuleBindingSpec} (attached : rule.bindings = some spec)
    (admitted : admittedFor rule spec = true) (sortsDeclared : dependencySortsDeclared language spec = true)
    {site : RulePatternSite} {locals : List TypeExpr} {path : List Nat} {name : String} {sort : TypeExpr}
    {dependencies : List TypeExpr} {arguments : List Pattern}
    (declaredSort : FreeTypeContext.ofList (instanceContext rule) name = some sort)
    (declaredDependencies : dependencies? spec name = some dependencies)
    (supplied : arguments? rule spec name site path = some arguments)
    (typedArguments : ArgumentsTyped locals arguments dependencies) :
    (elaborateOutputOccurrence? language rule spec locals site path name sort).isSome = true := by
  obtain ⟨index, entry⟩ := List.get_of_mem (mem_of_ofList_eq_some (instanceContext_sound declaredSort))
  have arities : ((metaArities (language := language) rule spec).get (metaIndex rule spec index)).1 =
      dependencies := by
    rw [metaArities_get, entry]
    simp only [declaredDependencies, Option.getD_some]
  have named : (rule.typeContext.get index).1 = name := congrArg Prod.fst entry
  have sorted : (rule.typeContext.get index).2 = sort := congrArg Prod.snd entry
  have declared : dependencies? spec name =
      some ((metaArities (language := language) rule spec).get (metaIndex rule spec index)).1 := by
    rw [arities]
    exact declaredDependencies
  rw [← arities] at typedArguments
  obtain ⟨ground, groundIs⟩ := Option.isSome_iff_exists.mp
    (groundOutputArguments?_isSome (language := language) (rule := rule) (spec := spec) (site := site)
      typedArguments)
  have candidate : (outputOccurrenceCandidate? language rule spec locals site path name sort index).isSome =
      true := by
    unfold outputOccurrenceCandidate?
    simp only [dite_eq_left named, dite_eq_left sorted, dite_eq_left declared]
    split
    · rename_i missing
      rw [supplied] at missing
      cases missing
    · rename_i patterns found
      rw [supplied] at found
      cases found
      split
      · rename_i missing
        rw [groundIs] at missing
        cases missing
      · rfl
  have gate : (decide (rule.bindings = some spec) && admittedFor rule spec &&
      dependencySortsDeclared language spec) = true := by
    simp [attached, admitted, sortsDeclared]
  rw [elaborateOutputOccurrence?, ite_eq_left gate]
  exact List.findSome?_isSome_iff.mpr ⟨index, List.mem_finRange index, candidate⟩

/-! ## Unwrapping a constructor argument -/

/-- **A typed constructor argument unwraps to a typed body**: the representation binders of its parameter are read
off the argument, and the body is typed below them, at the address after the binders. -/
theorem unwrap_argument {rule : RewriteRule} {spec : RuleBindingSpec} {childPath : List Nat}
    {locals : List TypeExpr} {parameter : TermParam} {source : Pattern} {expected : TypeExpr}
    (representation : MatchesParameterRepresentation parameter source)
    (expectedType : parameterType? parameter = some expected)
    (typed : DeclaredHasType language rule spec childPath locals source expected)
    (canonical : source.hasCanonicalBinderMetadata = true) :
    ∃ body : ParameterBody parameter source, parameterBody? parameter source = some body ∧
      DeclaredHasType language rule spec (childPath ++ body.pathSuffix) (body.binders ++ locals) body.body
        body.sort ∧
      sourceHeight body.body ≤ sourceHeight source ∧ body.body.hasCanonicalBinderMetadata = true ∧
      isObjectPattern body.body = isObjectPattern source ∧ bagFree body.body = bagFree source := by
  cases parameter with
  | simple name type =>
      simp only [parameterType?, Option.some.injEq] at expectedType
      subst expectedType
      refine ⟨_, rfl, ?_, le_refl _, canonical, rfl, rfl⟩
      simpa only [List.append_nil, List.nil_append] using typed
  | abstractionNamed binder name type =>
      cases source with
      | lambda label body =>
          simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true, Option.isNone_iff_eq_none] at canonical
          obtain ⟨rfl, bodyCanonical⟩ := canonical
          have height : sourceHeight body ≤ sourceHeight (.lambda none body) := by
            simp only [sourceHeight]
            omega
          cases type with
          | arrow domain codomain =>
              simp only [parameterType?, Option.some.injEq] at expectedType
              subst expectedType
              cases typed with
              | lambda bodyTyped => exact ⟨_, rfl, bodyTyped, height, bodyCanonical, rfl, rfl⟩
          | base sort =>
              simp only [parameterType?, Option.some.injEq] at expectedType
              subst expectedType
              cases typed with
              | lambda bodyTyped => exact ⟨_, rfl, bodyTyped, height, bodyCanonical, rfl, rfl⟩
          | multiBinder _ => simp [parameterType?] at expectedType
          | collection _ _ => simp [parameterType?] at expectedType
      | _ => simp [MatchesParameterRepresentation] at representation
  | multiAbstractionNamed binders name type =>
      cases source with
      | multiLambda count labels body =>
          simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true, List.isEmpty_iff] at canonical
          obtain ⟨rfl, bodyCanonical⟩ := canonical
          have height : sourceHeight body ≤ sourceHeight (.multiLambda count [] body) := by
            simp only [sourceHeight]
            omega
          cases type with
          | arrow domainType codomain =>
              cases domainType with
              | multiBinder domain =>
                  simp only [parameterType?, Option.some.injEq] at expectedType
                  subst expectedType
                  cases typed with
                  | multiLambda bodyTyped => exact ⟨_, rfl, bodyTyped, height, bodyCanonical, rfl, rfl⟩
              | _ => simp [parameterType?] at expectedType
          | base sort =>
              simp only [parameterType?, Option.some.injEq] at expectedType
              subst expectedType
              cases typed with
              | multiLambda bodyTyped => exact ⟨_, rfl, bodyTyped, height, bodyCanonical, rfl, rfl⟩
          | _ => simp [parameterType?] at expectedType
      | _ => simp [MatchesParameterRepresentation] at representation

/-! ## The walk accepts what is typed -/

/-- **What the output walk at `fuel` accepts**: every source typed against the declaration that is an object pattern
of canonical binder metadata, whose collections are vectors, no taller than the fuel. -/
def OutputWalkAccepts (rule : RewriteRule) (spec : RuleBindingSpec)
    (compile : (locals : List TypeExpr) → (path : List Nat) → (source : Pattern) → (sort : TypeExpr) →
      Option (OutputSchema language rule spec locals source sort)) (fuel : Nat) : Prop :=
  ∀ (locals : List TypeExpr) (path : List Nat) (source : Pattern) (sort : TypeExpr),
    sourceHeight source ≤ fuel → source.hasCanonicalBinderMetadata = true → isObjectPattern source = true →
      bagFree source = true → DeclaredHasType language rule spec path locals source sort →
        (compile locals path source sort).isSome = true

section Walk

variable {rule : RewriteRule} {spec : RuleBindingSpec} {fuel : Nat}

/-- The arguments of a constructor are compiled where the walk accepts each of their bodies. -/
theorem arguments_complete
    (compile : (locals : List TypeExpr) → (path : List Nat) → (source : Pattern) → (sort : TypeExpr) →
      Option (OutputSchema language rule spec locals source sort))
    (children : OutputWalkAccepts rule spec compile fuel) (locals : List TypeExpr) (path : List Nat)
    (sources : List Pattern) :
    ∀ {parameters : List TermParam} (offset : Nat),
      sourceListHeight sources ≤ fuel → Pattern.hasCanonicalBinderMetadataList sources = true →
        isObjectPatternList sources = true → bagFreeList sources = true →
          DeclaredArgumentsHaveTypes language rule spec path locals offset sources parameters →
            (outputConstructorArguments? compile locals path offset parameters sources).isSome = true := by
  induction sources with
  | nil =>
      intro parameters offset _ _ _ _ typed
      cases typed
      rfl
  | cons source sources ih =>
      intro parameters offset height canonical object bags typed
      cases typed with
      | cons representation expectedType argumentTyped rest =>
          simp only [sourceListHeight] at height
          simp only [Pattern.hasCanonicalBinderMetadataList, Bool.and_eq_true] at canonical
          simp only [isObjectPatternList, Bool.and_eq_true] at object
          simp only [bagFreeList, Bool.and_eq_true] at bags
          obtain ⟨body, bodyFound, bodyTyped, bodyHeight, bodyCanonical, bodyObject, bodyBags⟩ :=
            unwrap_argument representation expectedType argumentTyped canonical.1
          obtain ⟨head, headIs⟩ := Option.isSome_iff_exists.mp
            (children _ _ _ _ (by omega) bodyCanonical (bodyObject.trans object.1) (bodyBags.trans bags.1)
              bodyTyped)
          obtain ⟨tail, tailIs⟩ := Option.isSome_iff_exists.mp
            (ih (offset + 1) (by omega) canonical.2 object.2 bags.2 rest)
          simp only [outputConstructorArguments?, bodyFound, headIs, tailIs, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def, Option.isSome_some]

/-- The elements of a vector are compiled where the walk accepts each of them. -/
theorem elements_complete
    (compile : (locals : List TypeExpr) → (path : List Nat) → (source : Pattern) → (sort : TypeExpr) →
      Option (OutputSchema language rule spec locals source sort))
    (children : OutputWalkAccepts rule spec compile fuel) (locals : List TypeExpr) (path : List Nat)
    (elementSort : TypeExpr) (sources : List Pattern) :
    ∀ (offset : Nat),
      sourceListHeight sources ≤ fuel → Pattern.hasCanonicalBinderMetadataList sources = true →
        isObjectPatternList sources = true → bagFreeList sources = true →
          DeclaredElementsHaveType language rule spec path locals offset sources elementSort →
            (outputVectorElements? compile locals path offset elementSort sources).isSome = true := by
  induction sources with
  | nil =>
      intro _ _ _ _ _ _
      rfl
  | cons source sources ih =>
      intro offset height canonical object bags typed
      cases typed with
      | cons headTyped tailTyped =>
          simp only [sourceListHeight] at height
          simp only [Pattern.hasCanonicalBinderMetadataList, Bool.and_eq_true] at canonical
          simp only [isObjectPatternList, Bool.and_eq_true] at object
          simp only [bagFreeList, Bool.and_eq_true] at bags
          obtain ⟨head, headIs⟩ := Option.isSome_iff_exists.mp
            (children _ _ _ _ (by omega) canonical.1 object.1 bags.1 headTyped)
          obtain ⟨tail, tailIs⟩ := Option.isSome_iff_exists.mp
            (ih (offset + 1) (by omega) canonical.2 object.2 bags.2 tailTyped)
          simp only [outputVectorElements?, headIs, tailIs, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.isSome_some]

/-- **The output walk accepts what is typed**: with distinct labels and at most one vector carrier per category,
the walk at every fuel accepts every source typed against the declaration that is an object pattern of canonical
binder metadata, whose collections are vectors, no taller than the fuel. -/
theorem walk_complete (attached : rule.bindings = some spec) (admitted : admittedFor rule spec = true)
    (sortsDeclared : dependencySortsDeclared language spec = true) (labels : (language.terms.map (·.label)).Nodup)
    (carriers : ∀ declaration ∈ language.terms,
      (vectorConstructorCandidates language declaration.category).length ≤ 1) (fuel : Nat) :
    OutputWalkAccepts rule spec ((outputAssembly language rule spec .right).walk fuel) fuel := by
  induction fuel with
  | zero =>
      intro locals path source sort height
      have := sourceHeight_positive source
      omega
  | succ fuel ih =>
      change OutputWalkAccepts rule spec ((outputAssembly language rule spec .right).step
        ((outputAssembly language rule spec .right).walk fuel)) (fuel + 1)
      revert ih
      generalize (outputAssembly language rule spec .right).walk fuel = compile
      intro ih locals path source sort height canonical object bags typed
      cases source with
      | bvar index =>
          cases typed with
          | bvar lookup =>
              obtain ⟨position, found⟩ := Option.isSome_iff_exists.mp (boundPosition?_isSome lookup)
              simp only [Assembly.step, outputAssembly, groundOutputAssembly]
              split
              · rename_i missing
                simp [found] at missing
              · rfl
      | fvar name =>
          cases typed with
          | fvar declaredSort declaredDependencies supplied typedArguments =>
              obtain ⟨occurrence, occurrenceIs⟩ := Option.isSome_iff_exists.mp
                (free_complete attached admitted sortsDeclared declaredSort declaredDependencies supplied
                  typedArguments)
              simp only [Assembly.step, outputAssembly, occurrenceIs, Option.bind_eq_bind, Option.bind_some,
                Option.pure_def, Option.isSome_some]
      | apply label sources =>
          cases typed with
          | constructor member ordinary argumentsTyped =>
              obtain ⟨index, found⟩ := List.get_of_mem member
              subst found
              have notBare : usesBareCollection? (language.terms.get index) = false := by
                cases checked : usesBareCollection? (language.terms.get index) with
                | false => rfl
                | true => exact absurd ((usesBareCollection?_eq_true_iff _).mp checked) ordinary
              simp only [sourceHeight] at height
              obtain ⟨compiledArguments, foundArguments⟩ := Option.isSome_iff_exists.mp
                (arguments_complete compile ih locals path _ 0 (by omega)
                  (by simpa only [Pattern.hasCanonicalBinderMetadata] using canonical)
                  (by simpa only [isObjectPattern] using object) (by simpa only [bagFree] using bags)
                  argumentsTyped)
              simp only [Assembly.step, outputAssembly, groundOutputAssembly, Option.bind_eq_bind,
                selectConstructor?_complete (⟨index, candidates_of_labels labels index⟩ :
                  SelectedConstructor language (language.terms.get index).label),
                Option.bind_some, notBare, foundArguments, dite_true, Option.pure_def, Option.isSome_some]
      | lambda label body =>
          simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true, Option.isNone_iff_eq_none] at canonical
          obtain ⟨rfl, bodyCanonical⟩ := canonical
          cases typed with
          | lambda bodyTyped =>
              simp only [sourceHeight] at height
              obtain ⟨compiledBody, bodyIs⟩ := Option.isSome_iff_exists.mp
                (ih _ _ _ _ (by omega) bodyCanonical (by simpa only [isObjectPattern] using object)
                  (by simpa only [bagFree] using bags) bodyTyped)
              simp only [Assembly.step, bodyIs, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
                Option.isSome_some]
      | multiLambda arity labels body =>
          simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true, List.isEmpty_iff] at canonical
          obtain ⟨rfl, bodyCanonical⟩ := canonical
          cases typed with
          | multiLambda bodyTyped =>
              simp only [sourceHeight] at height
              obtain ⟨compiledBody, bodyIs⟩ := Option.isSome_iff_exists.mp
                (ih _ _ _ _ (by omega) bodyCanonical (by simpa only [isObjectPattern] using object)
                  (by simpa only [bagFree] using bags) bodyTyped)
              simp only [Assembly.step, bodyIs, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
                Option.isSome_some]
      | subst body replacement => cases typed
      | collection kind elements rest =>
          simp only [isObjectPattern, Bool.and_eq_true, Option.isNone_iff_eq_none] at object
          obtain ⟨rfl, elementsObject⟩ := object
          have elementsCanonical : Pattern.hasCanonicalBinderMetadataList elements = true := by
            simpa only [Pattern.hasCanonicalBinderMetadata] using canonical
          simp only [sourceHeight] at height
          cases kind with
          | hashBag => simp [bagFree] at bags
          | hashSet => simp [bagFree] at bags
          | vec =>
              have elementsBags : bagFreeList elements = true := by simpa only [bagFree] using bags
              cases typed with
              | collection elementsTyped _ =>
                  obtain ⟨compiledElements, foundElements⟩ := Option.isSome_iff_exists.mp
                    (elements_complete compile ih _ _ _ _ 0 (by omega) elementsCanonical elementsObject elementsBags
                      elementsTyped)
                  simp only [Assembly.step, outputAssembly, groundOutputAssembly, foundElements,
                    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.isSome_some]
              | collectionConstructor member shape elementsTyped _ =>
                  obtain ⟨index, found⟩ := List.get_of_mem member
                  subst found
                  have selection := SelectedVectorConstructor.selected (language := language)
                    { index := index, unique := vectorCandidates_of_carriers carriers index shape,
                      parameterName := _, elementSort := _, shape := shape, categorized := rfl }
                  obtain ⟨compiledElements, foundElements⟩ := Option.isSome_iff_exists.mp
                    (elements_complete compile ih _ _ _ _ 0 (by omega) elementsCanonical elementsObject elementsBags
                      elementsTyped)
                  simp only [Assembly.step, outputAssembly, groundOutputAssembly, selection, foundElements,
                    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.isSome_some]

end Walk

/-! ## The produced side's elaboration under its declared typing -/

/-- **A produced side typed against its declaration elaborates.** A rule whose produced side is typed against its
binding declaration, and is an object pattern of canonical binder metadata whose collections are vectors, in a
language with distinct labels and at most one vector carrier per category, has an elaborated produced side at the
type of the typing. -/
theorem right_elaborates_of_typing {n : Fin language.rewrites.length} {spec : RuleBindingSpec} {ty : TypeExpr}
    (attached : (language.rewrites.get n).bindings = some spec)
    (admitted : admittedFor (language.rewrites.get n) spec = true)
    (sortsDeclared : dependencySortsDeclared language spec = true)
    (labels : (language.terms.map (·.label)).Nodup)
    (carriers : ∀ declaration ∈ language.terms,
      (vectorConstructorCandidates language declaration.category).length ≤ 1)
    (typed : DeclaredHasType language (language.rewrites.get n) spec [] [] (language.rewrites.get n).right ty)
    (canonical : (language.rewrites.get n).right.hasCanonicalBinderMetadata = true)
    (rightObject : isObjectPattern (language.rewrites.get n).right.eraseBinderMetadata = true)
    (vectors : bagFree (language.rewrites.get n).right = true) :
    (elaborateAuthoredOutput? language n .right ty).isSome = true := by
  have erased := Pattern.eraseBinderMetadata_eq_self_of_canonical canonical
  have accepted : ((outputAssembly language (language.rewrites.get n) spec .right).walk
      (sourceHeight (language.rewrites.get n).right.eraseBinderMetadata) [] []
      (language.rewrites.get n).right.eraseBinderMetadata ty).isSome = true := by
    rw [erased]
    rw [erased] at rightObject
    exact walk_complete attached admitted sortsDeclared labels carriers _ [] [] _ ty (le_refl _) canonical
      rightObject vectors typed
  obtain ⟨compiled, compiledFound⟩ := Option.isSome_iff_exists.mp accepted
  have checked := checkSchemaType_complete_of_object (domains := declaredDomains language (language.rewrites.get n) [])
    (((scoped_of_declared typed).forget fun bound name type lookup =>
      instanceContext_sound (sortContext_sound bound name type lookup)).forget.eraseBinderMetadata) rightObject
  unfold elaborateAuthoredOutput?
  simp only [attached, admitted, sortsDeclared, checked, sitePattern?, siteBinders?, Option.bind_eq_bind,
    Option.bind_some, dite_true]
  split
  · rename_i missing
    rw [compiledFound] at missing
    cases missing
  · rfl

/-! ## Controls -/

namespace Controls

open Mettapedia.GSLT.Compilation.Correctness.LeftElaborationAtFiring.Controls (termSort binderSort vectorSort
  boxDeclaration zeroDeclaration restSpec controlScope)
open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck (declaredTyping_of_check)

/-- `X` depends on the variable `Box` binds; its produced occurrence reads the outer of two binders. -/
def reboxSpec : RuleBindingSpec :=
  { dependencies := [("X", [binderSort])],
    occurrences := [⟨"X", .left, [0, 0], [.bvar 0]⟩, ⟨"X", .right, [0, 0, 0, 0], [.bvar 1]⟩] }

/-- `Box(^x. X[x]) ~> Box(^y. Box(^z. X[y]))` -/
def reboxRule : RewriteRule :=
  { name := "rebox", typeContext := [("X", termSort)], premises := [],
    left := .apply "Box" [.lambda none (.fvar "X")],
    right := .apply "Box" [.lambda none (.apply "Box" [.lambda none (.fvar "X")])], bindings := some reboxSpec }

/-- `Y` depends on no binder. -/
def bagSpec : RuleBindingSpec := { dependencies := [("Y", [])] }

/-- Bags of terms. -/
def bagSort : TypeExpr := .collection .hashBag termSort

/-- `{Y} ~> {Y, Zero}`: the produced side is a bag. -/
def bagRule : RewriteRule :=
  { name := "grow", typeContext := [("Y", termSort)], premises := [],
    left := .collection .hashBag [.fvar "Y"] none,
    right := .collection .hashBag [.fvar "Y", .apply "Zero" []] none, bindings := some bagSpec }

/-- `[...R] ~> [Zero, ...R]`: the produced side has a rest. -/
def pushRule : RewriteRule :=
  { name := "push", typeContext := [("R", vectorSort)], premises := [],
    left := .collection .vec [] (some "R"), right := .collection .vec [.apply "Zero" []] (some "R"),
    bindings := some restSpec }

def controlLanguage : LanguageDef.Source :=
  LanguageDef.Source.ofRows "right-elaboration-controls" ["T", "U"] [boxDeclaration, zeroDeclaration] []
    [reboxRule, bagRule, pushRule]

def reboxIndex : Fin controlLanguage.rewrites.length := ⟨0, by decide⟩

def bagIndex : Fin controlLanguage.rewrites.length := ⟨1, by decide⟩

def pushIndex : Fin controlLanguage.rewrites.length := ⟨2, by decide⟩

theorem rebox_typed :
    DeclaredTyping controlLanguage (controlLanguage.rewrites.get reboxIndex) reboxSpec controlScope termSort :=
  declaredTyping_of_check (by decide +kernel)

/-- **Positive control**: the produced side of `Box(^x. X[x]) ~> Box(^y. Box(^z. X[y]))` elaborates. -/
theorem rebox_right_elaborates :
    (elaborateAuthoredOutput? controlLanguage reboxIndex .right termSort).isSome = true :=
  right_elaborates_of_typing (spec := reboxSpec) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rebox_typed.right rebox_typed.canonical (by decide +kernel) (by decide +kernel)

/-- **Negative control: a bag is not elaborated.** The rule `{Y} ~> {Y, Zero}` is typed against its declaration
and meets every hypothesis of `right_elaborates_of_typing` but that its collections are vectors, and its produced
side has no elaboration. -/
theorem vectors_needed :
    (controlLanguage.rewrites.get bagIndex).bindings = some bagSpec ∧
      admittedFor (controlLanguage.rewrites.get bagIndex) bagSpec = true ∧
      dependencySortsDeclared controlLanguage bagSpec = true ∧
      (controlLanguage.terms.map (·.label)).Nodup ∧
      (∀ declaration ∈ controlLanguage.terms,
        (vectorConstructorCandidates controlLanguage declaration.category).length ≤ 1) ∧
      DeclaredTyping controlLanguage (controlLanguage.rewrites.get bagIndex) bagSpec controlScope bagSort ∧
      isObjectPattern (controlLanguage.rewrites.get bagIndex).right.eraseBinderMetadata = true ∧
      bagFree (controlLanguage.rewrites.get bagIndex).right = false ∧
      (elaborateAuthoredOutput? controlLanguage bagIndex .right bagSort).isSome = false :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    declaredTyping_of_check (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Negative control: a rest is not elaborated.** The rule `[...R] ~> [Zero, ...R]` is typed against its
declaration and meets every hypothesis of `right_elaborates_of_typing` but that its produced side is an object
pattern, and its produced side has no elaboration. -/
theorem object_needed :
    (controlLanguage.rewrites.get pushIndex).bindings = some restSpec ∧
      admittedFor (controlLanguage.rewrites.get pushIndex) restSpec = true ∧
      dependencySortsDeclared controlLanguage restSpec = true ∧
      (controlLanguage.terms.map (·.label)).Nodup ∧
      (∀ declaration ∈ controlLanguage.terms,
        (vectorConstructorCandidates controlLanguage declaration.category).length ≤ 1) ∧
      DeclaredTyping controlLanguage (controlLanguage.rewrites.get pushIndex) restSpec controlScope vectorSort ∧
      isObjectPattern (controlLanguage.rewrites.get pushIndex).right.eraseBinderMetadata = false ∧
      bagFree (controlLanguage.rewrites.get pushIndex).right = true ∧
      (elaborateAuthoredOutput? controlLanguage pushIndex .right vectorSort).isSome = false :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    declaredTyping_of_check (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- No metavariable. -/
def emptySpec : RuleBindingSpec := { dependencies := [] }

/-- A second `Zero`, of the sort `U`. -/
def otherZeroDeclaration : GrammarRule :=
  { label := "Zero", category := "U", params := [], syntaxPattern := [.terminal "zero"] }

/-- `Zero ~> Zero` -/
def zeroRule : RewriteRule :=
  { name := "stay", typeContext := [], premises := [], left := .apply "Zero" [], right := .apply "Zero" [],
    bindings := some emptySpec }

def repeatedLanguage : LanguageDef.Source :=
  LanguageDef.Source.ofRows "repeated-label-controls" ["T", "U"] [zeroDeclaration, otherZeroDeclaration] [] [zeroRule]

def zeroIndex : Fin repeatedLanguage.rewrites.length := ⟨0, by decide⟩

/-- **Negative control: a repeated label selects no declaration.** With two declarations labelled `Zero`, the rule
`Zero ~> Zero` is typed against its declaration and meets every hypothesis of `right_elaborates_of_typing` but that
the labels are distinct, and its produced side has no elaboration. -/
theorem labels_needed :
    (repeatedLanguage.rewrites.get zeroIndex).bindings = some emptySpec ∧
      admittedFor (repeatedLanguage.rewrites.get zeroIndex) emptySpec = true ∧
      dependencySortsDeclared repeatedLanguage emptySpec = true ∧
      ¬ (repeatedLanguage.terms.map (·.label)).Nodup ∧
      (∀ declaration ∈ repeatedLanguage.terms,
        (vectorConstructorCandidates repeatedLanguage declaration.category).length ≤ 1) ∧
      DeclaredTyping repeatedLanguage (repeatedLanguage.rewrites.get zeroIndex) emptySpec controlScope termSort ∧
      isObjectPattern (repeatedLanguage.rewrites.get zeroIndex).right.eraseBinderMetadata = true ∧
      bagFree (repeatedLanguage.rewrites.get zeroIndex).right = true ∧
      (elaborateAuthoredOutput? repeatedLanguage zeroIndex .right termSort).isSome = false :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    declaredTyping_of_check (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The sort of the lists. -/
def listSort : TypeExpr := .base "L"

/-- `List(items)`, a bare vector of terms of the sort `L`. -/
def listDeclaration : GrammarRule :=
  { label := "List", category := "L", params := [.simple "items" vectorSort],
    syntaxPattern := [.nonTerminal "items"] }

/-- `Seq(items)`, a second bare vector of terms of the sort `L`. -/
def seqDeclaration : GrammarRule :=
  { label := "Seq", category := "L", params := [.simple "items" vectorSort],
    syntaxPattern := [.nonTerminal "items"] }

/-- `[Zero] ~> [Zero, Zero]`, at the sort `L`. -/
def doubleRule : RewriteRule :=
  { name := "double", typeContext := [], premises := [], left := .collection .vec [.apply "Zero" []] none,
    right := .collection .vec [.apply "Zero" [], .apply "Zero" []] none, bindings := some emptySpec }

def carrierLanguage : LanguageDef.Source :=
  LanguageDef.Source.ofRows "vector-carrier-controls" ["T", "L"] [zeroDeclaration, listDeclaration, seqDeclaration] []
    [doubleRule]

def doubleIndex : Fin carrierLanguage.rewrites.length := ⟨0, by decide⟩

/-- **Negative control: two vector carriers of one sort select neither.** With `List` and `Seq` both bare vectors
of terms of the sort `L`, the rule `[Zero] ~> [Zero, Zero]` at `L` is typed against its declaration and meets every
hypothesis of `right_elaborates_of_typing` but that each sort has at most one vector carrier, and its produced side
has no elaboration. -/
theorem carriers_needed :
    (carrierLanguage.rewrites.get doubleIndex).bindings = some emptySpec ∧
      admittedFor (carrierLanguage.rewrites.get doubleIndex) emptySpec = true ∧
      dependencySortsDeclared carrierLanguage emptySpec = true ∧
      (carrierLanguage.terms.map (·.label)).Nodup ∧
      ¬ (∀ declaration ∈ carrierLanguage.terms,
        (vectorConstructorCandidates carrierLanguage declaration.category).length ≤ 1) ∧
      DeclaredTyping carrierLanguage (carrierLanguage.rewrites.get doubleIndex) emptySpec controlScope listSort ∧
      isObjectPattern (carrierLanguage.rewrites.get doubleIndex).right.eraseBinderMetadata = true ∧
      bagFree (carrierLanguage.rewrites.get doubleIndex).right = true ∧
      (elaborateAuthoredOutput? carrierLanguage doubleIndex .right listSort).isSome = false :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    declaredTyping_of_check (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩

end Controls

#print axioms right_elaborates_of_typing
#print axioms walk_complete
#print axioms free_complete
#print axioms Controls.rebox_right_elaborates
#print axioms Controls.vectors_needed
#print axioms Controls.object_needed
#print axioms Controls.labels_needed
#print axioms Controls.carriers_needed

end Mettapedia.GSLT.Compilation.Correctness.RightElaborationOfTyping
