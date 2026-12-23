module

public import Mettapedia.Languages.HOLLight.SourceProfileModels

@[expose] public section

/-!
# Theories that declare, define and assume in any order

A theory of higher-order logic in the style of HOL Light starts from `bool`,
`fun` and `=` and grows by five kinds of steps: a type operator is declared, a
constant is declared, a constant is defined, a type is defined by a predicate
that is proved to hold of something, and a sentence is assumed.  Every finite
sequence of such steps, in any order, has a model with full function spaces,
provided that each assumed sentence is true in the intended models of the theory
before it: those in which `@` is a choice operator and the individuals are
infinite in number.  Such a theory therefore never proves falsity.

Declarations cannot always be moved to the front, because the type of a declared
constant may mention a type that was defined before.  Two facts carry the
construction through a declaration.  The model of the theory before the step
already interprets every symbol, and it interprets a constant that is not yet
declared in the same way at all instances of its type.

* `Family.declareType`, `Family.declareConstant`: the model before a declaration
  is a model after it.
* `History`: the sequences of steps; `History.exists_model`, `History.sound` and
  `History.consistent`.
* `Controls`: extensionality, choice and infinity may be assumed after the nine
  definitions that they use; a constant declared at a defined type; a sentence
  that is refused although it is consistent.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.HOLLight.DeclarationHistory

open Mettapedia.Logic Mettapedia.Languages.OpenTheory
open TypeFamilySemantics ModelInterpretation SignatureFormation ModelInstanceCoherence
open DefinitionAdapters DefinitionModelFamily ConstantHistoryExpandedTypes
open UniversalDefinitionHistory (schemaBackground)
open UniversalDefinitionModels (background_models_of_schemas)
open DefinitionSchemaClosure DefinitionSchemaInstances DefinitionSchemaSubstitution
open DefinitionHistorySchemas (LicensedSchema constantSchema constantSchema_translated)
open SourceTypeDefinitionTransport UniformTypeDefinitionModels
open SourceProfile (individualOperator individualBase)
open SourceProfileModels (individualDomain)
open DefinitionHistoryModels (ConstantHistory)

universe w

/-! ## Agreement on one more constant -/

/-- Models that agree on a signature agree on its extension by a constant as
soon as they agree at the instances of this constant. -/
theorem agreement_addConstant {signature : Signature}
    {first second : HOL.HenkinModel.{0, 0, w + 1} AtomicTy Symbol}
    (agreement : SourceAgreement signature first second) (constant : Const) (schema : Ty)
    (value : ∀ annotation {type} (typed : annotation.toHOL = type),
      TypeFormed signature annotation →
      ConstantInstance (signature.addConstant constant schema) constant annotation →
      HEq (first.constDen (.constant constant annotation typed))
        (second.constDen (.constant constant annotation typed))) :
    SourceAgreement (signature.addConstant constant schema) first second where
  carriers := fun type formed => agreement.carriers type
    ((typeFormed_eq_of_operators (signature.addConstant constant schema) signature rfl _).mp formed)
  constants := by
    intro candidate annotation type typed formed declared
    have earlier := (typeFormed_eq_of_operators (signature.addConstant constant schema) signature
      rfl _).mp formed
    by_cases same : candidate = constant
    · subst candidate
      exact value annotation typed earlier declared
    · obtain ⟨found, substitution, registered, equal⟩ := declared
      refine agreement.constants candidate annotation typed earlier ⟨found, substitution, ?_, equal⟩
      simpa [Signature.addConstant, Const.same_eq_true_iff, same] using registered
  variableValues := fun sourceVar _ typed formed => agreement.variableValues sourceVar typed
    ((typeFormed_eq_of_operators (signature.addConstant constant schema) signature rfl _).mp formed)

/-- A constant may be declared at any type, except that `@` keeps the type of a
choice operator. -/
def Reserved (constant : Const) (schema : Ty) : Prop :=
  constant = selectionConstant → ∃ parameter, schema = selectionType (.var parameter)

/-- The initial interpretation of a constant commutes with the instances of its
type. -/
theorem initial_instance (signature : Signature) {constant : Const} {schema : Ty}
    (reserved : Reserved constant schema) (other : OperatorFamilies.{w})
    (assignment : Assignment.{w}) (substitution : TypeSubst) {annotation : Ty}
    (declared : ConstantInstance (signature.addConstant constant schema) constant annotation)
    {type : HOL.Ty AtomicTy} (typed : annotation.toHOL = type) :
    HEq ((initialModel other (reindex (primitiveFamilies other) substitution assignment)).constDen
        (.constant constant annotation typed))
      ((initialModel other assignment).constDen
        (substitution.symbolInstance (.constant constant annotation typed))) := by
  by_cases choice : constant = selectionConstant
  · obtain ⟨parameter, rfl⟩ := reserved choice
    subst constant
    exact initial_constant_instance _ parameter
      (by simp [Signature.addConstant]) other assignment substitution _ annotation declared typed
  · obtain ⟨found, instantiation, registered, equal⟩ := declared
    refine initial_constant_instance
      ((signature.addConstant constant schema).addConstant selectionConstant
        (selectionType (.var (Name.global "A"))))
      (Name.global "A") (by simp [Signature.addConstant]) other assignment substitution constant
      annotation ⟨found, instantiation, ?_, equal⟩ typed
    simpa [Signature.addConstant, Const.same_eq_true_iff, choice] using registered

/-! ## Declarations keep the model -/

namespace Family

variable {initial context : TheoryContext} {theory : HOL.ClosedTheorySet Symbol}

/-- Constants that are not declared have the value of the initial
interpretation. -/
def Untouched (family : Family.{w} initial context theory) : Prop :=
  ∀ other assignment constant annotation {type} (typed : annotation.toHOL = type),
    context.signature.constants constant = none →
    HEq ((family.model other assignment).constDen (.constant constant annotation typed))
      ((initialModel (family.operators other) assignment).constDen
        (.constant constant annotation typed))

/-- A model of a theory is a model after the declaration of a type operator. -/
noncomputable def declareType (prior : Family.{w} initial context theory) (operator : TypeOp)
    (arity : Nat) (fresh : .typeOperator (operatorName operator) ∉ context.names) :
    Family.{w} initial (context.addTypeOperator operator arity fresh) theory where
  includes := prior.includes.trans (context.addTypeOperator_includes operator arity fresh)
  operators := prior.operators
  model := prior.model
  carrier := prior.carrier
  fullDomains := prior.fullDomains
  localSymbols := prior.localSymbols
  equations := prior.equations
  freshOperators := by
    intro other new family notBool notFunction absent
    refine prior.freshOperators other new family notBool notFunction ?_
    cases found : context.signature.typeOperators new with
    | none => rfl
    | some count =>
      rw [(context.addTypeOperator_includes operator arity fresh).1 _ _ found] at absent
      cases absent
  freshModels := fun other new family notBool notFunction absent assignment =>
    prior.freshModels_withTypes other (context.addTypeOperator operator arity fresh).signature
      (context.addTypeOperator_includes operator arity fresh).1 new family notBool notFunction
      absent assignment
  instances := fun other later types assignment substitution =>
    prior.instances other later
      (fun candidate count found =>
        types candidate count ((context.addTypeOperator_includes operator arity fresh).1 _ _ found))
      assignment substitution

/-- A model of a theory is a model after the declaration of a constant that had
no meaning of its own before. -/
noncomputable def declareConstant (prior : Family.{w} initial context theory)
    (untouched : Untouched prior) (constant : Const) (schema : Ty)
    (formed : TypeFormed context.signature schema) (reserved : Reserved constant schema)
    (fresh : .constant (constantName constant) ∉ context.names) :
    Family.{w} initial (context.addConstant constant schema formed fresh) theory where
  includes := prior.includes.trans (context.addConstant_includes constant schema formed fresh)
  operators := prior.operators
  model := prior.model
  carrier := prior.carrier
  fullDomains := prior.fullDomains
  localSymbols := prior.localSymbols
  equations := prior.equations
  freshOperators := prior.freshOperators
  freshModels := by
    intro other operator family notBool notFunction freshOperator assignment
    have absent := context.constant_unregistered constant fresh
    refine agreement_addConstant
      (prior.freshModels other operator family notBool notFunction freshOperator assignment)
      constant schema ?_
    intro annotation type typed formedAnnotation declared
    have before :=
      untouched (extend other operator family) assignment constant annotation typed absent
    rw [prior.freshOperators other operator family notBool notFunction freshOperator] at before
    have between := (initial_operator_agreement (context.signature.addConstant constant schema)
      (prior.operators other) operator family notBool notFunction freshOperator
      assignment).constants constant annotation typed
        ((typeFormed_eq_of_operators (context.signature.addConstant constant schema)
          context.signature rfl _).mpr formedAnnotation) declared
    exact (before.trans between).trans
      (untouched other assignment constant annotation typed absent).symm
  instances := by
    intro other later types assignment substitution
    have absent := context.constant_unregistered constant fresh
    refine agreement_addConstant (signature := withTypes context.signature later)
      (prior.instances other later types assignment substitution) constant schema ?_
    intro annotation type typed formedAnnotation declared
    have before := untouched other
      (reindex (primitiveFamilies (prior.operators other)) substitution assignment)
      constant annotation typed absent
    have between := initial_instance (withTypes context.signature later) reserved
      (prior.operators other) assignment substitution declared typed
    have after := untouched other assignment constant (substitution.apply annotation)
      (type := HOL.Ty.substitute substitution.baseInstance type)
      (by rw [← TypeSubst.substitute_toHOL, typed]) absent
    exact ((before.trans between).trans after.symm).trans
      (HOL.Ty.denoteSubstituteEquiv_symm_apply_heq substitution.baseInstance
        (prior.model other assignment).Carrier type
        ((prior.model other assignment).constDen
          (substitution.symbolInstance (.constant constant annotation typed)))).symm

/-- A declared type operator may be given a fixed meaning. -/
noncomputable def interpret (prior : Family.{w} initial context theory) (operator : TypeOp)
    (arity : Nat) (registered : context.signature.typeOperators operator = some arity)
    (meaning : List Domain.{w} → Domain.{w}) : Family.{w} initial context theory :=
  { Family.fixAmbientOperator (initial := context) { prior with includes := .refl _ }
      operator arity registered meaning with
    includes := prior.includes }

end Family

/-! ## Histories -/

/-- The models that the axioms of HOL Light speak about: they have full function spaces, `@`
chooses, and the individuals are infinite in number. -/
structure Intended (M : HOL.HenkinModel.{0, 0, w + 1} AtomicTy Symbol) : Prop where
  full : M.FullDomains
  chooses : ∀ operand, M.models (selectionFormula operand)
  infinite : M.HasDedekindInfiniteBase individualBase

/-- Falsity, that is `(λ p. p) = (λ p. T)`, is false in every model with full function spaces. -/
theorem falsity_refuted {M : HOL.HenkinModel.{0, 0, w + 1} AtomicTy Symbol}
    (full : M.FullDomains) : ¬ M.models PrimitiveSentences.falsityFormula :=
  fun holds => (holds (ULift.up False) (full .prop (ULift.up False))).mpr fun _ _ => Iff.rfl

/-- `History initial final records schemas`: the theory `final` arises from `initial` by
declarations, definitions and assumptions.  The recorded theorems are the defining equations and the
assumed sentences, the schemas are their closed formulas. -/
inductive History (initial : TheoryContext) :
    TheoryContext → List Theorem → List (HOL.ClosedFormula Symbol) → Prop where
  /-- No step. -/
  | nil : History initial initial [] []
  /-- A type operator is declared. -/
  | typeOperator {before : TheoryContext} {records : List Theorem}
      {schemas : List (HOL.ClosedFormula Symbol)}
      (prior : History initial before records schemas) (operator : TypeOp) (arity : Nat)
      (fresh : .typeOperator (operatorName operator) ∉ before.names) :
      History initial (before.addTypeOperator operator arity fresh) records schemas
  /-- A constant is declared. -/
  | symbol {before : TheoryContext} {records : List Theorem}
      {schemas : List (HOL.ClosedFormula Symbol)}
      (prior : History initial before records schemas) (constant : Const) (schema : Ty)
      (formed : TypeFormed before.signature schema) (reserved : Reserved constant schema)
      (fresh : .constant (constantName constant) ∉ before.names) :
      History initial (before.addConstant constant schema formed fresh) records schemas
  /-- A constant is defined. -/
  | constant {before : TheoryContext} {records : List Theorem}
      {schemas : List (HOL.ClosedFormula Symbol)}
      (prior : History initial before records schemas)
      (instances : InstanceWitnesses) (name : Name) (source : SourceTerm)
      (result : ContextConstantDefinitionResult)
      (accepted : admitConstantInTheory before instances name source = some result) :
      History initial result.context (records ++ [result.output.definitionTheorem])
        (schemas ++ [constantSchema result])
  /-- A type is defined by a predicate that is proved to hold of something. -/
  | typeDefinition {before : TheoryContext} {records : List Theorem}
      {schemas : List (HOL.ClosedFormula Symbol)}
      (prior : History initial before records schemas)
      (instances : InstanceWitnesses) (request : TypeOperatorDefinitionRequest)
      (result : SourceTypeDefinitionResult)
      (accepted : admitSourceTypeInTheory before instances request = some result)
      (existence : HOL.ClosedTheorySet.Provable (schemaBackground schemas)
        (TypeAdmission.admittedImage accepted).formula) :
      History initial result.context
        (records ++ [result.output.abstractionRepresentationTheorem,
          result.output.representationAbstractionTheorem])
        (schemas ++ [abstractionRepresentationSchema (request := request) (result := result)
            TypeSubst.empty,
          representationAbstractionSchema accepted TypeSubst.empty])
  /-- A sentence is assumed that is true in every intended model of the theory so far. -/
  | assume {before : TheoryContext} {records : List Theorem}
      {schemas : List (HOL.ClosedFormula Symbol)}
      (prior : History initial before records schemas)
      (statement : Theorem) (formula : HOL.ClosedFormula Symbol)
      (translated : TranslatesCompositionally [] statement.sequent.concl.term .prop formula)
      (formed : AnnotationsFormed before.signature statement.sequent.concl.term)
      (closed : statement.sequent.concl.term.HasNoFreeVariables)
      (valid : ∀ M : HOL.HenkinModel.{0, 0, 1} AtomicTy Symbol, Intended M →
        (∀ earlier ∈ schemaBackground schemas, M.models earlier) → M.models formula) :
      History initial before (records ++ [statement]) (schemas ++ [formula])

namespace History

variable {initial final : TheoryContext} {records : List Theorem}
  {schemas : List (HOL.ClosedFormula Symbol)}

/-- The language only grows. -/
theorem includes (history : History initial final records schemas) :
    initial.signature.Includes final.signature := by
  induction history with
  | nil => exact Signature.Includes.refl _
  | typeOperator _ operator arity fresh ih =>
      exact ih.trans (TheoryContext.addTypeOperator_includes _ operator arity fresh)
  | symbol _ constant schema formed _ fresh ih =>
      exact ih.trans (TheoryContext.addConstant_includes _ constant schema formed fresh)
  | constant _ _ _ _ _ accepted ih => exact ih.trans (admitConstantInTheory_result accepted).2.2.1
  | typeDefinition _ _ _ _ accepted _ ih =>
      exact ih.trans (admitSourceTypeInTheory_result accepted).1
  | assume _ _ _ _ _ _ _ ih => exact ih

/-- Every schema of a history is a closed formula of the language reached so far, and its symbols
are ordinary constants. -/
theorem schemas_formed (history : History initial final records schemas)
    (primitives : Primitives initial) :
    ∀ formula ∈ schemas, OrdinarySymbols formula ∧ LicensedSchema final.signature formula := by
  induction history with
  | nil => simp
  | typeOperator _ operator arity fresh ih =>
      exact fun formula member => (ih formula member).imp_right
        (·.mono (TheoryContext.addTypeOperator_includes _ operator arity fresh))
  | symbol _ constant schema formed _ fresh ih =>
      exact fun formula member => (ih formula member).imp_right
        (·.mono (TheoryContext.addConstant_includes _ constant schema formed fresh))
  | constant prior _ _ _ _ accepted ih =>
      have arity := prior.includes.1 _ _ primitives.functionArity
      have equality := prior.includes.2 _ _ primitives.equalityRegistered
      intro formula member
      rcases List.mem_append.mp member with earlier | added
      · exact (ih formula earlier).imp_right (·.mono (admitConstantInTheory_result accepted).2.2.1)
      · obtain rfl := List.mem_singleton.mp added
        exact ⟨DefinitionHistorySchemas.constantSchema_ordinary accepted _ equality,
          DefinitionHistorySchemas.constantSchema_licensed accepted arity _ equality⟩
  | typeDefinition prior _ _ _ accepted _ ih =>
      have arity := prior.includes.1 _ _ primitives.functionArity
      have equality := prior.includes.2 _ _ primitives.equalityRegistered
      intro formula member
      rcases List.mem_append.mp member with earlier | added
      · exact (ih formula earlier).imp_right (·.mono (admitSourceTypeInTheory_result accepted).1)
      · rcases List.mem_cons.mp added with rfl | added
        · exact ⟨ordinary_abstractionSchema accepted,
            DefinitionHistorySchemas.abstractionSchema_licensed accepted arity _ equality⟩
        · obtain rfl := List.mem_singleton.mp added
          exact ⟨ordinary_representationSchema accepted _ equality,
            DefinitionHistorySchemas.representationSchema_licensed accepted arity _ equality⟩
  | assume prior _ _ translated formed closed _ ih =>
      have equality := prior.includes.2 _ _ primitives.equalityRegistered
      intro formula member
      rcases List.mem_append.mp member with earlier | added
      · exact ih formula earlier
      · obtain rfl := List.mem_singleton.mp added
        exact ⟨ordinary_of_closed_translation _ _ equality translated formed closed,
          [], _, _, translated, formed, ContextFormed.nil _, rfl⟩

/-- The schemas and their type instances are closed under type substitution. -/
theorem background_closed (history : History initial final records schemas)
    (primitives : Primitives initial) :
    VariableFreeSubstitutionClosed (schemaBackground schemas) where
  variableFree := by
    rintro formula ⟨schema, member, image⟩ sourceVar
    exact (image.ordinary (history.schemas_formed primitives schema member).1).variableFree
      sourceVar
  substitutionClosed := by
    rintro substitution formula ⟨schema, member, image⟩
    rw [targetMap_eq_typeMap (image.ordinary (history.schemas_formed primitives schema member).1)]
    exact ⟨schema, member, TypeImageOrbit.image substitution.raw.types image⟩

private theorem translated_mono {first second : HOL.ClosedTheorySet Symbol}
    (included : first ⊆ second) {sequent : Sequent} (proof : TranslatedProvable first sequent) :
    TranslatedProvable second sequent := by
  obtain ⟨formula, translated, derivation⟩ := proof
  exact ⟨formula, translated, HOL.ClosedTheorySet.provable_mono
    (fun {_} member =>
      Set.union_subset_union_left (translatedHypotheses sequent.hyp) included member) derivation⟩

private theorem background_append (first second : List (HOL.ClosedFormula Symbol)) :
    schemaBackground first ⊆ schemaBackground (first ++ second) := by
  rintro formula ⟨schema, member, image⟩
  exact ⟨schema, List.mem_append_left _ member, image⟩

/-- The recorded theorems are provable from the schemas. -/
theorem record_provable (history : History initial final records schemas) {recorded : Theorem}
    (member : recorded ∈ records) :
    TranslatedProvable (schemaBackground schemas) recorded.sequent := by
  induction history with
  | nil => simp at member
  | typeOperator _ _ _ _ ih | symbol _ _ _ _ _ _ ih => exact ih member
  | constant _ _ _ _ result accepted ih =>
      rcases List.mem_append.mp member with earlier | added
      · exact translated_mono (background_append _ _) (ih earlier)
      · obtain rfl := List.mem_singleton.mp added
        exact (translatedProvable_iff_compositionallyProvable _ _).mpr ⟨constantSchema result,
          constantSchema_translated accepted, HOL.ClosedTheorySet.provable_of_mem
            (Or.inl ⟨_, List.mem_append_right _ List.mem_cons_self, TypeImageOrbit.original⟩)⟩
  | @typeDefinition _ _ earlierSchemas _ _ request result accepted _ ih =>
      rcases List.mem_append.mp member with earlier | added
      · exact translated_mono (background_append _ _) (ih earlier)
      · refine translated_mono ?_ (definition_rows_translated_provable accepted _
          (List.mem_map_of_mem (f := Theorem.sequent) added))
        rintro formula (first | second)
        · exact ⟨_, List.mem_append_right _ List.mem_cons_self, first⟩
        · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self),
            second⟩
  | assume _ _ formula translated _ _ _ ih =>
      rcases List.mem_append.mp member with earlier | added
      · exact translated_mono (background_append _ _) (ih earlier)
      · obtain rfl := List.mem_singleton.mp added
        exact (translatedProvable_iff_compositionallyProvable _ _).mpr ⟨formula, translated,
          HOL.ClosedTheorySet.provable_of_mem
            (Or.inl ⟨_, List.mem_append_right _ List.mem_cons_self, TypeImageOrbit.original⟩)⟩

/-- The recorded theorems may be used as axioms of the logic. -/
def Recorded (records : List Theorem) : AxiomPolicy :=
  fun sequent => ∃ recorded ∈ records, recorded.sequent = sequent

/-- What the logic derives from recorded theorems is provable from the schemas. -/
theorem derived_provable (history : History initial final records schemas)
    (primitives : Primitives initial) {policy : AxiomPolicy}
    (recorded : ∀ sequent, policy sequent → Recorded records sequent)
    {fact : Theorem} (derived : Derives (HOLLight.Rule policy) fact) :
    TranslatedProvable (schemaBackground schemas) fact.sequent := by
  apply derives_translatedProvable_of_policy (history.background_closed primitives) _
    (derives_shared _ derived)
  intro sequent authorized
  obtain ⟨_, member, rfl⟩ := recorded sequent authorized
  exact history.record_provable member

/-- A history that consists of definitions is a history. -/
theorem ofDefinitions (history : UniversalDefinitionHistory.History initial final records schemas) :
    History initial final records schemas := by
  induction history with
  | nil => exact .nil
  | constant _ instances name source result accepted ih =>
      exact ih.constant instances name source result accepted
  | typeDefinition _ instances request result accepted existence ih =>
      exact ih.typeDefinition instances request result accepted existence

/-- Definitions of constants continue a history. -/
theorem define (history : History initial final records schemas) {last : TheoryContext}
    (definitions : ConstantHistory final last) :
    History initial last (records ++ definitions.records.map (·.output.definitionTheorem))
      (schemas ++ definitions.records.map constantSchema) := by
  induction definitions with
  | nil => simpa [ConstantHistory.records] using history
  | snoc _ instances name source result accepted ih =>
      simpa [ConstantHistory.records] using ih.constant instances name source result accepted

/-- A type is defined by a theorem that the logic derives from recorded theorems. -/
theorem defineType (history : History initial final records schemas)
    (primitives : Primitives initial) (instances : InstanceWitnesses)
    (request : TypeOperatorDefinitionRequest) (result : SourceTypeDefinitionResult)
    (accepted : admitSourceTypeInTheory final instances request = some result)
    {policy : AxiomPolicy} (recorded : ∀ sequent, policy sequent → Recorded records sequent)
    (derived : Derives (HOLLight.Rule policy) request.existence) :
    History initial result.context
      (records ++ [result.output.abstractionRepresentationTheorem,
        result.output.representationAbstractionTheorem])
      (schemas ++ [abstractionRepresentationSchema (request := request) (result := result)
          TypeSubst.empty,
        representationAbstractionSchema accepted TypeSubst.empty]) := by
  refine history.typeDefinition instances request result accepted ?_
  obtain ⟨formula, translated, proven⟩ := (translatedProvable_iff_compositionallyProvable _ _).mp
    (history.derived_provable primitives recorded derived)
  cases translated.unique_eq (TypeAdmission.admittedImage accepted).conclusionTranslated
  refine HOL.ClosedTheorySet.provable_mono ?_ proven
  rintro sentence (known | ⟨term, member, _⟩)
  · exact known
  · rw [(UniformTypeDefinitionFamily.admitted_parameter_guards accepted).2.2] at member
    exact absurd member (Finset.notMem_empty _)

end History

/-! ## The model -/

/-- What every step of a history keeps true of the model: undeclared constants keep their initial
value, `@` chooses, and individuals are the natural numbers as soon as they are declared. -/
structure Standing {initial context : TheoryContext} {theory : HOL.ClosedTheorySet Symbol}
    (family : Family.{w} initial context theory) : Prop where
  untouched : Family.Untouched family
  chooses : ∀ other assignment operand,
    (family.model other assignment).models (selectionFormula operand)
  individuals : context.signature.typeOperators individualOperator ≠ none →
    ∀ other, family.operators other individualOperator = fun _ => individualDomain

namespace Standing

variable {initial context : TheoryContext} {theory : HOL.ClosedTheorySet Symbol}

/-- If the individuals are declared and still have no fixed meaning, they can be made the natural
numbers. -/
theorem exists_with_individuals (family : Family.{w} initial context theory)
    (untouched : Family.Untouched family)
    (chooses : ∀ other assignment operand,
      (family.model other assignment).models (selectionFormula operand))
    (free : ∀ other meaning,
      family.operators (extend other individualOperator meaning) individualOperator = meaning) :
    ∃ next : Family.{w} initial context theory, Standing next := by
  cases registered : context.signature.typeOperators individualOperator with
  | none => exact ⟨family, untouched, chooses, fun declared => absurd registered declared⟩
  | some arity =>
      exact ⟨Family.interpret family individualOperator arity registered
          (fun _ => individualDomain),
        fun other => untouched (extend other individualOperator _),
        fun other => chooses (extend other individualOperator _), fun _ other => free other _⟩

/-- When the individuals are natural numbers, the model is an intended one. -/
theorem intended {family : Family.{w} initial context theory} (standing : Standing family)
    {other : OperatorFamilies.{w}}
    (naturals : family.operators other individualOperator = fun _ => individualDomain)
    (assignment : Assignment.{w}) : Intended (family.model other assignment) where
  full := family.fullDomains other assignment
  chooses := standing.chooses other assignment
  infinite := by
    have carrier :
        (family.model other assignment).Carrier individualBase = ULift.{w + 1, 0} Nat := by
      rw [family.carrier]
      have meaning := congrFun naturals []
      simp only [individualOperator, Name.global] at meaning
      simp [atomicCarrier, individualBase, individualOperator, primitiveFamilies,
        TypeOp.bool, TypeOp.function, TypeOp.same, Name.global, meaning, individualDomain]
    exact ⟨HOL.HenkinModel.DedekindInfinityWitness.ofNatEquiv (family.fullDomains other assignment)
      ((Equiv.cast carrier).trans Equiv.ulift)⟩

/-- Some interpretation of the undeclared type operators makes the individuals natural numbers and
agrees with a given one on the language reached so far. -/
theorem exists_intended {family : Family.{w} initial context theory} (standing : Standing family)
    (other : OperatorFamilies.{w}) (assignment : Assignment.{w}) :
    ∃ next, Intended (family.model next assignment) ∧
      SourceAgreement context.signature (family.model next assignment)
        (family.model other assignment) := by
  cases registered : context.signature.typeOperators individualOperator with
  | some arity =>
      exact ⟨other,
        standing.intended (standing.individuals (by simp [registered]) other) assignment,
        ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => HEq.rfl, fun _ _ _ _ => HEq.rfl⟩⟩
  | none =>
      have notBool : individualOperator ≠ TypeOp.bool := by
        simp [individualOperator, TypeOp.bool, Name.global]
      have notFunction : individualOperator ≠ TypeOp.function := by
        simp [individualOperator, TypeOp.function, Name.global]
      refine ⟨extend other individualOperator (fun _ => individualDomain),
        standing.intended ?_ assignment,
        family.freshModels other individualOperator _ notBool notFunction registered assignment⟩
      rw [family.freshOperators other individualOperator _ notBool notFunction registered]
      funext arguments
      simp [extend, TypeOp.same_eq_true_iff]

/-- A symbol that is undeclared after a step was undeclared before it. -/
private theorem undeclared_before {Key Entry : Type} {before after : Key → Option Entry}
    (retained : ∀ key entry, before key = some entry → after key = some entry) {key : Key}
    (absent : after key = none) : before key = none := by
  cases found : before key with
  | none => rfl
  | some entry => rw [retained key entry found] at absent; cases absent

/-- The definition of a constant keeps the standing properties. -/
theorem constant {family : Family.{w} initial context theory} (standing : Standing family)
    (primitives : Primitives initial) {instances : InstanceWitnesses} {name : Name}
    {source : SourceTerm} {result : ContextConstantDefinitionResult}
    (accepted : admitConstantInTheory context instances name source = some result) :
    Standing (Family.constantCore primitives family instances name source result accepted) where
  untouched := by
    intro other assignment candidate annotation type typed absent
    have apart : candidate ≠ result.output.constant := by
      rintro rfl
      rw [(admitConstantInTheory_result accepted).2.2.2.2.2.1] at absent
      cases absent
    exact (heq_of_eq (ConstantAdmission.sourceExtension_constant_other result _ candidate
        annotation typed apart)).trans
      (standing.untouched other assignment candidate annotation typed
        (undeclared_before (admitConstantInTheory_result accepted).2.2.1.2 absent))
  chooses := by
    intro other assignment operand predicate admissible value present holds
    have apart : selectionConstant ≠ result.output.constant := by
      rw [(ConstantAdmission.source_equation accepted).1]
      exact fun same => nomatch (Const.mk.inj same).2
    have value := ConstantAdmission.sourceExtension_constant_other result
      (family.model other assignment) selectionConstant (selectionType operand)
      (selectionType_toHOL operand) apart
    exact (congrArg (fun chosen => (predicate chosen).down) (congrFun value predicate)).mpr
      (standing.chooses other assignment operand predicate admissible _ present holds)
  individuals := by
    intro declared
    refine standing.individuals ?_
    simpa only [admitted_constant_signature accepted, Signature.addConstant] using declared

/-- The definition of a type keeps the standing properties. -/
theorem typeDefinition {family : Family.{w} initial context theory} (standing : Standing family)
    (primitives : Primitives initial) {instances : InstanceWitnesses}
    {request : TypeOperatorDefinitionRequest} {result : SourceTypeDefinitionResult}
    (accepted : admitSourceTypeInTheory context instances request = some result)
    (existence : HOL.ClosedTheorySet.Provable theory
      (TypeAdmission.admittedImage accepted).formula) :
    Standing (Family.typeDefinitionCore primitives family instances request result accepted
      existence) where
  untouched := by
    intro other assignment candidate annotation type typed absent
    have registered := UniformTypeDefinitionInstances.new_constants_registered accepted
    have notAbstraction : candidate ≠ result.output.abstractionConstant := by
      rintro rfl
      rw [registered.1] at absent
      cases absent
    have notRepresentation : candidate ≠ result.output.representationConstant := by
      rintro rfl
      rw [registered.2] at absent
      cases absent
    have value := standing.untouched
      (extend other (operator request) (Witnessed.family family accepted existence other))
      assignment candidate annotation typed
      (undeclared_before (admitSourceTypeInTheory_result accepted).1.2 absent)
    rw [family.freshOperators other (operator request)
      (Witnessed.family family accepted existence other)
      (sourceOperator_nonprimitive request).1 (sourceOperator_nonprimitive request).2
      (admitted_operator_fresh accepted)] at value
    exact (heq_of_eq (TypeDefinitionModels.meanings_other family accepted existence other
      assignment typed notAbstraction notRepresentation)).trans value
  chooses := by
    intro other assignment operand predicate _ value _ holds
    have names := admitSourceTypeInTheory_pointwise accepted
    have apart : selectionConstant ≠ result.output.abstractionConstant ∧
        selectionConstant ≠ result.output.representationConstant := by
      rw [names.2.1, names.2.2.1]
      exact ⟨(fun same => nomatch (Const.mk.inj same).2),
        fun same => nomatch (Const.mk.inj same).2⟩
    have chosen := standing.chooses
      (extend other (operator request) (Witnessed.family family accepted existence other))
      assignment operand predicate (family.fullDomains _ _ _ _) value (family.fullDomains _ _ _ _)
      holds
    exact (congrArg (fun chosen => (predicate chosen).down)
      (congrFun (TypeDefinitionModels.meanings_other family accepted existence other assignment
        (selectionType_toHOL operand) apart.1 apart.2) predicate)).mpr chosen
  individuals := by
    intro declared other
    have apart : individualOperator ≠ operator request := fun same => nomatch (TypeOp.mk.inj same).2
    have value : (Family.typeDefinitionCore primitives family instances request result accepted
        existence).operators other individualOperator =
          family.operators other individualOperator := by
      funext arguments
      change extend (family.operators other) (operator request) _ individualOperator arguments = _
      simp only [extend, TypeOp.same_eq_true_iff, apart, ↓reduceIte]
    rw [value]
    refine standing.individuals ?_ other
    rw [UniformTypeDefinitionInstances.source_signature accepted] at declared
    simpa only [Signature.addConstant, Signature.addTypeOperator, sharedComparison_eq,
      TypeOp.same_eq_true_iff, apart, ↓reduceIte] using declared

end Standing

namespace History

variable {initial final : TheoryContext} {records : List Theorem}
  {schemas : List (HOL.ClosedFormula Symbol)}

/-- Every history has a model, and its interpretation keeps the standing properties. -/
theorem exists_family (history : History initial final records schemas)
    (primitives : Primitives initial) :
    ∃ family : Family.{0} initial final (schemaBackground schemas), Standing family := by
  induction history with
  | nil =>
      refine Standing.exists_with_individuals
        ((Family.nil primitives).retheorize (schemaBackground []) ?_) ?_ ?_ ?_
      · rintro _ _ _ ⟨_, member, _⟩
        simp at member
      · exact fun _ _ _ _ _ _ _ => HEq.rfl
      · exact fun other assignment operand => initialModel_models_selection other assignment operand
      · intro other meaning
        funext arguments
        simp [Family.nil, Family.retheorize, extend, TypeOp.same_eq_true_iff]
  | @typeOperator before _ _ _ operator arity fresh ih =>
      obtain ⟨family, standing⟩ := ih
      have declared := before.addTypeOperator_includes operator arity fresh
      cases registered : before.signature.typeOperators individualOperator with
      | some _ =>
          exact ⟨Family.declareType family operator arity fresh, standing.untouched,
            standing.chooses, fun _ => standing.individuals (by simp [registered])⟩
      | none =>
          refine Standing.exists_with_individuals (Family.declareType family operator arity fresh)
            standing.untouched standing.chooses fun other meaning => ?_
          have value := family.freshOperators other individualOperator meaning
            (by simp [individualOperator, TypeOp.bool, Name.global])
            (by simp [individualOperator, TypeOp.function, Name.global]) registered
          change family.operators (extend other individualOperator meaning) individualOperator =
            meaning
          rw [value]
          funext arguments
          simp [extend, TypeOp.same_eq_true_iff]
  | @symbol before _ _ _ constant schema formed reserved fresh ih =>
      obtain ⟨family, standing⟩ := ih
      refine ⟨Family.declareConstant family standing.untouched constant schema formed reserved
        fresh, ?_, standing.chooses, standing.individuals⟩
      intro other assignment candidate annotation type typed absent
      exact standing.untouched other assignment candidate annotation typed
        (Standing.undeclared_before (before.addConstant_includes constant schema formed fresh).2
          absent)
  | @constant before _ earlier prior instances name source result accepted ih =>
      obtain ⟨family, standing⟩ := ih
      have next := standing.constant primitives accepted
      have schemas := (prior.constant instances name source result
        accepted).schemas_formed primitives
      refine ⟨(Family.constantCore primitives family instances name source result
        accepted).retheorize _ (background_models_of_schemas _ primitives _
          (fun formula member => (schemas formula member).2) ?_),
        next.untouched, next.chooses, next.individuals⟩
      intro other assignment formula member
      rcases List.mem_append.mp member with present | added
      · exact (LicensedSchema.models_agreement
          (DefinitionHistorySchemas.constant_old_agreement accepted
            (family.model other assignment))
          (prior.includes.1 _ _ primitives.functionArity)
          (ConstantAdmission.sourceExtension_fullDomains _ _ (family.fullDomains other assignment))
          (family.fullDomains other assignment)
          (prior.schemas_formed primitives formula present).2).mpr
          (family.equations other assignment formula ⟨formula, present, TypeImageOrbit.original⟩)
      · obtain rfl := List.mem_singleton.mp added
        exact ConstantAdmission.sourceExtension_models_source_equation accepted _ TypeSubst.empty
          ((constantSchema_translated accepted).of_term_eq (TermSubst.typeInstance_identity _).symm)
  | @typeDefinition before _ earlier prior instances request result accepted existence ih =>
      obtain ⟨family, standing⟩ := ih
      have next := standing.typeDefinition primitives accepted existence
      have schemas := (prior.typeDefinition instances request result accepted
        existence).schemas_formed primitives
      refine ⟨(Family.typeDefinitionCore primitives family instances request result accepted
        existence).retheorize _ (background_models_of_schemas _ primitives _
          (fun formula member => (schemas formula member).2) ?_),
        next.untouched, next.chooses, next.individuals⟩
      intro other assignment formula member
      rcases List.mem_append.mp member with present | added
      · exact (LicensedSchema.models_agreement
          (TypeDefinitionModels.model_old_agreement family accepted existence other assignment)
          (prior.includes.1 _ _ primitives.functionArity)
          (TypeDefinitionModels.model_fullDomains family accepted existence other assignment)
          (family.fullDomains other assignment)
          (prior.schemas_formed primitives formula present).2).mpr
          (family.equations other assignment formula ⟨formula, present, TypeImageOrbit.original⟩)
      · rcases List.mem_cons.mp added with rfl | added
        · exact family_models_abstractionRepresentation family accepted existence other assignment
            TypeSubst.empty
        · obtain rfl := List.mem_singleton.mp added
          apply family_models_representationAbstraction family accepted existence other assignment
            primitives TypeSubst.empty
          have annotation := result.context.constantTypes _ _
            (UniformTypeDefinitionInstances.new_constants_registered accepted).1
          simpa only [abstractionAnnotation, TypeSubst.apply_empty] using
            (annotation.function_components _).2
  | @assume before _ earlier prior statement formula translated formed closed valid ih =>
      obtain ⟨family, standing⟩ := ih
      have schemas := (prior.assume statement formula translated formed closed
        valid).schemas_formed primitives
      refine ⟨family.retheorize _ (background_models_of_schemas _ primitives _
        (fun sentence member => (schemas sentence member).2) ?_),
        standing.untouched, standing.chooses, standing.individuals⟩
      intro other assignment sentence member
      rcases List.mem_append.mp member with present | added
      · exact family.equations other assignment sentence
          ⟨sentence, present, TypeImageOrbit.original⟩
      · obtain rfl := List.mem_singleton.mp added
        obtain ⟨next, intended, agreement⟩ := standing.exists_intended other assignment
        exact (LicensedSchema.models_agreement agreement
          (prior.includes.1 _ _ primitives.functionArity)
          (family.fullDomains next assignment) (family.fullDomains other assignment)
          (schemas sentence (List.mem_append_right _ List.mem_cons_self)).2).mp
          (valid _ intended (family.equations next assignment))

/-- The theory of a history has an intended model. -/
theorem exists_model (history : History initial final records schemas)
    (primitives : Primitives initial) :
    ∃ M : HOL.HenkinModel.{0, 0, 1} AtomicTy Symbol, Intended M ∧
      ∀ formula ∈ schemaBackground schemas, M.models formula := by
  obtain ⟨family, standing⟩ := history.exists_family primitives
  obtain ⟨next, intended, _⟩ :=
    standing.exists_intended (fun _ _ => individualDomain) (fun _ => individualDomain)
  exact ⟨_, intended, family.equations next _⟩

/-- Every theorem that the logic derives from the records of a history is true in an intended
model: wherever its hypotheses hold, its conclusion holds. -/
theorem sound (history : History initial final records schemas)
    (primitives : Primitives initial) :
    ∃ M : HOL.HenkinModel.{0, 0, 1} AtomicTy Symbol, Intended M ∧
      ∀ fact, Derives (HOLLight.Rule (Recorded records)) fact →
        ∃ formula, Translates [] fact.sequent.concl.term .prop formula ∧
          ((∀ hypothesis ∈ translatedHypotheses fact.sequent.hyp, M.models hypothesis) →
            M.models formula) := by
  obtain ⟨M, intended, background⟩ := history.exists_model primitives
  refine ⟨M, intended, fun fact derived => ?_⟩
  obtain ⟨formula, translated, proof⟩ :=
    history.derived_provable primitives (fun _ known => known) derived
  refine ⟨formula, translated, fun hypotheses => ?_⟩
  refine provable_models proof M
    (HOL.HenkinModel.functionsRespectEqv_of_fullDomains M intended.full) ?_
  rintro sentence (known | assumed)
  · exact background sentence known
  · exact hypotheses sentence assumed

/-- A history never proves falsity. -/
theorem consistent (history : History initial final records schemas)
    (primitives : Primitives initial) {fact : Theorem}
    (derived : Derives (HOLLight.Rule (Recorded records)) fact) (closed : fact.sequent.hyp = ∅) :
    ¬ Translates [] fact.sequent.concl.term .prop PrimitiveSentences.falsityFormula := by
  intro falsity
  obtain ⟨M, intended, models⟩ := history.sound primitives
  obtain ⟨formula, translated, holds⟩ := models fact derived
  cases eq_of_heq (translated.unique falsity).2
  refine falsity_refuted intended.full (holds ?_)
  rintro hypothesis ⟨term, member, _⟩
  rw [closed] at member
  exact absurd member (Finset.notMem_empty _)

/-- A sentence that is false in the intended models cannot be assumed after any history. -/
theorem not_assumable (history : History initial final records schemas)
    (primitives : Primitives initial) {formula : HOL.ClosedFormula Symbol}
    (refuted : ∀ M : HOL.HenkinModel.{0, 0, 1} AtomicTy Symbol, Intended M → ¬ M.models formula) :
    ¬ ∀ M : HOL.HenkinModel.{0, 0, 1} AtomicTy Symbol, Intended M →
      (∀ earlier ∈ schemaBackground schemas, M.models earlier) → M.models formula := by
  intro valid
  obtain ⟨M, intended, background⟩ := history.exists_model primitives
  exact refuted M intended (valid M intended background)

end History

namespace Controls

open DefinitionAdapters.ContextControls (coreContext)
open DefinitionHistoryModels.Controls (polymorphicDefinitions polymorphicAliasResult)
open UniformTypeDefinitionFamily.Controls UniformTypeDefinitionModels.Controls
open StandardTheoryInterpretation (Source.ontoResult referenceHistory)
open SourceProfileModels (definitionSchemas commitmentSchemas referenceSchemas sentences)

/-- A model of constant definitions is its own extension by them. -/
theorem extension_eq_of_models {initial final : TheoryContext}
    (definitions : ConstantHistory initial final) (primitives : Primitives initial)
    (M : HOL.HenkinModel.{0, 0, w + 1} AtomicTy Symbol) (full : M.FullDomains)
    (holds : ∀ result ∈ definitions.records, ∀ substitution : TypeSubst,
      M.models (HOL.mapTypes substitution.baseInstance substitution.symbolInstance
        (constantSchema result))) :
    definitions.extendModel M = M := by
  induction definitions with
  | nil => rfl
  | snoc prior _ _ _ result accepted ih =>
      change ConstantAdmission.sourceExtension result (prior.extendModel M) = M
      rw [ih fun earlier member => holds earlier (List.mem_append_left _ member)]
      exact DefinitionHistorySchemas.constant_extension_eq_of_schema accepted _
        (prior.includes.2 _ _ primitives.equalityRegistered) M full
        (holds result (List.mem_append_right _ List.mem_cons_self))

/-- Extensionality, choice and infinity are true in every intended model of the nine definitions
that they are written with. -/
theorem axioms_valid (M : HOL.HenkinModel.{0, 0, 1} AtomicTy Symbol) (intended : Intended M)
    (definitions : ∀ formula ∈ schemaBackground definitionSchemas, M.models formula) :
    ∀ sentence ∈ sentences, M.models sentence.formula := by
  have fixed : StandardTheoryInterpretation.Interpretation.ontoModel M = M :=
    (StandardTheoryInterpretation.referenceHistory_model M intended.full).symm.trans
      (extension_eq_of_models referenceHistory SourceProfileModels.primitives M intended.full
        fun result member substitution => definitions _
          ⟨_, List.mem_map.mpr ⟨result, member, rfl⟩, .image substitution .original⟩)
  have extensionality := StandardTheoryInterpretation.Interpretation.ontoModel_models_eta M
    intended.full (Ty.var (Name.global "A")).toHOL (Ty.var (Name.global "B")).toHOL
  have choice := StandardTheoryInterpretation.Interpretation.ontoModel_models_selection M
    intended.full (.var (Name.global "A")) (intended.chooses _)
  have infinity := StandardTheoryInterpretation.Interpretation.ontoModel_models_infinity M
    intended.full intended.infinite.some
  rw [fixed] at extensionality choice infinity
  intro sentence member
  simp only [sentences, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · refine SourceProfileModels.SourceSentence.models_of_direct _ _ ?_ M intended.full extensionality
    change Translates [] (StandardTheoryInterpretation.Source.etaAxiom.toDB []) .prop _
    simpa only [TypeCorrectTermSubstitution.ofTypes, TermSubst.typeInstance_identity,
      TypeSubst.apply_empty] using
        StandardTheoryInterpretation.Raw.etaAxiom_translated TypeSubst.empty
  · refine SourceProfileModels.SourceSentence.models_of_direct _ _ ?_ M intended.full choice
    change Translates [] (StandardTheoryInterpretation.Source.selectionAxiom.toDB []) .prop _
    simpa only [TypeCorrectTermSubstitution.ofTypes, TermSubst.typeInstance_identity,
      TypeSubst.apply_empty] using
        StandardTheoryInterpretation.Raw.selectionAxiom_translated TypeSubst.empty
  · refine SourceProfileModels.SourceSentence.models_of_direct _ _ ?_ M intended.full infinity
    change Translates [] (StandardTheoryInterpretation.Source.infinityAxiom.toDB []) .prop _
    simpa only [TypeCorrectTermSubstitution.ofTypes, TermSubst.typeInstance_identity]
      using StandardTheoryInterpretation.Raw.infinityAxiom_translated TypeSubst.empty

/-- A sentence as an axiom. -/
def assumption (sentence : SourceProfileModels.SourceSentence) : Theorem :=
  Theorem.axiomResult sentence.sequent
    ⟨sentence.boolean, fun _ member => absurd member (Finset.notMem_empty _)⟩

/-- The theory that HOL Light starts from.  Over `bool`, `fun` and `=` it declares the individuals
and `@`, makes nine definitions, and assumes extensionality, choice and infinity. -/
theorem base_theory : History coreContext Source.ontoResult.context
    (referenceHistory.records.map (·.output.definitionTheorem) ++ sentences.map assumption)
    referenceSchemas := by
  have declared : History coreContext SourceProfile.primitiveContext [] [] :=
    (History.nil.typeOperator individualOperator 0 _).symbol selectionConstant _
      SourceProfile.selection_schema_formed (fun _ => ⟨_, rfl⟩) _
  have defined := declared.define referenceHistory
  have valid (extra : List (HOL.ClosedFormula Symbol)) (sentence) (member : sentence ∈ sentences)
      (M : HOL.HenkinModel.{0, 0, 1} AtomicTy Symbol) (intended : Intended M)
      (known : ∀ earlier ∈ schemaBackground (definitionSchemas ++ extra), M.models earlier) :
      M.models sentence.formula :=
    axioms_valid M intended
      (fun earlier present => known earlier (History.background_append _ _ present)) sentence member
  have extensionality := defined.assume (assumption SourceProfileModels.etaSourceSentence) _
    SourceProfileModels.etaSourceSentence.translated SourceProfileModels.eta_formed
    SourceProfileModels.eta_closed
    (by simpa [definitionSchemas] using valid [] _ (by simp [sentences]))
  have choice := extensionality.assume (assumption SourceProfileModels.selectionSourceSentence) _
    SourceProfileModels.selectionSourceSentence.translated SourceProfileModels.selection_formed
    SourceProfileModels.selection_closed
    (by simpa [definitionSchemas] using valid [SourceProfileModels.etaSourceSentence.formula]
          SourceProfileModels.selectionSourceSentence (by simp [sentences]))
  have infinity := choice.assume (assumption SourceProfileModels.infinitySourceSentence) _
    SourceProfileModels.infinitySourceSentence.translated SourceProfileModels.infinity_formed
    SourceProfileModels.infinity_closed
    (by simpa [definitionSchemas] using valid [SourceProfileModels.etaSourceSentence.formula,
          SourceProfileModels.selectionSourceSentence.formula]
          SourceProfileModels.infinitySourceSentence (by simp [sentences]))
  simpa [referenceSchemas, definitionSchemas, commitmentSchemas, sentences] using infinity

/-- The type of the functions `bool → bool` that equal the identity, a defined type. -/
def definedType : Ty := sourceCarrierType polymorphicRequest booleanInstance

/-- A constant of the defined type. -/
def element : Const := .mk (Name.global "element") .undefined

/-- The name of the constant is new. -/
theorem element_fresh : .constant (constantName element) ∉ polymorphicResult.context.names := by
  have type : polymorphicResult.context.names =
      extendTypeNames polymorphicAliasResult.context.names polymorphicRequest :=
    (admitTypeInTheory_result
      (admitSourceTypeInTheory_result polymorphic_result_admitted).2.1).2.2.2.2.1
  rw [type, (admitConstantInTheory_result (result := polymorphicAliasResult)
      (Option.some_get DefinitionHistoryModels.Controls.polymorphic_alias_admission).symm).2.2.2.1,
    (admitConstantInTheory_result (result := ModelInterpretation.Controls.polymorphicIdentityResult)
      (Option.some_get
        ModelInterpretation.Controls.polymorphicIdentity_definition_admitted).symm).2.2.2.1]
  simp [element, extendTypeNames, polymorphicRequest, ContextControls.coreContext,
    ContextControls.baseContext, ContextControls.booleanContext, TheoryContext.addConstant,
    TheoryContext.addTypeOperator, TheoryContext.empty, operatorName, constantName, Const.equality,
    TypeOp.function, TypeOp.bool, Name.global]

/-- A constant is declared at a type that was defined before: two definitions, a type definition, a
declaration. -/
theorem declared_at_defined_type : ∃ records schemas, History coreContext
    (polymorphicResult.context.addConstant element definedType boolean_carrier_formed element_fresh)
    records schemas :=
  ⟨_, _, ((History.nil.define polymorphicDefinitions).defineType
    MixedDefinitionModelFamily.Controls.primitives polymorphicCertificates polymorphicRequest
    polymorphicResult polymorphic_result_admitted (fun _ impossible => False.elim impossible)
    polymorphic_existence_derived).symbol element definedType boolean_carrier_formed
    (fun same => by simp [element, selectionConstant, Name.global] at same) element_fresh⟩

/-- That declaration cannot come first: before the type definition its type is not formed. -/
theorem definedType_not_formed :
    ¬ TypeFormed polymorphicAliasResult.context.signature definedType := by
  intro formed
  simp only [definedType, sourceCarrierType, TypeFormed,
    admitted_operator_fresh polymorphic_result_admitted] at formed
  exact nomatch formed.1

/-- There is at most one individual. -/
def oneIndividual : HOL.ClosedFormula Symbol :=
  .all (σ := .base individualBase) (.all (σ := .base individualBase)
    (.eq (.var (.vs .vz)) (.var .vz)))

/-- The sentence is consistent: it holds in a full model in which `@` chooses. -/
theorem oneIndividual_consistent : ∃ M : HOL.HenkinModel.{0, 0, 1} AtomicTy Symbol,
    M.FullDomains ∧ (∀ operand, M.models (selectionFormula operand)) ∧ M.models oneIndividual := by
  let point : Domain.{0} := ⟨PUnit, .unit⟩
  let M := initialModel (fun _ _ => point) (fun _ => point)
  have carrier : M.Carrier individualBase = PUnit := by
    simp [M, point, initialModel, ModelInterpretation.model, TypeFamilySemantics.model,
      HOL.HenkinModel.standard, atomicCarrier, individualBase, individualOperator,
      primitiveFamilies, TypeOp.bool, TypeOp.function, TypeOp.same, Name.global]
  have single : Subsingleton (M.Carrier individualBase) := by rw [carrier]; infer_instance
  exact ⟨M, initialModel_fullDomains _ _, initialModel_models_selection _ _,
    fun _ _ _ _ => single.elim _ _⟩

/-- Yet no history may assume it, because the individuals of the intended models are infinite in
number. -/
theorem oneIndividual_refused {initial final : TheoryContext} {records : List Theorem}
    {schemas : List (HOL.ClosedFormula Symbol)} (history : History initial final records schemas)
    (primitives : Primitives initial) :
    ¬ ∀ M : HOL.HenkinModel.{0, 0, 1} AtomicTy Symbol, Intended M →
      (∀ earlier ∈ schemaBackground schemas, M.models earlier) → M.models oneIndividual := by
  refine history.not_assumable primitives fun M intended holds => ?_
  obtain ⟨witness⟩ := intended.infinite
  exact witness.omitted_not_image witness.omitted
    (holds (witness.successor witness.omitted) (M.base_mem _ _) witness.omitted (M.base_mem _ _))

end Controls

end Mettapedia.Languages.HOLLight.DeclarationHistory
