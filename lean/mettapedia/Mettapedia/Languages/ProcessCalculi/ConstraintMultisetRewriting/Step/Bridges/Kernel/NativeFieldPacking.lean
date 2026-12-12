module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Bridges.Kernel.NativeFieldMeaning
public import Mettapedia.Languages.HOLLight.SourceProducts

@[expose] public section

/-!
# Source product packing of the fields

The state nests its fields by source products: one product per field before the last, each using the
contract's pair and projection symbols at the field's type and at the type of the nesting of the fields
after it. Their interpretation is obtained from exact source projection and reconstruction readings in
one accepted history. No representation of a source product as Lean pairs, or atomicity of an arbitrary
source operator, is assumed.

Equal packed states then determine equal semantic field values. This is a boundary lemma for successive
calls, not a certificate-ingress procedure, a record-stream execution theorem or a native memory-layout
refinement. Concrete projection-law reads remain separate from these conditional results.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Bridges.Kernel.NativeFieldPacking

open Mettapedia.Logic Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open ProofExecution TypeFamilySemantics NativeFieldSchema

universe w

variable {Field : Type} [FieldIndex Field]

def productSignature (R : RecordSignature Field) (first second pair : Ty) : SourceProducts.Signature where
  first := first.toHOL
  second := second.toHOL
  pair := pair.toHOL
  constructor := .const (.constant R.pair (.function first (.function second pair))
    (by simp only [Ty.toHOL_function]))
  left := .const (.constant R.first (.function pair first)
    (by simp only [Ty.toHOL_function]))
  right := .const (.constant R.second (.function pair second)
    (by simp only [Ty.toHOL_function]))

/-- **The product at a cell of a nesting**: the field there, and the nesting of the fields after it. -/
def productAt (R : RecordSignature Field) (fields : List Field) (index : Fin fields.length) :
    SourceProducts.Signature :=
  productSignature R (R.type fields[index]) (R.nest (fields.drop (index.val + 1)))
    (R.nest (fields.drop index.val))

/-- The cells of the nesting of the state: one per field before the last, outermost first. -/
abbrev ProductIndex (Field : Type) [FieldIndex Field] := Fin (FieldIndex.front (Field := Field)).length

/-- The products that nest the state, outermost first; the last holds the last two fields. -/
def products (R : RecordSignature Field) : ProductIndex Field → SourceProducts.Signature :=
  productAt R FieldIndex.front

structure Indices where
  first : Nat
  second : Nat
  pair : Nat

def readProduct? (signature : SourceProducts.Signature) (state : Registered.State)
    (indices : Indices) : Option (SourceProducts.Readings signature state) := do
  return ⟨← ExactFormulaReadback.read? state indices.first signature.firstLaw,
    ← ExactFormulaReadback.read? state indices.second signature.secondLaw,
    ← ExactFormulaReadback.read? state indices.pair signature.pairLaw⟩

structure Readings (R : RecordSignature Field) (state : Registered.State) where
  laws : (index : ProductIndex Field) → SourceProducts.Readings (products R index) state

abbrev Fields (R : RecordSignature Field) (model : HOL.HenkinModel.{0,0,w+1} AtomicTy Symbol) :=
  (field : Field) → HOL.Ty.denote.{0,w+1} model.Carrier (R.fieldType field)

noncomputable def denoteFields {R : RecordSignature Field}
    (model : HOL.HenkinModel.{0,0,w+1} AtomicTy Symbol) {context : HOL.Ctx AtomicTy}
    (fields : (field : Field) → HOL.Term Symbol context (R.fieldType field))
    (values : model.Valuation context) : Fields R model :=
  fun field => model.denote (fields field) @values

/-- The semantic nesting of the fields `fields`, then the last field, by the products' constructors. -/
noncomputable def semanticPackFrom (R : RecordSignature Field)
    (model : HOL.HenkinModel.{0,0,w+1} AtomicTy Symbol) (values : Fields R model) :
    (fields : List Field) → HOL.Ty.denote.{0,w+1} model.Carrier (R.nest fields).toHOL
  | [] => values FieldIndex.last
  | field :: rest =>
      (productSignature R (R.type field) (R.nest rest) (R.nest (field :: rest))).construct model
        (values field) (semanticPackFrom R model values rest)

noncomputable def semanticPack (R : RecordSignature Field)
    (model : HOL.HenkinModel.{0,0,w+1} AtomicTy Symbol)
    (fields : Fields R model) : R.signature.State model :=
  semanticPackFrom R model fields FieldIndex.front

theorem packFrom_denote (R : RecordSignature Field)
    (model : HOL.HenkinModel.{0,0,w+1} AtomicTy Symbol) {context : HOL.Ctx AtomicTy}
    (fields : (field : Field) → HOL.Term Symbol context (R.fieldType field))
    (values : model.Valuation context) : ∀ list : List Field,
    model.denote (packFrom R fields list) @values =
      semanticPackFrom R model (denoteFields model fields @values) list
  | [] => rfl
  | field :: rest => by
      have later := packFrom_denote R model fields values rest
      change model.denote (pairConstant R field rest) @values (model.denote (fields field) @values)
          (model.denote (packFrom R fields rest) @values) = _
      rw [later]
      rfl

theorem pack_denote (R : RecordSignature Field)
    (model : HOL.HenkinModel.{0,0,w+1} AtomicTy Symbol) {context : HOL.Ctx AtomicTy}
    (fields : (field : Field) → HOL.Term Symbol context (R.fieldType field))
    (values : model.Valuation context) :
    model.denote (pack R fields) @values = semanticPack R model (denoteFields model fields @values) :=
  packFrom_denote R model fields values FieldIndex.front

theorem received_constructor_injective (product : SourceProducts.Signature)
    (commands : List Registered.Command) (state : Registered.State)
    (accepted : Registered.replayFrom SourceProfileModels.policy
      (Registered.empty SourceProfile.primitiveContext) commands = some state)
    (readings : SourceProducts.Readings product state)
    (other : OperatorFamilies.{w}) (assignment : Assignment.{w}) :
    let model := (SourceProfileModels.sourceReplayFrame commands state accepted).frame.model other assignment
    ∀ first second otherFirst otherSecond,
      product.construct model first second = product.construct model otherFirst otherSecond →
        first = otherFirst ∧ second = otherSecond := by
  dsimp only
  let equivalence := SourceProducts.receivedEquivalence product commands state accepted readings other assignment
  intro first second otherFirst otherSecond same
  change equivalence.symm (first, second) = equivalence.symm (otherFirst, otherSecond) at same
  have pairs := equivalence.symm.injective same
  exact ⟨congrArg Prod.fst pairs, congrArg Prod.snd pairs⟩

/-- **Nestings determine their fields**: in a model where the constructor of every cell is injective,
equal semantic nestings of `fields`, then the last field, have equal values at those fields and at the
last. -/
theorem semanticPackFrom_injective_of (R : RecordSignature Field)
    (model : HOL.HenkinModel.{0,0,w+1} AtomicTy Symbol) :
    ∀ (fields : List Field),
      (∀ (index : Fin fields.length) first second otherFirst otherSecond,
        (productAt R fields index).construct model first second =
            (productAt R fields index).construct model otherFirst otherSecond →
          first = otherFirst ∧ second = otherSecond) →
      ∀ first second : Fields R model,
        semanticPackFrom R model first fields = semanticPackFrom R model second fields →
          (∀ field ∈ fields, first field = second field) ∧
            first FieldIndex.last = second FieldIndex.last
  | [], _, _, _, same => ⟨fun _ member => absurd member List.not_mem_nil, same⟩
  | field :: rest, injective, first, second, same => by
      have outer := injective ⟨0, Nat.succ_pos _⟩ _ _ _ _ same
      have inner := semanticPackFrom_injective_of R model rest
        (fun index => injective index.succ) first second outer.2
      refine ⟨fun other member => ?_, inner.2⟩
      rcases List.mem_cons.mp member with rfl | later
      · exact outer.1
      · exact inner.1 other later

/-- In a model where the constructor of every product of the state is injective, the semantic packing
of the fields is injective. -/
theorem semanticPack_injective_of (R : RecordSignature Field)
    (model : HOL.HenkinModel.{0,0,w+1} AtomicTy Symbol)
    (injective : ∀ (index : ProductIndex Field) first second otherFirst otherSecond,
      (products R index).construct model first second =
          (products R index).construct model otherFirst otherSecond →
        first = otherFirst ∧ second = otherSecond) :
    Function.Injective (semanticPack R model) := by
  intro first second same
  have equal := semanticPackFrom_injective_of R model FieldIndex.front injective first second same
  funext field
  rcases List.mem_append.mp (FieldIndex.complete field) with front | last
  · exact equal.1 field front
  · rw [List.mem_singleton.mp last]
    exact equal.2

/-- **Nestings determine their fields** in the model of one accepted history, where the product laws
of every cell are read. -/
theorem semanticPackFrom_injective (R : RecordSignature Field)
    (commands : List Registered.Command) (state : Registered.State)
    (accepted : Registered.replayFrom SourceProfileModels.policy
      (Registered.empty SourceProfile.primitiveContext) commands = some state)
    (other : OperatorFamilies.{w}) (assignment : Assignment.{w}) :
    let model := (SourceProfileModels.sourceReplayFrame commands state accepted).frame.model other assignment
    ∀ (fields : List Field),
      ((index : Fin fields.length) → SourceProducts.Readings (productAt R fields index) state) →
      ∀ first second : Fields R model,
        semanticPackFrom R model first fields = semanticPackFrom R model second fields →
          (∀ field ∈ fields, first field = second field) ∧
            first FieldIndex.last = second FieldIndex.last := by
  dsimp only
  intro fields readings
  exact semanticPackFrom_injective_of R _ fields fun index =>
    received_constructor_injective _ commands state accepted (readings index) other assignment

theorem semanticPack_injective (R : RecordSignature Field)
    (commands : List Registered.Command) (state : Registered.State)
    (accepted : Registered.replayFrom SourceProfileModels.policy
      (Registered.empty SourceProfile.primitiveContext) commands = some state)
    (readings : Readings R state)
    (other : OperatorFamilies.{w}) (assignment : Assignment.{w}) :
    let model := (SourceProfileModels.sourceReplayFrame commands state accepted).frame.model other assignment
    Function.Injective (semanticPack R model) :=
  semanticPack_injective_of R _ fun index =>
    received_constructor_injective _ commands state accepted (readings.laws index) other assignment

theorem pack_fields_iff (R : RecordSignature Field)
    (commands : List Registered.Command) (state : Registered.State)
    (accepted : Registered.replayFrom SourceProfileModels.policy
      (Registered.empty SourceProfile.primitiveContext) commands = some state)
    (readings : Readings R state)
    (other : OperatorFamilies.{w}) (assignment : Assignment.{w}) :
    let model := (SourceProfileModels.sourceReplayFrame commands state accepted).frame.model other assignment
    ∀ {firstContext secondContext : HOL.Ctx AtomicTy}
      (first : (field : Field) → HOL.Term Symbol firstContext (R.fieldType field))
      (second : (field : Field) → HOL.Term Symbol secondContext (R.fieldType field))
      (firstValues : model.Valuation firstContext) (secondValues : model.Valuation secondContext),
      model.denote (pack R first) @firstValues = model.denote (pack R second) @secondValues ↔
        ∀ field, model.denote (first field) @firstValues = model.denote (second field) @secondValues := by
  dsimp only
  intro firstContext secondContext first second firstValues secondValues
  rw [pack_denote, pack_denote]
  constructor
  · intro same field
    exact congrFun (semanticPack_injective R commands state accepted readings other assignment same) field
  · intro same
    exact congrArg (semanticPack R _) (funext same)

theorem different_field_refused (R : RecordSignature Field)
    (commands : List Registered.Command) (state : Registered.State)
    (accepted : Registered.replayFrom SourceProfileModels.policy
      (Registered.empty SourceProfile.primitiveContext) commands = some state)
    (readings : Readings R state)
    (other : OperatorFamilies.{w}) (assignment : Assignment.{w}) :
    let model := (SourceProfileModels.sourceReplayFrame commands state accepted).frame.model other assignment
    ∀ {firstContext secondContext : HOL.Ctx AtomicTy}
      (first : (field : Field) → HOL.Term Symbol firstContext (R.fieldType field))
      (second : (field : Field) → HOL.Term Symbol secondContext (R.fieldType field))
      (firstValues : model.Valuation firstContext) (secondValues : model.Valuation secondContext)
      (field : Field),
      model.denote (first field) @firstValues ≠ model.denote (second field) @secondValues →
        model.denote (pack R first) @firstValues ≠ model.denote (pack R second) @secondValues := by
  dsimp only
  intro firstContext secondContext first second firstValues secondValues field different same
  exact different ((pack_fields_iff R commands state accepted readings other assignment
    first second firstValues secondValues).mp same field)

/-- An equality at a successive-call state boundary transports every actual
field label. The target frame and knowledge have not been reset here. -/
theorem successive_call_cells [DecidableEq Field] {n : Nat} (R : RecordSignature Field)
    (table : Fin n → Syntax R)
    (commands : List Registered.Command) (state : Registered.State)
    (accepted : Registered.replayFrom SourceProfileModels.policy
      (Registered.empty SourceProfile.primitiveContext) commands = some state)
    (readings : Readings R state)
    (other : OperatorFamilies.{w}) (assignment : Assignment.{w}) :
    let model := (SourceProfileModels.sourceReplayFrame commands state accepted).frame.model other assignment
    ∀ (first second : Fin n)
      (firstValues : model.Valuation ((table first).locals.map Ty.toHOL))
      (secondValues : model.Valuation ((table second).locals.map Ty.toHOL)),
      model.denote (pack R (table first).after) @firstValues =
        model.denote (pack R (table second).before) @secondValues →
      ∀ field, cell table model (table first).after field @firstValues =
        cell table model (table second).before field @secondValues := by
  dsimp only
  intro first second firstValues secondValues same field
  have fields := (pack_fields_iff R commands state accepted readings other assignment
    (table first).after (table second).before firstValues secondValues).mp same field
  simp only [cell, fields]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Bridges.Kernel.NativeFieldPacking
