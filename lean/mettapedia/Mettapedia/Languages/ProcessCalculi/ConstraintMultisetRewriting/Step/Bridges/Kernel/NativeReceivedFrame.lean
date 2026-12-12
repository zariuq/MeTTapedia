module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Bridges.Kernel.NativeInstanceFields
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Bridges.Kernel.NativeFieldPacking
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Bridges.Kernel.SourceProofSuffix
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Bridges.Kernel.NativeProductClosure

/-!
# Native readback in one explicitly carried source frame

The frame is an input throughout. Exact source facts are interpreted in this
one model, including facts earned by a proof-only suffix. No fresh replay-frame
choice is made between the instance, field and product meanings.
-/


@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Bridges.Kernel.NativeReceivedFrame

open Mettapedia.Logic Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open ProofExecution TypeFamilySemantics NativeFieldSchema

universe w

variable {Field : Type} [DecidableEq Field] [FieldIndex Field] {n : Nat}

theorem meanings {state : Registered.State} (profile : SourceProfileModels.ProfileFrame.{w} state)
    (other : OperatorFamilies.{w}) (assignment : Assignment.{w}) :
    ReferenceBooleanSemantics.Meanings (profile.frame.model other assignment) :=
  ReferenceBooleanSemantics.meanings_of_invariant _ profile.invariant other assignment

theorem instance_meaning {state : Registered.State} (profile : SourceProfileModels.ProfileFrame.{w} state)
    {native : NativeClauseReadback.Signature} (contract : NativeInstanceReadback.Signature native)
    (reading : NativeInstanceReadback.Reading contract state)
    (other : OperatorFamilies.{w}) (assignment : Assignment.{w}) :
    let model := profile.frame.model other assignment
    ∀ allow source record effect target, contract.instanceValue model allow source record effect target ↔
      native.stepValue model source record target ∧
      target = contract.resultValue model source record effect ∧ (allow source record effect).down := by
  exact (contract.equation_meaning (profile.frame.model other assignment)
    (profile.frame.model_fullDomains other assignment) (meanings profile other assignment)).mp
    (ExactFormulaReadback.read_models profile.frame other assignment _ reading.equation)

theorem cases_meaning {state : Registered.State} (profile : SourceProfileModels.ProfileFrame.{w} state)
    (native : NativeClauseReadback.Signature) (clauses : List native.Clause)
    (reading : NativeClauseReadback.Reading native clauses state)
    (other : OperatorFamilies.{w}) (assignment : Assignment.{w}) :
    let model := profile.frame.model other assignment
    ∀ source record target, native.stepValue model source record target ↔
      ∃ clause ∈ clauses, native.admitsClause model clause source record target := by
  have disjunction := SourceDisjunction.equation_meaning native.disjunction
    (profile.frame.model other assignment) (profile.frame.model_fullDomains other assignment)
    (meanings profile other assignment)
    (ExactFormulaReadback.read_models profile.frame other assignment _ reading.disjunction)
  exact (native.equation_meaning (profile.frame.model other assignment)
    (profile.frame.model_fullDomains other assignment) (meanings profile other assignment)
    disjunction clauses).mp
    (ExactFormulaReadback.read_models profile.frame other assignment _ reading.fact)

omit [DecidableEq Field] in
theorem field_cases {state : Registered.State} (profile : SourceProfileModels.ProfileFrame.{w} state)
    (R : RecordSignature Field) (logical : NativeFieldMeaning.LogicalOperations R) (table : Fin n → Syntax R)
    (reading : NativeClauseReadback.Reading (R.signature) (NativeFieldMeaning.clauses table) state)
    (other : OperatorFamilies.{w}) (assignment : Assignment.{w}) :
    let model := profile.frame.model other assignment
    ∀ source record target, (R.signature).stepValue model source record target ↔
      ∃ index values, NativeFieldMeaning.Realizes model (table index) source record target values := by
  dsimp only
  intro source record target
  rw [cases_meaning profile (R.signature) (NativeFieldMeaning.clauses table) reading other assignment]
  constructor
  · rintro ⟨clause, member, holds⟩
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
    exact ⟨index, (NativeFieldMeaning.sourceClause_meaning (profile.frame.model other assignment)
      logical (profile.frame.model_fullDomains other assignment) (meanings profile other assignment)
      (table index) source record target).mp holds⟩
  · rintro ⟨index, values, holds⟩
    exact ⟨(table index).sourceClause, List.mem_ofFn.mpr ⟨index, rfl⟩,
      (NativeFieldMeaning.sourceClause_meaning (profile.frame.model other assignment)
        logical (profile.frame.model_fullDomains other assignment) (meanings profile other assignment)
        (table index) source record target).mpr ⟨values, holds⟩⟩

theorem prepared_instance {state : Registered.State} (profile : SourceProfileModels.ProfileFrame.{w} state)
    {R : RecordSignature Field} (table : Fin n → Syntax R)
    (contract : NativeInstanceReadback.Signature (R.signature))
    (logical : NativeFieldMeaning.LogicalOperations R)
    (cases : NativeClauseReadback.Reading (R.signature) (NativeFieldMeaning.clauses table) state)
    (reading : NativeInstanceReadback.Reading contract state)
    (other : OperatorFamilies.{w}) (assignment : Assignment.{w}) (generation : Field → Nat) :
    let model := profile.frame.model other assignment
    let domains := NativeFieldExecution.sourceDomains profile.frame other assignment
    ∀ allow source record effect target, contract.instanceValue model allow source record effect target ↔
      NativeInstanceFields.preparedAdmits table contract model domains
        (NativeInstanceFields.sourcePacks table model) allow generation source record effect target := by
  dsimp only
  intro allow source record effect target
  rw [instance_meaning profile contract reading other assignment]
  rw [field_cases profile R logical table cases other assignment]
  exact NativeInstanceFields.adapter_admission_iff table contract _ _
    (NativeInstanceFields.sourcePacks table _) allow generation source record effect target

theorem product_models {state : Registered.State} (profile : SourceProfileModels.ProfileFrame.{w} state)
    (product : SourceProducts.Signature) (reading : SourceProducts.Readings product state)
    (other : OperatorFamilies.{w}) (assignment : Assignment.{w}) :
    let model := profile.frame.model other assignment
    model.models product.firstLaw ∧ model.models product.secondLaw ∧ model.models product.pairLaw :=
  ⟨ExactFormulaReadback.read_models profile.frame other assignment _ reading.first,
    ExactFormulaReadback.read_models profile.frame other assignment _ reading.second,
    ExactFormulaReadback.read_models profile.frame other assignment _ reading.pair⟩

theorem constructor_injective {state : Registered.State} (profile : SourceProfileModels.ProfileFrame.{w} state)
    (product : SourceProducts.Signature) (reading : SourceProducts.Readings product state)
    (other : OperatorFamilies.{w}) (assignment : Assignment.{w}) :
    let model := profile.frame.model other assignment
    ∀ first second otherFirst otherSecond,
      product.construct model first second = product.construct model otherFirst otherSecond →
        first = otherFirst ∧ second = otherSecond := by
  dsimp only
  have laws := product_models profile product reading other assignment
  let equivalence := product.equivalence (profile.frame.model other assignment)
    (profile.frame.model_fullDomains other assignment) (meanings profile other assignment)
    laws.1 laws.2.1 laws.2.2
  intro first second otherFirst otherSecond same
  change equivalence.symm (first, second) = equivalence.symm (otherFirst, otherSecond) at same
  have pairs := equivalence.symm.injective same
  exact ⟨congrArg Prod.fst pairs, congrArg Prod.snd pairs⟩

noncomputable def productFrame {before : Registered.State} {R : RecordSignature Field}
    (profile : SourceProfileModels.ProfileFrame.{w} before) (result : NativeProductClosure.Result before R) :
    SourceProfileModels.ProfileFrame.{w} result.after :=
  SourceProofSuffix.carry profile result.instances result.nodes result.replayed

omit [DecidableEq Field] in
theorem productFrame_model {before : Registered.State} {R : RecordSignature Field}
    (profile : SourceProfileModels.ProfileFrame.{w} before) (result : NativeProductClosure.Result before R)
    (other : OperatorFamilies.{w}) (assignment : Assignment.{w}) :
    (productFrame profile result).frame.model other assignment = profile.frame.model other assignment :=
  SourceProofSuffix.carry_model profile result.instances result.nodes result.replayed other assignment

noncomputable def retainInstance {before : Registered.State} {R : RecordSignature Field}
    (result : NativeProductClosure.Result before R) {native : NativeClauseReadback.Signature}
    (contract : NativeInstanceReadback.Signature native) (reading : NativeInstanceReadback.Reading contract before) :
    NativeInstanceReadback.Reading contract result.after where
  equation := SourceProofSuffix.retain_read result.instances result.nodes result.replayed reading.equation
  effect := SourceProofSuffix.retain_read result.instances result.nodes result.replayed reading.effect

noncomputable def retainCases {before : Registered.State} {R : RecordSignature Field}
    (result : NativeProductClosure.Result before R) (native : NativeClauseReadback.Signature)
    (clauses : List native.Clause) (reading : NativeClauseReadback.Reading native clauses before) :
    NativeClauseReadback.Reading native clauses result.after where
  disjunction := SourceProofSuffix.retain_read result.instances result.nodes result.replayed reading.disjunction
  fact := SourceProofSuffix.retain_read result.instances result.nodes result.replayed reading.fact

theorem prepared_after_products {before : Registered.State}
    (profile : SourceProfileModels.ProfileFrame.{w} before) {R : RecordSignature Field}
    (result : NativeProductClosure.Result before R) (table : Fin n → Syntax R)
    (contract : NativeInstanceReadback.Signature (R.signature))
    (logical : NativeFieldMeaning.LogicalOperations R)
    (cases : NativeClauseReadback.Reading (R.signature) (NativeFieldMeaning.clauses table) before)
    (reading : NativeInstanceReadback.Reading contract before)
    (other : OperatorFamilies.{w}) (assignment : Assignment.{w}) (generation : Field → Nat) :
    let final := productFrame profile result
    let model := final.frame.model other assignment
    let domains := NativeFieldExecution.sourceDomains final.frame other assignment
    ∀ allow source record effect target, contract.instanceValue model allow source record effect target ↔
      NativeInstanceFields.preparedAdmits table contract model domains
        (NativeInstanceFields.sourcePacks table model) allow generation source record effect target :=
  prepared_instance (productFrame profile result) table contract logical
    (retainCases result (R.signature) (NativeFieldMeaning.clauses table) cases)
    (retainInstance result contract reading) other assignment generation

omit [DecidableEq Field] in
theorem packing_injective {state : Registered.State} (profile : SourceProfileModels.ProfileFrame.{w} state)
    (R : RecordSignature Field) (readings : NativeFieldPacking.Readings R state)
    (other : OperatorFamilies.{w}) (assignment : Assignment.{w}) :
    Function.Injective (NativeFieldPacking.semanticPack R (profile.frame.model other assignment)) :=
  NativeFieldPacking.semanticPack_injective_of R _ fun index =>
    constructor_injective profile (NativeFieldPacking.products R index) (readings.laws index) other assignment

omit [DecidableEq Field] in
theorem packing_after_products {before : Registered.State}
    (profile : SourceProfileModels.ProfileFrame.{w} before) {R : RecordSignature Field}
    (result : NativeProductClosure.Result before R)
    (other : OperatorFamilies.{w}) (assignment : Assignment.{w}) :
    Function.Injective (NativeFieldPacking.semanticPack R
      ((productFrame profile result).frame.model other assignment)) :=
  packing_injective (productFrame profile result) R result.readings other assignment

noncomputable section

/-- Semantic values and the meaning they realize are indexed by the same
actual frame. A second frame requires an explicit transport. -/
structure CallView {state : Registered.State} (profile : SourceProfileModels.ProfileFrame.{w} state)
    (native : NativeClauseReadback.Signature) (other : OperatorFamilies.{w}) (assignment : Assignment.{w})
    {R : RecordSignature Field} (table : Fin n → Syntax R)
    (packs : NativeInstanceFields.PackAdapter native table (profile.frame.model other assignment))
    (index : Fin n) where
  source : native.State (profile.frame.model other assignment)
  record : native.Record (profile.frame.model other assignment)
  target : native.State (profile.frame.model other assignment)
  locals : (profile.frame.model other assignment).Valuation ((table index).locals.map Ty.toHOL)
  realizes : source = packs.before index locals ∧ record = packs.record index locals ∧
    target = packs.after index locals ∧
    ((profile.frame.model other assignment).denote (table index).guard locals).down

def actualCallView {state : Registered.State} (profile : SourceProfileModels.ProfileFrame.{w} state)
    {R : RecordSignature Field} (table : Fin n → Syntax R) (index : Fin n)
    (other : OperatorFamilies.{w}) (assignment : Assignment.{w}) : Type (w+1) :=
  CallView profile (R.signature) other assignment table
    (NativeInstanceFields.sourcePacks table (profile.frame.model other assignment)) index

end

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Bridges.Kernel.NativeReceivedFrame
