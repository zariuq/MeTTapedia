module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Bridges.Kernel.NativeFieldReconstruction

@[expose] public section

/-!
# Source meaning of the field schemas

Existential openings retain every typed witness in the received case formula.
The source conjunction and existential constants are identified explicitly;
their meanings come from the replay model's preserved Boolean definitions.
No native transition predicate occurs in a schema guard.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Bridges.Kernel.NativeFieldMeaning

open Mettapedia.Logic Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open NativeClauseReadback NativeFieldSchema ReferenceBooleanSemantics
open ProofExecution TypeFamilySemantics

universe w

variable {Field : Type} [DecidableEq Field] [FieldIndex Field] {n : Nat}

structure LogicalOperations (R : RecordSignature Field) : Type where
  conjunction : R.conjunction = StandardTheoryInterpretation.Source.conjunctionConstant
  existential : R.existential = StandardTheoryInterpretation.Source.existentialConstant

def logicalOperations? (R : RecordSignature Field) : Option (LogicalOperations R) :=
  if conjunction : Const.same R.conjunction StandardTheoryInterpretation.Source.conjunctionConstant = true then
    if existential : Const.same R.existential StandardTheoryInterpretation.Source.existentialConstant = true then
      some ⟨(Const.same_eq_true_iff _ _).mp conjunction,
        (Const.same_eq_true_iff _ _).mp existential⟩
    else none
  else none

variable (model : HOL.HenkinModel.{0,0,w+1} AtomicTy Symbol)

def joinValues : {front tail : HOL.Ctx AtomicTy} →
    model.Valuation front → model.Valuation tail → model.Valuation (front ++ tail)
  | [], _, _, tail => tail
  | _ :: _, _, front, tail =>
      model.extend (joinValues (fun entry => front (.vs entry)) tail) (front .vz)

@[simp] theorem joinValues_left {front tail : HOL.Ctx AtomicTy}
    (first : model.Valuation front) (second : model.Valuation tail)
    {type : HOL.Ty AtomicTy} (entry : HOL.Var front type) :
    joinValues model first second (appendRightVar entry) = first entry := by
  induction entry with
  | vz => rfl
  | vs previous ih => exact ih (fun entry => first (.vs entry))

@[simp] theorem joinValues_right {front tail : HOL.Ctx AtomicTy}
    (first : model.Valuation front) (second : model.Valuation tail)
    {type : HOL.Ty AtomicTy} (entry : HOL.Var tail type) :
    joinValues model first second (prependVar front entry) = second entry := by
  induction front with
  | nil => rfl
  | cons type rest ih => exact ih (fun entry => first (.vs entry))

@[simp] theorem denote_appendRight {front tail : HOL.Ctx AtomicTy}
    (first : model.Valuation front) (second : model.Valuation tail)
    {type : HOL.Ty AtomicTy} (term : HOL.Term Symbol front type) :
    model.denote (HOL.rename (appendRightVar (tail := tail)) term)
      (joinValues model first second) = model.denote term first := by
  rw [HOL.Soundness.denote_rename]
  congr 1
  funext type entry
  exact joinValues_left model first second entry

@[simp] theorem denote_prependVar {front tail : HOL.Ctx AtomicTy}
    (first : model.Valuation front) (second : model.Valuation tail)
    {type : HOL.Ty AtomicTy} (entry : HOL.Var tail type) :
    model.denote (.var (prependVar front entry)) (joinValues model first second) =
      second entry :=
  joinValues_right model first second entry

omit [DecidableEq Field] [FieldIndex Field] in
theorem conjunction_meaning {R : RecordSignature Field} (logical : LogicalOperations R)
    (meanings : Meanings model) {context : HOL.Ctx AtomicTy}
    (left right : HOL.Formula Symbol context) (valuation : model.Valuation context) :
    (model.denote (NativeFieldSchema.conjunction R left right) valuation).down ↔
      (model.denote left valuation).down ∧ (model.denote right valuation).down := by
  have same : NativeFieldSchema.conjunction R left right =
      ReferenceBooleanSemantics.conjunction left right := by
    simp only [NativeFieldSchema.conjunction, ReferenceBooleanSemantics.conjunction,
      StandardTheoryInterpretation.Interpretation.Symbols.conjunction,
      StandardTheoryInterpretation.Source.conjunctionSchema, logical.conjunction]
  rw [same, denote_conjunction model meanings]

omit [DecidableEq Field] [FieldIndex Field] in
theorem existsOne_meaning {R : RecordSignature Field} (logical : LogicalOperations R)
    (full : model.FullDomains) (meanings : Meanings model)
    (type : Ty) {context : HOL.Ctx AtomicTy}
    (body : HOL.Formula Symbol (type.toHOL :: context)) (valuation : model.Valuation context) :
    (model.denote (existsOne R type body) valuation).down ↔
      ∃ value, (model.denote body (model.extend valuation value)).down := by
  have same : existsOne R type body = ReferenceBooleanSemantics.existential body := by
    simp only [existsOne, ReferenceBooleanSemantics.existential,
      StandardTheoryInterpretation.Interpretation.Symbols.existential,
      logical.existential, Ty.fromHOL_toHOL]
  rw [same, denote_existential model meanings]
  have admitted : ∀ type value, model.adm type value := full
  simp only [admitted, true_and]

omit [DecidableEq Field] [FieldIndex Field] in
theorem existsMany_meaning {R : RecordSignature Field} (logical : LogicalOperations R)
    (full : model.FullDomains) (meanings : Meanings model)
    (locals : List Ty) {context : HOL.Ctx AtomicTy}
    (body : HOL.Formula Symbol (locals.map Ty.toHOL ++ context))
    (valuation : model.Valuation context) :
    (model.denote (existsMany R locals body) valuation).down ↔
      ∃ localValues : model.Valuation (locals.map Ty.toHOL),
        (model.denote body (joinValues model localValues valuation)).down := by
  induction locals generalizing context with
  | nil =>
      constructor
      · intro holds
        exact ⟨NativeClauseReadback.Signature.empty model, holds⟩
      · rintro ⟨_, holds⟩
        exact holds
  | cons type rest ih =>
      change (model.denote (existsMany R rest (existsOne R type body)) valuation).down ↔ _
      rw [ih, exists_congr (fun _ => existsOne_meaning model logical full meanings _ _ _)]
      constructor
      · rintro ⟨later, first, holds⟩
        exact ⟨model.extend later first, holds⟩
      · rintro ⟨values, holds⟩
        exact ⟨(fun entry => values (.vs entry)), values .vz, holds⟩

theorem equation_meaning (full : model.FullDomains) {context : HOL.Ctx AtomicTy}
    {type : HOL.Ty AtomicTy} (left right : HOL.Term Symbol context type)
    (valuation : model.Valuation context) :
    (model.denote (.eq left right) valuation).down ↔
      model.denote left valuation = model.denote right valuation :=
  model.eqv_iff_eq_of_fullDomains full _ _

def Realizes {R : RecordSignature Field} (spec : Syntax R)
    (source : R.signature.State model) (record : R.signature.Record model)
    (target : R.signature.State model)
    (values : model.Valuation (spec.locals.map Ty.toHOL)) : Prop :=
  source = model.denote (pack R spec.before) values ∧
  record = model.denote spec.record values ∧
  target = model.denote (pack R spec.after) values ∧
  (model.denote spec.guard values).down

omit [DecidableEq Field] in
theorem sourceClause_meaning {R : RecordSignature Field} (logical : LogicalOperations R)
    (full : model.FullDomains) (meanings : Meanings model) (spec : Syntax R)
    (source : R.signature.State model) (record : R.signature.Record model)
    (target : R.signature.State model) :
    R.signature.admitsClause model spec.sourceClause source record target ↔
      ∃ values, Realizes model spec source record target values := by
  unfold Signature.admitsClause Syntax.sourceClause
  rw [existsMany_meaning model logical full meanings]
  apply exists_congr
  intro values
  simp only [conjunction_meaning model logical meanings, equation_meaning model full,
    denote_appendRight, denote_prependVar, Realizes]
  rfl

def clauses {R : RecordSignature Field} (table : Fin n → Syntax R) :
    List R.signature.Clause :=
  List.ofFn (fun index => (table index).sourceClause)

omit [DecidableEq Field] in
/-- The checked source relation is exactly the existential field-schema
relation, in the model constructed from the same accepted source history. -/
theorem received_field_cases (R : RecordSignature Field) (logical : LogicalOperations R)
    (table : Fin n → Syntax R)
    (commands : List Registered.Command) (state : Registered.State)
    (accepted : Registered.replayFrom SourceProfileModels.policy
      (Registered.empty SourceProfile.primitiveContext) commands = some state)
    (reading : Reading R.signature (clauses table) state)
    (other : OperatorFamilies.{w}) (assignment : Assignment.{w}) :
    let model := (SourceProfileModels.sourceReplayFrame commands state accepted).frame.model other assignment
    ∀ source record target, R.signature.stepValue model source record target ↔
      ∃ index values, Realizes model (table index) source record target values := by
  let frame := (SourceProfileModels.sourceReplayFrame commands state accepted).frame
  dsimp only
  intro source record target
  rw [NativeClauseReadback.received_cases R.signature (clauses table)
    commands state accepted reading other assignment]
  constructor
  · rintro ⟨clause, member, holds⟩
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
    exact ⟨index, (sourceClause_meaning (frame.model other assignment) logical
      (frame.model_fullDomains other assignment)
      (replay_meanings commands state accepted other assignment) (table index)
      source record target).mp holds⟩
  · rintro ⟨index, values, holds⟩
    exact ⟨(table index).sourceClause, List.mem_ofFn.mpr ⟨index, rfl⟩,
      (sourceClause_meaning (frame.model other assignment) logical
        (frame.model_fullDomains other assignment)
        (replay_meanings commands state accepted other assignment) (table index)
        source record target).mpr ⟨values, holds⟩⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Bridges.Kernel.NativeFieldMeaning
