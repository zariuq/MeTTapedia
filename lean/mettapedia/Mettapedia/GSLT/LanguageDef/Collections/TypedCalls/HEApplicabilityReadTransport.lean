module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEOrderedApplicability
public import Mettapedia.Machines.VersionedValidation.Versions

/-!
# Reusing witnessed HE applicability queries

Only reads used in an applicability derivation require validation. Their
ordered replies include inference failures as well as types. Replacing
each witnessed reply with the same fresh reply preserves the ordered offers
and hence the reports in the same execution world.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEApplicabilityReadTransport

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open HEOrderedApplicability

variable {policy : Policy} {first next : Readings policy}

structure Supports (first next : Readings policy) : Prop where
  operators : ∀ frame subject expected replies,
    first.operator frame subject expected replies → next.operator frame subject expected replies
  inference : ∀ frame subject expected replies,
    first.infer frame subject expected replies → next.infer frame subject expected replies
  comparisons : ∀ left right frame replies,
    first.compare left right frame replies → next.compare left right frame replies

theorem Supports.separate {beforeOperator afterOperator beforeOperand afterOperand : Lookup}
    (operators : ∀ frame subject expected replies,
      beforeOperator frame subject expected replies → afterOperator frame subject expected replies)
    (operands : ∀ frame subject expected replies,
      beforeOperand frame subject expected replies → afterOperand frame subject expected replies) :
    Supports (separateReadings policy beforeOperator beforeOperand) (separateReadings policy afterOperator afterOperand) :=
  ⟨operators, operands, fun _ _ _ _ check => check⟩

theorem Supports.uniform {before after : Lookup}
    (same : ∀ frame subject expected replies, before frame subject expected replies → after frame subject expected replies) :
    Supports (singletonReadings policy before) (singletonReadings policy after) :=
  ⟨same, same, fun _ _ _ _ check => check⟩

theorem moveCandidates (supports : Supports first next) {expression formal : Atom} {position : Nat}
    {before : Frame} {types : List Inferred} {choices : List Choice}
    (trace : CandidateChecks first expression formal position before types choices) :
    CandidateChecks next expression formal position before types choices := by
  induction trace with
  | nil => exact .nil
  | inferredFailure _ moved => exact .inferredFailure moved
  | typeRejected check _ moved => exact .typeRejected (supports.comparisons _ _ _ _ check) moved
  | typeAccepted check _ moved => exact .typeAccepted (supports.comparisons _ _ _ _ check) moved

theorem moveOperand (supports : Supports first next) {expression subject formal : Atom} {position : Nat}
    {before : Frame} {choices : List Choice} (trace : Operand first expression subject formal position before choices) :
    Operand next expression subject formal position before choices := by
  cases trace with
  | kept kind cut => exact .kept kind cut
  | checked kind read checks =>
    exact .checked kind (supports.inference _ _ _ _ read) (moveCandidates supports checks)

mutual

theorem moveArguments (supports : Supports first next) {expression expected range : Atom} {position : Nat}
    {params : List (Atom × Atom)} {before : Frame} {choices : List Choice}
    (trace : Arguments first expression expected range position params before choices) :
    Arguments next expression expected range position params before choices :=
  match trace with
  | .returnRejected compared => .returnRejected (supports.comparisons _ _ _ _ compared)
  | .returnAccepted compared => .returnAccepted (supports.comparisons _ _ _ _ compared)
  | .argument operand rest => .argument (moveOperand supports operand) (moveContinuation supports rest)
termination_by structural trace

theorem moveContinuation (supports : Supports first next) {expression expected range : Atom} {position : Nat}
    {params : List (Atom × Atom)} {checks choices : List Choice}
    (trace : Continue first expression expected range position params checks choices) :
    Continue next expression expected range position params checks choices :=
  match trace with
  | .nil => .nil
  | .failure rest => .failure (moveContinuation supports rest)
  | .reached operand rest => .reached (moveArguments supports operand) (moveContinuation supports rest)
termination_by structural trace

end

theorem moveApplication (supports : Supports first next) {expression expected : Atom}
    {signature : SelectedTypePolicy} {before : Frame} {choices : List Choice}
    (trace : Application first expression expected signature before choices) :
    Application next expression expected signature before choices := by
  cases trace with
  | wrongArity expression arity => exact .wrongArity expression arity
  | check expression arity arguments => exact .check expression arity (moveArguments supports arguments)

theorem moveScan (supports : Supports first next) {expression expected : Atom} {before : Frame}
    {types : List Inferred} {outcome : Found} (scan : Scan first expression expected before types outcome) :
    Scan next expression expected before types outcome := by
  induction scan with
  | nil => exact .nil
  | skipFailure _ later => exact .skipFailure later
  | skipNonFunction notArrow _ later => exact .skipNonFunction notArrow later
  | selected checked found => exact .selected (moveApplication supports checked) found
  | rejected checked missing _ later => exact .rejected (moveApplication supports checked) missing later

theorem movePlan (supports : Supports first next) {expression operator expected : Atom} {before : Frame}
    {offered : List (CallOffer Frame)} (plan : Plan first expression operator expected before offered) :
    Plan next expression operator expected before offered := by
  cases plan with
  | operatorFailure read errors => exact .operatorFailure (supports.operators _ _ _ _ read) errors
  | selected read chosen => exact .selected (supports.operators _ _ _ _ read) (moveScan supports chosen)
  | exhausted read noError failed => exact .exhausted (supports.operators _ _ _ _ read) noError (moveScan supports failed)

theorem moveWorldRun {Context World : Type}
    {previous current : List String → Space → Readings policy} (env : WorldEnvironment Context World)
    (label : Context) (site : CallSite) (value : Entry.Value)
    (before after : World) (reports : List Result)
    (canRead : Supports (previous site.typeScope (env.view before label))
      (current site.typeScope (env.view before label)))
    (ran : WorldRun previous env label site value before reports after) :
    WorldRun current env label site value before reports after := by
  obtain ⟨entry, shape, offered, captured, completed⟩ := ran
  exact ⟨entry, shape, offered, movePlan canRead captured, completed⟩

open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.VersionedValidation
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)

abbrev InferenceProgram (Key Answer : Type) := Bindings → Atom → Atom → Program Key Answer (Option (List Inferred))

def freshInference {Key Answer : Type} (ask : InferenceProgram Key Answer) (view : Key → Answer) : Lookup :=
  fun frame subject expected types => (run view (ask frame subject expected)).answer = some types

def validatedInference {Key Answer Class : Type} [DecidableEq Class] {steps : Nat}
    (ask : InferenceProgram Key Answer) (view : Cut steps → Key → Answer)
    (classify : Key → Class) (version : Cut steps → Class → Nat) (earlier current : Cut steps) : Lookup :=
  fun frame subject expected types =>
    let observed := run (view earlier) (ask frame subject expected)
    observed.answer = some types ∧ StampAgrees version current (takeStamp classify version earlier observed.reads)

/-- No blanket snapshot equality is required. One stamped observation
justifies the ordered reply, and its unobserved coordinates may change. -/
theorem validated_inference_sound {Key Answer Class : Type} [DecidableEq Class] {steps : Nat}
    (ask : InferenceProgram Key Answer) (view : Cut steps → Key → Answer)
    (classify : Key → Class) (version : Cut steps → Class → Nat) {earlier current : Cut steps}
    (discipline : IsVersioning view classify version) (ordered : earlier ≤ current)
    {frame : Bindings} {subject expected : Atom} {types : List Inferred}
    (checked : validatedInference ask view classify version earlier current frame subject expected types) :
    freshInference ask (view current) frame subject expected types := by
  have reused := reuse_sound discipline ordered (ask frame subject expected) checked.2
  exact (congrArg Observation.answer reused).trans checked.1

theorem reuse_typed_reports {Context World Key Answer Class : Type} [DecidableEq Class] {steps : Nat}
    (ask : List String → InferenceProgram Key Answer) (view : Cut steps → Key → Answer)
    (classify : Key → Class) (version : Cut steps → Class → Nat) {earlier current : Cut steps}
    (discipline : IsVersioning view classify version) (ordered : earlier ≤ current)
    (env : WorldEnvironment Context World) (label : Context) (site : CallSite)
    (value : Entry.Value) (before after : World) (reports : List Result)
    (ran : WorldRun (fun scope _ => singletonReadings policy
      (validatedInference (ask scope) view classify version earlier current)) env label site value before reports after) :
    WorldRun (fun scope _ => singletonReadings policy (freshInference (ask scope) (view current)))
      env label site value before reports after := by
  refine moveWorldRun env label site value before after reports (Supports.uniform ?_) ran
  intro frame subject expected types checked
  exact validated_inference_sound (ask site.typeScope) view classify version discipline ordered checked

theorem reuse_separate_reports {Context World Key Answer Class : Type} [DecidableEq Class] {steps : Nat}
    (operators operands : List String → InferenceProgram Key Answer) (view : Cut steps → Key → Answer)
    (classify : Key → Class) (version : Cut steps → Class → Nat) {earlier current : Cut steps}
    (discipline : IsVersioning view classify version) (ordered : earlier ≤ current)
    (env : WorldEnvironment Context World) (label : Context) (site : CallSite)
    (value : Entry.Value) (before after : World) (reports : List Result)
    (ran : WorldRun (fun scope _ => separateReadings policy
      (validatedInference (operators scope) view classify version earlier current)
      (validatedInference (operands scope) view classify version earlier current)) env label site value before reports after) :
    WorldRun (fun scope _ => separateReadings policy (freshInference (operators scope) (view current))
      (freshInference (operands scope) (view current))) env label site value before reports after := by
  refine moveWorldRun env label site value before after reports (Supports.separate ?_ ?_) ran
  · intro frame subject expected types checked
    exact validated_inference_sound (operators site.typeScope) view classify version discipline ordered checked
  · intro frame subject expected types checked
    exact validated_inference_sound (operands site.typeScope) view classify version discipline ordered checked

#print axioms movePlan
#print axioms moveWorldRun
#print axioms reuse_typed_reports
#print axioms reuse_separate_reports

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEApplicabilityReadTransport
