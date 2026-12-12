module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenApplication
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineBoundMetatype
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineRecursiveTypeQuery
-- Kernel cbv reduction needs List.mergeSort body from Init.Data.List.Sort.Basic.
import all Init.Data.List.Sort.Basic

/-! Reached capture, recursive producers and bodies, and source arity
controls for the binding-producing call evaluator. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenApplicationControls

open Mettapedia.Logic.LP
open Mettapedia.Logic.ConstraintTypes (Trace)
open IntrinsicTypeFacts (signature TypeTerm named)
open MainlineOpenTypeGuard (Annotation Chain Query)
open MainlineOpenApplication
open MainlineCaptureEvidence (Carrier Evidence)
open IndependentTypeOutput (row elements)

abbrev World := Bool
abbrev Fault := Sum Bool MainlineRecursiveTypeQuery.Issue

inductive Effect where
  | makeSlot
  | choose
  | duplicate
  deriving DecidableEq

def seven : TypeTerm := .const (.number "7")
def nine : TypeTerm := .const (.number "9")
def slot : TypeTerm := row [named "slot", seven]
def token (type : TypeTerm) : TypeTerm := row [named "Token", type]
def number : TypeTerm := named "Number"
def identityChain : Chain := ⟨[.checked (token (.var 4)), .checked (.var 4)], .checked (.var 4)⟩
def duplication : Chain := ⟨[.checked number], .checked number⟩

def visibleTypes (world : World) : List Annotation := if world then [⟨0, slot, token number⟩] else []

def getType : Query World (Exit World Fault) :=
  MainlineRecursiveTypeQuery.guard 256 6 visibleTypes (fun issue => .source (.inr issue))

def duplicate (value : TypeTerm) : TypeTerm := row [named "duplicate", value]
def partialRequest : Request := ⟨⟨named "choose", []⟩, false, none, [named "make-slot"], [2], [identityChain], none⟩

def packPartial (carrier : Carrier) : TypeTerm := row [named "partial", carrier.base, row carrier.bound]

def requests (_ : World) (expression : TypeTerm) : Option Request :=
  if expression = named "make-partial" then some partialRequest else
  match elements expression with
  | some [operator, value] => if operator = named "duplicate" then
      some ⟨⟨operator, []⟩, false, none, [value], [1], [duplication], none⟩ else none
  | _ => none

def ordinary : Evaluation World Fault Effect := fun world _ expression =>
  if expression = named "make-slot" then .effect .makeSlot (.answer ⟨slot, true, Subst.id signature, none⟩ .done)
  else if expression = named "make-empty" then .answer ⟨row [], world, Subst.id signature, none⟩ .done
  else .answer ⟨expression, world, Subst.id signature, none⟩ .done

def body (world : World) (_ : List TypeTerm) (head : TypeTerm) (args : List TypeTerm) :
    Trace (BodyOccurrence World) (Exit World Fault) Effect :=
  match args with
  | [value] =>
    if head = named "duplicate" then
      let result : BodyOccurrence World := ⟨.value value, world, Subst.id signature⟩
      .effect .duplicate (.answer result (.answer result .done))
    else .fault (.source (.inl false))
  | [captured, value] =>
    if head = named "choose" ∧ captured = slot then
      .effect .choose (.answer ⟨.expression (duplicate value), world, Subst.id signature⟩ .done)
    else .fault (.source (.inl false))
  | _ => .fault (.source (.inl false))

def source : Source World Fault Effect :=
  ⟨requests, ordinary, getType, MainlineBoundMetatype.query (fun _ _ => false), body, packPartial,
    MainlineArgumentExecution.literalEmpty⟩

def first := evaluate source 6 false [] (named "make-partial")

def capture : Option Evidence := first.answers.head?.bind Answer.evidence

def expectedEvidence : Evidence :=
  ⟨⟨named "choose", [slot]⟩, [slot], [⟨[.checked number], .checked number⟩], false⟩

private theorem identity_image (term : TypeTerm) : Subst.applyTerm (@Term.var signature) term = term :=
  Subst.applyTerm_id term

theorem formed_capture_is_exact : capture = some expectedEvidence := by
  cbv
  simp only [Subst.applyTerm_id]

def calledBack (extra : TypeTerm) (evidence : Option Evidence) : Request :=
  ⟨⟨named "choose", [slot]⟩, true, evidence, [extra], [2], [identityChain], none⟩

theorem forming_a_partial_runs_its_operand_but_not_its_body :
    first.effects = [.makeSlot] ∧ first.answers.map Answer.value = [packPartial ⟨named "choose", [slot]⟩] ∧
      (capture.map (fun evidence => evidence.chains.map MainlineOpenChains.chainShape)) =
        some [MainlineOpenChains.chainShape ⟨[.checked number], .checked number⟩] := by decide +kernel

def completes := invoke source (evaluate source 6) (calledBack (duplicate nine) capture) false []

theorem captured_chain_feeds_recursive_arguments_and_bodies :
    completes.answers.map Answer.value = [nine, nine, nine, nine] ∧
      completes.effects = [.duplicate, .choose, .duplicate, .choose, .duplicate] ∧
      completes.terminalFault.isNone = true := by
  rw [completes, formed_capture_is_exact]
  cbv

def rechecked := invoke source (evaluate source 6) (calledBack (duplicate nine) none) false []

/-- At this world the stored slot no longer supplies the checked type.
Without evidence, rechecking refuses before the new argument. In neither
case is the old expression evaluated again. -/
theorem missing_evidence_rechecks_at_the_completion_world :
    rechecked.answers.length = 0 ∧ rechecked.effects = [] ∧ rechecked.terminalFault.isNone = true := by decide +kernel

def wrongArityEvidence : Evidence :=
  ⟨⟨named "choose", [slot]⟩, [slot], [⟨[], .checked number⟩], false⟩

theorem matched_evidence_wrong_remaining_arity_does_not_retry :
    (invoke source (evaluate source 6) (calledBack (duplicate nine) (some wrongArityEvidence)) true []).effects = [] ∧
      (invoke source (evaluate source 6) (calledBack nine (some wrongArityEvidence)) true []).answers.length = 0 := by
  decide +kernel

def renamedCarrier : Carrier := ⟨named "choose", [.var 2]⟩
def otherEvidence : Evidence := ⟨⟨named "choose", [.var 1]⟩, [.var 1], [duplication], false⟩

theorem a_variant_partial_has_no_claim_to_the_original_evidence :
    VariantMatching.sameVariant (σ := signature) renamedCarrier.bound otherEvidence.carrier.bound = true ∧
      MainlineCaptureEvidence.choose renamedCarrier [duplication] (some otherEvidence) = .recheck [.var 2] := by
  exact ⟨by decide +kernel, MainlineCaptureEvidence.mismatched_evidence_rechecks_values (by decide +kernel)⟩

theorem unknown_arity_is_partial_but_known_excess_is_overapplied :
    classify [] 3 = .undersaturated ∧ classify [1, 2] 3 = .overapplied ∧ classify [1, 3] 3 = .saturated := by
  decide +kernel

def excess : Request :=
  ⟨⟨named "choose", []⟩, false, none, [named "make-slot", nine, nine], [2, 1, 2],
    [⟨[.unchecked, .unchecked, .unchecked], .unchecked⟩], none⟩

theorem real_overapplication_does_not_evaluate_operands :
    invoke source (evaluate source 6) excess false [] = .fault (.overapplication (named "choose") [1, 2] 3) := by
  have phase : excess.phase = .overapplied := by decide +kernel
  have allowed : excess.allowedArities = [1, 2] := by cbv
  rw [overapplication_does_not_visit_arguments _ _ _ _ _ phase, allowed]
  rfl

def emptyArgumentRequest : Request :=
  ⟨⟨named "two-args", []⟩, false, none, [row [], nine], [2],
    [⟨[.unchecked, .unchecked], .unchecked⟩, ⟨[.atom, .unchecked], .unchecked⟩], none⟩

theorem restarting_the_key_does_not_remove_an_operand :
    (arguments (operations source (evaluate source 6)) emptyArgumentRequest false []).answers.map
      (fun frame => (frame.actuals, frame.seen)) = [([row [], nine], [nine])] := by
  cbv
  simp only [Subst.applyTerm_id]

def delayedEmptyRequest : Request := {emptyArgumentRequest with supplied := [named "make-empty", nine]}

/-- An expression producing the same empty value does not change a plan
that constructed a cons context around its output. -/
theorem later_empty_value_does_not_rewrite_the_plan :
    (arguments (operations source (evaluate source 6)) delayedEmptyRequest false []).answers.map
      (fun frame => (frame.actuals, frame.seen)) = [([row [], nine], [row [], nine])] := by
  cbv
  simp only [Subst.applyTerm_id]

def emitted : TypeTerm := .var 0
def prior : List TypeTerm := [.var 0, .var 7]
def firstLocal : Subst signature := Subst.single 0 (.var 3)
def secondLocal : Subst signature := Subst.single 0 (.var 4)
def capturesPrior : Subst signature := Subst.single 0 (.var 7)

theorem direct_and_grouped_agree_when_earlier_variables_are_local :
    VariantMatching.VariantBatch (σ := signature) ((prior ++ [emitted]).map firstLocal.applyTerm)
      ((prior ++ [emitted]).map secondLocal.applyTerm) := by
  have localGuard : ContextualGuardVariants.Local emitted prior firstLocal secondLocal := by
    have unused (name : Nat) (outside : name ∉ emitted.freeVars) : name ≠ 0 := by
      simpa [emitted, Term.freeVars] using outside
    constructor
    · intro name _ outside
      exact Subst.single_ne (σ := signature) (.var 3) (unused name outside)
    · intro name _ outside
      exact Subst.single_ne (σ := signature) (.var 4) (unused name outside)
    · intro name inPrior outside
      have namedAmong : name = 0 ∨ name = 7 := by
        simpa [VariantMatching.Occurs, prior, Term.freeVars] using inPrior
      have rest : name = 7 := namedAmong.resolve_left (unused name outside)
      subst name
      decide +kernel
  apply (ContextualGuardVariants.focus_iff_appended_context localGuard).mp
  apply (VariantMatching.same_variant_iff (σ := signature) _ _).mp
  decide +kernel

theorem focus_only_comparison_misses_an_accidentally_captured_earlier_name :
    VariantMatching.sameVariant (σ := signature) [capturesPrior.applyTerm emitted] [secondLocal.applyTerm emitted] = true ∧
      VariantMatching.sameVariant (σ := signature) ((prior ++ [emitted]).map capturesPrior.applyTerm)
        ((prior ++ [emitted]).map secondLocal.applyTerm) = false := by decide +kernel

end Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenApplicationControls
