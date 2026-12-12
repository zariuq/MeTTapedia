module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineDeclarationRead
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenApplicationControls
-- Kernel decide/cbv reduction needs List.mergeSort body from Init.Data.List.Sort.Basic.
import all Init.Data.List.Sort.Basic

/-! Executed controls for raw declaration selection, head entry and free schemes. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineDeclarationPlanningControls

open Mettapedia.Logic.LP (Subst)
open Mettapedia.Logic.ConstraintTypes (Trace)
open IntrinsicTypeFacts (signature TypeTerm named)
open IndependentTypeOutput (row)
open MainlineOpenApplication (Evaluation Exit Plan Source Answer)
open MainlineOpenApplicationControls (World Fault getType packPartial)
open MainlineDeclarationPlanning (Call selected plan)
open MainlineDeclarationAlternatives (planWindow)

inductive Effect where
  | head | operand | body | ordinary
  deriving DecidableEq

inductive Code where
  | head
  | untyped
  | value (expression : TypeTerm)

def number (spelling : String) : TypeTerm := .const (.number spelling)
def numType : TypeTerm := named "Number"
def rawArrow (types : List TypeTerm) : TypeTerm := row (named "->" :: types)
def good : TypeTerm := rawArrow [numType, numType]
def overlong : TypeTerm := rawArrow [numType, numType, numType]
def nonArrow : TypeTerm := named "Symbol"
def variableHeadWide : TypeTerm := row [.var 2, numType, named "Atom", numType]
def variableHeadShort : TypeTerm := row [.var 2, numType, numType]
def effectfulOperand : TypeTerm := named "produce-operand"

def callAt (arity : Nat) (supplied : List TypeTerm) : Call := ⟨.written (named "checked"), supplied, [arity]⟩

def source : Source World Fault Effect where
  request := fun _ _ => none
  ordinary := fun world _ term =>
    if term = effectfulOperand then .effect .operand (.answer ⟨number "7", world, Subst.id signature, none⟩ .done)
    else .answer ⟨term, world, Subst.id signature, none⟩ .done
  type := getType
  metatype := MainlineBoundMetatype.query (fun _ _ => false)
  enterBody := fun world _ _ _ => .effect .body (.answer ⟨.value (number "63"), world, Subst.id signature⟩ .done)
  packPartial := packPartial

def ordinary : MainlineOpenApplication.RunOrdinary Code World Fault Effect := fun _ world live code =>
  match code with
  | .value term => source.ordinary world live term
  | .untyped => .effect .ordinary (.answer ⟨number "11", world, Subst.id signature, none⟩ .done)
  | .head => .effect .head (.answer ⟨named "checked", true, Subst.single 8 (number "7"), none⟩ .done)

def launch (code : Plan Code) := MainlineOpenApplication.runPlan source ordinary (MainlineOpenApplication.evaluate source 6) false [] code

def fixedCase (call : Call) (visible : List TypeTerm) := launch (plan call visible (some .head) .untyped)

def values (trace : Trace (Answer World) (Exit World Fault) Effect) : List TypeTerm := trace.answers.map Answer.value

def translatedShape : Plan Code → Option (Bool × List Nat)
  | .checked request | .checkedAfter _ request => some (request.direct, request.entry.map fun chain => chain.parameters.length)
  | _ => none

theorem ground_identity_duplicates_keep_the_first_direct_family :
    let call := callAt 1 [effectfulOperand]
    selected call [good, overlong, good] = [good] ∧
      translatedShape (plan call [good, overlong, good] (none : Option Code) .untyped) = some (true, [1]) := by
  decide +kernel

theorem copied_variables_are_not_alpha_deduplicated_at_selection :
    let first := rawArrow [.var 10, .var 10]
    let second := rawArrow [.var 30, .var 30]
    selected (callAt 1 [effectfulOperand]) [second, first, second] = [second, first] := by
  decide +kernel

theorem no_selected_assignment_uses_ordinary_but_non_arrow_refusal_does_not :
    let call := callAt 1 [effectfulOperand]
    values (fixedCase call [overlong]) = [number "11"] ∧ (fixedCase call [overlong]).effects = [.ordinary] ∧
      values (fixedCase call [nonArrow]) = [] ∧ (fixedCase call [nonArrow]).effects = [] ∧
      values (fixedCase call [good, nonArrow]) = [] ∧ (fixedCase call [good, nonArrow]).effects = [] := by
  decide +kernel

theorem raw_variable_head_keeps_longer_decoded_chain_in_grouped_route :
    let call := callAt 1 [effectfulOperand]
    translatedShape (plan call [variableHeadWide] (some .head) .untyped) = some (false, [2]) ∧
      values (fixedCase call [variableHeadWide]) = [number "63"] ∧
      (fixedCase call [variableHeadWide]).effects = [.head, .operand, .body] := by
  decide +kernel

theorem raw_variable_head_can_fail_only_after_operand_effects :
    let call := callAt 2 [effectfulOperand, effectfulOperand]
    translatedShape (plan call [variableHeadShort] (some .head) .untyped) = some (false, [1]) ∧
      values (fixedCase call [variableHeadShort]) = [] ∧ (fixedCase call [variableHeadShort]).effects = [.head, .operand, .operand] := by
  decide +kernel

theorem binding_the_arrow_marker_refines_a_shared_domain :
    MainlineDeclarationPlanning.decode (row [.var 2, .var 2, numType]) =
      .finite ⟨[.checked (named "->")], .checked numType⟩ := by cbv

def excessAtTwo (trace : Trace (Answer World) (Exit World Fault) Effect) : Bool :=
  match trace.terminalFault with
  | some (.overapplication function [1] 2) => decide (function = named "checked")
  | _ => false

theorem nonempty_family_excess_runs_head_but_not_argument_goals :
    let trace := fixedCase (callAt 1 [effectfulOperand, effectfulOperand]) [nonArrow]
    excessAtTwo trace = true ∧ trace.effects = [.head] := by decide +kernel

theorem head_refinement_is_visible_to_the_argument_and_caller :
    let trace := fixedCase (callAt 1 [.var 8]) [good]
    values trace = [number "63"] ∧ trace.effects = [.head, .body] ∧
      (trace.answers.map fun answer => answer.bindings.applyTerm (.var 8)) = [number "7"] ∧
      trace.answers.map Answer.world = [true] := by decide +kernel

def rawFree : TypeTerm := .var 3
def window : MainlineOpenApplication.Translation Code World Fault Effect := fun world term =>
  if term = named "run-free" then
    planWindow (Exit.openDeclaration world) 3 (callAt 1 [effectfulOperand]) [rawFree] [] none .untyped
  else .answer (.ordinary (.value term)) .done

def freeTrace := MainlineOpenApplication.evaluateSelections source window ordinary 6 false [] (named "run-free")

def openIssue (trace : Trace (Answer World) (Exit World Fault) Effect) : Bool := match trace.terminalFault with
  | some (.openDeclaration _ term) => decide (term = rawFree)
  | _ => false

theorem productive_free_declaration_keeps_body_occurrences_and_open_tail :
    values freeTrace = [number "63", number "63"] ∧ openIssue freeTrace = true ∧
      freeTrace.effects = [.operand, .operand, .body, .operand, .body] := by decide +kernel

def partialBase : Call := ⟨.captured ⟨named "checked", [number "1", number "2"]⟩ none,
  [effectfulOperand], [3]⟩

theorem free_capture_skips_exactly_the_shorter_decodings :
    let offered := planWindow (Effect := Effect) (fun annotation => (Exit.openDeclaration false annotation : Exit World Fault))
      4 partialBase [rawFree] [] none Code.untyped
    offered.answers.map translatedShape = [some (false, [2]), some (false, [3])] := by decide +kernel

def assignments : List MainlineOpenTypeGuard.Annotation :=
  [⟨0, named "checked", good⟩, ⟨1, named "another-head", nonArrow⟩,
   ⟨2, named "checked", nonArrow⟩, ⟨3, named "checked", good⟩]

def compileLibrary (library : List MainlineOpenTypeGuard.Annotation) :
    Trace (Plan Code) (Exit World Fault) Effect := MainlineDeclarationRead.compile 256
    (fun problem => .source (.inr problem)) (.openDeclaration false) 4 (callAt 1 [effectfulOperand]) [] library (some .head) .untyped

theorem lookup_precedes_literal_exclusion_and_initialization :
    (MainlineDeclarationRead.rawAnswers 256 (callAt 1 [effectfulOperand]) [] assignments).answers = [good, nonArrow, good] ∧
    (compileLibrary assignments).answers.isEmpty = true ∧
    (compileLibrary [⟨0, named "checked", good⟩, ⟨1, named "checked", good⟩]).answers.map translatedShape = [some (true, [1])] := by
  decide +kernel

def wanted : TypeTerm := rawArrow [.var 0, .var 0]

theorem jointly_copied_assignments_preserve_variant_occurrences_and_local_sharing :
    (compileLibrary [⟨0, named "checked", wanted⟩, ⟨1, named "checked", wanted⟩]).answers.map translatedShape =
      [some (false, [1, 1])] ∧
    MainlineDeclarationRead.copyWord 5 [wanted, wanted] =
      [rawArrow [.var 5, .var 5], rawArrow [.var 6, .var 6]] := by decide +kernel

end Mettapedia.Languages.MeTTa.PeTTa.MainlineDeclarationPlanningControls
