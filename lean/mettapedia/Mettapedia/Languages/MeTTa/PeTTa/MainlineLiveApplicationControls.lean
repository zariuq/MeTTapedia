module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineLiveApplication
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineOpenApplicationControls
-- Kernel cbv reduction needs List.mergeSort body from Init.Data.List.Sort.Basic.
import all Init.Data.List.Sort.Basic

/-! Controls for planned type checks, reached dispatch and predicate-local catches. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineLiveApplicationControls

open Mettapedia.Logic.LP (Subst)
open Mettapedia.Logic.ConstraintTypes (Trace)
open IntrinsicTypeFacts (TypeTerm named signature)
open IndependentTypeOutput (elements row)
open MainlineOpenApplication (Answer Evaluation Exit Request Source)
open MainlineOpenApplicationControls (World Fault getType packPartial)
open MainlineLiveApplication (Ordinary Reached Runtime OperandTrace execute Service)
open MainlineReachedDispatch (Head Callable Reduces Registry reduce)

inductive Effect where
  | install | body | beforeRaise
  deriving DecidableEq

def number (digits : String) : TypeTerm := .const (.number digits)
def typedHead : TypeTerm := named "typed"
def bad : TypeTerm := named "bad"
def typedCall (value : TypeTerm) : TypeTerm := row [typedHead, value]
def lateCall (value : TypeTerm) : TypeTerm := row [.var 0, value]

def callable (arity : List Nat) : Callable := ⟨true, arity, false, fun _ => false, fun _ => false, false⟩

def native : Callable := {callable [] with native := true, predicateAt := (· == 1)}

def registry (world : World) : Registry
  | "typed" => {callable [1] with registered := world}
  | "wide" => callable [2, 1, 2]
  | "short" => {callable [1] with operator := true}
  | "native" => native
  | "retired" => {native with retiredAt := (· == 1)}
  | "recorded" => {native with inputArities := [1], retiredAt := (· == 1)}
  | "arity-free" => callable []
  | "morph" => callable [3]
  | "raises" | "unfinished" | "error-data" | "nested-excess" => callable [0]
  | _ => {callable [] with registered := false}

def runtime : Runtime World Fault Effect where
  registry := registry
  languageRaise := fun failed => match failed with | .inl actualRaise => actualRaise | .inr _ => false
  predicate := fun world _ head actuals =>
    let answer := fun value => MainlineArgumentExecution.Delivery.mk value world (Subst.id signature)
    match head with
    | "typed" => .effect .body (.answer (answer (number "42")) .done)
    | "raises" => .answer (answer (number "7")) (.effect .beforeRaise
        (.answer (answer (number "7")) (.fault (.source (.inl true)))))
    | "unfinished" => .fault (.unfoldingLimit world (row [named "unfinished"]))
    | "error-data" => .answer (answer (row [named "Error", named "kept"])) .done
    | "nested-excess" => .fault (.overapplication (named "inner") [1] 2)
    | _ => .answer (answer (row actuals)) .done

def checked : Source World Fault Effect where
  request := fun world expression =>
    match elements expression with
    | some [head, operand] => if world && decide (head = typedHead) then
        some (⟨⟨typedHead, []⟩, false, none, [operand], [1],
          [⟨[.checked (named "Number")], .checked (named "Number")⟩], none⟩ : Request)
      else none
    | _ => none
  ordinary := fun world _ expression => .answer ⟨expression, world, Subst.id signature, none⟩ .done
  type := getType
  metatype := MainlineBoundMetatype.query (fun _ _ => false)
  enterBody := fun world _ _ _ => .effect .body (.answer ⟨.value (number "42"), world, Subst.id signature⟩ .done)
  packPartial := packPartial

inductive Code where
  | plain (head : TypeTerm) (actuals : List TypeTerm)
  | install (actuals : List TypeTerm)

def vector (world : World) (head : Head) (actuals : List TypeTerm) : Reached World :=
  ⟨head, actuals, world, [], Subst.id signature⟩

def service : Service Code World Fault Effect where
  typed := checked
  runtime := runtime
  translateOrdinary := fun _ expression =>
    if expression = named "opens-late" then .late (.install [bad]) else
    match elements expression with
    | some [.var 0, value] => .late (.plain typedHead [value])
    | some [head, value] => .fixedData (.plain head [value])
    | _ => .other expression
  operandGoals := fun _ world _ code => match code with
    | .plain head actuals => .answer (vector world (.term head) actuals) .done
    | .install actuals => .effect .install (.answer (vector true (.term typedHead) actuals) .done)

def values (trace : MainlineLiveApplication.CallTrace World Fault Effect) : List TypeTerm := trace.answers.map Answer.value

def eval : Evaluation World Fault Effect := MainlineLiveApplication.evaluate service 8

theorem known_head_checks_but_reached_head_does_not :
    values (eval true [] (typedCall bad)) = [] ∧ (eval true [] (typedCall bad)).effects = [] ∧
    (eval true [] (typedCall bad)).terminalFault.isNone = true ∧
    values (eval true [] (lateCall bad)) = [number "42"] ∧ (eval true [] (lateCall bad)).effects = [.body] := by
  decide +kernel

theorem known_typed_route_has_a_successful_body :
    values (eval true [] (typedCall (number "5"))) = [number "42"] ∧
      (eval true [] (typedCall (number "5"))).effects = [.body] := by
  decide +kernel

theorem reached_registry_sees_an_operand_installation :
    values (eval false [] (named "opens-late")) = [number "42"] ∧
      (eval false [] (named "opens-late")).effects = [.install, .body] := by
  decide +kernel

def fixedBeforeInstall := MainlineOpenApplication.runPlan checked (MainlineLiveApplication.runOrdinary service)
    eval true [] (MainlineLiveApplication.translate service false (typedCall bad))

theorem prepared_data_does_not_become_a_call :
    values fixedBeforeInstall = [typedCall bad] ∧ fixedBeforeInstall.effects = [] := by
  decide +kernel

theorem free_head_does_not_enumerate_the_registry :
    Reduces (registry true) (.term (.var 0)) [bad] (.data (.var 0) [bad]) := .nonsymbol _ rfl

theorem operator_native_and_known_arity_controls :
    reduce (registry true) (.term (named "short")) [bad] = .closure "short" [bad] ∧
    reduce (registry true) (.term (named "native")) [bad] = .invoke "native" [bad] ∧
    reduce (registry true) (.term (named "retired")) [bad] = .closure "retired" [bad] ∧
    reduce (registry true) (.term (named "recorded")) [bad] = .invoke "recorded" [bad] ∧
    reduce (registry true) (.term (named "wide")) [bad, bad, bad] = .excess "wide" [1, 2] 3 := by
  exact ⟨rfl, rfl, rfl, rfl, by cbv⟩

def heldValue : TypeTerm := row [named "effect", named "not-run"]

theorem a_private_partial_expands_but_authored_partial_is_data :
    reduce (registry true) (.captured (.captured (.term (named "morph")) [heldValue]) [bad]) [number "9"] =
      .invoke "morph" [heldValue, bad, number "9"] ∧
    reduce (registry true) (.term (row [named "partial", named "morph", row [heldValue, bad]])) [number "9"] =
      .data (row [named "partial", named "morph", row [heldValue, bad]]) [number "9"] := by
  exact ⟨rfl, rfl⟩

def one (head : String) (actuals : List TypeTerm := []) : Reached World := vector true (.term (named head)) actuals

def executeFixture (operands : OperandTrace World Fault Effect) := execute runtime packPartial operands

theorem late_partial_does_not_claim_type_evidence :
    let trace := executeFixture (.answer (one "arity-free" [bad]) .done)
    values trace = [packPartial ⟨named "arity-free", [bad]⟩] ∧ trace.answers.map (fun a => a.evidence.isNone) = [true] := by
  decide +kernel

def afterward : OperandTrace World Fault Effect := .answer (one "typed" [bad]) .done

theorem predicate_catch_keeps_earned_occurrences_and_continues_caller :
    let trace := executeFixture (.answer (one "raises") afterward)
    values trace = [number "7", number "7", number "42"] ∧ trace.effects = [.beforeRaise, .body] ∧
      trace.terminalFault.isNone = true := by
  decide +kernel

theorem operand_raise_and_dispatch_overapplication_are_not_caught_here :
    executeFixture (.fault (.source (.inl true))) = .fault (.source (.inl true)) ∧
    executeFixture (.answer (one "wide" [bad, bad, bad]) afterward) = .fault (.overapplication (named "wide") [1, 2] 3) := by
  exact ⟨rfl, by cbv⟩

theorem nested_overapplication_is_inside_its_callers_catch :
    values (executeFixture (.answer (one "nested-excess") afterward)) = [number "42"] := by
  decide +kernel

theorem unfinished_call_is_not_a_caught_language_raise :
    executeFixture (.answer (one "unfinished") afterward) = .fault (.unfoldingLimit true (row [named "unfinished"])) := rfl

theorem returned_error_is_data :
    values (executeFixture (.answer (one "error-data") .done)) = [row [named "Error", named "kept"]] := by
  decide +kernel

end Mettapedia.Languages.MeTTa.PeTTa.MainlineLiveApplicationControls
