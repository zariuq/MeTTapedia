module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardControlNTT
public import Mettapedia.GSLT.LanguageDef.StructuredCTransitionAdmission
public import Mettapedia.GSLT.LanguageDef.CarrierWellSorted

/-!
# StructuredC lowering for PeTTa mainline call-guard transitions

The generated target contains one cold compiler transition and one executor
transition.  Iteration remains the responsibility of the surrounding machine
loop.  Every semantic observation is an explicit external call, while branch
selection, mode dispatch, currentness, and the exact-before-metatype soft cut
remain visible StructuredC control.

The external functions in this module are narrow hooks.  None returns a
precomputed plan, family decision, or successful-declaration list.
-/

@[expose] public section

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef

set_option autoImplicit false

protected def sc (label : String) (arguments : List Pattern := []) : Pattern :=
  .apply label arguments
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (sc)

protected def token (name : String) : Pattern := sc name
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (token)

protected def identifier (name : String) : Pattern :=
  sc "structured-c:identifier" [token name]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (identifier)

protected def functionName (name : String) : Pattern :=
  sc "structured-c:function-name" [token name]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (functionName)

protected def externalName (name : String) : Pattern :=
  sc "structured-c:external-name" [token name]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (externalName)

protected def namedType (name : String) : Pattern :=
  sc "structured-c:type-named" [identifier name]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (namedType)

protected def pointerType (name : String) (isConst : Bool) : Pattern :=
  let base := namedType name
  let target := if isConst then sc "structured-c:type-const" [base] else base
  sc "structured-c:type-pointer" [target]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (pointerType)

@[expose] def valueSymbol (name : String) : Pattern :=
  sc "structured-c:value-symbol" [identifier name]

protected def constant (name : String) : Pattern :=
  sc "structured-c:expression-constant" [valueSymbol name]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (constant)

protected def variableExpression (name : String) : Pattern :=
  sc "structured-c:expression-variable" [identifier name]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (variableExpression)

protected def expressionList : List Pattern → Pattern
  | [] => sc "structured-c:expressions-nil"
  | expression :: rest =>
      sc "structured-c:expressions-cons" [expression, Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC.expressionList rest]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (expressionList)

protected def call (name : String) (arguments : List Pattern) : Pattern :=
  sc "structured-c:expression-call" [externalName name,
    expressionList arguments]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (call)

protected def statements : List Pattern → Pattern
  | [] => sc "structured-c:statements-nil"
  | statement :: rest =>
      sc "structured-c:statements-cons" [statement, Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC.statements rest]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (statements)

protected def effect (expression : Pattern) : Pattern :=
  sc "structured-c:effect" [expression]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (effect)

protected def returnSymbol (name : String) : Pattern :=
  sc "structured-c:return" [constant name]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (returnSymbol)

protected def ifStatement (condition thenBranch elseBranch : Pattern) : Pattern :=
  sc "structured-c:if" [condition, thenBranch, elseBranch]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (ifStatement)

protected def caseStatement (value body : Pattern) : Pattern :=
  sc "structured-c:case" [value, body]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (caseStatement)

protected def cases : List Pattern → Pattern
  | [] => sc "structured-c:cases-nil"
  | one :: rest => sc "structured-c:cases-cons" [one, Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC.cases rest]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (cases)

protected def switchStatement
    (scrutinee cases defaultBranch : Pattern) : Pattern :=
  sc "structured-c:switch" [scrutinee, cases, defaultBranch]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (switchStatement)

protected def parameter (name typeName : String) (isConst : Bool) : Pattern :=
  sc "structured-c:parameter" [identifier name,
    pointerType typeName isConst]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (parameter)

protected def valueParameter (name typeName : String) : Pattern :=
  sc "structured-c:parameter" [identifier name, namedType typeName]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (valueParameter)

protected def parameterList : List Pattern → Pattern
  | [] => sc "structured-c:parameters-nil"
  | one :: rest =>
      sc "structured-c:parameters-cons" [one, Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC.parameterList rest]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (parameterList)

protected def function (name : String) (parameters body : Pattern) : Pattern :=
  sc "structured-c:function" [functionName name,
    namedType "CettaPeTTaCallGuardTransitionOutcomeV1", parameters, body]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (function)

protected def externalFunction (name returnType : String)
    (parameters : Pattern) : Pattern :=
  sc "structured-c:external-function" [externalName name,
    namedType returnType, parameters]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (externalFunction)

protected def externalFunctions : List Pattern → Pattern
  | [] => sc "structured-c:external-functions-nil"
  | one :: rest =>
      sc "structured-c:external-functions-cons" [one,
        Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC.externalFunctions rest]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (externalFunctions)

protected def functions : List Pattern → Pattern
  | [] => sc "structured-c:functions-nil"
  | one :: rest =>
      sc "structured-c:functions-cons" [one, Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC.functions rest]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (functions)

protected def stateParameters : Pattern := parameterList [
  parameter "state" "CettaPeTTaCallGuardTransitionStateV1" false,
  parameter "receipt" "CettaPeTTaCallGuardTransitionReceiptV1" false]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (stateParameters)

protected def stateOnlyParameters : Pattern := parameterList [
  parameter "state" "CettaPeTTaCallGuardTransitionStateV1" false]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (stateOnlyParameters)

protected def engineFault : Pattern := statements [
  returnSymbol "CETTA_PETTA_CALL_GUARD_ENGINE_FAULT_V1"]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (engineFault)

protected def advanced : Pattern := statements [
  returnSymbol "CETTA_PETTA_CALL_GUARD_ADVANCED_V1"]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (advanced)

protected def rejected : Pattern := statements [
  effect (call "cetta_petta_call_guard_reject_plan_v1" [variableExpression "state"]),
  returnSymbol "CETTA_PETTA_CALL_GUARD_REJECTED_V1"]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (rejected)

protected def fallback (reason : String) : Pattern := statements [
  effect (call "cetta_petta_call_guard_record_fallback_v1"
    [variableExpression "state", constant reason]),
  returnSymbol reason]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (fallback)

protected def emitInputChecked : Pattern := statements [
  effect (call "cetta_petta_call_guard_emit_eval_checked_mode_v1"
    [variableExpression "state"]),
  returnSymbol "CETTA_PETTA_CALL_GUARD_ADVANCED_V1"]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (emitInputChecked)

protected def emitInputUnchecked : Pattern := statements [
  effect (call "cetta_petta_call_guard_emit_eval_unchecked_mode_v1"
    [variableExpression "state"]),
  returnSymbol "CETTA_PETTA_CALL_GUARD_ADVANCED_V1"]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (emitInputUnchecked)

protected def compileInputMode : Pattern := statements [ifStatement
  (call "cetta_petta_call_guard_expected_is_atom_v1" [variableExpression "state"])
  (statements [
    effect (call "cetta_petta_call_guard_emit_raw_mode_v1"
      [variableExpression "state"]),
    returnSymbol "CETTA_PETTA_CALL_GUARD_ADVANCED_V1"])
  (statements [ifStatement
    (call "cetta_petta_call_guard_expected_is_undefined_v1"
      [variableExpression "state"])
    emitInputUnchecked
    (statements [ifStatement
      (call "cetta_petta_call_guard_expected_is_hole_v1"
        [variableExpression "state"])
      emitInputUnchecked
      (statements [ifStatement
        (call "cetta_petta_call_guard_expected_is_closed_v1"
          [variableExpression "state"])
        emitInputChecked
        (fallback
          "CETTA_PETTA_CALL_GUARD_FALLBACK_OUTSIDE_FRAGMENT_V1")])])])]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (compileInputMode)

protected def emitResultUnchecked : Pattern := statements [
  effect (call "cetta_petta_call_guard_emit_result_unchecked_mode_v1"
    [variableExpression "state"]),
  returnSymbol "CETTA_PETTA_CALL_GUARD_ADVANCED_V1"]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (emitResultUnchecked)

protected def emitResultChecked : Pattern := statements [
  effect (call "cetta_petta_call_guard_emit_result_checked_mode_v1"
    [variableExpression "state"]),
  returnSymbol "CETTA_PETTA_CALL_GUARD_ADVANCED_V1"]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (emitResultChecked)

protected def compileResultMode : Pattern := statements [ifStatement
  (call "cetta_petta_call_guard_expected_is_undefined_v1"
    [variableExpression "state"])
  emitResultUnchecked
  (statements [ifStatement
    (call "cetta_petta_call_guard_expected_is_hole_v1"
      [variableExpression "state"])
    emitResultUnchecked
    (statements [ifStatement
      (call "cetta_petta_call_guard_expected_is_atom_v1"
        [variableExpression "state"])
      emitResultUnchecked
      (statements [ifStatement
        (call "cetta_petta_call_guard_expected_is_closed_v1"
          [variableExpression "state"])
        emitResultChecked
        (fallback
          "CETTA_PETTA_CALL_GUARD_FALLBACK_OUTSIDE_FRAGMENT_V1")])])])]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (compileResultMode)

protected def compileStateCases : Pattern := cases [
  caseStatement (valueSymbol "CETTA_PETTA_CALL_GUARD_COMPILE_FINISH_V1")
    (statements [
      effect (call "cetta_petta_call_guard_finish_compiled_family_v1"
        [variableExpression "state"]),
      returnSymbol "CETTA_PETTA_CALL_GUARD_COMPILED_V1"]),
  caseStatement (valueSymbol "CETTA_PETTA_CALL_GUARD_COMPILE_INSPECT_V1")
    (statements [ifStatement
      (call "cetta_petta_call_guard_declaration_relevant_v1"
        [variableExpression "state"])
      (statements [effect (call
        "cetta_petta_call_guard_begin_mode_compilation_v1"
        [variableExpression "state"])])
      (statements [effect (call
        "cetta_petta_call_guard_skip_declaration_v1"
        [variableExpression "state"])]),
      returnSymbol "CETTA_PETTA_CALL_GUARD_ADVANCED_V1"]),
  caseStatement (valueSymbol "CETTA_PETTA_CALL_GUARD_COMPILE_INPUT_V1")
    compileInputMode,
  caseStatement (valueSymbol "CETTA_PETTA_CALL_GUARD_COMPILE_RESULT_V1")
    compileResultMode,
  caseStatement (valueSymbol "CETTA_PETTA_CALL_GUARD_COMPILE_EMIT_V1")
    (statements [
      effect (call "cetta_petta_call_guard_emit_plan_v1" [variableExpression "state"]),
      effect (call "cetta_petta_call_guard_advance_declaration_v1"
        [variableExpression "state"]),
      returnSymbol "CETTA_PETTA_CALL_GUARD_ADVANCED_V1"]),
  caseStatement (valueSymbol
      "CETTA_PETTA_CALL_GUARD_COMPILE_OUTSIDE_FRAGMENT_V1")
    (fallback "CETTA_PETTA_CALL_GUARD_FALLBACK_OUTSIDE_FRAGMENT_V1"),
  caseStatement (valueSymbol "CETTA_PETTA_CALL_GUARD_COMPILE_HALTED_V1")
    (statements [returnSymbol "CETTA_PETTA_CALL_GUARD_TERMINAL_V1"])]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (compileStateCases)

/-- One explicit cold compiler micro-transition. -/
def loweredCompileTransitionBody : Pattern := statements [
  switchStatement
    (call "cetta_petta_call_guard_compile_state_tag_v1" [variableExpression "state"])
    compileStateCases engineFault]

def executeCheckedArgument : Pattern := statements [
  effect (call "cetta_petta_call_guard_evaluate_argument_v1"
    [variableExpression "state", variableExpression "receipt"]),
  ifStatement
    (call "cetta_petta_call_guard_get_type_v1"
      [variableExpression "state", variableExpression "receipt"])
    (statements [
      effect (call "cetta_petta_call_guard_advance_argument_v1"
        [variableExpression "state"]),
      returnSymbol "CETTA_PETTA_CALL_GUARD_ADVANCED_V1"])
    (statements [ifStatement
      (call "cetta_petta_call_guard_get_metatype_v1"
        [variableExpression "state", variableExpression "receipt"])
      (statements [
        effect (call "cetta_petta_call_guard_advance_argument_v1"
          [variableExpression "state"]),
        returnSymbol "CETTA_PETTA_CALL_GUARD_ADVANCED_V1"])
      rejected])]

protected def executeArgumentCases : Pattern := cases [
  caseStatement (valueSymbol "CETTA_PETTA_CALL_GUARD_ARG_RAW_V1")
    (statements [ifStatement
      (call "cetta_petta_call_guard_raw_argument_equal_v1"
        [variableExpression "state", variableExpression "receipt"])
      (statements [
        effect (call "cetta_petta_call_guard_advance_argument_v1"
          [variableExpression "state"]),
        returnSymbol "CETTA_PETTA_CALL_GUARD_ADVANCED_V1"])
      rejected]),
  caseStatement (valueSymbol "CETTA_PETTA_CALL_GUARD_ARG_EVAL_UNCHECKED_V1")
    (statements [
      effect (call "cetta_petta_call_guard_evaluate_argument_v1"
        [variableExpression "state", variableExpression "receipt"]),
      effect (call "cetta_petta_call_guard_advance_argument_v1"
        [variableExpression "state"]),
      returnSymbol "CETTA_PETTA_CALL_GUARD_ADVANCED_V1"]),
  caseStatement (valueSymbol "CETTA_PETTA_CALL_GUARD_ARG_EVAL_CHECKED_V1")
    executeCheckedArgument]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (executeArgumentCases)

protected def executeCheckedResult : Pattern := statements [
  ifStatement
    (call "cetta_petta_call_guard_get_result_type_v1"
      [variableExpression "state", variableExpression "receipt"])
    (statements [
      effect (call "cetta_petta_call_guard_advance_result_v1"
        [variableExpression "state"]),
      returnSymbol "CETTA_PETTA_CALL_GUARD_ADVANCED_V1"])
    (statements [ifStatement
      (call "cetta_petta_call_guard_get_result_metatype_v1"
        [variableExpression "state", variableExpression "receipt"])
      (statements [
        effect (call "cetta_petta_call_guard_advance_result_v1"
          [variableExpression "state"]),
        returnSymbol "CETTA_PETTA_CALL_GUARD_ADVANCED_V1"])
      rejected])]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (executeCheckedResult)

protected def executeResultCases : Pattern := cases [
  caseStatement (valueSymbol "CETTA_PETTA_CALL_GUARD_RESULT_UNCHECKED_V1")
    (statements [
      effect (call "cetta_petta_call_guard_advance_result_v1"
        [variableExpression "state"]),
      returnSymbol "CETTA_PETTA_CALL_GUARD_ADVANCED_V1"]),
  caseStatement (valueSymbol "CETTA_PETTA_CALL_GUARD_RESULT_CHECKED_V1")
    executeCheckedResult]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (executeResultCases)

protected def arityCheck : Pattern := statements [ifStatement
  (call "cetta_petta_call_guard_arity_matches_v1" [variableExpression "state"])
  (statements [
    effect (call "cetta_petta_call_guard_begin_plan_v1"
      [variableExpression "state"]),
    returnSymbol "CETTA_PETTA_CALL_GUARD_ADVANCED_V1"])
  (fallback "CETTA_PETTA_CALL_GUARD_FALLBACK_WRONG_ARITY_V1")]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (arityCheck)

protected def headCheck : Pattern := statements [ifStatement
  (call "cetta_petta_call_guard_head_matches_v1" [variableExpression "state"])
  arityCheck
  (fallback "CETTA_PETTA_CALL_GUARD_FALLBACK_WRONG_HEAD_V1")]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (headCheck)

protected def revisionCheck : Pattern := statements [ifStatement
  (call "cetta_petta_call_guard_revision_current_v1" [variableExpression "state"])
  headCheck
  (fallback "CETTA_PETTA_CALL_GUARD_FALLBACK_STALE_REVISION_V1")]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (revisionCheck)

def currentnessChecks : Pattern := statements [ifStatement
  (call "cetta_petta_call_guard_owner_current_v1" [variableExpression "state"])
  revisionCheck
  (fallback "CETTA_PETTA_CALL_GUARD_FALLBACK_FOREIGN_OWNER_V1")]

protected def executeStateCases : Pattern := cases [
  caseStatement (valueSymbol "CETTA_PETTA_CALL_GUARD_EXECUTE_AUTHORITY_V1")
    currentnessChecks,
  caseStatement (valueSymbol "CETTA_PETTA_CALL_GUARD_EXECUTE_ARGUMENT_V1")
    (statements [switchStatement
      (call "cetta_petta_call_guard_argument_mode_tag_v1" [variableExpression "state"])
      executeArgumentCases engineFault]),
  caseStatement (valueSymbol "CETTA_PETTA_CALL_GUARD_EXECUTE_BODY_V1")
    (statements [
      effect (call "cetta_petta_call_guard_evaluate_call_v1"
        [variableExpression "state", variableExpression "receipt"]),
      effect (call "cetta_petta_call_guard_begin_result_v1"
        [variableExpression "state"]),
      returnSymbol "CETTA_PETTA_CALL_GUARD_ADVANCED_V1"]),
  caseStatement (valueSymbol "CETTA_PETTA_CALL_GUARD_EXECUTE_RESULT_V1")
    (statements [switchStatement
      (call "cetta_petta_call_guard_execution_result_mode_tag_v1"
        [variableExpression "state"])
      executeResultCases engineFault]),
  caseStatement (valueSymbol "CETTA_PETTA_CALL_GUARD_EXECUTE_INSTALL_V1")
    (statements [
      effect (call "cetta_petta_call_guard_install_occurrence_v1"
        [variableExpression "state", variableExpression "receipt"]),
      effect (call "cetta_petta_call_guard_advance_plan_v1"
        [variableExpression "state"]),
      returnSymbol "CETTA_PETTA_CALL_GUARD_INSTALLED_V1"]),
  /- `begin_plan` selects this explicit phase when the mode, source, and
     evaluated-argument vectors do not have the same shape. -/
  caseStatement (valueSymbol "CETTA_PETTA_CALL_GUARD_EXECUTE_REJECT_V1")
    rejected,
  caseStatement (valueSymbol "CETTA_PETTA_CALL_GUARD_EXECUTE_EMPTY_V1")
    (statements [returnSymbol "CETTA_PETTA_CALL_GUARD_EXECUTED_EMPTY_V1"]),
  caseStatement (valueSymbol "CETTA_PETTA_CALL_GUARD_EXECUTE_DONE_V1")
    (statements [returnSymbol "CETTA_PETTA_CALL_GUARD_EXECUTED_V1"]),
  caseStatement (valueSymbol "CETTA_PETTA_CALL_GUARD_EXECUTE_OUTSIDE_V1")
    (fallback "CETTA_PETTA_CALL_GUARD_FALLBACK_OUTSIDE_FRAGMENT_V1")]
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (executeStateCases)

/-- One explicit hot executor micro-transition. -/
def loweredExecuteTransitionBody : Pattern := statements [
  switchStatement
    (call "cetta_petta_call_guard_execute_state_tag_v1" [variableExpression "state"])
    executeStateCases engineFault]

def loweredCompileTransition : Pattern :=
  function "cetta_generated_petta_call_guard_compile_transition_v1"
    stateOnlyParameters loweredCompileTransitionBody

def loweredExecuteTransition : Pattern :=
  function "cetta_generated_petta_call_guard_execute_transition_v1"
    stateParameters loweredExecuteTransitionBody

protected def stateHook (name returnType : String) : Pattern :=
  externalFunction name returnType stateOnlyParameters
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (stateHook)

protected def stateReceiptHook (name returnType : String) : Pattern :=
  externalFunction name returnType stateParameters
open Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC (stateReceiptHook)

def primitiveHooks : List Pattern := [
  stateHook "cetta_petta_call_guard_compile_state_tag_v1" "CettaTagV1",
  stateHook "cetta_petta_call_guard_declaration_relevant_v1" "CettaBoolV1",
  stateHook "cetta_petta_call_guard_begin_mode_compilation_v1" "CettaUnitV1",
  stateHook "cetta_petta_call_guard_skip_declaration_v1" "CettaUnitV1",
  stateHook "cetta_petta_call_guard_expected_is_atom_v1" "CettaBoolV1",
  stateHook "cetta_petta_call_guard_expected_is_undefined_v1" "CettaBoolV1",
  stateHook "cetta_petta_call_guard_expected_is_hole_v1" "CettaBoolV1",
  stateHook "cetta_petta_call_guard_expected_is_closed_v1" "CettaBoolV1",
  stateHook "cetta_petta_call_guard_emit_raw_mode_v1" "CettaUnitV1",
  stateHook "cetta_petta_call_guard_emit_eval_unchecked_mode_v1" "CettaUnitV1",
  stateHook "cetta_petta_call_guard_emit_eval_checked_mode_v1" "CettaUnitV1",
  stateHook "cetta_petta_call_guard_emit_result_unchecked_mode_v1" "CettaUnitV1",
  stateHook "cetta_petta_call_guard_emit_result_checked_mode_v1" "CettaUnitV1",
  stateHook "cetta_petta_call_guard_emit_plan_v1" "CettaUnitV1",
  stateHook "cetta_petta_call_guard_advance_declaration_v1" "CettaUnitV1",
  stateHook "cetta_petta_call_guard_finish_compiled_family_v1" "CettaUnitV1",
  stateHook "cetta_petta_call_guard_execute_state_tag_v1" "CettaTagV1",
  stateHook "cetta_petta_call_guard_owner_current_v1" "CettaBoolV1",
  stateHook "cetta_petta_call_guard_revision_current_v1" "CettaBoolV1",
  stateHook "cetta_petta_call_guard_head_matches_v1" "CettaBoolV1",
  stateHook "cetta_petta_call_guard_arity_matches_v1" "CettaBoolV1",
  stateHook "cetta_petta_call_guard_begin_plan_v1" "CettaUnitV1",
  stateHook "cetta_petta_call_guard_argument_mode_tag_v1" "CettaTagV1",
  stateReceiptHook "cetta_petta_call_guard_raw_argument_equal_v1" "CettaBoolV1",
  stateReceiptHook "cetta_petta_call_guard_evaluate_argument_v1" "CettaUnitV1",
  stateReceiptHook "cetta_petta_call_guard_get_type_v1" "CettaBoolV1",
  stateReceiptHook "cetta_petta_call_guard_get_metatype_v1" "CettaBoolV1",
  stateHook "cetta_petta_call_guard_advance_argument_v1" "CettaUnitV1",
  stateHook "cetta_petta_call_guard_reject_plan_v1" "CettaUnitV1",
  stateReceiptHook "cetta_petta_call_guard_evaluate_call_v1" "CettaUnitV1",
  stateHook "cetta_petta_call_guard_begin_result_v1" "CettaUnitV1",
  stateHook "cetta_petta_call_guard_execution_result_mode_tag_v1" "CettaTagV1",
  stateReceiptHook "cetta_petta_call_guard_get_result_type_v1" "CettaBoolV1",
  stateReceiptHook "cetta_petta_call_guard_get_result_metatype_v1" "CettaBoolV1",
  stateHook "cetta_petta_call_guard_advance_result_v1" "CettaUnitV1",
  stateReceiptHook "cetta_petta_call_guard_install_occurrence_v1" "CettaUnitV1",
  stateHook "cetta_petta_call_guard_advance_plan_v1" "CettaUnitV1",
  externalFunction "cetta_petta_call_guard_record_fallback_v1" "CettaUnitV1"
    (parameterList [
      parameter "state" "CettaPeTTaCallGuardTransitionStateV1" false,
      valueParameter "reason" "CettaPeTTaCallGuardTransitionOutcomeV1"])]

def loweredProgram : Pattern := sc "structured-c:program" [
  externalFunctions primitiveHooks,
  functions [loweredCompileTransition, loweredExecuteTransition]]

theorem lowered_compile_transition_has_type :
    CarrierWellSorted.HasType
      Mettapedia.GSLT.LanguageDef.StructuredC.language
      WellSorted.FreeTypeContext.empty [] loweredCompileTransition
      (.base "Function") := by
  apply CarrierWellSorted.checkHasType_sound
  set_option maxRecDepth 100000 in
    decide +kernel

theorem lowered_execute_transition_has_type :
    CarrierWellSorted.HasType
      Mettapedia.GSLT.LanguageDef.StructuredC.language
      WellSorted.FreeTypeContext.empty [] loweredExecuteTransition
      (.base "Function") := by
  apply CarrierWellSorted.checkHasType_sound
  set_option maxRecDepth 100000 in
    decide +kernel

theorem lowered_program_has_type :
    CarrierWellSorted.HasType
      Mettapedia.GSLT.LanguageDef.StructuredC.language
      WellSorted.FreeTypeContext.empty [] loweredProgram (.base "Program") := by
  apply CarrierWellSorted.checkHasType_sound
  set_option maxRecDepth 100000 in
    decide +kernel

/-! Syntactic mutation canaries for the load-bearing target order. -/

def metatypeBeforeExactMutation : Pattern := statements [
  effect (call "cetta_petta_call_guard_evaluate_argument_v1"
    [variableExpression "state", variableExpression "receipt"]),
  ifStatement
    (call "cetta_petta_call_guard_get_metatype_v1"
      [variableExpression "state", variableExpression "receipt"])
    advanced
    (statements [ifStatement
      (call "cetta_petta_call_guard_get_type_v1"
        [variableExpression "state", variableExpression "receipt"])
      advanced rejected])]

def revisionBeforeOwnerMutation : Pattern := statements [
  ifStatement
    (call "cetta_petta_call_guard_revision_current_v1" [variableExpression "state"])
    advanced
    (fallback "CETTA_PETTA_CALL_GUARD_FALLBACK_STALE_REVISION_V1")]

theorem exact_before_metatype_is_load_bearing :
    executeCheckedArgument ≠ metatypeBeforeExactMutation := by
  set_option maxRecDepth 100000 in
    decide +kernel

theorem owner_before_revision_is_load_bearing :
    currentnessChecks ≠ revisionBeforeOwnerMutation := by
  set_option maxRecDepth 100000 in
    decide +kernel

theorem compiled_empty_and_outside_fragment_are_distinct :
    valueSymbol "CETTA_PETTA_CALL_GUARD_EXECUTED_EMPTY_V1" ≠
      valueSymbol "CETTA_PETTA_CALL_GUARD_FALLBACK_OUTSIDE_FRAGMENT_V1" := by
  decide +kernel

#print axioms lowered_compile_transition_has_type
#print axioms lowered_execute_transition_has_type
#print axioms lowered_program_has_type
#print axioms exact_before_metatype_is_load_bearing
#print axioms owner_before_revision_is_load_bearing
#print axioms compiled_empty_and_outside_fragment_are_distinct

end Mettapedia.Languages.MeTTa.PeTTa.MainlineCallGuardToStructuredC
