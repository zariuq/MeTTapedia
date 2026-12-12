module

public import Mettapedia.Validation.GSLT.ScopedEvaluation.C.SymbolTable
public import Mettapedia.Validation.GSLT.ScopedEvaluation.C.ReplyLoops

/-! # Operand origins and tests in private-call bodies

A local is represented by where its value came from. Inputs start at their
declared ports. A match can select a child or the body of an abstraction.
Each call contributes its own reply fields. Resolving names in this way
keeps repeated bindings, field order and scoped operations visible in the
comparison of the C body with its certified schedule.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.RuleC.OperandTrace

open Algorithms.MeTTa.Simple.Parser (SExpr)
open PrivateCalls.Execution.ClauseSchedule (Clause Kind ScopeChange Operation mapEdit)
open PrivateCalls.RuleC (SymbolTable Constructor)

/-- Canonical operand syntax. The outer constructors identify origin and
operation. Authored labels only appear as data inside their fields. -/
def form (operator : String) (fields : List SExpr) : SExpr := .list (.atom operator :: fields)

def number (value : Nat) : SExpr := .atom (toString value)

def input (index : Nat) : SExpr := form "input" [number index]

def symbol (name : String) : SExpr := form "symbol" [.atom name]

def natural (value : Nat) : SExpr := form "natural" [number value]

def bound (index : Nat) : SExpr := form "bound" [number index]

def construct (name : String) (fields : List SExpr) : SExpr :=
  if fields.isEmpty then symbol name else form "construct" (.atom name :: fields)

def child (parent : SExpr) (index : Nat) : SExpr := form "child" [parent,number index]

def result (call : Nat) : SExpr := form "result" [number call]

def saved (slot : Nat) : SExpr := form "saved" [number slot]

def scopeName (slot : Nat) : SExpr := form "scope-name" [number slot]

def replyField (reply : SExpr) (arity index : Nat) : SExpr := form "reply-field" [reply,number arity,number index]

structure Trace where
  operations : Array Operation := #[]
  calls : Nat := 0
  deriving Repr

def Trace.add (trace : Trace) (operation : Operation) : Trace :=
  {trace with operations := trace.operations.push operation}

def Trace.invoke (trace : Trace) (search : Bool) (name : String) (args : List SExpr)
    (edits : List ScopeChange := []) : Trace × SExpr :=
  (⟨trace.operations.push (Operation.invoke search name args edits), trace.calls + 1⟩, result trace.calls)

structure Register where
  value : SExpr
  abstraction : Bool := false

abbrev Registers := List (String × Register)

structure Planned where
  registers : Registers := []
  trace : Trace := {}

def isRegister (name : String) : Bool := name.startsWith "$" && name != "$"

def register (env : Registers) (name : String) : Except String Register :=
  match env.lookup name with
  | some value => .ok value
  | none => .error s!"unknown scheduled register {name}"

def literal (name : String) : Except String SExpr := do
  if name.startsWith "^" then
    let some index := (name.drop 1).toString.toNat? | throw "invalid bound index in scheduled operand"
    return bound index
  if name == "z" then return natural 0
  if let some value := name.toNat? then return natural value
  return symbol name

def expression (env : Registers) : SExpr → Except String SExpr
  | .atom name =>
    if isRegister name then do
      let found ← register env name
      return if found.abstraction then form "lambda" [found.value] else found.value
    else literal name
  | .list [.atom "s",n] => return form "successor" [← expression env n]
  | .list [.atom "@native-scope-slot", .atom raw] =>
    match raw.toNat? with | some slot => pure (scopeName slot) | none => throw "invalid private scoped name slot"
  | .list [.atom "@apply",.atom name,argument] => do
    let binder ← register env name
    return form "open" [binder.value,← expression env argument]
  | .list [.atom "lam",.list [.atom "@apply",.atom name,.atom "^0"]] => do
    let binder ← register env name
    return form "lambda" [binder.value]
  | .list [.atom "lam",.list [.atom "@text",body]] => return form "lambda" [← expression env body]
  | .list (.atom label :: children) => do
    unless !["lam","@apply","@text"].contains label do throw "unqualified binder form in a scheduled operand"
    return construct label (← children.attach.mapM fun operand => expression env operand.val)
  | _ => throw "malformed scheduled operand"
termination_by value => sizeOf value
decreasing_by
  all_goals try (have smaller := List.sizeOf_lt_of_mem operand.property)
  all_goals simp_wf
  all_goals omega

def Planned.bind (plan : Planned) (name : String) (value : SExpr) (abstraction := false) : Except String Planned := do
  if name.startsWith "$_" then return plan
  match plan.registers.lookup name with
  | none => return {plan with registers := (name,⟨value,abstraction⟩) :: plan.registers}
  | some earlier =>
    unless earlier.abstraction == abstraction do throw "scheduled match changes a register's binder kind"
    return {plan with trace := plan.trace.add (.test true value earlier.value)}

def pattern (plan : Planned) (value : SExpr) : SExpr → Except String Planned
  | .atom name =>
    if isRegister name then plan.bind name value
    else do
      let expected ← literal name
      return {plan with trace := plan.trace.add (.test true value expected)}
  | .list [.atom "s",previous] =>
    pattern {plan with trace := plan.trace.add (.positive value)} (form "predecessor" [value]) previous
  | slotPattern@(.list [.atom "@native-scope-slot", .atom _]) => do
    let expected ← expression plan.registers slotPattern
    return {plan with trace := plan.trace.add (.test true value expected)}
  | .list [.atom "lam",.list [.atom "@apply",.atom name,.atom "^0"]] =>
    let body := form "abstraction-body" [value]
    {plan with trace := plan.trace.add (.present body)}.bind name body true
  | .list (.atom label :: fields) => do
    unless !["lam","@apply","@text","@native-scope-slot"].contains label do
      throw "unqualified binder pattern in a scheduled match"
    let plan := {plan with trace := plan.trace.add (.tag value label fields.length)}
    (fields.attach.zipIdx).foldlM (fun current (field,index) => pattern current (child value index) field.val) plan
  | _ => throw "malformed scheduled binding pattern"
termination_by item => sizeOf item
decreasing_by
  all_goals try (have smaller := List.sizeOf_lt_of_mem field.property)
  all_goals simp_wf
  all_goals omega

def patterns (plan : Planned) (values shapes : List SExpr) : Except String Planned := do
  unless values.length == shapes.length do throw "scheduled match has a different number of values and patterns"
  (values.zip shapes).foldlM (fun current (value,shape) => pattern current value shape) plan

def scheduled (clause : Clause) : Except String (List Operation) := do
  let head ← patterns {} ((List.range clause.inputs.length).map input) clause.inputs
  let mut plan := if clause.freshNames = 0 then head
    else {head with trace := head.trace.add (.scopeFrame clause.freshNames)}
  for premise in clause.scheduled do
    let args ← premise.inputs.mapM (expression plan.registers)
    match premise.kind with
    | .check =>
        let [left,right] := args | throw "invalid comparison width in the scheduled body"
        plan := {plan with trace := plan.trace.add (.test (premise.predicate == "=") left right)}
    | .host =>
        let [subject] := args | throw "invalid closed-miss subject"
        plan := {plan with trace := plan.trace.add (.host subject)}
    | .close =>
        let [name,body] := args | throw "invalid close operands"
        let closed := form "close" [name,body]
        plan ← patterns {plan with trace := plan.trace.add (.present closed)} [closed] premise.outputs
    | .call | .search =>
        let scope ← premise.scope.mapM (mapEdit (expression plan.registers))
        let (trace,reply) := plan.trace.invoke (premise.kind == .search) premise.predicate args scope
        let width := premise.outputs.length
        let values := if width == 1 then [reply] else (List.range width).map (replyField reply width)
        let trace := if premise.kind == .call && width == 1 then trace.add (.present reply) else trace
        plan ← patterns {plan with trace} values premise.outputs
  let results ← clause.outputs.mapM (expression plan.registers)
  let terminal := if clause.freshNames = 0 || results.isEmpty then Operation.returned results else .scopedReturn results
  return (plan.trace.add terminal).operations.toList

end Mettapedia.GSLT.Compilation.PrivateCalls.RuleC.OperandTrace
