module

public import Std.Data.String.ToNat
public import Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.OrderedReplies
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Execution.Clauses
import all Mettapedia.Validation.GSLT.ScopedEvaluation.Execution.Clauses

/-! # Execution of symbolic clause operands

Interpret symbolic operands in a scheduled clause. A reply is
bound to its ordinal for this candidate only. The driver supplies the
private table, the work clock and the isolated root probe through the same
operations as the instruction interpreter. Term operations here use the
structural operand view.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Execution.OperandTrace

open Algorithms.MeTTa.Simple.Parser (SExpr)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open PrivateCalls.Execution.Operands (Operand opened openedLevel openAt wireClosed millerBody)
open PrivateCalls.Execution.Clauses (BodyOperations modeName close operandNodes)
open Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling (forEachPaid)
open PrivateCalls.Execution.ClauseSchedule (Premise Operation)

structure Ports where
  inputs : Array Operand
  replies : Array (List Operand) := #[]

def Ports.returned (ports : Ports) (value : List Operand) : Ports :=
  {ports with replies := ports.replies.push value}

theorem Ports.earlier_reply (ports : Ports) (value : List Operand) (slot : Nat) (inside : slot < ports.replies.size) :
    (ports.returned value).replies[slot]? = ports.replies[slot]? := by
  simp only [returned, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt inside)]

theorem Ports.new_reply (ports : Ports) (value : List Operand) :
    (ports.returned value).replies[ports.replies.size]? = some value := Array.getElem?_push_size

inductive Value where
  | operand (value : Operand)
  | tuple (fields : List Operand)
  | absent
  deriving DecidableEq, Repr

def Ports.readResult (ports : Ports) (index : Nat) : Except String Value := do
  match ports.replies[index]? with
  | none => throw "C operand refers to an unbound reply"
  | some [value] => pure (.operand value)
  | some values => pure (.tuple values)

def Value.getOperand : Value → Except String Operand
  | .operand value => pure value
  | _ => throw "C expression expects one operand"

def Value.term (value : Value) : Except String Pattern := do
  (← value.getOperand).asTerm

def Value.body : Value → Except String Pattern
  | .operand (.term value) | .operand (.abstraction value) => pure value
  | _ => throw "C expression expects an abstraction body"

def successor : Value → Except String Value
  | .operand (.natural n) =>
    if n + 1 < 2 ^ 29 then pure (.operand (.natural (n+1)))
    else throw "C successor exceeds the immediate integer payload"
  | _ => throw "C successor expects a natural operand"

def predecessor : Value → Except String Value
  | .operand (.natural (n+1)) => pure (.operand (.natural n))
  | _ => throw "C predecessor follows a failed positive test"

def abstraction : Value → Value
  | .operand value => (millerBody value).elim .absent (fun body => .operand (.abstraction body))
  | _ => .absent

def selectChild : Value → Nat → Except String Value
  | .operand (.term (.apply "PcOpened" [.apply label []])),0 => do
    let some level := label.toNat? | throw "invalid opened name in a C operand"
    return .operand (.level level)
  | .operand (.term (.apply _ children)),index => do
    let some selected := children[index]? | throw "C child index is outside the matched constructor"
    return .operand (.term selected)
  | _,_ => throw "C child read follows a failed node test"

def selectField : Value → Nat → Nat → Except String Value
  | .tuple values,arity,index => do
    unless values.length == arity do throw "C reply field uses another tuple width"
    let some operand := values[index]? | throw "C reply is missing its selected field"
    return .operand operand
  | _ ,_ ,_ => throw "C reply field follows a failed tuple test"

theorem selectField_exact (values : List Operand) (index : Nat) {value : Operand} :
    selectField (.tuple values) values.length index = .ok (.operand value) ↔ values[index]? = some value := by
  cases found : values[index]? <;> simp [selectField,found,pure,Except.pure]

def literalNumber (text : String) : Except String Nat := do
  let some number := text.toNat? | throw "malformed numeric field in C operand syntax"
  return number

def build (name : String) (values : List Value) : Except String Value := do
  match name,values with
  | "lv",[.operand (.natural level)] => pure (.operand (.level level))
  | "fv",[.operand (.level level)] => pure (.operand (.term (opened level)))
  | "lv",_ | "fv",_ => throw "C level constructor has the wrong operand"
  | _,_ => return .operand (.term (.apply name (← values.mapM Value.term)))

def evaluate (ports : Ports) : SExpr → Except String Value
  | .list [.atom "input",.atom slot] => do
    let index ← literalNumber slot
    let some value := ports.inputs[index]? | throw "C operand refers outside its input vector"
    return .operand value
  | .list [.atom "result",.atom slot] => do ports.readResult (← literalNumber slot)
  | .list [.atom "symbol",.atom name] => pure (.operand (PrivateCalls.Execution.Operands.symbol name))
  | .list [.atom "natural",.atom number] => return .operand (.natural (← literalNumber number))
  | .list [.atom "bound",.atom number] => return .operand (.term (.bvar (← literalNumber number)))
  | .list [.atom "child",subject,.atom index] => do selectChild (← evaluate ports subject) (← literalNumber index)
  | .list [.atom "reply-field",reply,.atom arity,.atom index] => do
    selectField (← evaluate ports reply) (← literalNumber arity) (← literalNumber index)
  | .list [.atom "abstraction-body",value] => return abstraction (← evaluate ports value)
  | .list [.atom "successor",value] => do successor (← evaluate ports value)
  | .list [.atom "predecessor",value] => do predecessor (← evaluate ports value)
  | .list [.atom "lambda",body] => return .operand (.term (.apply "PcBinder" [← (← evaluate ports body).body]))
  | .list [.atom "open",body,arg] => do
    let argument ← (← evaluate ports arg).term
    unless wireClosed 0 argument do throw "C binder open requires a closed wire argument"
    return .operand (.term (openAt argument 0 (← (← evaluate ports body).body)))
  | .list [.atom "close",name,body] => do
    let fields ← close [← (← evaluate ports name).getOperand,← (← evaluate ports body).getOperand]
    let [closed] := fields | throw "binder close must return one operand"
    return .operand closed
  | .list (.atom "construct" :: .atom name :: args) => do
    build name (← args.attach.mapM fun operand => evaluate ports operand.val)
  | _ => throw "unrecognized symbolic C operand"
termination_by value => sizeOf value
decreasing_by
  all_goals try (have smaller := List.sizeOf_lt_of_mem operand.property)
  all_goals simp_wf
  all_goals omega

theorem evaluate_open_at (ports : Ports) (body arg : SExpr) (wire operand : Pattern)
    (readBody : (evaluate ports body).bind Value.body = .ok wire)
    (readArgument : (evaluate ports arg).bind Value.term = .ok operand)
    (safe : wireClosed 0 operand = true) :
    evaluate ports (.list [.atom "open",body,arg]) = .ok (.operand (.term (openAt operand 0 wire))) := by
  cases argumentValue : evaluate ports arg with
  | error _ => simp [argumentValue,Except.bind] at readArgument
  | ok value =>
      simp only [argumentValue,Except.bind] at readArgument
      cases bodyValue : evaluate ports body with
      | error _ => simp [bodyValue,Except.bind] at readBody
      | ok captured =>
          simp only [bodyValue,Except.bind] at readBody
          rw [evaluate.eq_def]
          simp [argumentValue,bodyValue,readArgument,readBody,safe,bind,pure,Except.bind,Except.pure]

theorem evaluate_close_at (ports : Ports) (name body : SExpr) (level : Nat) (wire : Pattern)
    (readName : evaluate ports name = .ok (.operand (.term (opened level))))
    (readBody : evaluate ports body = .ok (.operand (.term wire))) :
    evaluate ports (.list [.atom "close",name,body]) =
      .ok (.operand (.term (PrivateCalls.Queries.Ordered.GuestDepth.closeAt level 0 wire))) := by
  rw [evaluate.eq_def]
  have parsed : openedLevel (opened level) = some level := by
    change (Nat.repr level).toNat? = some level
    exact Nat.toNat?_repr level
  simp [readName,readBody,Value.getOperand,close,parsed,bind,pure,Except.bind,Except.pure]

def arguments (ports : Ports) (args : List SExpr) : Except String (List Operand) :=
  args.mapM fun value => do (← evaluate ports value).getOperand

def matchesTag (label : String) (arity : Nat) : Value → Bool
  | .operand (.term (.apply actual children)) =>
    if label == "fv" then actual == "PcOpened" && arity == 1 && (openedLevel (.apply actual children)).isSome
    else label == actual && arity == children.length
  | _ => false

structure Body where
  mode : String
  calls : Array Premise
  operations : List Operation

structure Program where
  tabled : List Body
  direct : List Body

def execute {m : Type → Type} [Monad m] [MonadLiftT (Except String) m] [MonadExceptOf String m]
    (ops : BodyOperations m) (body : Body) (tabled : Bool)
    (invoke : String → List Operand → m (Option (List Operand)))
    (emit : List Operand → m (Option (List Operand))) :
    List Operation → Ports → Bool → m (Option (List Operand))
  | [],_,_ => throw "C body has no return after its operand tests"
  | operation :: rest,ports,looped => do
    match operation with
    | .test equal left right =>
      let a ← evaluate ports left
      let b ← evaluate ports right
      if (a == b) == equal then execute ops body tabled invoke emit rest ports looped else return none
    | .tag subject label arity =>
      if matchesTag label arity (← evaluate ports subject) then execute ops body tabled invoke emit rest ports looped
      else return none
    | .positive subject =>
      match ← evaluate ports subject with
      | .operand (.natural (_+1)) => execute ops body tabled invoke emit rest ports looped
      | _ => return none
    | .present subject =>
      match ← evaluate ports subject with
      | .absent => return none
      | _ => execute ops body tabled invoke emit rest ports looped
    | .host subject =>
      unless tabled do throw "direct C judgment opened a root probe"
      let .term raw ← (← evaluate ports subject).getOperand | throw "C probe expects a term"
      if ← ops.miss raw then execute ops body tabled invoke emit rest ports looped else return none
    | .call search name args =>
      let some premise := body.calls[ports.replies.size]? | throw "C invocation is outside its declared sites"
      unless premise.predicate == name && (premise.kind == .search) == search do
        throw "C invocation disagrees with its declared judgment"
      let values ← arguments ports args
      if search then
        unless tabled do throw "direct C judgment opened a reply loop"
        let (mode,ids) ← ops.demand premise values
        forEachPaid ops.charge (fun id => do
          let reply ← ops.reply mode id
          let _ ← execute ops body tabled invoke emit rest (ports.returned reply) true) ids
        return none
      else
        let some reply ← invoke name values | return none
        unless reply.length == premise.outputs.length do return none
        execute ops body tabled invoke emit rest (ports.returned reply) looped
    | .returned values =>
      if looped && (← ops.denied) then return none
      emit (← arguments ports values)
    | .scopedCall .. | .scopeFrame .. | .scopedReturn .. =>
      throw "scoped execution needs context and fresh-frame operations"

def runDirect {m : Type → Type} [Monad m] [MonadLiftT (Except String) m] [MonadExceptOf String m]
    (ops : BodyOperations m) (program : Program) : Nat → String → List Operand → m (Option (List Operand))
  | 0,name,_ => throw s!"direct C judgment {name} did not descend structurally"
  | fuel+1,name,values => do
    unless ← ops.charge do return none
    for body in program.direct do
      if body.mode != name then continue
      let result ← execute ops body false (runDirect ops program fuel) (fun reply => pure (some reply))
        body.operations ⟨values.toArray,#[]⟩ false
      if result.isSome then return result
    return none

def runBodies {m : Type → Type} [Monad m] [MonadLiftT (Except String) m] [MonadExceptOf String m]
    (ops : BodyOperations m) (program : Program) (role : String) (values : List Operand) : m Unit := do
  let invoke := fun name args => runDirect ops program ((args.map operandNodes).sum + 1) name args
  for body in program.tabled do
    if modeName body.mode != role then continue
    let _ ← execute ops body true invoke (fun reply => do ops.publish reply; pure none)
      body.operations ⟨values.toArray,#[]⟩ false

namespace Controls

#guard abstraction (.operand (.term (.apply "PcBinder" [.bvar 0]))) == .operand (.abstraction (.bvar 0))
#guard abstraction (.operand (.term (.apply "PcBinder" [.bvar 1]))) == .absent
#guard (successor (.operand (.natural (2 ^ 29 - 2)))).isOk
#guard !(successor (.operand (.natural (2 ^ 29 - 1)))).isOk

end Controls

end Mettapedia.GSLT.Compilation.PrivateCalls.Execution.OperandTrace
