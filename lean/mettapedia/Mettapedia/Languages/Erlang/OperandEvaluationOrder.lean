module

public import Mettapedia.Languages.Erlang.Machine
public import Mettapedia.Languages.Erlang.Assembly

/-! # Visiting Core Erlang operands in either order

The arena and its code references are shared. Argument order is selected at
an argument-list entry. Gathered values are restored to their source positions
before building a tuple, invoking a primitive or issuing an actor request.
Function position, sequence, clause choice and guard semantics use the existing
Erlang machine. The left-to-right reading agrees at every machine state.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.Erlang.OperandEvaluationOrder

inductive Order where
  | leftToRight | rightToLeft
  deriving DecidableEq, Repr

def Order.visit {α : Type*} : Order → List α → List α
  | .leftToRight => id
  | .rightToLeft => List.reverse

/-- At the last gather, the stack stores values in reverse visitation order. -/
def Order.gathered {α : Type*} : Order → List α → List α
  | .leftToRight => List.reverse
  | .rightToLeft => id

/-- Every independently returning operand contributes its value in source
position, even for an order-sensitive consumer such as subtraction. -/
theorem independent_values {α β : Type*} (o : Order) (operands : List α) (value : α → β) :
    o.gathered (((o.visit operands).map value).reverse) = operands.map value := by
  cases o <;> simp [Order.visit,Order.gathered,List.map_reverse]

def enter (o : Order) (p : Program) (k : Build) (args : List Code) (e : Environment) (stack : Continuation) :=
  startArguments p k (o.visit args) e stack

def executeAt (o : Order) (p : Program) (pc : Code) (inst : Instruction) (e : Environment) (stack : Continuation) :=
  match inst with
  | .values fields => enter o p .values fields e stack
  | .tuple fields => enter o p .tuple fields e stack
  | .cons x y => enter o p .cons [x,y] e stack
  | .primitive op args => enter o p (.primitive op) args e stack
  | .actor op args => enter o p (.actor op) args e stack
  | other => execute p pc other e stack

def returnedAt (o : Order) (p : Program) (vs : List Value) (stack : Continuation) : Except InternalError MachineState :=
  match stack with
  | .applyFunction args e :: rest => do enter o p (.apply (← oneValue vs)) args e rest
  | .gather k [] _ rev :: rest => do finishBuild p k (o.gathered ((← oneValue vs) :: rev)) rest
  | _ => returnValues p vs stack

def step (o : Order) (p : Program) : MachineState → Except InternalError (Option MachineState)
  | .evaluate pc e stack => do
    let some inst := p.instruction? pc | throw (.missingCode pc)
    return some (← executeAt o p pc inst e stack)
  | .returned vs stack => do return some (← returnedAt o p vs stack)
  | other => other.step? p

theorem step_left (p : Program) (q : MachineState) : step .leftToRight p q = q.step? p := by
  cases q with
  | evaluate pc e stack =>
    cases h : p.instruction? pc with
    | none => simp [step,MachineState.step?,evaluateInstruction,h,bind,Except.bind]; rfl
    | some i => cases i <;> simp [step,MachineState.step?,evaluateInstruction,h,executeAt,enter,Order.visit,execute]
  | returned vs stack =>
    cases stack with
    | nil => rfl
    | cons f rest => cases f <;> first | rfl | (rename_i k todo e acc; cases todo <;> rfl)
  | choose | request | halted => rfl

def run (o : Order) (p : Program) : Nat → MachineState → Except InternalError MachineState
  | 0,q => .ok q
  | n + 1,q => match step o p q with
    | .error e => .error e
    | .ok none => .ok q
    | .ok (some r) => run o p n r

theorem run_left (p : Program) (n : Nat) (q : MachineState) : run .leftToRight p n q = advance p n q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [run,advance,step_left]
    cases q.step? p with
    | error => rfl
    | ok next => cases next <;> simp [ih]

namespace Controls
open Assembly

def independent : Program := assemble (primitive .subtract [integer 11,integer 4])
def competingFaults : Program := assemble (tuple [
  primitive .add [atom "bad",integer 1],apply (integer 3) []])
def sends : Program := assemble (tuple [
  actor .send [variableRef 0,atom "first"],actor .send [variableRef 0,atom "second"]])

def observations (o : Order) (p : Program) (q : MachineState) : Nat → Except InternalError (List Value)
  | 0 => pure []
  | n+1 => do
    match ← run o p 100 q with
    | .request (.send _ message) stack =>
      return message :: (← observations o p (.returned [message] stack) n)
    | _ => pure []

def hasFault (o : Order) (f : Fault) : Bool :=
  match run o competingFaults 100 (begin competingFaults) with
  | .ok (.halted (.error actual)) => actual == f
  | _ => false

def valueOf (o : Order) : Bool :=
  match run o independent 100 (begin independent) with
  | .ok (.halted (.ok [actual])) => actual == .literal (.integer 7)
  | _ => false

theorem fault_order : hasFault .leftToRight .badarith = true ∧
    hasFault .rightToLeft (.badfun (.literal (.integer 3))) = true := by decide_cbv

theorem subtraction_positions : valueOf .leftToRight = true ∧ valueOf .rightToLeft = true := by decide_cbv

def messages (o : Order) :=
  (observations o sends (.evaluate sends.entry [.pid 7] []) 3).toOption.map
    (List.map fun | .literal (.atom a) => a | _ => "")

theorem send_order : messages .leftToRight = some ["first","second"] ∧
    messages .rightToLeft = some ["second","first"] := by decide_cbv
end Controls
end Mettapedia.Languages.Erlang.OperandEvaluationOrder
