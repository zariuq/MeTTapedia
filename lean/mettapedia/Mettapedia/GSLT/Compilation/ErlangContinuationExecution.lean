module

public import Mettapedia.GSLT.Compilation.ErlangOperandMachine
import all Mettapedia.GSLT.Compilation.ErlangOperandMachine
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.ErlangBindingExecution
public import Batteries.Tactic.OpenPrivate
public import Mettapedia.GSLT.Core.ComputationQuotient
import all Mettapedia.GSLT.Compilation.ErlangContinuationRules

/-! # Realization of the receiving continuations in indexed Core Erlang

One source return through a let becomes a return to the binder worker and
one recursive transition per supplied slot, followed by success or an
arity diagnostic. The original expected count and value vector are available
even after several bindings. A sequence immediately enters its body.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ErlangContinuationRules.Execution
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator Step)
open Mettapedia.OSLF.MeTTaIL.Match (Bindings applyBindings)
open Mettapedia.Languages.Erlang.OperandEvaluationOrder (Order)
open Mettapedia.GSLT.LanguageDef.ModuleFormat
open ErlangCompilation (node count code values valueList environment extend)
open private instance_step checkRow from Mettapedia.GSLT.Compilation.ErlangOperandMachine

abbrev machine (o : Order) (input : LanguageDef.Source) := ErlangOperandMachine.install o (install input)
abbrev Walk (base : BasePremiseEvaluator) (o : Order) (input : LanguageDef.Source) :=
  ComputationQuotient.Split.Trace (fun (_ : Unit) => Step base (machine o input))

private theorem checked : rows.all (fun r => checkRow r && !ErlangOperandMachine.operandPort r.left) = true := by decide +kernel

private theorem fires (o : Order) (input : LanguageDef.Source) {r : RewriteRule} (member : r ∈ rows) (b : Bindings) (base : BasePremiseEvaluator) :
    Step base (machine o input) (applyBindings b r.left) (applyBindings b r.right) := by
  obtain ⟨ok,outside⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked _ member)
  exact instance_step (ErlangOperandMachine.inherited o (included input member) (by simpa using outside)) ok b base

/-- The receiving frame records the lexical body and environment while the child executes. -/
theorem normal (base : BasePremiseEvaluator) (o : Order) (l : LanguageDef.Source) (m : Receive Pattern) (vs body env k : Pattern) :
    Step base (machine o l) (returnTo vs (frame m body env k)) (resume m vs body env k) := by
  let b : Bindings := [("values",vs),("body",body),("environment",env),("rest",k)]
  cases m with
  | discard =>
    have f := fires o l (r := (continuationRows "Sequence" .discard)[0]) (by decide +kernel) b base
    simpa [rows,continuationRows,returnTo,frame,resume,evaluate,ErlangCompilation.rule,node,v,b,applyBindings,List.find?] using f
  | bindExact n =>
    have f := fires o l (r := (continuationRows "LetValues" (.bindExact (v "count")))[0]) (by decide +kernel) (("count",n)::b) base
    simpa [rows,continuationRows,returnTo,frame,resume,bindLoop,ErlangCompilation.rule,node,v,b,applyBindings,List.find?] using f

theorem unwind (base : BasePremiseEvaluator) (o : Order) (l : LanguageDef.Source) (m : Receive Pattern) (fault body env k : Pattern) :
    Step base (machine o l) (raiseTo fault (frame m body env k)) (raiseTo fault k) := by
  let b : Bindings := [("fault",fault),("body",body),("environment",env),("rest",k)]
  cases m with
  | discard =>
    have f := fires o l (r := (continuationRows "Sequence" .discard)[1]) (by decide +kernel) b base
    simpa [rows,continuationRows,raiseTo,frame,ErlangCompilation.rule,node,v,b,applyBindings,List.find?] using f
  | bindExact n =>
    have f := fires o l (r := (continuationRows "LetValues" (.bindExact (v "count")))[1]) (by decide +kernel) (("count",n)::b) base
    simpa [rows,continuationRows,raiseTo,frame,ErlangCompilation.rule,node,v,b,applyBindings,List.find?] using f

def invalid (expected original : Pattern) := node "ErInvalid" [node "ErReturnArity" [expected,original]]

private def registers (body env k expected original : Pattern) : Bindings :=
  [("body",body),("environment",env),("rest",k),("expected",expected),("original",original)]

local macro "binding_fields" : tactic => `(tactic|
  simp [rows,bindingRows,bindLoop,evaluate,invalid,ErlangCompilation.rule,node,v,registers,applyBindings,List.find?,count,values,ErlangCompilation.linked] at *)

/-- The number of worker transitions is one plus the number of successfully
paired slots. A mismatched vector never reaches the body through this path. -/
theorem bind_walk (base : BasePremiseEvaluator) (o : Order) (l : LanguageDef.Source) (arity : Nat) (args : List Pattern)
    (scope body expected original k : Pattern) :
    Walk base o l (bindLoop (count arity) (values args) scope body expected original k)
      (List.replicate (min arity args.length + 1) ())
      (if args.length = arity then evaluate body (extend args scope) k else invalid expected original) := by
  induction args generalizing arity scope with
  | nil =>
    cases arity with
    | zero =>
      have f := fires o l (r := bindingRows[1]) (by decide +kernel) (registers body scope k expected original) base
      apply ComputationQuotient.Split.Trace.cons (by binding_fields; exact f)
      exact .nil _
    | succ n =>
      have f := fires o l (r := bindingRows[2]) (by decide +kernel) (("count",count n)::registers body scope k expected original) base
      apply ComputationQuotient.Split.Trace.cons (by binding_fields; exact f)
      exact .nil _
  | cons h t ih =>
    cases arity with
    | zero =>
      have f := fires o l (r := bindingRows[3]) (by decide +kernel) (("head",h)::("tail",values t)::registers body scope k expected original) base
      apply ComputationQuotient.Split.Trace.cons (by binding_fields; exact f)
      exact .nil _
    | succ n =>
      have f := fires o l (r := bindingRows[0]) (by decide +kernel) (("head",h)::("tail",values t)::("count",count n)::registers body scope k expected original) base
      have step : Step base (machine o l) (bindLoop (count (n+1)) (values (h::t)) scope body expected original k)
          (bindLoop (count n) (values t) (node "ErEnvironmentCons" [h,scope]) body expected original k) := by
        binding_fields; exact f
      simpa [List.length_cons,Nat.succ_min_succ,List.replicate_succ,extend,List.foldl_cons] using
        (ComputationQuotient.Split.Trace.cons (l := ()) step (ih n (node "ErEnvironmentCons" [h,scope])))

open Mettapedia.Languages.Erlang (Program MachineState Value Environment Continuation Frame Fault)
open Mettapedia.Languages.Erlang.OperandEvaluationOrder (step returnedAt)
open ErlangCompilation.BindingExecution (environment_extend valueList_eq_values)

/-- Independent source return and the generated return agree for every sequence,
including a child which produced zero or several values. -/
theorem sequence_return (base : BasePremiseEvaluator) (o : Order) (l : LanguageDef.Source) (p : Program)
    (vs : List Value) (body : Nat) (env : Environment) (stack : Continuation) (k : Pattern) :
    step o p (.returned vs (.sequence body env :: stack)) = .ok (some (.evaluate body env stack)) ∧
    Step base (machine o l) (returnTo (valueList vs) (frame .discard (code body) (environment env) k))
      (evaluate (code body) (environment env) k) :=
  ⟨rfl, normal base o l .discard ..⟩

/-- At the source an arity mismatch is an internal diagnostic. The wire records the
actual vector alongside the original expected count, including after a partial bind. -/
theorem let_return (base : BasePremiseEvaluator) (o : Order) (l : LanguageDef.Source) (p : Program)
    (n body : Nat) (vs : List Value) (env : Environment) (stack : Continuation) (k : Pattern) :
    step o p (.returned vs (.letValues n body env :: stack)) =
      (if vs.length = n then .ok (some (.evaluate body (Mettapedia.Languages.Erlang.extend env vs) stack))
       else .error (.returnArity n vs.length)) ∧
    Walk base o l (returnTo (valueList vs) (frame (.bindExact (count n)) (code body) (environment env) k))
      (() :: List.replicate (min n vs.length + 1) ())
      (if vs.length = n then evaluate (code body) (environment (Mettapedia.Languages.Erlang.extend env vs)) k
       else invalid (count n) (valueList vs)) := by
  constructor
  · by_cases h : vs.length = n <;> simp [step,returnedAt,Mettapedia.Languages.Erlang.returnValues,h,
      bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]
  · refine .cons (normal base o l (.bindExact (count n)) ..) ?_
    simpa only [resume,valueList_eq_values,List.length_map,environment_extend] using
      bind_walk base o l n (vs.map ErlangCompilation.value) (environment env) (code body) (count n) (valueList vs) k

/-- Both frames discard their saved body when a fault propagates. The independent
machine unwinds to the first handler in one call; the generated rules pop one frame. -/
theorem fault_unwinds (base : BasePremiseEvaluator) (o : Order) (l : LanguageDef.Source) (m : Receive Nat)
    (f : Fault) (body : Nat) (env : Environment) (stack : Continuation) (k : Pattern) :
    Mettapedia.Languages.Erlang.raiseFault f ((match m with
      | .discard => Frame.sequence body env | .bindExact n => .letValues n body env) :: stack) =
      Mettapedia.Languages.Erlang.raiseFault f stack ∧
    Step base (machine o l) (raiseTo (ErlangCompilation.fault f) (frame (m.map count) (code body) (environment env) k))
      (raiseTo (ErlangCompilation.fault f) k) :=
  ⟨by cases m <;> rfl, unwind base o l (m.map count) ..⟩

end Mettapedia.GSLT.Compilation.ErlangContinuationRules.Execution
