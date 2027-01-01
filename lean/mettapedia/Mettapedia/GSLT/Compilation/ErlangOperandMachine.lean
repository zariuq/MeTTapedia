module

public import Mettapedia.GSLT.Compilation.ErlangContinuationRules
public import Mettapedia.Languages.Erlang.OperandEvaluationOrder
public import Mettapedia.OSLF.Framework.CongruenceInstanceSteps
public import Mettapedia.Languages.MeTTa.PLeaTTa.Source.Reader
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Printer
import all Init.Data.Repr

/-! # Operand order in the indexed Core Erlang presentation

The arena compiler enters one list port for values, tuples, conses,
primitives, actor operations and arguments of an already evaluated
function. A strategy selects the visit order and whether the accumulated
values must be reversed before the lexical consumer receives them. A
common list-reversal schema emits the two accumulator workers. No
program execution or source rule label is consulted in choosing a row.

Sequence and multiple-value let use generated continuation rules. The arena
retains its other instruction dispatch, function selection and actor requests. The ordinary external
primitive, pattern-failure and guard relations retain their interfaces.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ErlangOperandMachine

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.Erlang
open Mettapedia.Languages.Erlang.OperandEvaluationOrder (Order)
open Mettapedia.GSLT.LanguageDef.ModuleFormat
open Mettapedia.OSLF.Framework.CongruenceInstances

def read (text : String) : Except String Order := do
  let ast ← Mettapedia.Languages.MeTTa.PLeaTTa.Source.Runtime.parseSExpr text
  match ast with
  | .expr [.sym "operand-order",.sym "left-to-right"] => return .leftToRight
  | .expr [.sym "operand-order",.sym "right-to-left"] => return .rightToLeft
  | _ => throw "expected (operand-order left-to-right) or (operand-order right-to-left)"

abbrev app (name : String) (args : List Pattern := []) : Pattern := .apply name args
abbrev var := Pattern.fvar

structure ListSort where
  sort : String
  element : String
  nil : String
  cons : String

def codeList : ListSort := ⟨"ErCodes","ErCode","ErCodesNil","ErCodesCons"⟩
def valueList : ListSort := ⟨"ErValues","ErValue","ErValuesNil","ErValuesCons"⟩

def ListSort.encode (l : ListSort) (xs : List Pattern) := ErlangCompilation.linked l.cons l.nil xs
def ListSort.push (l : ListSort) (x xs : Pattern) := app l.cons [x,xs]
def ListSort.empty (l : ListSort) := app l.nil

@[simp] theorem ListSort.encode_nil (l : ListSort) : l.encode [] = l.empty := rfl
@[simp] theorem ListSort.encode_cons (l : ListSort) (x : Pattern) (xs : List Pattern) :
    l.encode (x::xs) = l.push x (l.encode xs) := rfl

/-- The list notation carries both its constructor sorts and its field sorts. -/
def ListSort.declared (l : ListSort) (language : LanguageDef.Source) : Bool :=
  language.terms.any (fun g => g.label == l.nil && g.category == l.sort && g.params.isEmpty) &&
  language.terms.any (fun g => g.label == l.cons && g.category == l.sort &&
    g.params.map TermParam.typeExpr == [.base l.element,.base l.sort])

theorem authored_list_sorts : codeList.declared ErlangCompilation.baseLanguage = true ∧
    valueList.declared ErlangCompilation.baseLanguage = true := by decide +kernel

def constructor (name result : String) (fields : List (String × String)) : GrammarRule :=
  {label := name, category := result, params := fields.map fun (v,s) => .simple v (.base s), syntaxPattern := []}

/-- The continuation, environment and operation are saved across every
operand. The same field order is used by the existing exception unwinder. -/
def gather (kind todo env seen k : Pattern) := app "ErKGather" [kind,todo,env,seen,k]
def evalAt (pc env k : Pattern) := app "ErEvaluate" [pc,env,k]
def returned (vs k : Pattern) := app "ErReturn" [vs,k]
def build (kind vs env original k : Pattern) := app "ErBuildConfig" [kind,vs,env,original,k]
def start (kind refs env k : Pattern) := app "ErStart" [kind,refs,env,k]
def visit (o : Order) (kind refs env k : Pattern) := match o with
  | .leftToRight => start kind refs env k
  | .rightToLeft => app "ErVisitOrderedCodes" [kind,refs,env,k]
def reverseCodes (kind todo seen env k : Pattern) := app "ErReverseOperandCodes" [kind,todo,seen,env,k]
def reverseValues (kind todo seen env original k : Pattern) := app "ErReverseBuild" [kind,todo,seen,env,original,k]

def knd := var "kind"
def env := var "environment"
def k := var "rest"
def v := var "value"
def todo := var "later"
def rev := var "reversed"
def first := var "first"
abbrev rule := ErlangCompilation.rule

/-- Two rules for reversing any one typed list. The frame-specific pack
and finish functions retain the other fields unchanged across the loop. -/
def reverseRows (name : String) (l : ListSort) (pack : Pattern → Pattern → Pattern)
    (finish : Pattern → Pattern) : List RewriteRule :=
  [rule (name ++ "More") (pack (l.push first todo) rev) (pack todo (l.push first rev)),
   rule (name ++ "Done") (pack l.empty rev) (finish rev)]

def codeReverseRows := reverseRows "OperandCodes" codeList
  (fun t a => reverseCodes knd t a env k) (fun a => visit .rightToLeft knd a env k)

def resultReverseRows := reverseRows "OperandValues" valueList
  (fun t a => reverseValues knd t a env (var "original") k) (fun a => build knd a env (var "original") k)

def entryRule := rule "OrderOperandCodes" (start knd todo env k) (reverseCodes knd todo codeList.empty env k)

def visitEmpty (o : Order) := rule "OperandsEmpty" (visit o knd codeList.empty env k)
  (build knd valueList.empty env valueList.empty k)

def visitMore (o : Order) := rule "OperandsEnter" (visit o knd (codeList.push first todo) env k)
  (evalAt first env (gather knd todo env valueList.empty k))

def returnMore := rule "OperandsNext"
  (returned (valueList.push v valueList.empty) (gather knd (codeList.push first todo) env rev k))
  (evalAt first env (gather knd todo env (valueList.push v rev) k))

def returnLast (o : Order) :=
  let seen := valueList.push v rev
  rule "OperandsLast" (returned (valueList.push v valueList.empty) (gather knd codeList.empty env rev k))
    (match o with
    | .leftToRight => reverseValues knd seen valueList.empty env seen k
    | .rightToLeft => build knd seen env seen k)

def rejectArity (name : String) (actual : Pattern) :=
  rule name (returned actual (gather knd todo env rev k))
    (app "ErInvalid" [app "ErOneValueRequired" [actual]])

def rows (o : Order) : List RewriteRule :=
  [visitEmpty o,visitMore o,returnMore,returnLast o,
    rejectArity "OperandEmptyResult" valueList.empty,
    rejectArity "OperandManyResults" (valueList.push first (valueList.push v (var "tail")))] ++
    resultReverseRows ++ (match o with | .leftToRight => [] | .rightToLeft => entryRule :: codeReverseRows)

def constructors : Order → List GrammarRule
  | .leftToRight => []
  | .rightToLeft =>
    [constructor "ErReverseOperandCodes" "ErMachineConfig"
      [("kind","ErBuild"),("remaining",codeList.sort),("seen",codeList.sort),("env","ErEnvironment"),("k","ErContinuation")],
     constructor "ErVisitOrderedCodes" "ErMachineConfig"
      [("kind","ErBuild"),("ordered",codeList.sort),("env","ErEnvironment"),("k","ErContinuation")]]

/-- Ownership is by the control port and continuation constructor on the
left side. Independent code labels and semantic operation rules are opaque. -/
def operandPort : Pattern → Bool
  | .apply "ErStart" _ | .apply "ErReverseBuild" _ => true
  | .apply "ErReturn" [_,.apply "ErKGather" _] => true
  | _ => false

def install (o : Order) (input : LanguageDef.Source) : LanguageDef.Source :=
  {input with
    terms := input.terms ++ constructors o
    «rewrites» := input.rewrites.filter (fun r => !operandPort r.left) ++ rows o}

theorem inherited {input : LanguageDef.Source} {r : RewriteRule} (o : Order)
    (member : r ∈ input.rewrites) (outside : operandPort r.left = false) :
    r ∈ (install o input).rewrites := List.mem_append_left _ (List.mem_filter.mpr ⟨member,by simp [outside]⟩)

theorem installed {o : Order} {r : RewriteRule} (input : LanguageDef.Source) (member : r ∈ rows o) :
    r ∈ (install o input).rewrites := List.mem_append_right _ member

/-- The selected ports of the actual file are the two list-entry rows,
four return shapes and the two value-reversal rows. This inventory tests
the interface; code generation does not inspect these labels. -/
theorem authored_ports :
    (ErlangCompilation.baseLanguage.rewrites.filter (fun r => operandPort r.left)).map (·.name) =
      ["ReturnGatherMore","ReturnGatherLast","ReturnGatherEmpty","ReturnGatherMany",
       "StartEmpty","StartMore","ReverseMore","ReverseDone"] := by decide +kernel

/-- Public input is an assembled Core Erlang program and a strategy text. -/
def derive (text : String) (program : Program) (initialDepth : Nat := 0) : Except String LanguageDef.Source := do
  let o ← read text
  let prepared ← ErlangCompilation.prepareWith ErlangContinuationRules.instruction program initialDepth
  let machine := install o (ErlangContinuationRules.install prepared.compiled)
  if machine.validate.isEmpty then return machine
  else throw s!"invalid derived machine: {reprStr machine.validate}"

theorem derive_iff (text : String) (program : Program) (depth : Nat) (output : LanguageDef.Source) :
    derive text program depth = .ok output ↔
      ∃ o prepared, read text = .ok o ∧ ErlangCompilation.prepareWith ErlangContinuationRules.instruction program depth = .ok prepared ∧
        (install o (ErlangContinuationRules.install prepared.compiled)).validate = [] ∧ output = install o (ErlangContinuationRules.install prepared.compiled) := by
  unfold derive
  cases parsed : read text with
  | error msg => simp [bind,Except.bind]
  | ok o =>
    cases code : ErlangCompilation.prepareWith ErlangContinuationRules.instruction program depth with
    | error msg => simp [bind,Except.bind]
    | ok prepared =>
      cases valid : (install o (ErlangContinuationRules.install prepared.compiled)).validate with
      | nil =>
        simp [bind,Except.bind,pure,Except.pure,valid]
        exact eq_comm
      | cons err rest => simp [bind,Except.bind,valid,throw,throwThe,MonadExceptOf.throw]

def asModule (machine : LanguageDef.Source) : LanguageDef.ModuleSource.Module :=
  ⟨[],"ErlangOperandMachine",[⟨"Execution",[],.extend none
    [.types machine.types,.terms machine.terms,.equations machine.equations,.rewrites machine.rewrites]⟩],
    some (["Execution"],[])⟩

open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.Match (Bindings applyBindings)
open Mettapedia.GSLT.Compilation.Uniform.MatchesAndInstances (vectorRests bagRests)

private def checkRow (r : RewriteRule) :=
  Admissible r && (vectorRests r.left).isEmpty && (bagRests r.left).isEmpty && r.premises.isEmpty

private theorem checked (o : Order) : (rows o).all checkRow = true := by cases o <;> decide +kernel

private theorem instance_step {lang : LanguageDef.Source} {r : RewriteRule} (member : r ∈ lang.rewrites)
    (ok : checkRow r = true) (b : Bindings) (base : BasePremiseEvaluator) :
    Step base lang (applyBindings b r.left) (applyBindings b r.right) := by
  simp only [checkRow,Bool.and_eq_true,List.isEmpty_iff] at ok
  refine step_of_admissible_instance member ok.1.1.1 ?_ ?_ ?_
  · simp [RestsSettled,ok.1.1.2,ok.1.2,
      Mettapedia.GSLT.Compilation.Uniform.OrderedMatching.Settled,
      Mettapedia.GSLT.Compilation.Uniform.MatchesAndInstances.BagSettled]
  · simp [ok.2]
  · simp [ok.2]

/-- Every generated rule fires at every substitution in the installed
language, for any base premise evaluator. -/
theorem fires {o : Order} (input : LanguageDef.Source) {r : RewriteRule} (member : r ∈ rows o)
    (b : Bindings) (base : BasePremiseEvaluator) :
    Step base (install o input) (applyBindings b r.left) (applyBindings b r.right) :=
  instance_step (installed input member) (List.all_eq_true.mp (checked o) r member) b base

abbrev Runs (base : BasePremiseEvaluator) (o : Order) (input : LanguageDef.Source) :=
  Relation.ReflTransGen (Step base (install o input))

private def held (kind environment rest : Pattern) (more : Bindings) : Bindings :=
  ("kind",kind) :: ("environment",environment) :: ("rest",rest) :: more

local macro "operand_fields" : tactic => `(tactic|
  simp [reverseRows,codeReverseRows,resultReverseRows,entryRule,visitMore,visitEmpty,returnLast,returnMore,
    held,knd,env,k,first,todo,rev,v,reverseCodes,reverseValues,visit,evalAt,gather,start,returned,build,
    Order.gathered,applyBindings,ErlangCompilation.rule,List.find?,ListSort.push,ListSort.empty,codeList,valueList,
    ListSort.encode,ErlangCompilation.linked,ErlangCompilation.node] at *)

private theorem code_reversal (input : LanguageDef.Source) (base : BasePremiseEvaluator) (kind environment rest : Pattern)
    (xs acc : List Pattern) :
    Runs base .rightToLeft input
      (reverseCodes kind (codeList.encode xs) (codeList.encode acc) environment rest)
      (visit .rightToLeft kind (codeList.encode (xs.reverse ++ acc)) environment rest) := by
  induction xs generalizing acc with
  | nil =>
    apply Relation.ReflTransGen.single
    have fire := fires (o := .rightToLeft) input (r := codeReverseRows[1]) (by decide +kernel)
      (held kind environment rest [("reversed",codeList.encode acc)]) base
    operand_fields
    exact fire
  | cons x xs ih =>
    have step : Step base (install .rightToLeft input)
        (reverseCodes kind (codeList.encode (x::xs)) (codeList.encode acc) environment rest)
        (reverseCodes kind (codeList.encode xs) (codeList.encode (x::acc)) environment rest) := by
      have fire := fires (o := .rightToLeft) input (r := codeReverseRows[0]) (by decide +kernel)
        (held kind environment rest [("first",x),("later",codeList.encode xs),("reversed",codeList.encode acc)]) base
      operand_fields
      exact fire
    simpa [List.reverse_cons,List.append_assoc] using (ih (x::acc)).head step

private theorem values_reversal (input : LanguageDef.Source) (base : BasePremiseEvaluator) (o : Order)
    (kind environment original rest : Pattern) (xs acc : List Pattern) :
    Runs base o input (reverseValues kind (valueList.encode xs) (valueList.encode acc) environment original rest)
      (build kind (valueList.encode (xs.reverse ++ acc)) environment original rest) := by
  induction xs generalizing acc with
  | nil =>
    apply Relation.ReflTransGen.single
    have fire := fires (o := o) input (r := resultReverseRows[1]) (by cases o <;> decide +kernel)
      (held kind environment rest [("reversed",valueList.encode acc),("original",original)]) base
    operand_fields
    exact fire
  | cons x xs ih =>
    have step : Step base (install o input)
        (reverseValues kind (valueList.encode (x::xs)) (valueList.encode acc) environment original rest)
        (reverseValues kind (valueList.encode xs) (valueList.encode (x::acc)) environment original rest) := by
      have fire := fires (o := o) input (r := resultReverseRows[0]) (by cases o <;> decide +kernel)
        (held kind environment rest [("first",x),("later",valueList.encode xs),
          ("reversed",valueList.encode acc),("original",original)]) base
      operand_fields
      exact fire
    simpa [List.reverse_cons,List.append_assoc] using (ih (x::acc)).head step

theorem entry_visits (input : LanguageDef.Source) (base : BasePremiseEvaluator) (o : Order)
    (kind environment rest : Pattern) (xs : List Pattern) :
    Runs base o input (start kind (codeList.encode xs) environment rest)
      (visit o kind (codeList.encode (o.visit xs)) environment rest) := by
  cases o with
  | leftToRight => exact .refl
  | rightToLeft =>
    have step : Step base (install .rightToLeft input) (start kind (codeList.encode xs) environment rest)
        (reverseCodes kind (codeList.encode xs) codeList.empty environment rest) := by
      have fire := fires (o := .rightToLeft) input (r := entryRule) (by decide +kernel) (held kind environment rest [("later",codeList.encode xs)]) base
      operand_fields
      exact fire
    simpa [Order.visit] using (code_reversal input base kind environment rest xs []).head step

private theorem last_value (input : LanguageDef.Source) (base : BasePremiseEvaluator) (o : Order)
    (kind environment rest x : Pattern) (acc : List Pattern) :
    Runs base o input (returned (valueList.encode [x]) (gather kind codeList.empty environment (valueList.encode acc) rest))
      (build kind (valueList.encode (o.gathered (x::acc))) environment (valueList.encode (x::acc)) rest) := by
  have fire := fires (o := o) input (r := returnLast o) (by cases o <;> decide +kernel)
    (held kind environment rest [("value",x),("reversed",valueList.encode acc)]) base
  cases o with
  | leftToRight =>
    have one : Step base (install .leftToRight input)
        (returned (valueList.encode [x]) (gather kind codeList.empty environment (valueList.encode acc) rest))
        (reverseValues kind (valueList.encode (x::acc)) valueList.empty environment (valueList.encode (x::acc)) rest) := by
      operand_fields
      exact fire
    simpa [Order.gathered] using
      (values_reversal input base .leftToRight kind environment (valueList.encode (x::acc)) rest (x::acc) []).head one
  | rightToLeft =>
    apply Relation.ReflTransGen.single
    operand_fields
    exact fire

private theorem gather_all (input : LanguageDef.Source) (base : BasePremiseEvaluator) (o : Order)
    (kind environment rest : Pattern) (f : Pattern → Pattern) (x : Pattern) (xs acc : List Pattern)
    (returns : ∀ c ∈ x::xs, ∀ frame, Runs base o input (evalAt c environment frame)
      (returned (valueList.encode [f c]) frame)) :
    let collected := ((x::xs).map f).reverse ++ acc
    Runs base o input (evalAt x environment (gather kind (codeList.encode xs) environment (valueList.encode acc) rest))
      (build kind (valueList.encode (o.gathered collected)) environment (valueList.encode collected) rest) := by
  dsimp only
  induction xs generalizing x acc with
  | nil =>
    simpa using (returns x (by simp) _).trans (last_value input base o kind environment rest (f x) acc)
  | cons y ys ih =>
    have step : Step base (install o input)
        (returned (valueList.encode [f x]) (gather kind (codeList.encode (y::ys)) environment (valueList.encode acc) rest))
        (evalAt y environment (gather kind (codeList.encode ys) environment (valueList.encode (f x :: acc)) rest)) := by
      have fire := fires (o := o) input (r := returnMore) (by cases o <;> decide +kernel)
        (held kind environment rest [("value",f x),("first",y),("later",codeList.encode ys),("reversed",valueList.encode acc)]) base
      operand_fields
      exact fire
    have later := ih y (f x :: acc) (fun c inside frame => returns c (List.mem_cons_of_mem _ inside) frame)
    simpa [List.reverse_cons,List.append_assoc] using ((returns x (by simp) _).tail step).trans later

/-- For every arity, every list of independently returning operands feeds
the lexical values to the real consumer. The traversal executes the
installed rows; the hypothesis concerns only evaluation of individual code
references with the pending continuation. No cost or effect-independence
claim is made for an arbitrary Erlang operand. -/
theorem lexical_operands (input : LanguageDef.Source) (base : BasePremiseEvaluator) (o : Order)
    (kind environment rest : Pattern) (f : Pattern → Pattern) (xs : List Pattern)
    (returns : ∀ c ∈ xs, ∀ frame, Runs base o input (evalAt c environment frame)
      (returned (valueList.encode [f c]) frame)) :
    Runs base o input (start kind (codeList.encode xs) environment rest)
      (build kind (valueList.encode (xs.map f)) environment
        (valueList.encode (((o.visit xs).map f).reverse)) rest) := by
  rw [← OperandEvaluationOrder.independent_values o xs f]
  apply (entry_visits input base o kind environment rest xs).trans
  generalize equation : o.visit xs = visited
  cases visited with
  | nil =>
    have one := fires (o := o) input (r := visitEmpty o) (by cases o <;> decide +kernel)
      (held kind environment rest []) base
    apply Relation.ReflTransGen.single
    cases o <;> operand_fields <;> exact one
  | cons x nexts =>
    have enter : Step base (install o input) (visit o kind (codeList.encode (x::nexts)) environment rest)
        (evalAt x environment (gather kind (codeList.encode nexts) environment valueList.empty rest)) := by
      have fire := fires (o := o) input (r := visitMore o) (by cases o <;> decide +kernel)
        (held kind environment rest [("first",x),("later",codeList.encode nexts)]) base
      cases o <;> operand_fields <;> exact fire
    have permitted (c : Pattern) (found : c ∈ x::nexts) : c ∈ xs := by
      rw [← equation] at found
      cases o <;> simpa [Order.visit] using found
    simpa using (gather_all input base o kind environment rest f x nexts []
      (fun c found => returns c (permitted c found))).head enter

end Mettapedia.GSLT.Compilation.ErlangOperandMachine
