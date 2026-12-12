module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineTypedSource
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceDeclarations
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceTypeQueries
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceTypeLibrary
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineOperandGraphControls
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineTypedSource
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceDeclarations
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceTypeQueries
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceTypeLibrary
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineOperandGraphControls

/-!
Open operand and body occurrences run as source goals. Declaration checks
use the normal grouped typed-call consumer; these controls do not supply
fake answers or a hand-computed substitution to that consumer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineTypedSourceControls

open Mettapedia.Logic.LP (Subst)
open Mettapedia.Logic.ConstraintTypes (Trace)
open Mettapedia.Logic.Prolog
open Mettapedia.Logic.Prolog.SourceSignature (atom integer call predicate list var)
open Mettapedia.Machines.OrderedProtocol.Offers (readWorld yieldOne)
open IntrinsicTypeFacts (TypeTerm named signature)
open IndependentTypeOutput (row elements)
open MainlineOpenApplication (Answer Exit Plan BodyReply)
open MainlineRetainedGraph (World)
open MainlineGraphSourceControls (sourceWorld)
open MainlineGraphReduceControls (encoding memory)
open MainlineGraphResolutionControls (defaultHook)
open MainlineOperandGraphControls (mark)
open MainlineTypedSource (Request Schedule directBody prepareBody)

inductive Fault where
  | typeRead (reason : MainlineSourceTypeQueries.Issue)
  | typeLibrary (issue : ReaderProgram.Error (ReaderDirective.Error Unit))
  | source (reason : MainlineReachedLength.Issue MainlineRetainedGraph.Fault)
  | observation (reason : MainlineSourceAnswer.Issue)
  | arityProfile (reason : MainlineSourceArityFacts.Issue)

abbrev Result := Trace (Answer World) (Exit World Fault) String

inductive Ordinary where
  | literal (expression : TypeTerm)
  | translated (request : Request)
  | late (request : MainlineTypedSource.LateRequest)

def schedule : Schedule Fault Result :=
  ⟨Trace.effect, fun _ _ _ _ pause cursor => pause .graphStillRunning cursor, 450, .source, .observation⟩

def graphSchedule : MainlineLiveRegistryGraph.Schedule Mettapedia.Logic.LP.FiniteUnificationBoundary.Delay Result :=
  ⟨encoding, [], Trace.effect, schedule.window,
    fun _ _ _ _ _ pause session => pause .graphStillRunning session, 300, 300, 450, 100⟩

def num (value : Int) : TypeTerm := .const (.number (toString value))
def x : TypeTerm := .var 2
def y : TypeTerm := .var 4
def app (name : String) (args : List TypeTerm) : TypeTerm := row (named name :: args)

def computedOperand : TypeTerm := row [app "which-late" [], x]

def computedGoal : MainlineTypedSource.LateRequest :=
  let head := var "Head" 0
  let caller : SourceSignature.Term := .var (MainlineSourceAnswer.callerPort 2)
  ⟨⟨call "which-late" [head], .succeed, head, list [caller], .var MainlineTypedSource.resultPort⟩, [2]⟩

def declaration (function : String) (types : List String) : SourceSignature.Clause :=
  ⟨predicate "&self" [atom ":", atom function, list (atom "->" :: types.map atom)], .succeed, .ordinary, none⟩

def declarations : SourceSignature.Program :=
  [declaration "sum-two" ["Number", "Number", "Number"],
    declaration "sum-two" ["Number", "Number", "Atom"],
    declaration "merge" ["Atom", "Atom", "Atom"],
    declaration "outer" ["Atom", "Number"],
    declaration "consume" ["Number", "Number"],
    declaration "flip" ["Bool", "Bool"]]

def registration (name : String) (input : Nat) : SourceSignature.Program :=
  [⟨predicate "fun" [atom name], .succeed, .ordinary, none⟩,
    ⟨predicate "arity" [atom name, integer (input + 1)], .succeed, .ordinary, none⟩]

def registered : SourceSignature.Program :=
  ["sum-two", "merge"].flatMap (registration · 2) ++ ["outer", "consume", "flip"].flatMap (registration · 1)

def compileOrdinary (expression : TypeTerm) :
    Trace (Plan Ordinary) (Exit World Fault) Empty :=
  if expression = computedOperand then .answer (.ordinary (.late computedGoal)) .done
  else match elements expression with
  | some (head@(.const (.symbol name)) :: actuals) =>
    if name ∈ ["switch", "respond", "cyclic", "produce-local", "make-tag"] then
      match prepareBody directBody head actuals with
      | .ok prepared => .answer (.ordinary (.translated prepared)) .done
      | .error issue => .fault (.source (.observation issue))
    else .answer (.ordinary (.literal expression)) .done
  | _ => .answer (.ordinary (.literal expression)) .done

def services : MainlineTypedSearch.Services Ordinary World Fault Result where
  type := MainlineSourceTypeQueries.guard 2000 .type (.source ∘ .typeRead)
  metatype := MainlineSourceTypeQueries.guard 2000 .metatype (.source ∘ .typeRead)
  translate := fun _ _ => compileOrdinary
  ordinary := fun _ live code => match code with
    | .literal expression => readWorld fun current => yieldOne ⟨expression, current.world, Subst.id signature, none⟩
    | .translated request => MainlineTypedSource.operand schedule request live
    | .late request => MainlineTypedSource.lateOperand schedule graphSchedule request live
  body := fun live head actuals =>
    let reply : TypeTerm → BodyReply := if head = named "outer" then .expression else .value
    MainlineTypedSource.body schedule directBody reply live head actuals
  packPartial := fun carrier => app "partial" [carrier.base, row carrier.bound]

def plan : MainlineTypedSearch.Planning Ordinary World Fault Result := fun live expression =>
  match compileOrdinary expression, elements expression with
  | .answer (.ordinary (.literal _)) _, some (.const (.symbol name) :: actuals) =>
    MainlineSourceDeclarations.written schedule .arityProfile "&self" 8 name actuals live none (.literal expression)
  | _, _ => MainlineTypedSearch.purePlans services live expression

def run (program : SourceSignature.Program) (expression : TypeTerm) (live : List TypeTerm := []) : Result :=
  match MainlineSourceTypeLibrary.load with
  | .error issue => .fault (.source (.typeLibrary issue))
  | .ok types => MainlineTypedSearch.runWithPlans services plan 12
      ⟨sourceWorld (types ++ registered ++ declarations ++ program) (memory #[]), 0⟩ live expression

def rule (name : String) (arguments : List SourceSignature.Term) (body : SourceSignature.Goal) : SourceSignature.Clause :=
  ⟨predicate name arguments, body, .ordinary, none⟩

def localA : SourceSignature.Term := var "A" 0
def localB : SourceSignature.Term := var "B" 1

def firstChoice : SourceSignature.Clause := rule "switch" [integer 1, integer 10] .succeed

def newlyVisible : SourceSignature.Clause :=
  rule "switch" [integer 2, integer 20] (call "nb_getval" [atom "enabled", atom "yes"])

def rejectAfterWrite : SourceSignature.Clause :=
  rule "respond" [integer 1, atom "bad"]
    (.conj (call "nb_setval" [atom "enabled", atom "yes"]) (mark "enabled"))

def secondResponse : SourceSignature.Clause := rule "respond" [integer 2, integer 2] .succeed

def reachedSum : SourceSignature.Clause := rule "sum-two" [integer 20, integer 2, integer 22] (mark "sum")

def liveRetry : Result :=
  run [firstChoice, newlyVisible, rejectAfterWrite, secondResponse, reachedSum]
    (app "sum-two" [app "switch" [x], app "respond" [x]])

def aGuardRefusalRetriesTheActualSourceWithTheNewWorld : Bool :=
  decide (liveRetry.answers.map Answer.value = [num 22] ∧ liveRetry.answers.map (fun one => one.bindings 2) = [num 2] ∧
    liveRetry.effects = ["enabled", "sum"] ∧ liveRetry.terminalFault.isNone = true)
#guard aGuardRefusalRetriesTheActualSourceWithTheNewWorld

def separateSecondOperandIsNotAlreadyConstrained : Bool :=
  let result := run [firstChoice, newlyVisible, rejectAfterWrite, secondResponse, reachedSum]
    (app "sum-two" [app "switch" [x], app "respond" [y]])
  -- Prolog may answer for the independent operand without using the input
  -- binding. The raw source substitutions, not its final value alone,
  -- distinguish that execution.
  decide (result.answers.map (fun one => (one.bindings 2, one.bindings 4)) = [(num 2, num 2)] ∧
    result.effects = ["enabled", "enabled", "sum"] ∧ result.terminalFault.isNone = true)
#guard separateSecondOperandIsNotAlreadyConstrained

def aLateOperandRefinesTheGuardedCaller : Bool :=
  let program := [defaultHook,
    rule "which-late" [atom "pin"] (mark "head"),
    rule "fun" [atom "pin"] .succeed,
    rule "arity" [atom "pin", integer 2] .succeed,
    rule "pin" [integer 7, integer 10] (mark "pin"),
    rule "sum-two" [integer 10, integer 7, integer 17] (mark "sum")]
  let result := run program (app "sum-two" [computedOperand, x])
  decide (result.answers.map (fun answer => (answer.value, answer.bindings 2)) = [(num 17, num 7)] ∧
    result.effects = ["head", "pin", "sum"] ∧ result.terminalFault.isNone = true)
#guard aLateOperandRefinesTheGuardedCaller

def mergeClause : SourceSignature.Clause :=
  rule "merge" [localA, localA, list [atom "shared", localA, localA]] (mark "body")

def openBodyRetainsSharingAndEqualBodyOccurrences : Bool :=
  let result := run [mergeClause, mergeClause] (app "merge" [x, y])
  match result.answers with
  | [first, second] =>
    let agrees := fun (answer : Answer World) =>
      answer.bindings 2 = answer.bindings 4 ∧ answer.value = app "shared" [answer.bindings 2, answer.bindings 4]
    decide (agrees first ∧ agrees second ∧ first.value = second.value ∧ result.effects = ["body", "body"] ∧
      result.terminalFault.isNone = true)
  | _ => false
#guard openBodyRetainsSharingAndEqualBodyOccurrences

def distinctLocals : SourceSignature.Clause :=
  rule "produce-local" [list [atom "fresh", localA, localA, localB]] .succeed

def noPrivateSourceNameCollidesWithAReservedCallerName : Bool :=
  let result := run [distinctLocals] (app "produce-local" []) [(.var 100 : TypeTerm)]
  match result.answers.map Answer.value with
  | [value] =>
    match elements value with
    | some [_, .var a, .var same, .var b] =>
      decide (a = same ∧ a ≠ b ∧ 100 < a ∧ 100 < b ∧ result.terminalFault.isNone = true)
    | _ => false
  | _ => false
#guard noPrivateSourceNameCollidesWithAReservedCallerName

def outerClause : SourceSignature.Clause :=
  rule "outer" [localA, list [atom "consume", localA]] (.conj (.unify localA (integer 6)) (mark "outer"))

def consumeClause : SourceSignature.Clause := rule "consume" [integer 6, integer 66] (mark "consume")

def recursivelyProducedBodyKeepsItsCallerBinding : Bool :=
  let result := run [outerClause, consumeClause] (app "outer" [x])
  decide (result.answers.map (fun answer => (answer.value, answer.bindings 2)) = [(num 66, num 6)] ∧
    result.effects = ["outer", "consume"] ∧ result.terminalFault.isNone = true)
#guard recursivelyProducedBodyKeepsItsCallerBinding

def theNextCallSeesANewNonArrowAssignment : Bool :=
  let introduced := SourceSignature.compound "&self" [atom ":", atom "consume", atom "Symbol"]
  let updates := rule "outer" [localA, list [atom "consume", localA]]
    (.conj (.unify localA (integer 6)) (.conj (call "assertz" [introduced]) (mark "introduced")))
  let reached := run [updates, consumeClause] (app "outer" [x])
  decide (reached.answers.isEmpty = true ∧ reached.effects = ["introduced"] ∧ reached.terminalFault.isNone = true)
#guard theNextCallSeesANewNonArrowAssignment

def declarationCollectionPrecedesTheExactArityRead : Bool :=
  let installs := rule "&self" [atom ":", atom "changes-arity", list [atom "->", atom "Number", atom "Number"]]
    (.conj (call "assertz" [SourceSignature.compound "arity" [atom "changes-arity", integer 2]]) (mark "arity added"))
  let program := [rule "fun" [atom "changes-arity"] .succeed, installs,
    rule "changes-arity" [integer 3, integer 4] (mark "body")]
  let reached := run program (app "changes-arity" [num 3])
  decide (reached.answers.map Answer.value = [num 4] ∧ reached.effects = ["arity added", "body"] ∧
    reached.terminalFault.isNone = true)
#guard declarationCollectionPrecedesTheExactArityRead

def openArityMetadataIsNotAnEmptyRegistry : Bool :=
  let program := [rule "fun" [atom "open-arity"] .succeed, rule "arity" [atom "open-arity", localA] .succeed,
    declaration "open-arity" ["Number", "Number"]]
  let reached := run program (app "open-arity" [num 3])
  match reached.terminalFault with
  | some (.source (.arityProfile (.notAnArityFact _))) => reached.answers.isEmpty
  | _ => false
#guard openArityMetadataIsNotAnEmptyRegistry

def anUnregisteredWrittenHeadDoesNotConsultItsDeclarations : Bool :=
  let data := app "not-registered" [num 3]
  let program := [rule "&self" [atom ":", atom "not-registered", atom "Symbol"] (mark "unread")]
  let reached := run program data
  decide (reached.answers.map Answer.value = [data] ∧ reached.effects = [] ∧ reached.terminalFault.isNone = true)
#guard anUnregisteredWrittenHeadDoesNotConsultItsDeclarations

def sourceBooleansKeepTheirPrimitiveType : Bool :=
  let compiled := rule "flip" [atom "true", atom "false"] (mark "flip")
  let result := run [compiled] (app "flip" [.const (.boolean true)])
  let uppercaseAtom := run [compiled] (app "flip" [named "True"])
  decide (result.answers.map Answer.value = [.const (.boolean false)] ∧
    result.effects = ["flip"] ∧ result.terminalFault.isNone = true ∧
    uppercaseAtom.answers.isEmpty = true ∧ uppercaseAtom.effects = [])
#guard sourceBooleansKeepTheirPrimitiveType

def inputGuardReadsTheAssignmentWrittenByTheOperand : Bool :=
  let teaches := call "assertz" [SourceSignature.compound "&self" [atom ":", atom "token", atom "Signal"]]
  let profile := registration "accept-signal" 1 ++ [declaration "accept-signal" ["Signal", "Number"],
    rule "accept-signal" [atom "token", integer 9] (mark "body")]
  let argument := app "accept-signal" [app "make-tag" []]
  let withWrite := run (rule "make-tag" [atom "token"] (.conj teaches (mark "taught")) :: profile) argument
  let withoutWrite := run (rule "make-tag" [atom "token"] .succeed :: profile) argument
  decide (withWrite.answers.map Answer.value = [num 9] ∧ withWrite.effects = ["taught", "body"] ∧
    withWrite.terminalFault.isNone = true ∧ withoutWrite.answers.isEmpty = true ∧
    withoutWrite.effects = [] ∧ withoutWrite.terminalFault.isNone = true)
#guard inputGuardReadsTheAssignmentWrittenByTheOperand

def returnGuardReadsTheAssignmentWrittenByTheBody : Bool :=
  let teaches := call "assertz" [SourceSignature.compound "&self" [atom ":", atom "token", atom "Signal"]]
  let profile := registration "give-signal" 0 ++ [declaration "give-signal" ["Signal"]]
  let command := app "give-signal" []
  let withWrite := run (rule "give-signal" [atom "token"] (.conj teaches (mark "body")) :: profile) command
  let withoutWrite := run (rule "give-signal" [atom "token"] (mark "body") :: profile) command
  decide (withWrite.answers.map Answer.value = [named "token"] ∧ withWrite.effects = ["body"] ∧
    withWrite.terminalFault.isNone = true ∧ withoutWrite.answers.isEmpty = true ∧
    withoutWrite.effects = ["body"] ∧ withoutWrite.terminalFault.isNone = true)
#guard returnGuardReadsTheAssignmentWrittenByTheBody

def cycleClause : SourceSignature.Clause :=
  rule "cyclic" [localA] (.unify localA (list [atom "ring", localA]))

def aRationalTypedObservationIsNotAnEmptyAnswerWord : Bool :=
  let result := run [cycleClause] (app "cyclic" [])
  match result.terminalFault with
  | some (.source (.observation (.readback .notFinite))) => result.answers.isEmpty
  | _ => false
#guard aRationalTypedObservationIsNotAnEmptyAnswerWord

end Mettapedia.Languages.MeTTa.PeTTa.MainlineTypedSourceControls
