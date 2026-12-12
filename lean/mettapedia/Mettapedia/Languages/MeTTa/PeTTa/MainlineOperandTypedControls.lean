module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineOperandGraphControls
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineReachedSearch
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineDeclarationRead
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineBoundMetatype
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineLiveRegistryGraph
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineOperandGraphControls
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineReachedSearch
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineDeclarationRead
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineBoundMetatype
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineLiveRegistryGraph

/-! A declared and a reached call to the same source predicate, in one
evaluator. The observations in this example are closed scalar results. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineOperandTypedControls

open Mettapedia.Logic.ConstraintTypes (Trace)
open Mettapedia.Logic.LP (Subst)
open Mettapedia.Logic.LP.FiniteUnificationBoundary (Delay)
open Mettapedia.Logic.LP.RuntimeQuery (dereferencedRootCell)
open Mettapedia.Logic.Prolog
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma)
open Mettapedia.Logic.Prolog.SourceSignature (atom integer call list predicate)
open Mettapedia.Machines.OrderedProtocol.Offers (bind raise readWorld yieldOne)
open IntrinsicTypeFacts (TypeTerm named signature)
open IndependentTypeOutput (elements row)
open MainlineGraphData (Publication)
open MainlineGraphReduceControls (encoding memory)
open MainlineGraphResolutionControls (defaultHook)
open MainlineGraphSourceControls (sourceWorld)
open MainlineLiveApplication (Ordinary)
open MainlineOpenApplication (Answer BodyOccurrence Exit Plan)
open MainlineOperandGraph (PendingReduce)
open MainlineOperandGraphControls (argumentVar headVar mark outputVar)
open MainlineRetainedGraph (World Stop)
open MainlineTypedSearch (Flow Services)

inductive Fault where
  | query (issue : MainlineRecursiveTypeQuery.Issue)
  | graph (issue : MainlineReachedLength.Issue MainlineRetainedGraph.Fault)
  | outsideClosedExample

abbrev Result := Trace (Answer World) (Exit World Fault) String

def translateStop : Stop → Exit World Fault
  | .source issue => .source (.graph issue)
  | .overapplication head allowed «given» => .overapplication head allowed «given»
  | .unfoldingLimit world expression => .unfoldingLimit world expression
  | .openDeclaration world declaration => .openDeclaration world declaration
  | .constraintDelay world reason => .constraintDelay world reason

def preserveExits {A : Type} (offer : MainlineOperandGraph.Producer A Delay Result) : Flow A World Fault Result :=
  fun success pending saved fault pause => offer success pending saved (fault ∘ translateStop) pause

def schedule : MainlineLiveRegistryGraph.Schedule Delay Result :=
  ⟨encoding, [], Trace.effect,
    fun _ _ _ _ pause cursor => pause .graphStillRunning cursor,
    fun _ _ _ _ _ pause session => pause .graphStillRunning session,
    180, 320, 220, 48⟩

def number (digits : String) : TypeTerm := .const (.number digits)

def fromScalarPublication (publication : Publication Sigma) : Option TypeTerm :=
  match dereferencedRootCell publication.memory.heap publication.root with
  | .ok (_, .const (.integer value)) => some (number (toString value))
  | .ok (_, .const (.atom name)) => some (named name)
  | _ => none

def headProducer : SourceSignature.Clause :=
  ⟨predicate "which-head" [atom "typed"], mark "head", .ordinary, none⟩

def testedBody : SourceSignature.Clause :=
  ⟨predicate "typed" [argumentVar, integer 42], mark "predicate", .ordinary, none⟩

def sourceRegistration : SourceSignature.Clause :=
  ⟨predicate "fun" [atom "typed"], .succeed, .ordinary, none⟩

def sourceArity : SourceSignature.Clause :=
  ⟨predicate "arity" [atom "typed", integer 2], .succeed, .ordinary, none⟩

def bad : TypeTerm := named "bad"
def typed (operand : TypeTerm) : TypeTerm := row [named "typed", operand]
def reached : TypeTerm := row [row [named "which-head"], bad]

def declarations : List MainlineOpenTypeGuard.Annotation :=
  [⟨0, named "typed", row [named "->", named "Number", named "Number"]⟩]

def latePrefix : PendingReduce :=
  ⟨call "which-head" [headVar], .succeed, headVar, list [atom "bad"], outputVar⟩

def compile (world : World) (live : List TypeTerm) (expression : TypeTerm) :
    Trace (Plan (Ordinary PendingReduce)) (Exit World Fault) Empty :=
  if expression = reached then .answer (.ordinary (.late latePrefix)) .done
  else match elements expression with
    | some [head, operand] =>
      if head = named "typed" then
        MainlineDeclarationRead.compile 128 (.source ∘ .query) (.openDeclaration world) 5
          ⟨.written head, [operand], [1]⟩ live declarations none (.other expression)
      else .answer (.ordinary (.other expression)) .done
    | _ => .answer (.ordinary (.other expression)) .done

/-- In the declared case, the typed guard calls the already selected
predicate directly. It does not make a second `reduce` decision. -/
def body (target : TypeTerm) (actuals : List TypeTerm) : Flow (BodyOccurrence World) World Fault Result :=
  match target, actuals with
  | .const (.symbol "typed"), [.const (.number digits)] =>
    match digits.toInt? with
    | none => raise (.source .outsideClosedExample)
    | some value =>
      let input := integer value
      let prepared : PendingReduce :=
        ⟨call "typed" [input, outputVar], .succeed, atom "typed", list [input], outputVar⟩
      bind (preserveExits (MainlineOperandGraph.operandOffers Trace.effect schedule.sourceWindow 180 prepared)) fun answer =>
        match fromScalarPublication ⟨answer.memory, answer.destination⟩ with
        | none => raise (.source .outsideClosedExample)
        | some result => readWorld fun session => yieldOne ⟨.value result, session.world, Subst.id signature⟩
  | _, _ => raise (.source .outsideClosedExample)

def source : Services (Ordinary PendingReduce) World Fault Result where
  type := MainlineRecursiveTypeQuery.guard 128 7 (fun _ => []) (.source ∘ .query)
  metatype := MainlineBoundMetatype.query (fun _ _ => false)
  translate := compile
  ordinary := fun _ _ code => match code with
    | .other value => readWorld fun session => yieldOne ⟨value, session.world, Subst.id signature, none⟩
    | _ => raise (.source .outsideClosedExample)
  body := fun _ => body
  packPartial := fun carrier => row [named "partial", carrier.base, row carrier.bound]

def services : Services (Ordinary PendingReduce) World Fault Result :=
  MainlineReachedSearch.withLate source fun _ _ pending =>
    bind (preserveExits (MainlineLiveRegistryGraph.runLate schedule pending)) fun found =>
      match fromScalarPublication (found.elim id id) with
      | none => raise (.source .outsideClosedExample)
      | some result => readWorld fun session => yieldOne ⟨result, session.world, Subst.id signature, none⟩

def eval (expression : TypeTerm) : Result :=
  let program := [defaultHook, sourceRegistration, sourceArity, headProducer, testedBody]
  MainlineTypedSearch.run services 8 ⟨sourceWorld program (memory #[]), 0⟩ [] expression

def theWrittenCallRejectsBeforeThePredicateRuns : Bool :=
  let observed := eval (typed bad)
  decide (observed.answers.isEmpty = true ∧ observed.effects = [] ∧ observed.terminalFault.isNone = true)
#guard theWrittenCallRejectsBeforeThePredicateRuns

def theComputedHeadReachesThePredicateOnTheSameOperand : Bool :=
  let observed := eval reached
  decide (observed.answers.map Answer.value = [number "42"] ∧ observed.effects = ["head", "predicate"] ∧
    observed.terminalFault.isNone = true)
#guard theComputedHeadReachesThePredicateOnTheSameOperand

def anAdmittedWrittenCallRunsThatPredicate : Bool :=
  let observed := eval (typed (number "5"))
  decide (observed.answers.map Answer.value = [number "42"] ∧ observed.effects = ["predicate"] ∧
    observed.terminalFault.isNone = true)
#guard anAdmittedWrittenCallRunsThatPredicate

end Mettapedia.Languages.MeTTa.PeTTa.MainlineOperandTypedControls
