module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceAnswer
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineRetainedGraph
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineTypedSearch
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineLiveRegistryGraph

import all Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceAnswer
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineRetainedGraph
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineTypedSearch
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineLiveRegistryGraph
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# Reached source producers for PeTTa typed calls

Run a translated source goal on the ordinary Prolog machine. Its next
answer retains the logical source choice, not a buffered list; the typed
continuation can make persistent changes before asking for that choice.
Only a finite typed observation projects the reached result and caller
bindings. Late raw graph dispatch has no such projection.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineTypedSource

open Mettapedia.Logic.Prolog
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma)
open Mettapedia.Logic.LP.RuntimeQuery (QueryError)
open Mettapedia.Logic.LP.FiniteUnificationBoundary (Delay)
open Mettapedia.Machines.OrderedProtocol.Offers (bind raise readWorld yieldOne)
open IntrinsicTypeFacts (TypeTerm)
open MainlineOpenApplication (Answer BodyOccurrence BodyReply Exit)
open MainlineRetainedGraph (World Session Stop)
open MainlineSourceAnswer (Issue Refined callerSupport encode)
open MainlineTypedSearch (Flow)

structure Request where
  goal : SourceSignature.Goal
  result : SourceSignature.Variable
  ports : List Nat

structure Schedule (Fault Result : Type) where
  emit : String → Result → Result
  window : ReachedQuery.Flow Sigma Delay Result
  budget : Nat
  sourceIssue : MainlineReachedLength.Issue MainlineRetainedGraph.Fault → Fault
  observationIssue : Issue → Fault

def translateStop {Fault Result : Type} (schedule : Schedule Fault Result) : Stop → Exit World Fault
  | .source issue => .source (schedule.sourceIssue issue)
  | .overapplication head allowed «given» => .overapplication head allowed «given»
  | .unfoldingLimit world expression => .unfoldingLimit world expression
  | .openDeclaration world declaration => .openDeclaration world declaration
  | .constraintDelay world reason => .constraintDelay world reason

def entryWorld (current : Session) : World :=
  {current.world with world := {current.world.world with nextScope := max current.nextName current.world.world.nextScope}}

def openAt (request : Request) (entry : World) : Except QueryError (RuntimeControl.Session Sigma) :=
  ReachedQuery.startPreparingAt SourceRuntime.services entry.world entry.retainedTop RuntimeControl.queryMaterializer request.goal

theorem typed_source_entry_keeps_the_checkpoint (request : Request) (entry : World)
    {source : RuntimeControl.Session Sigma} (started : openAt request entry = .ok source) :
    source.state.queryCheckpoint = entry.world.memory.checkpoint ∧ source.state.persistentHeapFloor = entry.retainedTop := by
  obtain ⟨checkpoint, floor, _, _, _⟩ := ReachedQuery.prepared_checkpoint_and_floor_are_distinct SourceRuntime.services
    entry.world entry.retainedTop RuntimeControl.queryMaterializer request.goal started
  exact ⟨checkpoint, floor⟩

variable {Fault Result : Type}

def publish (schedule : Schedule Fault Result) (project : Nat → Except Issue Refined) : Flow Refined World Fault Result :=
  fun success pending _ fault _ current =>
    match project current.nextName with
    | .error issue => fault (.source (schedule.observationIssue issue)) current
    | .ok found => success found pending {current with nextName := found.nextName}

def expose (schedule : Schedule Fault Result) (request : Request) (scope : Nat) (live : List TypeTerm)
    (answer : Mettapedia.Logic.LP.RuntimeQuery.Answer Sigma) : Flow Refined World Fault Result :=
  publish schedule fun next => MainlineSourceAnswer.observe scope next live request.ports request.result answer

theorem refused_readback_is_not_a_logical_refusal (schedule : Schedule Fault Result) (request : Request)
    (scope : Nat) (live : List TypeTerm) (answer : Mettapedia.Logic.LP.RuntimeQuery.Answer Sigma)
    (current : Session) (issue : Issue)
    (unavailable : MainlineSourceAnswer.observe scope current.nextName live request.ports request.result answer = .error issue) :
    ∀ success pending saved fault pause,
      expose schedule request scope live answer success pending saved fault pause current =
        fault (.source (schedule.observationIssue issue)) current := by
  intro success pending saved fault pause
  simp only [expose, publish, unavailable]

def offer (schedule : Schedule Fault Result) (request : Request) (live : List TypeTerm) :
    Flow Refined World Fault Result :=
  fun success pending saved fault pause current =>
    let entry := entryWorld current
    match openAt request entry with
    | .error problem => fault (.source (schedule.sourceIssue (.source (.runtime problem)))) current
    | .ok started =>
      let source := MainlineRetainedGraph.relaySource started (ReachedQuery.offer schedule.emit schedule.window schedule.budget)
      source (fun answer retry reached => expose schedule request entry.world.nextScope live answer success retry saved fault pause reached)
        pending saved (fault ∘ translateStop schedule) pause current

def asOperand (offers : Flow Refined World Fault Result) :
    Flow (Answer World) World Fault Result :=
  bind offers fun reached => readWorld fun session =>
    yieldOne ⟨reached.value, session.world, reached.bindings, none⟩

def operand (schedule : Schedule Fault Result) (request : Request) (live : List TypeTerm) :
    Flow (Answer World) World Fault Result :=
  asOperand (offer schedule request live)

structure LateRequest where
  translated : MainlineOperandGraph.PendingReduce
  ports : List Nat

def lateOperand (schedule : Schedule Fault Result) (graph : MainlineLiveRegistryGraph.Schedule Delay Result)
    (request : LateRequest) (live : List TypeTerm) : Flow (Answer World) World Fault Result :=
  let source := MainlineLiveRegistryGraph.runWithOrigin graph request.translated
  let pending : Flow _ World Fault Result :=
    fun success noAnswer saved fault pause current => source success noAnswer saved (fault ∘ translateStop schedule) pause current
  asOperand (bind pending fun (origin, result) => publish schedule fun next =>
    MainlineSourceAnswer.observeAt origin.queryScope next live request.ports result.root ⟨result.memory, origin.varMap⟩)

def resultPort : SourceSignature.Variable := ⟨"Returned", 0⟩

/-- The call has been selected before this step. `CompileBody` supplies its
translated source goal, with the reached values and result position filled
in. It is not a second `reduce` or a declaration lookup. -/
abbrev CompileBody := String → List SourceSignature.Term → SourceSignature.Term → SourceSignature.Goal

def directBody : CompileBody := fun name arguments result => SourceSignature.call name (arguments ++ [result])

def prepareBody (prepare : CompileBody) (target : TypeTerm) (actuals : List TypeTerm) : Except Issue Request := do
  let .const (.symbol name) := target | .error (.nonSymbolHead target)
  let arguments ← actuals.mapM encode
  pure ⟨prepare name arguments (.var resultPort), resultPort, callerSupport actuals⟩

theorem prepared_body_exports_all_actual_variables (prepare : CompileBody) (target : TypeTerm) (actuals : List TypeTerm)
    {request : Request} (built : prepareBody prepare target actuals = .ok request) (name : Nat) :
    name ∈ request.ports ↔ ∃ actual ∈ actuals, name ∈ actual.freeVars := by
  cases target with
  | var identity => simp [prepareBody] at built
  | app head children => simp [prepareBody] at built
  | const constant =>
    cases constant with
    | symbol head =>
      cases encoded : actuals.mapM encode with
      | error issue => simp [prepareBody, encoded, Bind.bind, Except.bind] at built
      | ok arguments =>
        simp only [prepareBody, encoded, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at built
        subst request
        exact MainlineSourceAnswer.callerSupport_exact actuals name
    | number _ | string _ | boolean _ => simp [prepareBody] at built

def body (schedule : Schedule Fault Result) (prepare : CompileBody) (reply : TypeTerm → BodyReply)
    (live : List TypeTerm) (head : TypeTerm) (actuals : List TypeTerm) : Flow (BodyOccurrence World) World Fault Result :=
  match prepareBody prepare head actuals with
  | .error issue => raise (.source (schedule.observationIssue issue))
  | .ok request => bind (offer schedule request (live ++ actuals)) fun found =>
      readWorld fun session => yieldOne ⟨reply found.value, session.world, found.bindings⟩

end Mettapedia.Languages.MeTTa.PeTTa.MainlineTypedSource

end
