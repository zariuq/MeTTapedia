module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineOperandGraph
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineOperandGraph
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceRegistry
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceRegistry
import all Init.Control.Basic
import all Init.Data.Option.Basic
import all Init.Data.Option.Lemmas
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineClauseExecution
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineRetainedGraph
import all Mettapedia.Logic.Prolog.ReachedQuery
import all Mettapedia.Logic.Prolog.ReaderOperator
@[expose] public section

/-!
# PeTTa live dispatch with source-owned registration

The graph machine executes the same reduction and choice moves as before.
A `fun/1` query discharges its reached-symbol read. A length already
committed invokes only the phase selector, so a retry can see changed
arity and predicate facts without re-entering the `fun/1` guard.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineLiveRegistryGraph

open Mettapedia.Logic.Prolog
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma)
open Mettapedia.Machines.OrderedProtocol.Offers (bind yieldOne)
open MainlineGraphData (Publication)
open MainlineGraphReduce (Encoding Frontier Move Invocation Receipt nextMove afterRegistration)
open MainlineGraphSearch (ScanQuery Window Flow Producer)
open MainlineRetainedGraph (World Session Fault atMemory scopeAt recordMove rebase freshNames)
open MainlineOperandGraph (PendingReduce Origin)
open MainlineSourceRegistry (Decision)

variable {Pause Result : Type}

structure Schedule (Pause Result : Type) where
  encoding : Encoding Sigma
  operators : ReaderOperator.Table
  emit : String → Result → Result
  sourceWindow : ReachedQuery.Flow Sigma Pause Result
  graphWindow : Window Sigma World (Publication Sigma) Fault Pause Result
  operandFuel : Nat
  queryFuel : Nat
  predicateFuel : Nat
  graphFuel : Nat

def scan (schedule : Schedule Pause Result) : ScanQuery Sigma World Fault Pause Result :=
  fun frontier resume fault pause current =>
    match frontier.tasks with
    | [] => resume .finished current
    | task :: suffix =>
      match rebase current.world task with
      | .error problem => resume (.failed (.allocation problem)) current
      | .ok (ready, memory) =>
        let scope := scopeAt current frontier
        let entry := atMemory current.world memory
        match nextMove (Fault := Fault) schedule.encoding freshNames ⟨ready :: suffix, scope⟩ with
        | .ready receipt =>
          let (move, reached) := recordMove entry scope receipt
          resume move reached
        | .readRegistration name application rest =>
          MainlineSourceRegistry.offer (.isRegistered name) schedule.emit schedule.sourceWindow schedule.queryFuel
            (fun registered checked =>
              let restored := {application with memory := checked.world.world.memory}
              let scope := scopeAt checked frontier
              let receipt := afterRegistration schedule.encoding.list registered name restored rest scope
              let (move, reached) := recordMove checked.world scope receipt
              resume move reached) fault pause ⟨entry, current.nextName⟩

/-- In particular this covers a saved length alternative: its next move
is already ready, even if that head's registration has since changed. -/
theorem ready_move_runs_no_registration_query (schedule : Schedule Pause Result)
    (current : Session) (task ready : MainlineGraphReduce.Task Sigma) (rest : List (MainlineGraphReduce.Task Sigma))
    (scope : Nat) (memory : MainlineRetainedGraph.HeapMemory) (receipt : Receipt Sigma Fault)
    (restored : rebase current.world task = .ok (ready, memory))
    (chosen : nextMove schedule.encoding freshNames ⟨ready :: rest, scopeAt current ⟨task :: rest, scope⟩⟩ = .ready receipt) :
    ∀ resume fault pause,
      scan schedule ⟨task :: rest, scope⟩ resume fault pause current =
        let (move, reached) := recordMove (atMemory current.world memory) (scopeAt current ⟨task :: rest, scope⟩) receipt
        resume move reached := by
  intro resume fault pause
  simp only [scan, restored, chosen]

/-- When the graph has completed a length, re-read the phase from the
current source world. The result has the original operand and output
addresses. Only after selection may invocation install its catcher. -/
def enter (schedule : Schedule Pause Result) (selected : Invocation Sigma) :
    Producer (Publication Sigma) World Fault Pause Result :=
  fun success pending saved fault pause current =>
    if current.world.world.memory = selected.memory then
      MainlineSourceRegistry.offer (.phase schedule.operators selected.head selected.actuals.length)
        schedule.emit schedule.sourceWindow schedule.queryFuel
        (fun phase checked =>
          let entered := {selected with memory := checked.world.world.memory}
          MainlineRetainedGraph.enterOpened schedule.emit schedule.sourceWindow schedule.predicateFuel entered
            (fun reached owns => match phase with
              | .invoke => MainlineGraphSourceEntry.openInvocation reached.world reached.retainedTop entered owns
              | .returnPartial => MainlineGraphSourceEntry.openPartial reached.world reached.retainedTop entered owns)
            success pending saved fault pause checked) fault pause current
    else fault (.source (.allocation .illFormedHeap)) current

def drive (schedule : Schedule Pause Result) : Nat → Frontier Sigma →
    Flow Sigma World (Publication Sigma) Fault Pause Result :=
  MainlineGraphSearch.driveQuery (scan schedule) (enter schedule) schedule.graphWindow

theorem drive_window_add (schedule : Schedule Pause Result) (first more : Nat) (frontier : Frontier Sigma) :
    drive schedule (first + more) frontier =
      MainlineGraphSearch.driveQuery (scan schedule) (enter schedule) (drive schedule more) first frontier :=
  MainlineGraphSearch.driveQuery_window_add (scan schedule) (enter schedule) schedule.graphWindow first more frontier

def runLate (schedule : Schedule Pause Result) (form : PendingReduce) :
    Flow Sigma World (Publication Sigma) Fault Pause Result :=
  MainlineOperandGraph.followWith (drive schedule schedule.graphFuel)
    (MainlineOperandGraph.operandOffers schedule.emit schedule.sourceWindow schedule.operandFuel form)

/-- A typed consumer can request the originating source scope and variable
addresses. They follow their own operand occurrence; neither a graph retry
nor a different operand occurrence replaces them with its own map. -/
def runWithOrigin (schedule : Schedule Pause Result) (form : PendingReduce) :
    Producer (Origin × Publication Sigma) World Fault Pause Result :=
  let operands := MainlineOperandGraph.operandOffersWith schedule.emit schedule.sourceWindow schedule.operandFuel form
    (fun origin ports answer => (origin, ports.reach answer))
  bind operands fun (origin, application) =>
    bind (MainlineOperandGraph.atApplication (drive schedule schedule.graphFuel) application) fun found =>
      yieldOne (origin, found.elim id id)

theorem carrying_origin_does_not_change_publications (schedule : Schedule Pause Result) (form : PendingReduce) :
    bind (runWithOrigin schedule form) (fun packet => yieldOne packet.2) =
      bind (runLate schedule form) (fun found => yieldOne (found.elim id id)) := by
  rfl

end Mettapedia.Languages.MeTTa.PeTTa.MainlineLiveRegistryGraph

end
