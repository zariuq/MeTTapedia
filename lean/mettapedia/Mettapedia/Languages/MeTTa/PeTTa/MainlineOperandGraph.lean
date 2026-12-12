module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineRetainedGraph

@[expose] public section

/-!
# Reaching a late PeTTa application from translated source goals

For the source form that ends in `reduce`, one variable map materializes
the head goals, operand goals, and reduction roots. The goals are offered
as source search, not run to completion before reduction. Each yield
uses the original three roots in its reached heap; retry returns through
the same source continuation with the caller's live effects.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineOperandGraph

open Mettapedia.Logic.LP (ScopedVar)
open Mettapedia.Logic.LP.RuntimeMaterialize (BuilderM materializeTermAux runChecked)
open Mettapedia.Logic.LP.RuntimeQuery (Answer MaterializedQuery QueryError QueryMaterializer)
open Mettapedia.Logic.LP.RuntimeTerm (Addr Memory MemoryError)
open Mettapedia.Logic.Prolog
open Mettapedia.Logic.Prolog.RuntimeControl (RuntimeGoal materializeGoalAux)
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma)
open Mettapedia.Machines.OrderedProtocol.Offers (bind yieldOne readWorld)
open MainlineGraphData (Application Publication)
open MainlineRetainedGraph (World Session Fault ReadRegistry)

/-- Source translation has already selected the late `reduce` form.
The terms here are the translated results, not expressions to evaluate
again. A shared source variable may occur in any of these five positions. -/
structure PendingReduce where
  headGoals : SourceSignature.Goal
  operandGoals : SourceSignature.Goal
  head : SourceSignature.Term
  arguments : SourceSignature.Term
  output : SourceSignature.Term

structure Ports where
  head : Addr
  arguments : Addr
  output : Addr

def Ports.live (ports : Ports) (memory : Memory Sigma.scoped) : Bool :=
  decide (ports.head < memory.heap.size ∧ ports.arguments < memory.heap.size ∧ ports.output < memory.heap.size)

def Ports.reach (ports : Ports) (answer : Answer Sigma) : Application Sigma :=
  ⟨answer.memory, ports.head, ports.arguments, ports.output⟩

structure Prepared where
  query : MaterializedQuery Sigma (RuntimeGoal Sigma.scoped)
  ports : Ports

def scopedTerm (scope : Nat) (term : SourceSignature.Term) :
    Mettapedia.Logic.LP.Term Sigma.scoped :=
  term.renameVars (ScopedVar.at scope)

def builder (scope : Nat) (form : PendingReduce) :
    BuilderM Sigma.scoped (List (RuntimeGoal Sigma.scoped) × Ports) := do
  let goals ← materializeGoalAux ((Goal.conj form.headGoals form.operandGoals).atScope scope)
  let head ← materializeTermAux (scopedTerm scope form.head)
  let arguments ← materializeTermAux (scopedTerm scope form.arguments)
  let output ← materializeTermAux (scopedTerm scope form.output)
  pure (goals, ⟨head, arguments, output⟩)

theorem builder_preserves_source_goal_order (scope : Nat) (form : PendingReduce) :
    builder scope form = (do
      let headGoals ← materializeGoalAux (form.headGoals.atScope scope)
      let operandGoals ← materializeGoalAux (form.operandGoals.atScope scope)
      let head ← materializeTermAux (scopedTerm scope form.head)
      let arguments ← materializeTermAux (scopedTerm scope form.arguments)
      let output ← materializeTermAux (scopedTerm scope form.output)
      pure (headGoals ++ operandGoals, ⟨head, arguments, output⟩)) := by
  simp only [builder, Goal.atScope, materializeGoalAux, bind_assoc, pure_bind]

def prepare (memory : Memory Sigma.scoped) (scope : Nat) (form : PendingReduce) : Except MemoryError Prepared :=
  match runChecked (builder scope form) memory.heap with
  | .error problem => .error problem
  | .ok ((goals, ports), built) =>
    let reached : Memory Sigma.scoped := ⟨built.heap, memory.trail⟩
    if ports.live reached then .ok ⟨⟨reached, goals, built.varMap⟩, ports⟩ else .error .illFormedHeap

theorem prepared_ports_are_live_and_the_trail_is_unchanged
    (memory : Memory Sigma.scoped) (scope : Nat) (form : PendingReduce) {ready : Prepared}
    (prepared : prepare memory scope form = .ok ready) :
    ready.ports.live ready.query.memory = true ∧ ready.query.memory.trail = memory.trail := by
  unfold prepare at prepared
  split at prepared
  · cases prepared
  · dsimp only at prepared
    split at prepared
    · rename_i valid
      cases prepared
      exact ⟨valid, rfl⟩
    · cases prepared

def usePrepared : QueryMaterializer Sigma (RuntimeGoal Sigma.scoped) Prepared where
  materialize _ _ ready := .ok ready.query

def openPrefix (current : World) (form : PendingReduce) : Except QueryError (Ports × RuntimeControl.Session Sigma) :=
  match prepare current.world.memory current.world.nextScope form with
  | .error problem => .error (.memory problem)
  | .ok ready =>
    (ReachedQuery.startPreparingAt SourceRuntime.services current.world current.retainedTop usePrepared ready).map
      (fun opened => (ready.ports, opened))

theorem opened_prefix_owns_checkpoint_and_original_ports
    (current : World) (form : PendingReduce) {ports : Ports} {opened : RuntimeControl.Session Sigma}
    (entered : openPrefix current form = .ok (ports, opened)) :
    ports.live opened.state.memory = true ∧
    opened.state.queryCheckpoint = current.world.memory.checkpoint ∧
    opened.state.persistentHeapFloor = current.retainedTop := by
  unfold openPrefix at entered
  cases plan : prepare current.world.memory current.world.nextScope form with
  | error _ => simp [plan] at entered
  | ok ready =>
      rw [plan] at entered
      cases started : ReachedQuery.startPreparingAt SourceRuntime.services current.world current.retainedTop
        usePrepared ready with
      | error _ => simp [started, Except.map] at entered
      | ok session =>
          simp only [started, Except.map, Except.ok.injEq] at entered
          cases entered
          obtain ⟨built, made, rfl⟩ := ReachedQuery.prepared_entry_shape SourceRuntime.services current.world
            current.retainedTop usePrepared ready started
          change Except.ok ready.query = Except.ok built at made
          cases made
          exact ⟨(prepared_ports_are_live_and_the_trail_is_unchanged _ _ _ plan).1, rfl, rfl⟩

/-- At completion of the outer source prefix, the search step offers the
reached heap itself. There is no intermediate substitution or new heap. -/
theorem completed_prefix_yields_its_memory (session : RuntimeControl.Session Sigma)
    (dispatch : session.state.phase = .dispatch) (noGoals : session.state.control.current = [])
    (noFrames : session.state.control.frames = []) :
    RuntimeControl.stepSession session = .next
      {session with state := {session.state with phase := .afterAnswer}}
      (some (.answer ⟨session.state.memory, session.state.queryVarMap⟩)) := by
  apply RuntimeControl.stepSession_next_of_stepWith
  simp [RuntimeControl.stepWith, dispatch, noGoals, noFrames]

variable {Pause Result : Type}

abbrev Producer (Value Pause Result : Type) := MainlineGraphSearch.Producer Value World Fault Pause Result

structure Origin where
  queryScope : Nat
  varMap : List (ScopedVar Sigma.vars × Addr)

def operandOffersWith {Value : Type} (emit : String → Result → Result) (window : ReachedQuery.Flow Sigma Pause Result)
    (fuel : Nat) (form : PendingReduce) (selected : Origin → Ports → Answer Sigma → Value) : Producer Value Pause Result :=
  fun success pending saved fault pause initial =>
    let world := initial.world.world
    let reached : World := {initial.world with world := {world with nextScope := max initial.nextName world.nextScope}}
    match openPrefix reached form with
    | .error problem => fault (.source (.source (.runtime problem))) initial
    | .ok (ports, opened) =>
      MainlineRetainedGraph.relaySource opened
        (bind (ReachedQuery.offer emit window fuel) (fun answer =>
          yieldOne (selected ⟨reached.world.nextScope, answer.queryVarMap⟩ ports answer)))
        success pending saved fault pause initial

def operandOffers (emit : String → Result → Result) (window : ReachedQuery.Flow Sigma Pause Result)
    (fuel : Nat) (form : PendingReduce) : Producer (Application Sigma) Pause Result :=
  operandOffersWith emit window fuel form fun _ ports answer => ports.reach answer

structure Schedule (Pause Result : Type) where
  encoding : MainlineGraphReduce.Encoding Sigma
  registry : ReadRegistry
  emit : String → Result → Result
  sourceWindow : ReachedQuery.Flow Sigma Pause Result
  graphWindow : MainlineGraphSearch.Window Sigma World (Publication Sigma) Fault Pause Result
  operandFuel : Nat
  sourceFuel : Nat
  graphFuel : Nat

def atApplication (drive : MainlineGraphReduce.Frontier Sigma →
    MainlineGraphSearch.Flow Sigma World (Publication Sigma) Fault Pause Result) (application : Application Sigma) :
    MainlineGraphSearch.Flow Sigma World (Publication Sigma) Fault Pause Result :=
  readWorld fun session => drive ⟨[.reduce application], session.nextName⟩

def followWith (drive : MainlineGraphReduce.Frontier Sigma →
    MainlineGraphSearch.Flow Sigma World (Publication Sigma) Fault Pause Result)
    (operands : Producer (Application Sigma) Pause Result) :
    MainlineGraphSearch.Flow Sigma World (Publication Sigma) Fault Pause Result :=
  bind operands (atApplication drive)

def follow (schedule : Schedule Pause Result) (operands : Producer (Application Sigma) Pause Result) :
    MainlineGraphSearch.Flow Sigma World (Publication Sigma) Fault Pause Result :=
  followWith (MainlineRetainedGraph.drive schedule.encoding schedule.registry schedule.emit
    schedule.sourceWindow schedule.sourceFuel schedule.graphWindow schedule.graphFuel) operands

def runLate (schedule : Schedule Pause Result) (form : PendingReduce) :
    MainlineGraphSearch.Flow Sigma World (Publication Sigma) Fault Pause Result :=
  follow schedule (operandOffers schedule.emit schedule.sourceWindow schedule.operandFuel form)

theorem operand_fault_does_not_enter_dispatch (schedule : Schedule Pause Result) (reason : MainlineRetainedGraph.Stop) :
    follow schedule (fun _ _ _ fault _ session => fault reason session) =
      fun _ _ _ fault _ session => fault reason session := rfl

theorem operand_suspension_does_not_enter_dispatch (schedule : Schedule Pause Result) (reason : Pause) :
    follow schedule (fun _ _ _ _ pause session => pause reason session) =
      fun _ _ _ _ pause session => pause reason session := rfl

end Mettapedia.Languages.MeTTa.PeTTa.MainlineOperandGraph

end
