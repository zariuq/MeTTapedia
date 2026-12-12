module

public import Mettapedia.Logic.Prolog.RuntimeControl
public import Mettapedia.Logic.LP.RuntimeRetainedCheckpoint
public import Mettapedia.Machines.OrderedProtocol.Offers

import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.OrderInstances
import all Init.Data.String.Legacy
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Char.Basic
import all Init.Data.Char.Lemmas
import all Init.Data.List.Lex
import all Init.Data.ByteArray.Basic
import all Mettapedia.Logic.Prolog.RuntimeControl
import all Mettapedia.Logic.LP.RuntimeRetainedCheckpoint
import all Mettapedia.Machines.OrderedProtocol.Offers

public section

/-!
# Prolog queries over already reached roots

An already materialized goal is a word of instructions in the current
heap. Opening it neither copies its operands nor reads them back as finite
terms. The ordinary query opener still owns the scope check, control stack,
and checkpoint. The ordered producer below observes the same source
session transitions one at a time, including output and the reached
persistent state.
-/

set_option autoImplicit false

namespace Mettapedia.Logic.Prolog.ReachedQuery

open Mettapedia.Logic.LP (LPSignature)
open Mettapedia.Logic.LP.RuntimeTerm (Memory MemoryError)
open Mettapedia.Logic.LP.RuntimeRetainedCheckpoint (Extends protected_restore_extends_saved_snapshot)
open Mettapedia.Logic.LP.RuntimeQuery (Answer QueryError QueryMaterializer heapScopesBelow closeMemory)
open Mettapedia.Machines.OrderedProtocol.Offers
open RuntimeControl (RuntimeGoal Services Session World stepSession)

variable {σ : LPSignature} {Pause Result Input : Type}

def worldChecks (world : World σ) : Bool :=
  world.memory.heap.checkWellFormed && world.memory.heap.checkWellShaped &&
  (world.globals.all fun rooted => rooted.2 < world.memory.heap.size)

def checks (world : World σ) (goals : List (RuntimeGoal σ.scoped)) : Bool :=
  worldChecks world && RuntimeGoal.checkAll world.memory.heap goals

private def materializer :
    QueryMaterializer σ (RuntimeGoal σ.scoped) (List (RuntimeGoal σ.scoped)) where
  materialize memory _ goals := .ok ⟨memory, goals, []⟩

private def enterUsing (services : Services σ) (world : World σ) (retainedTop : Nat)
    (build : QueryMaterializer σ (RuntimeGoal σ.scoped) Input) (input : Input) :
    Except QueryError (Session σ) := do
  let entered ← Mettapedia.Logic.LP.RuntimeQuery.openQueryCore (SourceClause := Clause σ)
    build world.memory world.nextScope (world.nextScope + 1) input
  pure {
    database := world.database
    globals := world.globals
    services := services
    state := {entered with persistentHeapFloor := retainedTop}
  }

def start (services : Services σ) (world : World σ) (goals : List (RuntimeGoal σ.scoped)) :
    Except QueryError (Session σ) :=
  if checks world goals then enterUsing services world world.memory.heap.size materializer goals
  else .error (.memory .illFormedHeap)

private def checked (build : QueryMaterializer σ (RuntimeGoal σ.scoped) Input) :
    QueryMaterializer σ (RuntimeGoal σ.scoped) Input where
  materialize memory scope input := do
    let prepared ← build.materialize memory scope input
    if RuntimeGoal.checkAll prepared.memory.heap prepared.current &&
        (prepared.varMap.all fun slot => slot.2 < prepared.memory.heap.size) then
      pure prepared
    else .error .illFormedHeap

private theorem checked_materialization (build : QueryMaterializer σ (RuntimeGoal σ.scoped) Input)
    (memory : Memory σ.scoped) (scope : Nat) (input : Input)
    {prepared : Mettapedia.Logic.LP.RuntimeQuery.MaterializedQuery σ (RuntimeGoal σ.scoped)}
    (accepted : (checked build).materialize memory scope input = .ok prepared) :
    build.materialize memory scope input = .ok prepared := by
  unfold checked at accepted
  cases made : build.materialize memory scope input with
  | error _ => simp [made, Bind.bind, Except.bind] at accepted
  | ok _ =>
      simp only [made, Bind.bind, Except.bind] at accepted
      split at accepted
      · exact accepted
      · cases accepted

/-- The checkpoint before preparation can be above the persistent floor.
An enclosing branch may already have allocated local cells that are
needed by this query but must not survive a later rewind of that branch. -/
def startPreparingAt (services : Services σ) (world : World σ) (retainedTop : Nat)
    (build : QueryMaterializer σ (RuntimeGoal σ.scoped) Input) (input : Input) :
    Except QueryError (Session σ) :=
  if !(worldChecks world && decide (retainedTop ≤ world.memory.heap.size) &&
      (world.globals.all fun rooted => rooted.2 < retainedTop)) then .error (.memory .illFormedHeap)
  else if !heapScopesBelow world.memory.heap world.nextScope then
    .error (.staleScopeSupply world.nextScope (world.nextScope + 1))
  else enterUsing services world retainedTop (checked build) input

/-- Opening a top-level prepared query protects the entire entry heap. -/
def startPreparing (services : Services σ) (world : World σ)
    (build : QueryMaterializer σ (RuntimeGoal σ.scoped) Input) (input : Input) :
    Except QueryError (Session σ) :=
  startPreparingAt services world world.memory.heap.size build input

/-- No materialization, closing, or new name assignment happens to the
reached roots on entry. Only the clause activation scope advances. -/
theorem start_exact (services : Services σ) (world : World σ) (goals : List (RuntimeGoal σ.scoped))
    (wellFormed : checks world goals = true)
    (fresh : heapScopesBelow world.memory.heap (world.nextScope + 1) = true) :
    start services world goals = .ok {
      database := world.database
      globals := world.globals
      services := services
      state := {
        memory := world.memory, control := ⟨goals, 0, []⟩, choices := []
        queryCheckpoint := world.memory.checkpoint, queryVarMap := []
        nextScope := world.nextScope + 1, persistentHeapFloor := world.memory.heap.size, phase := .dispatch
      }
    } := by
  simp [start, wellFormed, enterUsing, Mettapedia.Logic.LP.RuntimeQuery.openQueryCore, fresh, materializer]

theorem bad_roots_do_not_enter (services : Services σ) (world : World σ) (goals : List (RuntimeGoal σ.scoped))
    (bad : RuntimeGoal.checkAll world.memory.heap goals = false) :
    start services world goals = .error (.memory .illFormedHeap) := by
  simp [start, checks, bad]

theorem stale_scope_does_not_enter (services : Services σ) (world : World σ) (goals : List (RuntimeGoal σ.scoped))
    (wellFormed : checks world goals = true)
    (stale : heapScopesBelow world.memory.heap (world.nextScope + 1) = false) :
    start services world goals = .error (.staleScopeSupply world.nextScope (world.nextScope + 1)) := by
  simp [start, wellFormed, enterUsing, Mettapedia.Logic.LP.RuntimeQuery.openQueryCore, stale]

theorem successful_entry_passed_checks (services : Services σ) (world : World σ)
    (goals : List (RuntimeGoal σ.scoped)) {session : Session σ}
    (entered : start services world goals = .ok session) :
    checks world goals = true ∧ heapScopesBelow world.memory.heap (world.nextScope + 1) = true := by
  cases checked : checks world goals with
  | false => simp [start, checked] at entered
  | true =>
      refine ⟨rfl, ?_⟩
      cases fresh : heapScopesBelow world.memory.heap (world.nextScope + 1) with
      | true => rfl
      | false => rw [stale_scope_does_not_enter services world goals checked fresh] at entered; cases entered

/-- The actual opened session contains the builder's checked instructions,
but names, the rewind checkpoint and the protected floor remain the
canonical owner's, not the builder's. -/
theorem prepared_entry_shape (services : Services σ) (world : World σ) (retainedTop : Nat)
    (build : QueryMaterializer σ (RuntimeGoal σ.scoped) Input) (input : Input) {session : Session σ}
    (entered : startPreparingAt services world retainedTop build input = .ok session) :
    ∃ prepared, build.materialize world.memory world.nextScope input = .ok prepared ∧
      session = {
        database := world.database
        globals := world.globals
        services := services
        state := {
          memory := prepared.memory, control := ⟨prepared.current, 0, []⟩, choices := []
          queryCheckpoint := world.memory.checkpoint, queryVarMap := prepared.varMap
          nextScope := world.nextScope + 1, persistentHeapFloor := retainedTop, phase := .dispatch
        }
      } := by
  unfold startPreparingAt at entered
  split at entered
  · cases entered
  · split at entered
    · cases entered
    · simp only [enterUsing, Mettapedia.Logic.LP.RuntimeQuery.openQueryCore, Nat.lt_succ_self, ite_true] at entered
      split at entered
      · split at entered
        · cases entered
        · rename_i prepared built
          cases entered
          exact ⟨prepared, checked_materialization build world.memory world.nextScope input built, rfl⟩
      · cases entered

theorem prepared_checkpoint_and_floor_are_distinct (services : Services σ) (world : World σ) (retainedTop : Nat)
    (build : QueryMaterializer σ (RuntimeGoal σ.scoped) Input) (input : Input) {session : Session σ}
    (entered : startPreparingAt services world retainedTop build input = .ok session) :
    session.state.queryCheckpoint = world.memory.checkpoint ∧
    session.state.persistentHeapFloor = retainedTop ∧ session.state.nextScope = world.nextScope + 1 ∧
    session.database = world.database ∧ session.globals = world.globals := by
  obtain ⟨_, _, rfl⟩ := prepared_entry_shape services world retainedTop build input entered
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem prepared_checkpoint_is_before_allocation (services : Services σ) (world : World σ)
    (build : QueryMaterializer σ (RuntimeGoal σ.scoped) Input) (input : Input) {session : Session σ}
    (entered : startPreparing services world build input = .ok session) :
    session.state.queryCheckpoint = world.memory.checkpoint ∧
    session.state.persistentHeapFloor = world.memory.heap.size ∧ session.state.nextScope = world.nextScope + 1 ∧
    session.database = world.database ∧ session.globals = world.globals :=
  prepared_checkpoint_and_floor_are_distinct services world _ build input entered

/-- Close an owned query through the canonical protected rewind. A known
logical checkpoint remains available by its original addresses in the
returned world, alongside any non-backtrackable allocations. -/
def closeWithPrefix (session : Session σ) (prior : Memory σ.scoped)
    (original : session.state.memory.restore session.state.queryCheckpoint = .ok prior) :
    Except MemoryError { world : World σ // Extends prior world.memory } :=
  match closed : closeMemory session.state with
  | .error reason => .error reason
  | .ok memory =>
    .ok ⟨session.worldWithMemory memory,
      protected_restore_extends_saved_snapshot original
        (by simpa only [closeMemory, RuntimeControl.Session.worldWithMemory] using closed)⟩

theorem closeWithPrefix_returns_the_canonical_world (session : Session σ) (prior : Memory σ.scoped)
    (original : session.state.memory.restore session.state.queryCheckpoint = .ok prior) :
    (closeWithPrefix session prior original).map Subtype.val =
      (closeMemory session.state).map session.worldWithMemory := by
  unfold closeWithPrefix
  split
  · next _ found => simp [found, Except.map]
  · next _ found => simp [found, Except.map]

/-- The actual persistent floor is independent of the size of the heap
passed to a caller. In particular a completed child still returns the
entry graph cells above its inherited floor. -/
structure ReachedWorld (σ : LPSignature) where
  world : World σ
  retainedTop : Nat

def ReachedWorld.ofActive (session : Session σ) : ReachedWorld σ :=
  ⟨{ database := session.database, globals := session.globals,
     memory := session.state.memory, nextScope := session.state.nextScope },
    session.state.persistentHeapFloor⟩

inductive Cursor (σ : LPSignature) where
  | active (session : Session σ)
  | closed (reached : ReachedWorld σ)

def Cursor.view : Cursor σ → ReachedWorld σ
  | .active current => .ofActive current
  | .closed reached => reached

inductive Fault (σ : LPSignature) where
  | raised (packet : Mettapedia.Logic.LP.RuntimeException.Packet σ)
  | runtime (reason : QueryError)

def Fault.isRaise : Fault σ → Bool
  | .raised _ => true
  | .runtime _ => false

abbrev Flow (σ : LPSignature) (Pause Result : Type) :=
  Producer (Answer σ) (Cursor σ) (Fault σ) Pause Result

abbrev CheckedFlow (σ : LPSignature) (Failure Pause Result : Type) :=
  Producer (Answer σ) (Cursor σ) Failure Pause Result

/-- Interpret the same reached source transitions with a checked step
provider. A refused transition reports a fault at its entry cursor, not a
completed search. Windows keep the active provider and continuations. -/
def offerWith {Failure : Type}
    (step : Session σ → Except Failure (RuntimeControl.SessionStepResult σ)) (sourceFault : Fault σ → Failure)
    (emit : String → Result → Result) (atWindow : CheckedFlow σ Failure Pause Result) :
    Nat → CheckedFlow σ Failure Pause Result
  | 0 => readWorld fun
      | .closed _ => refuse
      | .active _ => atWindow
  | fuel + 1 => fun success pending saved fault pause cursor =>
    match cursor with
    | .closed _ => pending cursor
    | .active current =>
      let later := offerWith step sourceFault emit atWindow fuel success pending saved fault pause
      match step current with
      | .error issue => fault issue (.active current)
      | .ok (.next next none) => later (.active next)
      | .ok (.next next (some (.answer reply))) => success reply later (.active next)
      | .ok (.next next (some (.output text))) => emit text (later (.active next))
      | .ok (.terminal (.completed _) reached) => pending (.closed ⟨reached, current.state.persistentHeapFloor⟩)
      | .ok (.terminal (.raised packet _) reached) =>
        fault (sourceFault (.raised packet)) (.closed ⟨reached, current.state.persistentHeapFloor⟩)
      | .ok (.terminal (.runtimeError reason _) reached) =>
        fault (sourceFault (.runtime reason)) (.closed ⟨reached, current.state.persistentHeapFloor⟩)

/-- Consume canonical source transitions, not an already collected word.
A retry is offered the caller's reached session; this preserves writes
made through the persistent source operations on that session. -/
def offer [DecidableEq σ.scoped.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    [DecidableEq σ.relationSymbols] (emit : String → Result → Result)
    (atWindow : Flow σ Pause Result) : Nat → Flow σ Pause Result :=
  offerWith (fun current => .ok (stepSession current)) id emit atWindow

theorem completed_offer_passes_the_actual_floor
    [DecidableEq σ.scoped.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    [DecidableEq σ.relationSymbols] (emit : String → Result → Result) (atWindow : Flow σ Pause Result)
    (fuel : Nat) (current : Session σ) (memory : Memory σ.scoped) (reached : World σ)
    (done : stepSession current = .terminal (.completed memory) reached) :
    ∀ success pending saved fault pause,
      offer emit atWindow (fuel + 1) success pending saved fault pause (.active current) =
        pending (.closed ⟨reached, current.state.persistentHeapFloor⟩) := by
  intro success pending saved fault pause
  simp only [offer, offerWith, done]

theorem offerWith_window_add {Failure : Type}
    (step : Session σ → Except Failure (RuntimeControl.SessionStepResult σ)) (sourceFault : Fault σ → Failure)
    (emit : String → Result → Result) (atWindow : CheckedFlow σ Failure Pause Result)
    (first more : Nat) :
    offerWith step sourceFault emit atWindow (first + more) =
      offerWith step sourceFault emit (offerWith step sourceFault emit atWindow more) first := by
  induction first with
  | zero =>
      funext success pending saved fault pause cursor
      rw [Nat.zero_add]
      cases cursor with
      | active current => rfl
      | closed world => cases more <;> rfl
  | succ first ih =>
      funext success pending saved fault pause cursor
      simp only [Nat.succ_add, offerWith, ih]

theorem offer_window_add
    [DecidableEq σ.scoped.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    [DecidableEq σ.relationSymbols] (emit : String → Result → Result) (atWindow : Flow σ Pause Result)
    (first more : Nat) :
    offer emit atWindow (first + more) = offer emit (offer emit atWindow more) first :=
  offerWith_window_add (fun current => .ok (stepSession current)) id emit atWindow first more

end Mettapedia.Logic.Prolog.ReachedQuery

end
