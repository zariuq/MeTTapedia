module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineRetainedGraph
public import Mettapedia.Logic.Prolog.ReaderOperator
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineClauseExecution
import all Mettapedia.Logic.Prolog.ReachedQuery

@[expose] public section

/-!
# Live source queries for PeTTa dispatch

Registration is its own committed test. The subsequent choice of call,
partial or arity error runs at a reached operand length. These queries run
on the source machine, rather than reading the names of stored clauses as
if their goals had succeeded. The operator guard uses the explicit operator
table of the source profile; this does not implement changes to that table
during source evaluation.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceRegistry

open Mettapedia.Logic.LP (ScopedVar)
open Mettapedia.Logic.LP.RuntimeTerm (Cell Memory)
open Mettapedia.Logic.LP.RuntimeQuery (Answer QueryError dereferencedRootCell)
open Mettapedia.Logic.LP.RuntimeRetainedCheckpoint (Extends rewindSaved)
open Mettapedia.Logic.Prolog
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma)
open Mettapedia.Logic.Prolog.SourceSignature (atom call compound integer var)
open MainlineRetainedGraph (World Session Fault Stop onCursor)

inductive Decision where
  | invoke
  | returnPartial
  deriving DecidableEq

inductive Query : Type → Type where
  | isRegistered (head : String) : Query Bool
  | phase (operators : ReaderOperator.Table) (head : String) (inputs : Nat) : Query Decision

def reply : SourceSignature.Variable := ⟨"Choice", 0⟩

def stamp (value : String) : SourceSignature.Goal := .unify (.var reply) (atom value)

def arity (name : String) (count : SourceSignature.Term) : SourceSignature.Goal :=
  call "arity" [atom name, count]

/-- Registered arity is sufficient on its own. Retirement is a veto only
inside the native-predicate fallback. `current_predicate` is ground. -/
def exactCandidate (name : String) (inputs : Nat) : SourceSignature.Goal :=
  let count := integer (inputs + 1)
  .disj (arity name count)
    (.conj (call "native_function" [atom name])
      (.conj (call "current_predicate" [compound "/" [atom name, count]])
        (.neg (call "no_equations_clause" [atom name, count, var "Reference" 1]))))

def operatorBlocks (operators : ReaderOperator.Table) (name : String) (inputs : Nat) : Bool :=
  operators.any (fun declaration => declaration.name == name) && decide (inputs ≤ 1)

def incomplete (name : String) (inputs : Nat) : SourceSignature.Goal :=
  let count := var "KnownArity" 2
  .disj (.conj (arity name count) (call ">=" [count, integer (inputs + 1)]))
    (.neg (arity name (var "AnyArity" 3)))

/-- Raise in the selector, not in the invoked predicate's catcher. Keep
the source arithmetic and sort (including signed Prolog integers). -/
def excess (name : String) (inputs : Nat) : SourceSignature.Goal :=
  let armed := var "Arity" 4
  let reported := var "InputArity" 5
  let gathered := var "InputArities" 6
  let ordered := var "KnownInputArities" 7
  .conj (.findall reported
    (.conj (arity name armed) (call "is" [reported, compound "-" [armed, integer 1]])) gathered)
    (.conj (call "sort" [gathered, ordered])
      (.throw (compound "error" [compound "domain_error"
        [compound "function_input_arities" [atom name, ordered], integer inputs], atom "none"])))

def goal {A : Type} : Query A → SourceSignature.Goal
  | .isRegistered name => .ifThenElse (call "fun" [atom name]) (stamp "registered") (stamp "absent")
  | .phase operators name inputs =>
    -- Test the operator after *each* exact candidate, before committing.
    -- Even a blocked candidate does not skip the rest of the disjunction.
    .ifThenElse (.conj (exactCandidate name inputs)
      (if operatorBlocks operators name inputs then .fail else .succeed))
      (stamp "invoke") (.ifThenElse (incomplete name inputs) (stamp "partial") (excess name inputs))

def decode {A : Type} : Query A → Cell Sigma.scoped → Except QueryError A
  | .isRegistered _, .const (.atom "registered") => .ok true
  | .isRegistered _, .const (.atom "absent") => .ok false
  | .phase .., .const (.atom "invoke") => .ok .invoke
  | .phase .., .const (.atom "partial") => .ok .returnPartial
  | _, _ => .error .predicateMismatch

def readReply {A : Type} (query : Query A) (scope : Nat) (answer : Answer Sigma) : Except QueryError A := do
  let some (_, root) := answer.queryVarMap.find? (fun entry => entry.1 == ScopedVar.at scope reply)
    | .error .predicateMismatch
  let (_, cell) ← dereferencedRootCell answer.memory.heap root
  decode query cell

def openAt {A : Type} (query : Query A) (entry : World) : Except QueryError (RuntimeControl.Session Sigma) :=
  ReachedQuery.startPreparingAt SourceRuntime.services entry.world entry.retainedTop
    RuntimeControl.queryMaterializer (goal query)

theorem opened_query_has_the_original_checkpoint {A : Type} (query : Query A) (entry : World)
    {session : RuntimeControl.Session Sigma} (opened : openAt query entry = .ok session) :
    session.state.queryCheckpoint = entry.world.memory.checkpoint ∧
    session.state.persistentHeapFloor = entry.retainedTop ∧
    session.database = entry.world.database ∧ session.globals = entry.world.globals := by
  obtain ⟨checkpoint, floor, _, database, globals⟩ := ReachedQuery.prepared_checkpoint_and_floor_are_distinct
    SourceRuntime.services entry.world entry.retainedTop RuntimeControl.queryMaterializer (goal query) opened
  exact ⟨checkpoint, floor, database, globals⟩

/-- The reply is a scalar control choice. Close the probe before passing it
to the next graph step. Persistent effects stay; temporary roots and the
probe's logical bindings do not. A failed rewind is not a negative reply. -/
def close (entry : World) (reached : RuntimeControl.Session Sigma) : Except QueryError World := do
  let retained ← (rewindSaved reached.state.memory entry.world.memory reached.state.persistentHeapFloor).mapError .memory
  pure ⟨reached.worldWithMemory retained.val, reached.state.persistentHeapFloor⟩

theorem closed_probe_preserves_the_entry_cells (entry : World) (active : RuntimeControl.Session Sigma)
    {reached : World} (closed : close entry active = .ok reached) :
    Extends entry.world.memory reached.world.memory ∧
    reached.world.database = active.rollbackAllDatabase ∧ reached.world.globals = active.globals ∧
    reached.retainedTop = active.state.persistentHeapFloor := by
  cases rewound : rewindSaved active.state.memory entry.world.memory active.state.persistentHeapFloor with
  | error problem => simp [close, rewound, Except.mapError, bind, Except.bind] at closed
  | ok retained =>
    simp only [close, rewound, Except.mapError, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at closed
    subst reached
    exact ⟨retained.property, rfl, rfl, rfl⟩

variable {A Pause Result : Type}

abbrev Check (A Pause Result : Type) :=
  (A → Session → Result) → (Stop → Session → Result) → (Pause → Session → Result) → Session → Result

def withScope (current : Session) : World :=
  {current.world with world := {current.world.world with nextScope := max current.nextName current.world.world.nextScope}}

/-- Inspect the first reply of a source test or completed collection, then
close that read. The reply can be something other than a scalar. Source
faults and reply-projection faults remain distinct for the caller. -/
def readFirst {Failure : Type}
    (project : Session → Nat → Answer Sigma → Except Failure A) (sourceFault : Fault → Failure)
    (emit : String → Result → Result) (atWindow : ReachedQuery.Flow Sigma Pause Result) (fuel : Nat)
    (cursor : ReachedQuery.Cursor Sigma) :
    (A → Session → Result) → (Failure → Session → Result) → (Pause → Session → Result) → Session → Result :=
  fun accept fault pause current =>
    let entry := withScope current
    let stopped := fun problem session => fault (sourceFault problem) session
    let malformed := fun cursor => stopped (.runtime .predicateMismatch) (onCursor current cursor)
    ReachedQuery.offer emit atWindow fuel
      (fun answer _ cursor =>
        match cursor with
        | .closed _ => malformed cursor
        | .active active =>
          match project (onCursor current cursor) entry.world.nextScope answer with
          | .error problem => fault problem (onCursor current cursor)
          | .ok selected =>
            match close entry active with
            | .error problem => stopped (.runtime problem) (onCursor current cursor)
            | .ok reached => accept selected (onCursor current (.closed reached)))
      malformed malformed (fun problem cursor => stopped problem (onCursor current cursor))
      (fun reason cursor => pause reason (onCursor current cursor)) cursor

def continueFrom (query : Query A) (emit : String → Result → Result)
    (atWindow : ReachedQuery.Flow Sigma Pause Result) (fuel : Nat) (cursor : ReachedQuery.Cursor Sigma) :
    Check A Pause Result :=
  readFirst (fun _ scope answer => (readReply query scope answer).mapError (fun issue => .source (.source (.runtime issue))))
    (fun issue => .source (.source issue)) emit atWindow fuel cursor

def offer (query : Query A) (emit : String → Result → Result)
    (atWindow : ReachedQuery.Flow Sigma Pause Result) (fuel : Nat) : Check A Pause Result :=
  fun accept fault pause current => match openAt query (withScope current) with
    | .error problem => fault (.source (.source (.runtime problem))) current
    | .ok opened => continueFrom query emit atWindow fuel (.active opened) accept fault pause current

theorem unopened_probe_never_supplies_a_reply (query : Query A) (emit : String → Result → Result)
    (atWindow : ReachedQuery.Flow Sigma Pause Result) (fuel : Nat) (current : Session) (reason : QueryError)
    (refused : openAt query (withScope current) = .error reason) :
    ∀ accept fault pause,
      offer query emit atWindow fuel accept fault pause current = fault (.source (.source (.runtime reason))) current := by
  intro accept fault pause
  simp only [offer, refused]

theorem opened_probe_at_window_has_not_decided (query : Query A) (emit : String → Result → Result)
    (current : Session) (reason : Pause) (opened : RuntimeControl.Session Sigma)
    (here : openAt query (withScope current) = .ok opened) :
    ∀ accept fault pause,
      offer query emit (fun _ _ _ _ suspend cursor => suspend reason cursor) 0 accept fault pause current =
        pause reason (onCursor current (.active opened)) := by
  intro accept fault pause
  simp only [offer, here, continueFrom, readFirst, ReachedQuery.offer, ReachedQuery.offerWith,
    Mettapedia.Machines.OrderedProtocol.Offers.readWorld]

/-- Replenishing the query window preserves the already entered source
search. The metadata goal is not opened a second time. -/
theorem offer_window_add (query : Query A) (emit : String → Result → Result)
    (atWindow : ReachedQuery.Flow Sigma Pause Result) (first more : Nat) :
    offer query emit atWindow (first + more) = offer query emit (ReachedQuery.offer emit atWindow more) first := by
  funext accept fault pause current
  simp only [offer, continueFrom, readFirst]
  rw [ReachedQuery.offer_window_add (σ := Sigma) emit atWindow first more]

theorem running_probe_passes_a_source_raise (query : Query A) (emit : String → Result → Result)
    (atWindow : ReachedQuery.Flow Sigma Pause Result) (fuel : Nat) (current : Session)
    (active : RuntimeControl.Session Sigma)
    (packet : Mettapedia.Logic.LP.RuntimeException.Packet Sigma) (memory : Memory Sigma.scoped)
    (reached : RuntimeControl.World Sigma)
    (raises : RuntimeControl.stepSession active = .terminal (.raised packet memory) reached) :
    ∀ accept fault pause,
      continueFrom query emit atWindow (fuel + 1) (.active active) accept fault pause current =
        fault (.source (.source (.raised packet)))
          (onCursor current (.closed ⟨reached, active.state.persistentHeapFloor⟩)) := by
  intro accept fault pause
  simp only [continueFrom, readFirst, ReachedQuery.offer, ReachedQuery.offerWith, raises, id_eq]

theorem running_probe_yields_only_after_restoring (query : Query A) (emit : String → Result → Result)
    (atWindow : ReachedQuery.Flow Sigma Pause Result) (fuel : Nat) (current : Session)
    (active next : RuntimeControl.Session Sigma) (answer : Answer Sigma) (selected : A) (reached : World)
    (offered : RuntimeControl.stepSession active = .next next (some (.answer answer)))
    (decoded : readReply query (withScope current).world.nextScope answer = .ok selected)
    (restored : close (withScope current) next = .ok reached) :
    ∀ accept fault pause,
      continueFrom query emit atWindow (fuel + 1) (.active active) accept fault pause current =
        accept selected (onCursor current (.closed reached)) := by
  intro accept fault pause
  simp only [continueFrom, readFirst, ReachedQuery.offer, ReachedQuery.offerWith, offered, decoded, Except.mapError, restored]

end Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceRegistry

end
