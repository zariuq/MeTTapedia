module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineTypedSource

import all Mettapedia.Languages.MeTTa.PeTTa.MainlineTypedSource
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
# Reached source type and metatype queries

The typed guard consumes a pure word of refinements. Use the reached
source evaluator to obtain that word. A checked provider prevents writes
and output from becoming silent logical steps; a reply must also leave
the caller's pre-existing cells intact. Open terms, shared variables, and
the query's first successful prefix are observed jointly.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceTypeQueries

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.RuntimeQuery (Answer DatabaseRequest)
open Mettapedia.Logic.Prolog
open Mettapedia.Logic.Prolog.RuntimeControl (Session SessionStepResult stepWith stepSession applyDatabaseRequest)
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma)
open Mettapedia.Logic.ConstraintTypes (Trace)
open IntrinsicTypeFacts (signature TypeTerm)
open MainlineOpenTypeGuard (Bindings Offers Query)
open MainlineRetainedGraph (World)

inductive Issue where
  | source (reason : ReachedQuery.Fault Sigma)
  | forbiddenRequest (request : DatabaseRequest)
  | output (text : String)
  | callerCellsChanged
  | escapedSourceVariable (identity : MainlineSourceAnswer.Key)
  | observation (issue : MainlineSourceAnswer.Issue)
  | unavailable (predicate : String)
  | window

/-- Reflection of clauses and lookup of globals use the reached database.
They do not authorize changing it, opening transactions, or host IO. -/
def readRequest : DatabaseRequest → Bool
  | .clause .. | .globalGet .. => true
  | _ => false

def step (current : Session Sigma) : Except Issue (SessionStepResult Sigma) :=
  match stepWith current.services current.program current.state with
  | .next _ (some (.output text)) => .error (.output text)
  | .next next observed => .ok (.next {current with state := next} observed)
  | .terminal ended => .ok (.terminal ended (current.worldWithMemory ended.memory))
  | .databaseRequest request next =>
    if readRequest request then .ok (applyDatabaseRequest current next request)
    else .error (.forbiddenRequest request)

theorem accepted_step_is_the_source_step (current : Session Sigma) (next : SessionStepResult Sigma)
    (accepted : step current = .ok next) : stepSession current = next := by
  unfold step stepSession at *
  cases source : stepWith current.services current.program current.state with
  | next advanced observed =>
    cases observed with
    | none => simpa only [source, Except.ok.injEq] using accepted
    | some event =>
      cases event with
      | answer _ => simpa only [source, Except.ok.injEq] using accepted
      | output _ => simp [source] at accepted
  | terminal _ => simpa only [source, Except.ok.injEq] using accepted
  | databaseRequest action _ =>
    cases permitted : readRequest action <;> simp [source, permitted] at accepted
    exact accepted

theorem refused_write_never_reaches_the_handler (current : Session Sigma) (request : DatabaseRequest)
    (ready : RuntimeControl.State Sigma)
    (requested : stepWith current.services current.program current.state = .databaseRequest request ready)
    (blocked : readRequest request = false) : step current = .error (.forbiddenRequest request) := by
  simp [step, requested, blocked]

inductive Operation where
  | type | metatype

def Operation.name : Operation → String
  | .type => "get-type"
  | .metatype => "get-metatype"

def Operation.installed (operation : Operation) (world : World) : Bool :=
  world.world.database.visibleClauses.any fun entry =>
    entry.2.head.symbol.name == operation.name && entry.2.head.symbol.arity == 2

def prepare (operation : Operation) (subject requested : TypeTerm) : Except Issue MainlineTypedSource.Request := do
  let value ← (MainlineSourceAnswer.encode subject).mapError .observation
  let expected ← (MainlineSourceAnswer.encode requested).mapError .observation
  let root := MainlineTypedSource.resultPort
  pure ⟨.conj (SourceSignature.call operation.name [value, expected]) (.unify (.var root) expected),
    root, MainlineSourceAnswer.callerSupport [subject, requested]⟩

/-- Even a source read of a shared global may attempt a logical update.
The pure guard boundary cannot publish that update as a substitution on
the request's private variable ports. -/
def callerIntact (entry : World) (answer : Answer Sigma) : Prop :=
  answer.memory.heap.extract 0 entry.world.memory.heap.size = entry.world.memory.heap ∧
  answer.memory.trail.extract 0 entry.world.memory.trail.size = entry.world.memory.trail

instance (entry : World) (answer : Answer Sigma) : Decidable (callerIntact entry answer) := by
  unfold callerIntact
  infer_instance

def project (entry : World) (next : Nat) (live : List TypeTerm) (request : MainlineTypedSource.Request)
    (answer : Answer Sigma) : Except Issue Bindings :=
  if callerIntact entry answer then do
    let scope := entry.world.nextScope
    let raw ← (MainlineSourceAnswer.capture scope request.ports request.result answer).mapError .observation
    match raw.support.find? (fun identity => decide (identity.scope < scope)) with
    | some identity => .error (.escapedSourceVariable identity)
    | none => ((MainlineSourceAnswer.refine scope next live request.ports raw).map
          MainlineSourceAnswer.Refined.bindings).mapError .observation
  else .error .callerCellsChanged

theorem projection_keeps_the_caller_prefix (entry : World) (next : Nat) (live : List TypeTerm)
    (request : MainlineTypedSource.Request) (answer : Answer Sigma) (bindings : Bindings)
    (published : project entry next live request answer = .ok bindings) : callerIntact entry answer := by
  by_contra changed
  simp [project, changed] at published

/-- A projected substitution never silently detaches an unbound variable
from an older source scope. That alias needs a graph-carrying guard. -/
theorem projection_does_not_export_an_older_variable (entry : World) (next : Nat) (live : List TypeTerm)
    (request : MainlineTypedSource.Request) (answer : Answer Sigma) (bindings : Bindings) (raw : MainlineSourceAnswer.Raw)
    (captured : MainlineSourceAnswer.capture entry.world.nextScope request.ports request.result answer = .ok raw)
    (published : project entry next live request answer = .ok bindings) :
    ∀ identity ∈ raw.support, entry.world.nextScope ≤ identity.scope := by
  have intact := projection_keeps_the_caller_prefix entry next live request answer bindings published
  simp only [project, intact, ite_true, captured, Except.mapError, Bind.bind, Except.bind] at published
  cases located : raw.support.find? (fun identity => decide (identity.scope < entry.world.nextScope)) with
  | some identity => simp [located] at published
  | none =>
    intro identity appears
    have absent := (List.find?_eq_none.mp located) identity appears
    apply Nat.le_of_not_gt
    intro older
    exact absent (by simp [older])

def run (budget : Nat) (world : World) (request : MainlineTypedSource.Request) (live : List TypeTerm) : Offers Issue :=
  let first := FiniteNameFloor.floor (σ := signature) id (live ++ request.ports.map (Term.var (σ := signature)))
  let entry := MainlineTypedSource.entryWorld ⟨world, first⟩
  match MainlineTypedSource.openAt request entry with
  | .error failure => .fault (.source (.runtime failure))
  | .ok opened =>
    let window : ReachedQuery.CheckedFlow Sigma Issue Unit (Offers Issue) := fun _ _ _ fault _ cursor => fault .window cursor
    let offered := ReachedQuery.offerWith step Issue.source (fun output _ => .fault (.output output)) window budget
    offered (fun answer retry reached =>
        match project entry reached.view.world.nextScope live request answer with
        | .error issue => .fault issue
        | .ok answer => .answer answer (retry reached))
      (fun _ => .done) (fun _ => .done) (fun issue _ => .fault issue) (fun _ _ => .fault .window) (.active opened)

def guard {Fault : Type} (budget : Nat) (operation : Operation) (label : Issue → Fault) : Query World Fault :=
  fun world live subject requested =>
    if operation.installed world then
      match prepare operation subject requested with
      | .error issue => .fault (label issue)
      | .ok request => (run budget world request (subject :: requested :: live)).mapFault label
    else .fault (label (.unavailable operation.name))

theorem missing_source_entry_is_not_refusal {Fault : Type} (budget : Nat) (operation : Operation) (label : Issue → Fault)
    (world : World) (live : List TypeTerm) (subject requested : TypeTerm) (missing : operation.installed world = false) :
    guard budget operation label world live subject requested = .fault (label (.unavailable operation.name)) := by
  simp [guard, missing]

end Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceTypeQueries

end
