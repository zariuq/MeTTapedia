module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphReduce
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphData
public import Mettapedia.Logic.Prolog.ReachedQuery
public import Mettapedia.Logic.Prolog.SourceRuntime

@[expose] public section

/-!
# Entering a PeTTa graph predicate in the source query machine

An ordinary dispatched goal appends the reached output cell to the
argument vector. The source machine opens on those same roots. The
registry and arity decisions precede this entry, and the separately
selected memoized goal is not replaced by the ordinary one.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSource

open Mettapedia.Logic.LP.RuntimeMaterialize (RuntimeAtom)
open Mettapedia.Logic.LP.RuntimeQuery (Answer QueryError)
open Mettapedia.Logic.Prolog
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma)
open Mettapedia.Logic.Prolog.RuntimeControl (RuntimeGoal Session World)
open Mettapedia.Machines.OrderedProtocol.Offers (Producer bind yieldOne)
open MainlineGraphReduce (Invocation)
open MainlineGraphData (Publication)

def directCall (entered : Invocation Sigma) : RuntimeAtom Sigma.scoped :=
  ⟨⟨entered.head, entered.actuals.length + 1⟩, (entered.actuals ++ [entered.destination]).toArray⟩

theorem directCall_roots (entered : Invocation Sigma) :
    (directCall entered).args.toList = entered.actuals ++ [entered.destination] := by simp [directCall]

theorem directCall_is_live (entered : Invocation Sigma)
    (liveActuals : ∀ root ∈ entered.actuals, root < entered.memory.heap.size)
    (liveOutput : entered.destination < entered.memory.heap.size) :
    (directCall entered).WellFormed entered.memory.heap := by
  refine ⟨by simp [directCall, SourceRuntime.Sigma, Mettapedia.Logic.Prolog.SourceSignature.signature,
    Mettapedia.Logic.LP.LPSignature.scoped], ?_⟩
  intro root present
  rw [directCall_roots] at present
  rcases List.mem_append.mp present with input | output
  · exact liveActuals root input
  · simpa only [List.mem_singleton.mp output] using liveOutput

/-- The source world owns the graph at entry. A saved heap from a different
choice is not interchangeable with this world just because it has the
same number of cells. -/
def openDirect (world : World Sigma) (entered : Invocation Sigma)
    (_owns : world.memory = entered.memory) : Except QueryError (Session Sigma) :=
  ReachedQuery.start SourceRuntime.services world [.call (directCall entered)]

theorem openDirect_has_original_arguments_and_output (world : World Sigma) (entered : Invocation Sigma)
    (owns : world.memory = entered.memory) (session : Session Sigma)
    (opened : openDirect world entered owns = .ok session) :
    session.state.memory = entered.memory ∧
    session.state.control.current = [.call (directCall entered)] ∧
    session.state.queryCheckpoint = entered.memory.checkpoint ∧
    session.database = world.database ∧ session.globals = world.globals := by
  unfold openDirect at opened
  obtain ⟨valid, fresh⟩ := ReachedQuery.successful_entry_passed_checks _ _ _ opened
  rw [ReachedQuery.start_exact _ _ _ valid fresh] at opened
  cases opened
  exact ⟨owns, rfl, congrArg (·.checkpoint) owns, rfl, rfl⟩

def publish (entered : Invocation Sigma) (answer : Answer Sigma) : Publication Sigma :=
  ⟨answer.memory, entered.destination⟩

def offerDirect {Pause Result : Type} (emit : String → Result → Result)
    (atWindow : ReachedQuery.Flow Sigma Pause Result) (fuel : Nat) (entered : Invocation Sigma) :
    Producer (Publication Sigma) (ReachedQuery.Cursor Sigma) (ReachedQuery.Fault Sigma) Pause Result :=
  bind (ReachedQuery.offer emit atWindow fuel) (fun answer => yieldOne (publish entered answer))

end Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphSource

end
