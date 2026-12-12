module

public import Mettapedia.GSLT.Core.DefinitionalExtension
public import Mettapedia.GSLT.Meredith.RhoExample
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Bridges.RhoScopedAllocation
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.ReflectiveReplication

/-!
# Replication definitions over rho

A replicator takes its code channel as an argument. An input-guarded
replicator retains a waiting server and releases one instantiated handler per
request. Both forms expand to the existing reflective protocols. The
primitive unfolding rule runs by one core communication, and the primitive
guarded reception by the two communications that receive and rearm. The
allocation rule serves a request, advances the seed, and binds the answer
in a scoped continuation.

The defining equations permit ordinary rho reductions at the expanded
program. Thus the result concerns reachability of base observations,
including observations that can see the supplied control channels.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.PiCalculus.Bridges.RhoReplicationExtension

open Mettapedia.GSLT
open Mettapedia.GSLT.Meredith.RhoExample (rhoGSLT)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.DerivedPresentationSyntax (FreeSortContext)
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Reduction
open RhoScopedServers (Channel Handler parallel send receive)
open RhoScopedAllocation (allocationHandler stateToken seedCode)

/-- Rho with an explicit code channel for each replication definition. -/
inductive Term (free : FreeSortContext) where
  | core (body : Pattern)
  | par (members : List (Term free))
  | replicate (channel : Pattern) (body : Term free)
  | persistentInput (self request : Channel free) (handler : Handler free)

variable {free : FreeSortContext}

def expand : Term free → Pattern
  | .core body => body
  | .par members => parallel (members.map expand)
  | .replicate channel body => ReflectiveReplication.replicate channel (expand body)
  | .persistentInput self request handler =>
      GuardedReplication.idle self.term request.term handler.term

/-- The active client holds a reply binder beside the allocator's seed. -/
def allocationRequest (self state request reply : Channel free)
    (body : Handler free) (index : Nat) : Term free :=
  .par [.core (send request.term (.apply "PDrop" [reply.term])),
    .persistentInput self request (allocationHandler state),
    .core (stateToken state index), .core (receive reply.term body.term)]

/-- The client opens its body with the supplied name, retaining the
allocator with the successor token. -/
def allocationResult (self state request : Channel free)
    (body : Handler free) (index : Nat) : Term free :=
  .par [.persistentInput self request (allocationHandler state),
    .core (stateToken state (index + 1)), .core (semanticCommSubst body.term (seedCode index))]

/-- Primitive rules of the extension, independently of core reduction.
Parallel composition retains every other member. -/
inductive PrimitiveStep : Term free → Term free → Prop where
  | unfold (channel : Pattern) (body : Term free)
      (inert : ReflectiveReplication.ChannelInert channel) :
      PrimitiveStep (.replicate channel body) (.par [.replicate channel body, body])
  | receive (self request : Channel free) (handler : Handler free) (payload : Pattern) :
      PrimitiveStep
        (.par [.core (send request.term payload), .persistentInput self request handler])
        (.par [.persistentInput self request handler, .core (semanticCommSubst handler.term payload)])
  | allocate (self state request reply : Channel free) (body : Handler free) (index : Nat) :
      PrimitiveStep (allocationRequest self state request reply body index)
        (allocationResult self state request body index)
  | par (before after : List (Term free)) {source target : Term free} (step : PrimitiveStep source target) :
      PrimitiveStep (.par (before ++ source :: after)) (.par (before ++ target :: after))

/-- A nonempty retained rho path supplies the corresponding GSLT path. -/
theorem transGen_of_reducesN {length : Nat} {source target : Pattern}
    (path : ReducesN length source target) (positive : 0 < length) :
    Relation.TransGen rhoGSLT.Step source target := by
  induction path with
  | zero => omega
  | @succ length _ _ _ first rest ih =>
      cases length with
      | zero =>
          cases rest
          exact .single ⟨first⟩
      | succ length => exact Relation.TransGen.head ⟨first⟩ (ih (Nat.succ_pos length))

private theorem transGen_in_parallel (before after : List Pattern) {source target : Pattern}
    (path : Relation.TransGen rhoGSLT.Step source target) :
    Relation.TransGen rhoGSLT.Step (parallel (before ++ [source] ++ after))
      (parallel (before ++ [target] ++ after)) := by
  induction path with
  | single edge =>
      obtain ⟨firing⟩ := edge
      exact .single ⟨Reduces.par_any firing⟩
  | tail _ edge ih =>
      obtain ⟨firing⟩ := edge
      exact .tail ih ⟨Reduces.par_any firing⟩

theorem primitive_realized {source target : Term free} (step : PrimitiveStep source target) :
    Relation.TransGen rhoGSLT.Step (expand source) (expand target) := by
  induction step with
  | unfold channel body inert =>
      change @Relation.TransGen Pattern rhoGSLT.Step
        (expand (.replicate channel body)) (expand (.par [.replicate channel body, body]))
      have firing : rhoGSLT.Step (ReflectiveReplication.replicate channel (expand body))
          (parallel [ReflectiveReplication.replicate channel (expand body), expand body]) :=
        ReflectiveReplication.replicate_unfold inert (expand body)
      simpa only [expand, List.map_cons, List.map_nil] using Relation.TransGen.single firing
  | receive self request handler payload =>
      obtain ⟨path⟩ := RhoScopedServers.request_reduces self request handler payload
      simpa only [expand, List.map_cons, List.map_nil] using transGen_of_reducesN path (by decide)
  | allocate self state request reply body index =>
      obtain ⟨path⟩ := RhoScopedAllocation.client_reduces self state request reply body index
      simpa only [allocationRequest, allocationResult, expand, List.map_cons, List.map_nil,
        RhoScopedAllocation.clientInvocation, RhoScopedAllocation.clientReturned, RhoScopedAllocation.server]
        using transGen_of_reducesN path (by decide)
  | @par before after source target _ ih =>
      simpa only [expand, List.map_append, List.map_cons, List.append_assoc, List.singleton_append]
        using transGen_in_parallel (before.map expand) (after.map expand) ih

def theory (free : FreeSortContext) : GSLT :=
  DefinitionalExtension.withDefinitions rhoGSLT (expand (free := free)) PrimitiveStep

/-- The operational license for adding replication definitions to rho. -/
noncomputable def extension (free : FreeSortContext) : DefinitionalExtension rhoGSLT (theory free) :=
  DefinitionalExtension.ofRules (base := rhoGSLT) (Term.core (free := free)) (expand (free := free))
    (fun term => expand.eq_1 term) PrimitiveStep (fun step => primitive_realized step)

theorem persistent_receive_step (self request : Channel free) (handler : Handler free) (payload : Pattern) :
    (theory free).Step
      (.par [.core (send request.term payload), .persistentInput self request handler])
      (.par [.persistentInput self request handler, .core (semanticCommSubst handler.term payload)]) :=
  DefinitionalExtension.primitive_step (.receive self request handler payload)

theorem allocate_step (self state request reply : Channel free) (body : Handler free) (index : Nat) :
    (theory free).Step (allocationRequest self state request reply body index)
      (allocationResult self state request body index) :=
  DefinitionalExtension.primitive_step (.allocate self state request reply body index)

/-- The guarded definition can wait indefinitely without taking an
autonomous step. In particular no primitive rule unfolds it eagerly. -/
theorem persistent_input_waits (self request : Channel free) (handler : Handler free) :
    ∀ target, ¬ (theory free).Step (.persistentInput self request handler) target := by
  have starts {source target : Pattern} (path : Relation.TransGen rhoGSLT.Step source target) :
      CanStep source := by
    induction path with
    | single step => exact ⟨_, step⟩
    | tail _ _ ih => exact ih
  intro target step
  have path := DefinitionalExtension.step_expands (base := rhoGSLT) (expand := expand)
    (primitive := PrimitiveStep) (source := .persistentInput self request handler) (target := target)
    (fun primitive => primitive_realized primitive) step
  exact RhoScopedServers.idle_blocked self request handler
    (by simpa only [expand] using starts path)

end Mettapedia.Languages.ProcessCalculi.PiCalculus.Bridges.RhoReplicationExtension
