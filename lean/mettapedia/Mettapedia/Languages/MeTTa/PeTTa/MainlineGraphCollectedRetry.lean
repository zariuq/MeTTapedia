module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphCheckpointPacking

@[expose] public section

/-!
# Retry roots in the reached PeTTa graph

Pending tasks supply their operands, free tails and unifier pairs to the
collector. The current world supplies the global roots and the persistent
floor. These roots are separate from the older cells in a minor collection
and from the saved payloads in the undo log.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphCollectedRetry

open Mettapedia.Logic.LP
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma)
open Mettapedia.Machines
open CellHeapCollection (Mode TermNode ReferencesLive collect)
open CellHeapReachability (Roots Generations)
open CellHeapPacking (rank below_mark_iff retained_rank_lt_of_lt)
open MainlineRetainedGraph (World HeapMemory rebase)
open MainlineGraphReduce (Task)
open MainlineGraphCheckpointPacking (packWorld packTask taskRoots Supports packed_rebase)
open RuntimeCellRelocation (Label cells readWithIdentities compactIdentities)
open RuntimeCheckpointCollection (undoRoots protectUndo collection_fits_retry collected_source_memory_read)
open RuntimeMemoryPacking (packMemory packHeap_size)

def pendingAddresses (current : World) (pending : List (Task Sigma)) : List Nat :=
  pending.flatMap taskRoots ++ current.world.globals.map Prod.snd

def retryRoots (current : World) (pending : List (Task Sigma)) (outer : Roots) : Roots :=
  {outer with alternatives := pendingAddresses current pending ++ outer.alternatives}

private theorem roots_collected (mode : Mode) (current : World) (pending : List (Task Sigma))
    (state : Generations (TermNode (Label Sigma.scoped))) (outer : Roots)
    (represents : state.machine.heap = cells current.world.memory.heap)
    (barrier : state.valid TermNode.children)
    (allocated : ∀ address ∈ pendingAddresses current pending, address < current.world.memory.heap.size) :
    let roots := protectUndo current.world.memory (retryRoots current pending outer)
    ∀ address ∈ pendingAddresses current pending, address ∈ (collect mode state roots).retained := by
  intro roots address present
  have live : address < state.machine.heap.top := by
    rw [represents]
    exact allocated address present
  have root : roots.all TermNode.children state.machine address := by
    left
    simp [roots,protectUndo,retryRoots,Roots.current,present]
  exact mode.reachable_kept state roots barrier live ⟨address,root,.refl _⟩

/-- A single collection keeps the support of every suspended graph
alternative. A remembered edge alone does not describe this support. -/
theorem all_pending_tasks_have_collected_roots (mode : Mode) (current : World) (pending : List (Task Sigma))
    (state : Generations (TermNode (Label Sigma.scoped))) (outer : Roots)
    (represents : state.machine.heap = cells current.world.memory.heap)
    (barrier : state.valid TermNode.children)
    (allocated : ∀ address ∈ pendingAddresses current pending, address < current.world.memory.heap.size) :
    let roots := protectUndo current.world.memory (retryRoots current pending outer)
    ∀ task ∈ pending, Supports (collect mode state roots).retained task := by
  intro roots task waits address read
  have inAgenda : address ∈ pendingAddresses current pending :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨task,waits,read⟩)
  exact roots_collected mode current pending state outer represents barrier allocated address inAgenda

theorem global_stays_below_the_moved_floor (mode : Mode) (current : World) (pending : List (Task Sigma))
    (state : Generations (TermNode (Label Sigma.scoped))) (outer : Roots)
    (represents : state.machine.heap = cells current.world.memory.heap)
    (barrier : state.valid TermNode.children)
    (allocated : ∀ address ∈ pendingAddresses current pending, address < current.world.memory.heap.size)
    (named : Sigma.constants × Nat) (global : named ∈ current.world.globals) :
    let roots := protectUndo current.world.memory (retryRoots current pending outer)
    let kept := (collect mode state roots).retained
    rank kept named.2 < (packWorld kept current).retainedTop ↔ named.2 < current.retainedTop := by
  have part : named.2 ∈ pendingAddresses current pending :=
    List.mem_append_right _ (List.mem_map.mpr ⟨named,global,rfl⟩)
  exact below_mark_iff (roots_collected mode current pending state outer represents barrier allocated named.2 part)

/-- On the moved heap the original PeTTa rebase succeeds with the
transported logical task and memory. Every reached operand that was live
after the source retry is still allocated after the transported retry. -/
theorem rebase_after_collection (mode : Mode) (current : World) (pending : List (Task Sigma))
    (state : Generations (TermNode (Label Sigma.scoped))) (outer : Roots)
    (represents : state.machine.heap = cells current.world.memory.heap)
    (barrier : state.valid TermNode.children) (edgesLive : ReferencesLive state.machine.heap)
    (allocated : ∀ address ∈ pendingAddresses current pending, address < current.world.memory.heap.size)
    (historyLive : ∀ address ∈ undoRoots current.world.memory, address < current.world.memory.heap.size)
    {task ready : Task Sigma} {after : HeapMemory} (waits : task ∈ pending)
    (retried : rebase current task = .ok (ready,after))
    (operandsLive : ∀ address ∈ taskRoots ready, address < after.heap.size) :
    let roots := protectUndo current.world.memory (retryRoots current pending outer)
    let moved := collect mode state roots
    let retained := moved.retained
    (∀ dense, (packWorld retained current).world.memory.heap[dense]? =
      readWithIdentities moved.state.machine.heap (compactIdentities current.world.memory.heap retained) dense) ∧
    ∃ keepsTask : Supports retained task, ∃ keepsReady : Supports retained ready,
      rebase (packWorld retained current) (packTask retained task keepsTask) =
        .ok (packTask retained ready keepsReady,packMemory retained after) ∧
      ∀ address ∈ taskRoots ready, rank retained address < (packMemory retained after).heap.size := by
  let roots := protectUndo current.world.memory (retryRoots current pending outer)
  let retained := (collect mode state roots).retained
  have keepsTask : Supports retained task :=
    all_pending_tasks_have_collected_roots mode current pending state outer represents barrier allocated task waits
  have fits := collection_fits_retry mode current.world.memory state (retryRoots current pending outer)
    represents barrier edgesLive historyLive
  obtain ⟨keepsReady,step⟩ := packed_rebase fits keepsTask retried
  refine ⟨collected_source_memory_read mode current.world.memory state roots represents,keepsTask,keepsReady,step,?_⟩
  intro address member
  change rank retained address < (RuntimeMemoryPacking.packHeap retained after.heap).size
  rw [packHeap_size]
  exact retained_rank_lt_of_lt (keepsReady address member) (operandsLive address member)

#print axioms all_pending_tasks_have_collected_roots
#print axioms global_stays_below_the_moved_floor
#print axioms rebase_after_collection

end Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphCollectedRetry

end
