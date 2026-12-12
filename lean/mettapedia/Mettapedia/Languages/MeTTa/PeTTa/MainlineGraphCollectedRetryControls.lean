module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphCollectedRetry
public import Mathlib.Tactic.IntervalCases
-- cbv needs Array.all body from Init
import all Init.Data.Array.Basic

/-!
# A moved open tail and a pending unifier in one PeTTa world

The pending alternatives share a source checkpoint but carry different
controls. A newly reached global is protected below the persistent
floor. Major collection removes an earlier unrelated cell, so the
old number for the free tail names the right list instead.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 1800000

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphCollectedRetryControls

open Mettapedia.Logic.LP
open Mettapedia.Logic.Prolog
open SourceRuntime (Sigma)
open Mettapedia.Machines
open CellHeapCollection (Mode TermNode collect)
open CellHeapReachability (Roots Generations graph)
open RememberedSetTrace (Reach fullSurvivor)
open CellHeapPacking (rank)
open MainlineRetainedGraph (World HeapMemory rebase)
open MainlineGraphReduce (Task AppendChoice)
open MainlineGraphCheckpointPacking (packWorld packTask taskRoots Supports packFreeSpine packUnifier)
open MainlineGraphCollectedRetry
open RuntimeCheckpointCollection (undoRoots protectUndo)
open RuntimeCellRelocation (Label cells)
open RuntimeMemoryPacking (packMemory packHeap_read packHeap_size)
open RuntimeListCompletion (FreeSpine)

protected def name : ScopedVar Sigma.vars := .at 7 ⟨"Tail",0⟩
open Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphCollectedRetryControls (name)
protected def saved : HeapMemory := ⟨#[.const (.atom "unrelated"),.var name none,.const .nil],#[]⟩
open Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphCollectedRetryControls (saved)
protected def before : HeapMemory :=
  {saved with heap := (saved.heap.push (.const (.atom "persistent"))).push (.const (.atom "temporary"))}
open Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphCollectedRetryControls (before)
protected def after : HeapMemory := {saved with heap := saved.heap.push (.const (.atom "persistent"))}
open Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphCollectedRetryControls (after)
protected def current : World := ⟨⟨RuntimeDatabase.Database.ofProgram [],before,11,[(.atom "global",3)]⟩,4⟩
open Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphCollectedRetryControls (current)
protected def freeTail : FreeSpine Sigma := ⟨saved,[],1,name,rfl⟩
open Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphCollectedRetryControls (freeTail)
protected theorem keptSaved : RuntimeRetainedCheckpoint.Extends saved after := ⟨rfl,rfl⟩
open Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphCollectedRetryControls (keptSaved)
protected def appendEntry : AppendChoice Sigma := ⟨2,freeTail,2,2⟩
open Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphCollectedRetryControls (appendEntry)
protected def appendTask : Task Sigma := .appendChoice appendEntry 2
open Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphCollectedRetryControls (appendTask)
protected def appendReady : Task Sigma := .appendChoice {appendEntry with left := freeTail.inRetained keptSaved} 2
open Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphCollectedRetryControls (appendReady)
protected def comparison : RuntimeUnification.Configuration Sigma.scoped :=
  ⟨saved,[(1,2),(2,1)],[(2,2)],0,.compare⟩
open Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphCollectedRetryControls (comparison)
protected def unifyTask : Task Sigma := .unifyData 1 (.running comparison)
open Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphCollectedRetryControls (unifyTask)
protected def unifyReady : Task Sigma := .unifyData 1 (.running {comparison with memory := after})
open Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphCollectedRetryControls (unifyReady)
private def pending := [appendTask,unifyTask]
private def outer : Roots := ⟨[4],[],[]⟩
private def generation : Generations (TermNode (Label Sigma.scoped)) := ⟨⟨cells before.heap,[]⟩,0,∅⟩
private def allRoots := protectUndo before (retryRoots current pending outer)
protected def retained : Finset Nat := {1,2,3,4}
open Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphCollectedRetryControls (retained)
private abbrev edge := graph TermNode.children generation.machine.heap

private theorem app_retry : rebase current appendTask = .ok (appendReady,after) := by cbv
private theorem unify_retry : rebase current unifyTask = .ok (unifyReady,after) := by cbv

private theorem no_edge (source target : Nat) : ¬edge source target := by
  rintro ⟨cell,stored,reference⟩
  change (cells before.heap).read source = some cell at stored
  rw [RuntimeCellRelocation.cells_read] at stored
  obtain ⟨old,read,rfl⟩ := Option.map_eq_some_iff.mp stored
  rw [RuntimeCellRelocation.encoded_references] at reference
  have localBound : source < 5 := (Array.getElem?_eq_some_iff.mp read).1
  interval_cases source
  · have found : before.heap[0]? = some (.const (.atom "unrelated")) := rfl
    rw [found] at read
    cases read
    cases reference
  · have found : before.heap[1]? = some (.var name none) := rfl
    rw [found] at read
    cases read
    cases reference
  · have found : before.heap[2]? = some (.const .nil) := rfl
    rw [found] at read
    cases read
    cases reference
  · have found : before.heap[3]? = some (.const (.atom "persistent")) := rfl
    rw [found] at read
    cases read
    cases reference
  · have found : before.heap[4]? = some (.const (.atom "temporary")) := rfl
    rw [found] at read
    cases read
    cases reference

private theorem roots_exact (slot : Nat) :
    allRoots.all TermNode.children generation.machine slot ↔ slot ∈ retained := by
  have addresses : pendingAddresses current pending = [1,2,2,2,1,1,2,2,1,2,2,3] := rfl
  simp [allRoots,protectUndo,retryRoots,addresses,outer,undoRoots,before,saved,generation,
    Roots.all,Roots.current,CellHeapReachability.trailRoots,CellHeapTrail.trail,retained]
  tauto

private theorem keeps_four : (collect .major generation allRoots).retained = retained := by
  ext slot
  change slot ∈ Mode.retained .major generation allRoots ↔ slot ∈ retained
  rw [Mode.retained_iff]
  constructor
  · rintro ⟨_,start,root,path⟩
    cases path with
    | refl _ => exact (roots_exact _).mp root
    | step first _ => exact (no_edge _ _ first).elim
  · intro kept
    have inHeap : slot < generation.machine.heap.top := by
      have possible : slot = 1 ∨ slot = 2 ∨ slot = 3 ∨ slot = 4 := by simpa [retained] using kept
      rcases possible with rfl | rfl | rfl | rfl <;> decide
    exact ⟨inHeap,slot,(roots_exact slot).mpr kept,.refl _⟩

private theorem barrier : generation.valid TermNode.children := by
  intro source target linked _ _
  exact (no_edge source target linked).elim

private theorem live : CellHeapCollection.ReferencesLive generation.machine.heap := by
  intro source target linked
  exact (no_edge source target linked).elim

private theorem allocated : ∀ slot ∈ pendingAddresses current pending, slot < current.world.memory.heap.size := by
  intro slot member
  have addresses : pendingAddresses current pending = [1,2,2,2,1,1,2,2,1,2,2,3] := rfl
  rw [addresses] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem no_history : ∀ slot ∈ undoRoots current.world.memory, slot < current.world.memory.heap.size := by
  intro slot reached
  change slot ∈ [] at reached
  cases reached

private theorem restored_append_roots : ∀ slot ∈ taskRoots appendReady, slot < after.heap.size := by
  intro slot reached
  change slot ∈ [1,2,2,2] at reached
  simp only [List.mem_cons,List.not_mem_nil,or_false] at reached
  rcases reached with rfl | rfl | rfl | rfl <;> decide

private theorem restored_unifier_roots : ∀ slot ∈ taskRoots unifyReady, slot < after.heap.size := by
  intro slot reached
  change slot ∈ [1,1,2,2,1,2,2] at reached
  simp only [List.mem_cons,List.not_mem_nil,or_false] at reached
  rcases reached with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem tail_moves : rank retained 1 = 0 := by decide +kernel
private theorem nil_moves : rank retained 2 = 1 := by decide +kernel
private theorem global_moves : rank retained 3 = 2 := by decide +kernel
private theorem floor_moves : rank retained 4 = 3 := by decide +kernel

private def Rebased (kept : Finset Nat) (task ready : Task Sigma) : Prop :=
  ∃ input : Supports kept task, ∃ output : Supports kept ready,
    rebase (packWorld kept current) (packTask kept task input) =
      .ok (packTask kept ready output,packMemory kept after)

private theorem exhibit_rebase (task ready : Task Sigma) (waits : task ∈ pending)
    (ran : rebase current task = .ok (ready,after))
    (operands : ∀ slot ∈ taskRoots ready, slot < after.heap.size) : Rebased retained task ready := by
  obtain ⟨_,input,output,step,_⟩ := rebase_after_collection .major current pending generation outer
    rfl barrier live allocated no_history waits ran operands
  have actual : Rebased (collect .major generation allRoots).retained task ready := ⟨input,output,step⟩
  rwa [keeps_four] at actual

theorem major_collection_resumes_the_original_open_tail :
    ∃ input : Supports retained appendTask, ∃ output : Supports retained appendReady,
      rebase (packWorld retained current) (packTask retained appendTask input) =
        .ok (packTask retained appendReady output,packMemory retained after) ∧
      (match packTask retained appendReady output with
       | .appendChoice choice next => choice.left.tail = 0 ∧ choice.left.identity = name ∧ next = 2
       | _ => False) ∧
      (packWorld retained current).world.globals = [(.atom "global",2)] ∧
      (packMemory retained after).heap[2]? = some (.const (.atom "persistent")) ∧
      (packMemory retained after).heap[3]? = none := by
  obtain ⟨input,output,ran⟩ := exhibit_rebase appendTask appendReady (by simp [pending]) app_retry restored_append_roots
  have atGlobal := packHeap_read (retained := retained) (heap := after.heap) (slot := 3)
    (cell := .const (.atom "persistent")) (by decide) rfl
  refine ⟨input,output,ran,?_,?_,?_,?_⟩
  · exact ⟨tail_moves,rfl,rfl⟩
  · simp [packWorld,current,global_moves]
  · simpa only [packMemory,global_moves,RuntimeCellRelocation.relocate] using atGlobal
  · apply Array.getElem?_eq_none_iff.mpr
    change (RuntimeMemoryPacking.packHeap retained after.heap).size ≤ 3
    rw [packHeap_size,show after.heap.size = 4 from rfl,floor_moves]

theorem keeping_the_old_tail_address_reads_the_wrong_cell :
    (packMemory retained after).heap[1]? = some (.const .nil) ∧
      (packMemory retained after).heap[0]? = some (.var name none) := by
  have nil := packHeap_read (retained := retained) (heap := after.heap) (slot := 2)
    (cell := .const .nil) (by decide) rfl
  have tail := packHeap_read (retained := retained) (heap := after.heap) (slot := 1)
    (cell := .var name none) (by decide) rfl
  exact ⟨by simpa only [packMemory,nil_moves,RuntimeCellRelocation.relocate] using nil,
    by simpa only [packMemory,tail_moves,RuntimeCellRelocation.relocate,Option.map_none] using tail⟩

theorem major_collection_moves_the_pending_unifier_in_order :
    ∃ input : Supports retained unifyTask, ∃ output : Supports retained unifyReady,
      rebase (packWorld retained current) (packTask retained unifyTask input) =
        .ok (packTask retained unifyReady output,packMemory retained after) ∧
      match packTask retained unifyReady output with
      | .unifyData destination (.running active) =>
        destination = 0 ∧ active.agenda = [(0,1),(1,0)] ∧ active.visited = [(1,1)] ∧ active.entryMark = 0
      | _ => False := by
  obtain ⟨input,output,ran⟩ := exhibit_rebase unifyTask unifyReady (by simp [pending]) unify_retry restored_unifier_roots
  refine ⟨input,output,ran,?_⟩
  change rank retained 1 = 0 ∧
    [(rank retained 1,rank retained 2),(rank retained 2,rank retained 1)] = [(0,1),(1,0)] ∧
    [(rank retained 2,rank retained 2)] = [(1,1)] ∧ 0 = 0
  rw [tail_moves,nil_moves]
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms major_collection_resumes_the_original_open_tail
#print axioms keeping_the_old_tail_address_reads_the_wrong_cell
#print axioms major_collection_moves_the_pending_unifier_in_order

end Mettapedia.Languages.MeTTa.PeTTa.MainlineGraphCollectedRetryControls
