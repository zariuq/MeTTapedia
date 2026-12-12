module

public import Mettapedia.Logic.LP.RuntimeCheckpointCollection
public import Mathlib.Tactic.IntervalCases
-- Upstream Init.Data.Array.Basic needed for kernel reduction of Array.all in cbv/decide
import all Init.Data.Array.Basic

/-!
# A sparse collection between a PeTTa-style write and retry

The saved choice contains a free variable and an unused constant.
Two writes later, its current link points to temporary storage, but its
previous link points to a persistent cell. The major collector must
keep the previous link's target. Retry keeps the persistent cell without
pinning the temporary one, using the moved persistent floor.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 1600000

namespace Mettapedia.Logic.LP.RuntimeCheckpointCollectionControls

open Mettapedia.Machines
open RememberedSetTrace (Reach YoungReach fullSurvivor)
open CellHeapCollection (Mode TermNode collect)
open CellHeapReachability (Generations Roots graph)
open CellHeapPacking (rank)
open RuntimeTerm (Memory Cell TrailEntry)
open RuntimeCellRelocation (Label cells)
open RuntimeMemoryPacking (packMemory packHeap_size packHeap_read)
open RuntimeCheckpointCollection
open RuntimeRetainedCheckpoint (rewindSaved)

protected abbrev sig : LPSignature.{0,0,0,0} :=
  ⟨Nat,Nat,Unit,fun _ => 1,Unit,fun _ => 1⟩
open Mettapedia.Logic.LP.RuntimeCheckpointCollectionControls (sig)

protected def variableCell (target : Option Nat) : Cell sig := .var 7 target
open Mettapedia.Logic.LP.RuntimeCheckpointCollectionControls (variableCell)
protected def older : TrailEntry sig := ⟨0,variableCell none⟩
open Mettapedia.Logic.LP.RuntimeCheckpointCollectionControls (older)
protected def newer : TrailEntry sig := ⟨0,variableCell (some 2)⟩
open Mettapedia.Logic.LP.RuntimeCheckpointCollectionControls (newer)
protected def saved : Memory sig := ⟨#[variableCell none,.const 11],#[]⟩
open Mettapedia.Logic.LP.RuntimeCheckpointCollectionControls (saved)
protected def before : Memory sig := ⟨#[variableCell (some 3),.const 11,.const 22,.const 41,.const 77],#[older,newer]⟩
open Mettapedia.Logic.LP.RuntimeCheckpointCollectionControls (before)
protected def after : Memory sig := ⟨#[variableCell none,.const 11,.const 22],#[]⟩
open Mettapedia.Logic.LP.RuntimeCheckpointCollectionControls (after)
private def staleAfter : Memory sig := ⟨#[variableCell none,.const 11,.const 22,.const 41],#[]⟩
protected def floor := 3
open Mettapedia.Logic.LP.RuntimeCheckpointCollectionControls (floor)

protected def writes : Except RuntimeTerm.MemoryError (Memory sig) := do
  let (persistent, withPersistent) ← saved.allocate (.const 22)
  let (temporary, withTemporary) ← withPersistent.allocate (.const 41)
  let (_, working) ← withTemporary.allocate (.const 77)
  let first ← working.write 0 (variableCell (some persistent))
  first.write 0 (variableCell (some temporary))
open Mettapedia.Logic.LP.RuntimeCheckpointCollectionControls (writes)

theorem both_saved_payloads_arise_from_source_writes : writes = .ok before := by cbv

private theorem actual_retry : (rewindSaved before saved floor).map Subtype.val = .ok after := by cbv
private theorem late_floor_retry : (rewindSaved before saved 4).map Subtype.val = .ok staleAfter := by cbv

protected def generation : Generations (TermNode (Label sig)) := ⟨⟨cells before.heap,[]⟩,2,{0}⟩
open Mettapedia.Logic.LP.RuntimeCheckpointCollectionControls (generation)
protected def roots : Roots := ⟨[],[],[0]⟩
protected def visibleRoots := protectUndo before RuntimeCheckpointCollectionControls.roots
open Mettapedia.Logic.LP.RuntimeCheckpointCollectionControls (visibleRoots)
private def retained : Finset Nat := {0,2,3}
private abbrev edge := graph TermNode.children generation.machine.heap

private theorem graph_exact (source target : Nat) : edge source target ↔ source = 0 ∧ target = 3 := by
  constructor
  · rintro ⟨physical,stored,reference⟩
    change (cells before.heap).read source = some physical at stored
    rw [RuntimeCellRelocation.cells_read] at stored
    obtain ⟨cell,read,rfl⟩ := Option.map_eq_some_iff.mp stored
    have size : source < 5 := (Array.getElem?_eq_some_iff.mp read).1
    rw [RuntimeCellRelocation.encoded_references] at reference
    interval_cases source
    · have found : before.heap[0]? = some (variableCell (some 3)) := rfl
      rw [found] at read
      cases read
      exact ⟨rfl,by simpa [variableCell,RuntimeTerm.Cell.references] using reference⟩
    · have found : before.heap[1]? = some (.const 11) := rfl
      rw [found] at read
      cases read
      cases reference
    · have found : before.heap[2]? = some (.const 22) := rfl
      rw [found] at read
      cases read
      cases reference
    · have found : before.heap[3]? = some (.const 41) := rfl
      rw [found] at read
      cases read
      cases reference
    · have found : before.heap[4]? = some (.const 77) := rfl
      rw [found] at read
      cases read
      cases reference
  · rintro ⟨rfl,rfl⟩
    refine ⟨.alias 3,?_,by simp [CellHeapReachability.references]⟩
    change (cells before.heap).read 0 = some (.alias 3)
    rw [RuntimeCellRelocation.cells_read]
    rfl

private theorem reached_endpoints {start slot : Nat} (path : Reach edge start slot) :
    slot = start ∨ (start = 0 ∧ slot = 3) := by
  induction path with
  | refl _ => exact .inl rfl
  | step first _ ih =>
    obtain ⟨rfl,rfl⟩ := (graph_exact ..).mp first
    rcases ih with rfl | ⟨impossible,_⟩
    · exact .inr ⟨rfl,rfl⟩
    · cases impossible

private theorem history_roots (slot : Nat) :
    visibleRoots.all TermNode.children generation.machine slot ↔ slot = 0 ∨ slot = 2 := by
  have history : undoRoots before = [0,0,2] := rfl
  simp [visibleRoots,protectUndo,history,RuntimeCheckpointCollectionControls.roots,Roots.all,Roots.current,CellHeapReachability.trailRoots,
    generation,CellHeapTrail.trail]
  tauto

private theorem plain_roots (slot : Nat) :
    RuntimeCheckpointCollectionControls.roots.all TermNode.children generation.machine slot ↔ slot = 0 := by
  simp [RuntimeCheckpointCollectionControls.roots,Roots.all,Roots.current,CellHeapReachability.trailRoots,generation,CellHeapTrail.trail]

private theorem valid_barrier : generation.valid TermNode.children := by
  intro origin target followed _ _
  obtain ⟨rfl,_⟩ := (graph_exact ..).mp followed
  simp [generation]

private theorem valid_references : CellHeapCollection.ReferencesLive generation.machine.heap := by
  intro source target followed
  obtain ⟨_,rfl⟩ := (graph_exact source target).mp followed
  decide

private theorem valid_history : ∀ slot ∈ undoRoots before, slot < before.heap.size := by
  intro slot part
  have history : undoRoots before = [0,0,2] := rfl
  rw [history] at part
  simp only [List.mem_cons,List.not_mem_nil,or_false] at part
  rcases part with rfl | rfl | rfl <;> decide

private theorem major_keeps_three : (collect .major generation visibleRoots).retained = retained := by
  ext slot
  change slot ∈ Mode.retained .major generation visibleRoots ↔ slot ∈ retained
  rw [Mode.retained_iff]
  change slot < 5 ∧ fullSurvivor edge (visibleRoots.all TermNode.children generation.machine) slot ↔ slot ∈ retained
  constructor
  · rintro ⟨_,start,root,path⟩
    have fromRoot := (history_roots start).mp root
    rcases reached_endpoints path with endpoint | ⟨_,endpoint⟩
    · rw [endpoint]
      rcases fromRoot with rfl | rfl <;> decide
    · rw [endpoint]
      decide
  · intro kept
    have one : slot = 0 ∨ slot = 2 ∨ slot = 3 := by simpa [retained] using kept
    rcases one with rfl | rfl | rfl
    · exact ⟨by decide,0,(history_roots 0).mpr (.inl rfl),.refl _⟩
    · exact ⟨by decide,2,(history_roots 2).mpr (.inr rfl),.refl _⟩
    · exact ⟨by decide,0,(history_roots 0).mpr (.inl rfl),.step ((graph_exact 0 3).mpr ⟨rfl,rfl⟩) (.refl _)⟩

theorem history_only_target_is_not_a_current_graph_root :
    2 ∉ (collect .major generation RuntimeCheckpointCollectionControls.roots).retained ∧ 2 ∈ (collect .major generation visibleRoots).retained := by
  constructor
  · intro kept
    change 2 ∈ Mode.retained .major generation RuntimeCheckpointCollectionControls.roots at kept
    obtain ⟨_,start,root,path⟩ := (Mode.retained_iff .major generation RuntimeCheckpointCollectionControls.roots 2).mp kept
    obtain rfl := (plain_roots start).mp root
    rcases reached_endpoints path with impossible | ⟨_,impossible⟩ <;> cases impossible
  · rw [major_keeps_three]
    decide

theorem minor_keeps_an_unreachable_old_cell_while_major_drops_it :
    1 ∈ (collect .minor generation visibleRoots).retained ∧ 1 ∉ (collect .major generation visibleRoots).retained := by
  constructor
  · exact (Mode.retained_iff .minor generation visibleRoots 1).mpr ⟨by decide,.inl (by decide)⟩
  · rw [major_keeps_three]
    decide

private theorem transported_floor : rank retained floor = 2 := by decide +kernel
private theorem transported_late_floor : rank retained 4 = 3 := by decide +kernel
private theorem transported_first_slot : rank retained 0 = 0 := by decide +kernel
private theorem transported_persistent_slot : rank retained 2 = 1 := by decide +kernel
private theorem transported_temporary_slot : rank retained 3 = 2 := by decide +kernel

theorem major_then_retry_keeps_only_the_moved_persistent_prefix :
    let next := collect .major generation visibleRoots
    let moved := packMemory next.retained before
    let recovered := packMemory next.retained after
    (rewindSaved moved (packMemory next.retained saved) (rank next.retained floor)).map Subtype.val = .ok recovered ∧
      recovered.heap.size = 2 ∧ recovered.heap[0]? = some (variableCell none) ∧
      recovered.heap[1]? = some (.const 22) ∧ recovered.heap[2]? = none ∧ recovered.trail.size = 0 := by
  have physical := (rewind_after_collection .major before saved after floor generation RuntimeCheckpointCollectionControls.roots
    rfl valid_barrier valid_references valid_history actual_retry).2
  change (rewindSaved (packMemory (collect .major generation visibleRoots).retained before)
    (packMemory (collect .major generation visibleRoots).retained saved)
    (rank (collect .major generation visibleRoots).retained floor)).map Subtype.val =
      .ok (packMemory (collect .major generation visibleRoots).retained after) at physical
  dsimp only
  rw [major_keeps_three]
  have size : (packMemory retained after).heap.size = 2 := by
    change (RuntimeMemoryPacking.packHeap retained after.heap).size = 2
    rw [packHeap_size]
    exact transported_floor
  have old := packHeap_read (retained := retained) (heap := after.heap) (slot := 0)
    (cell := variableCell none) (by decide) rfl
  have persistent := packHeap_read (retained := retained) (heap := after.heap) (slot := 2)
    (cell := .const 22) (by decide) rfl
  exact ⟨by rwa [major_keeps_three] at physical,size,
    by simpa only [packMemory,transported_first_slot,variableCell,RuntimeCellRelocation.relocate,Option.map_none] using old,
    by simpa only [packMemory,transported_persistent_slot,RuntimeCellRelocation.relocate] using persistent,
    Array.getElem?_eq_none_iff.mpr (by rw [size]),by simp [packMemory,after]⟩

/-- Reusing the old number for the floor is not harmless: after packing,
that number protects the temporary cell as well. -/
theorem using_the_unmoved_floor_keeps_the_temporary :
    let next := collect .major generation visibleRoots
    ∃ reached, (rewindSaved (packMemory next.retained before)
        (packMemory next.retained saved) floor).map Subtype.val = .ok reached ∧
      reached.heap[2]? = some (.const 41) := by
  dsimp only
  rw [major_keeps_three]
  refine ⟨packMemory retained staleAfter,?_,?_⟩
  · have physical := (rewind_after_collection .major before saved staleAfter 4 generation RuntimeCheckpointCollectionControls.roots
      rfl valid_barrier valid_references valid_history late_floor_retry).2
    change (rewindSaved (packMemory (collect .major generation visibleRoots).retained before)
      (packMemory (collect .major generation visibleRoots).retained saved)
      (rank (collect .major generation visibleRoots).retained 4)).map Subtype.val =
        .ok (packMemory (collect .major generation visibleRoots).retained staleAfter) at physical
    rwa [major_keeps_three,transported_late_floor] at physical
  · have temporary := packHeap_read (retained := retained) (heap := staleAfter.heap) (slot := 3)
      (cell := .const 41) (by decide) rfl
    simpa only [packMemory,transported_temporary_slot,RuntimeCellRelocation.relocate] using temporary

#print axioms both_saved_payloads_arise_from_source_writes
#print axioms history_only_target_is_not_a_current_graph_root
#print axioms minor_keeps_an_unreachable_old_cell_while_major_drops_it
#print axioms major_then_retry_keeps_only_the_moved_persistent_prefix
#print axioms using_the_unmoved_floor_keeps_the_temporary

end Mettapedia.Logic.LP.RuntimeCheckpointCollectionControls
