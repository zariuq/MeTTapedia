import Mettapedia.Logic.LP.RuntimeUnifierPackedStep
import Mettapedia.Logic.LP.RuntimePackedAcyclic
import Mathlib.Tactic.IntervalCases

/-!
# Source unifier runs across a hole in the heap

One run closes a rational comparison using the visited pair. Another
binds the younger free variable, then disagrees on a constant and
restores the previous cell. A separate corrupt variable cycle shows
why a fuel-exhaustion address is not an invariant of graph packing.
-/

set_option autoImplicit false
set_option maxRecDepth 2000

namespace Mettapedia.Logic.LP.RuntimeUnifierPackedStepControls

open Mettapedia.Machines.CellHeapPacking (rank)
open RuntimeTerm (Heap Memory)
open RuntimeUnification
open RuntimeUnifierPacking (packMachine packConfig packPairs)
open RuntimeUnifierPackedStep (Ready packed_run_from_ready)
open RuntimePackedDeref (NoVariableCycles VariableEdge packHeap_full_width moveRead)
open RuntimeMemoryPacking (packMemory packHeap packHeap_read)

private abbrev sig : LPSignature.{0,0,0,0} := ⟨Nat,Nat,Unit,fun _ => 1,Unit,fun _ => 1⟩

private theorem no_cycles_without_links (heap : Heap sig) (empty : ∀ a b, ¬VariableEdge heap a b) :
    NoVariableCycles heap := by
  intro start cycle
  obtain ⟨target,first,_⟩ := Relation.TransGen.head'_iff.mp cycle
  exact empty start target first

private def cycleHeap : Heap sig := #[.app () #[2],.const 99,.app () #[0]]
private def cycleMemory : Memory sig := ⟨cycleHeap,#[]⟩
private def cycleKept : Finset Nat := {0,2}
private def rational : Configuration sig := ⟨cycleMemory,[(0,2)],[],0,.compare⟩
private def afterExpansion : Configuration sig := {rational with agenda := [(2,0)],visited := [(0,2)]}

private theorem rational_ready : Ready cycleKept rational := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro slot kept payload read child reference
    have address : slot = 0 ∨ slot = 2 := by simpa [cycleKept] using kept
    rcases address with rfl | rfl
    · have stored : cycleHeap[0]? = some (.app () #[2]) := rfl
      change cycleHeap[0]? = some payload at read
      rw [stored] at read
      cases read
      have same : child = 2 := by simpa [RuntimeTerm.Cell.references] using reference
      subst child
      decide
    · have stored : cycleHeap[2]? = some (.app () #[0]) := rfl
      change cycleHeap[2]? = some payload at read
      rw [stored] at read
      cases read
      have same : child = 0 := by simpa [RuntimeTerm.Cell.references] using reference
      subst child
      decide
  · intro entry logged
    change entry ∈ (#[] : Array (RuntimeTerm.TrailEntry sig)) at logged
    simp at logged
  · intro slot kept
    have address : slot = 0 ∨ slot = 2 := by simpa [cycleKept] using kept
    rcases address with rfl | rfl <;> decide
  · intro pair pending
    change pair ∈ [(0,2)] at pending
    obtain rfl := List.mem_singleton.mp pending
    exact ⟨by decide,by decide⟩
  · intro pair pending
    cases pending
  · intro _
    apply no_cycles_without_links cycleHeap
    rintro source target ⟨identity,read⟩
    have live : source < 3 := (Array.getElem?_eq_some_iff.mp read).1
    interval_cases source <;> cbv at read <;> cases read

private theorem rational_supported (active : Configuration sig) (source : Machine.running rational = .running active) :
    Ready cycleKept active :=
  (Machine.running.inj source) ▸ rational_ready

theorem a_rational_comparison_keeps_its_visited_pair_and_finishes :
    runSteps 1 (packMachine cycleKept (.running rational)) =
      .running (packConfig cycleKept afterExpansion) ∧
    (packConfig cycleKept afterExpansion).agenda = [(1,0)] ∧
    (packConfig cycleKept afterExpansion).visited = [(0,1)] ∧
    runSteps 3 (packMachine cycleKept (.running rational)) = .terminal (.success (packMemory cycleKept cycleMemory)) := by
  have expanded : runSteps 1 (.running rational) = .running afterExpansion := by cbv
  have finished : runSteps 3 (.running rational) = .terminal (.success cycleMemory) := by cbv
  have zero : rank cycleKept 0 = 0 := by decide +kernel
  have one : rank cycleKept 2 = 1 := by decide +kernel
  refine ⟨?_,?_,?_,?_⟩
  · rw [packed_run_from_ready cycleKept 1 _ rational_supported,expanded]
    rfl
  · change [(rank cycleKept 2,rank cycleKept 0)] = _
    rw [one,zero]
  · change [(rank cycleKept 0,rank cycleKept 2)] = _
    rw [zero,one]
  · rw [packed_run_from_ready cycleKept 3 _ rational_supported,finished]
    rfl

private def bindingMemory : Memory sig := ⟨#[.var 10 none,.const 99,.var 20 none,.const 5,.const 6],#[]⟩
private def boundMemory : Memory sig :=
  ⟨#[.var 10 none,.const 99,.var 20 (some 0),.const 5,.const 6],#[⟨2,.var 20 none⟩]⟩
private def bindingKept : Finset Nat := {0,2,3,4}
private def attempt : Configuration sig := ⟨bindingMemory,[(0,2),(3,4)],[],0,.compare⟩
private def afterBinding : Configuration sig := {attempt with memory := boundMemory,agenda := [(3,4)]}

private theorem attempt_ready : Ready bindingKept attempt := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro slot _ payload read child reference
    change bindingMemory.heap[slot]? = some payload at read
    have live : slot < 5 := (Array.getElem?_eq_some_iff.mp read).1
    interval_cases slot <;> cbv at read <;> cases read <;> cases reference
  · intro entry logged
    change entry ∈ (#[] : Array (RuntimeTerm.TrailEntry sig)) at logged
    simp at logged
  · intro slot kept
    have address : slot = 0 ∨ slot = 2 ∨ slot = 3 ∨ slot = 4 := by simpa [bindingKept] using kept
    rcases address with rfl | rfl | rfl | rfl <;> decide
  · intro pair pending
    change pair ∈ [(0,2),(3,4)] at pending
    simp only [List.mem_cons,List.not_mem_nil,or_false] at pending
    rcases pending with rfl | rfl <;> exact ⟨by decide,by decide⟩
  · intro pair pending
    cases pending
  · intro _
    apply no_cycles_without_links bindingMemory.heap
    rintro source target ⟨identity,read⟩
    have live : source < 5 := (Array.getElem?_eq_some_iff.mp read).1
    interval_cases source <;> cbv at read <;> cases read

private theorem attempt_supported (active : Configuration sig) (source : Machine.running attempt = .running active) :
    Ready bindingKept active :=
  (Machine.running.inj source) ▸ attempt_ready

theorem bind_then_mismatch_undoes_the_moved_write :
    runSteps 1 (packMachine bindingKept (.running attempt)) =
      .running (packConfig bindingKept afterBinding) ∧
    (packConfig bindingKept afterBinding).memory.heap[1]? = some (.var 20 (some 0)) ∧
    (packConfig bindingKept afterBinding).memory.trail[0]? = some ⟨1,.var 20 none⟩ ∧
    runSteps 4 (packMachine bindingKept (.running attempt)) =
      .terminal (.failure (packMemory bindingKept bindingMemory)) := by
  have sourceBind : runSteps 1 (.running attempt) = .running afterBinding := by cbv
  have sourceFail : runSteps 4 (.running attempt) = .terminal (.failure bindingMemory) := by cbv
  have zero : rank bindingKept 0 = 0 := by decide +kernel
  have one : rank bindingKept 2 = 1 := by decide +kernel
  have bound := packHeap_read (retained := bindingKept) (heap := boundMemory.heap) (slot := 2)
    (cell := .var 20 (some 0)) (by decide) rfl
  refine ⟨?_,?_,?_,?_⟩
  · rw [packed_run_from_ready bindingKept 1 _ attempt_supported,sourceBind]
    rfl
  · simpa only [packConfig,packMemory,afterBinding,one,zero,RuntimeCellRelocation.relocate,Option.map_some] using bound
  · have source : boundMemory.trail[0]? = some ⟨2,.var 20 none⟩ := rfl
    change (boundMemory.trail.map (RuntimeMemoryPacking.packEntry bindingKept))[0]? = _
    rw [Array.getElem?_map,source]
    simp only [Option.map_some,RuntimeMemoryPacking.packEntry,one,RuntimeCellRelocation.relocate,Option.map_none]
  · rw [packed_run_from_ready bindingKept 4 _ attempt_supported,sourceFail]
    rfl

private def malformed : Heap sig := #[.var 10 (some 2),.const 99,.var 20 (some 0)]

theorem a_corrupt_cycle_does_not_keep_its_budget_witness :
    malformed.deref 0 = .ok (.variableCycle 0) ∧
    (packHeap cycleKept malformed).deref (rank cycleKept 0) = .ok (.variableCycle 1) ∧
    (packHeap cycleKept malformed).deref (rank cycleKept 0) ≠ moveRead (rank cycleKept) (malformed.deref 0) := by
  have zero : rank cycleKept 0 = 0 := by decide +kernel
  have one : rank cycleKept 2 = 1 := by decide +kernel
  have stored0 := packHeap_read (retained := cycleKept) (heap := malformed) (slot := 0)
    (cell := .var 10 (some 2)) (by decide) rfl
  have stored1 := packHeap_read (retained := cycleKept) (heap := malformed) (slot := 2)
    (cell := .var 20 (some 0)) (by decide) rfl
  have first : (packHeap cycleKept malformed)[0]? = some (.var 10 (some 1)) := by
    simpa only [zero,one,RuntimeCellRelocation.relocate,Option.map_some] using stored0
  have second : (packHeap cycleKept malformed)[1]? = some (.var 20 (some 0)) := by
    simpa only [zero,one,RuntimeCellRelocation.relocate,Option.map_some] using stored1
  have width : (packHeap cycleKept malformed).size = 2 := by
    rw [packHeap_full_width]
    · decide
    · intro slot kept
      have address : slot = 0 ∨ slot = 2 := by simpa [cycleKept] using kept
      rcases address with rfl | rfl <;> decide
  have source : malformed.deref 0 = .ok (.variableCycle 0) := by cbv
  have packed : (packHeap cycleKept malformed).deref (rank cycleKept 0) = .ok (.variableCycle 1) := by
    simp only [Heap.deref,zero,width,Heap.derefLoop,first,second]
  exact ⟨source,packed,by rw [packed,source]; simp [moveRead,zero]⟩

/-- The same rational graph as in the successful comparison, viewed by
the finite-result check. Start at slot 2 so the witness actually moves. -/
theorem compound_back_edge_keeps_its_graph_witness :
    RuntimeTermAcyclic.check cycleHeap 2 = .cycle 2 ∧
    RuntimeTermAcyclic.check (packHeap cycleKept cycleHeap) 1 = .cycle 1 := by
  have old : RuntimeTermAcyclic.check cycleHeap 2 = .cycle 2 := by cbv
  have moved := RuntimePackedAcyclic.packed_graph_check (heap := cycleHeap)
    rational_ready.fits.current rational_ready.allocated (show 2 ∈ cycleKept by decide)
  have one : rank cycleKept 2 = 1 := by decide +kernel
  exact ⟨old,by simpa only [one,old,RuntimePackedAcyclic.moveVerdict] using moved⟩

#print axioms a_rational_comparison_keeps_its_visited_pair_and_finishes
#print axioms bind_then_mismatch_undoes_the_moved_write
#print axioms a_corrupt_cycle_does_not_keep_its_budget_witness
#print axioms compound_back_edge_keeps_its_graph_witness

end Mettapedia.Logic.LP.RuntimeUnifierPackedStepControls
