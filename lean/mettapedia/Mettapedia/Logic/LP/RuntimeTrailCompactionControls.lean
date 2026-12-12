module

public import Mettapedia.Logic.LP.RuntimeTrailClients
public import Mettapedia.Logic.LP.RuntimeUnification
-- `cbv` checks restored heaps with `Array.all`, whose core body its module keeps private.
import all Init.Data.Array.Basic

/-!
# Nested writes, remapped trail positions, and the last cleanup client

The old position in the shortened trail need not be out of bounds.
It can quietly unwind the wrong suffix. Separately, a real source cut
can remove its last alternative without committing the query's heap.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.RuntimeTrailCompactionControls

open Mettapedia.Machines.MarkedUndoLog (boundaryMark)
open RuntimeTerm (Heap Memory TrailEntry)
open RuntimeProtectedUndo (withHistory)
open RuntimeTrailCompaction (compactIntervals checkpointAt mergeAfter restore_compacted_boundary
  remapMark remapCheckpoint later_writes_have_their_own_history_bound protects_heap_prefix_after_compaction)
open RuntimeQuery (StateCore cutStep closeMemory)
open RuntimeTrailClients (cut_then_close_with_compacted_trail)

protected abbrev sig : LPSignature.{0,0,0,0} := ⟨Nat,Nat,Unit,fun _ => 1,Unit,fun _ => 1⟩
open Mettapedia.Logic.LP.RuntimeTrailCompactionControls (sig)
protected def initial : Memory sig.scoped := ⟨#[.const 10],#[]⟩
open Mettapedia.Logic.LP.RuntimeTrailCompactionControls (initial)
protected def heap : Heap sig.scoped := #[.const 33]
open Mettapedia.Logic.LP.RuntimeTrailCompactionControls (heap)
protected def entry (value : Nat) : TrailEntry sig.scoped := ⟨0,.const value⟩
open Mettapedia.Logic.LP.RuntimeTrailCompactionControls (entry)
protected def intervals : List (List (TrailEntry sig.scoped)) :=
  [[entry 10,entry 11],[entry 12,entry 21]]
open Mettapedia.Logic.LP.RuntimeTrailCompactionControls (intervals)
protected def later : List (TrailEntry sig.scoped) := [entry 22]
open Mettapedia.Logic.LP.RuntimeTrailCompactionControls (later)
protected def raw : Memory sig.scoped := withHistory heap intervals.flatten later
open Mettapedia.Logic.LP.RuntimeTrailCompactionControls (raw)
protected def compacted : List (List (TrailEntry sig.scoped)) := compactIntervals intervals
open Mettapedia.Logic.LP.RuntimeTrailCompactionControls (compacted)
protected def swapped : Memory sig.scoped := withHistory heap compacted.flatten later
open Mettapedia.Logic.LP.RuntimeTrailCompactionControls (swapped)

theorem the_log_is_produced_by_source_writes :
    (do
      let first ← initial.write 0 (.const 11)
      let second ← first.write 0 (.const 12)
      let third ← second.write 0 (.const 21)
      let fourth ← third.write 0 (.const 22)
      fourth.write 0 (.const 33)) = .ok raw := by
  cbv

private theorem whole_history_is_live :
    ∀ e ∈ intervals.flatten ++ later, e.address < heap.size := by
  intro e logged
  simp [intervals,later] at logged
  rcases logged with rfl | rfl | rfl | rfl | rfl <;> decide

theorem both_saved_values_survive_later_writes :
    boundaryMark intervals 1 = 2 ∧ boundaryMark compacted 1 = 1 ∧
    raw.restorePreserving 0 (checkpointAt intervals 1 1) =
      .ok ⟨#[.const 12],#[entry 10,entry 11]⟩ ∧
    swapped.restorePreserving 0 (checkpointAt compacted 1 1) =
      .ok ⟨#[.const 12],#[entry 10]⟩ ∧
    swapped.restorePreserving 0 (checkpointAt compacted 0 1) = .ok initial := by
  have started : raw.restorePreserving 0 (checkpointAt intervals 1 1) =
      .ok ⟨#[.const 12],#[entry 10,entry 11]⟩ := by cbv
  have legal : ∀ e ∈ (intervals.drop 1).flatten ++ later, e.address < heap.size := by
    intro e logged
    simp [intervals,later] at logged
    rcases logged with rfl | rfl | rfl <;> decide
  have moved := restore_compacted_boundary heap intervals 1 1 0 later (by decide) legal
  change swapped.restorePreserving 0 (checkpointAt compacted 1 1) =
    (raw.restorePreserving 0 (checkpointAt intervals 1 1)).map _ at moved
  rw [started] at moved
  refine ⟨by cbv,by cbv,started,moved.trans ?_,by cbv⟩
  cbv

theorem an_in_bounds_but_stale_mark_restores_the_wrong_cell :
    (checkpointAt intervals 1 1).trailSize ≤ swapped.trail.size ∧
    swapped.restorePreserving 0 (checkpointAt intervals 1 1) =
      .ok ⟨#[.const 22],#[entry 10,entry 12]⟩ ∧
    swapped.restorePreserving 0 (checkpointAt intervals 1 1) ≠
      swapped.restorePreserving 0 (checkpointAt compacted 1 1) := by
  refine ⟨by decide +kernel,by cbv,?_⟩
  cbv
  intro impossible
  cases impossible

theorem translation_accepts_marks_but_not_interior_positions :
    remapMark ([] :: intervals) 2 = some 1 ∧ remapMark intervals 1 = none ∧
    remapCheckpoint intervals ⟨1,2⟩ = some ⟨1,1⟩ := by
  constructor
  · cbv
  · constructor <;> cbv

protected def heapBeforeLater : Heap sig.scoped := #[.const 22]
open Mettapedia.Logic.LP.RuntimeTrailCompactionControls (heapBeforeLater)
protected def trailBeforeLater : Memory sig.scoped := withHistory heapBeforeLater compacted.flatten []
open Mettapedia.Logic.LP.RuntimeTrailCompactionControls (trailBeforeLater)

theorem a_stale_mark_can_hide_a_forbidden_write :
    (withHistory heapBeforeLater intervals.flatten []).protectsHeapPrefixSince (boundaryMark intervals 1) 1 = false ∧
    trailBeforeLater.protectsHeapPrefixSince (boundaryMark compacted 1) 1 = false ∧
    trailBeforeLater.protectsHeapPrefixSince (boundaryMark intervals 1) 1 = true := by
  have blocked :
      (withHistory heapBeforeLater intervals.flatten []).protectsHeapPrefixSince (boundaryMark intervals 1) 1 = false := by
    cbv
  refine ⟨blocked,?_,by cbv⟩
  exact (protects_heap_prefix_after_compaction heapBeforeLater intervals 1 1 []).trans blocked

theorem a_checked_write_adds_history_without_allocating_a_cell :
    trailBeforeLater.heap.size = swapped.heap.size ∧
    trailBeforeLater.trail.size + 1 = swapped.trail.size ∧ swapped.trail.size ≤ 3 := by
  have ran : trailBeforeLater.write 0 (.const 33) = .ok swapped := by cbv
  have writes : RuntimeTerm.Memory.WritesN 1 trailBeforeLater swapped := .tail (.refl _) ran
  have inside : ∀ e ∈ intervals.flatten, e.address < heapBeforeLater.size := by
    intro e inLog
    exact whole_history_is_live e (List.mem_append_left _ inLog)
  exact ⟨rfl,rfl,later_writes_have_their_own_history_bound heapBeforeLater intervals inside 1 1 swapped writes (by decide)⟩

protected def rollingBack (memory : Memory sig.scoped) : RuntimeUnification.Machine sig.scoped :=
  .running ⟨memory,[],[],0,.rollback .unificationFailure⟩
open Mettapedia.Logic.LP.RuntimeTrailCompactionControls (rollingBack)

/-- A raw pending rollback can have identical completed semantics and
different bounded semantics. This example makes no reachability claim
about the writes produced inside a well-formed matching activation. -/
theorem undo_record_coalescing_can_change_an_exact_unifier_budget :
    let current : Heap sig.scoped := #[.const 12]
    let first := intervals.take 1
    let original := rollingBack (withHistory current first.flatten [])
    let shortened := rollingBack (withHistory current (compactIntervals first).flatten [])
    RuntimeUnification.runSteps 2 original = rollingBack initial ∧
    RuntimeUnification.runSteps 2 shortened = .terminal (.failure initial) ∧
    RuntimeUnification.runSteps 3 original = .terminal (.failure initial) := by
  constructor
  · cbv
  · constructor <;> cbv

protected def beforeCut : StateCore sig Unit Unit :=
  { memory := raw
    control := ⟨[],0,[]⟩
    choices := [.branch ⟨checkpointAt intervals 1 1,⟨[],0,[]⟩⟩]
    queryCheckpoint := initial.checkpoint
    queryVarMap := []
    nextScope := 0
    phase := .dispatch }
open Mettapedia.Logic.LP.RuntimeTrailCompactionControls (beforeCut)

protected def afterCut : StateCore sig Unit Unit := {beforeCut with choices := []}
open Mettapedia.Logic.LP.RuntimeTrailCompactionControls (afterCut)
protected def merged : List (List (TrailEntry sig.scoped)) := compactIntervals (mergeAfter intervals 0)
open Mettapedia.Logic.LP.RuntimeTrailCompactionControls (merged)
protected def maintained : StateCore sig Unit Unit :=
  { afterCut with
    memory := withHistory heap merged.flatten later
    queryCheckpoint := checkpointAt merged 0 1 }
open Mettapedia.Logic.LP.RuntimeTrailCompactionControls (maintained)

theorem cut_with_no_remaining_alternative_still_owes_query_cleanup :
    cutStep beforeCut [] = .next afterCut none ∧ afterCut.choices = [] ∧
    closeMemory maintained = .ok initial ∧
    closeMemory {afterCut with memory := ⟨raw.heap,#[]⟩} ≠ .ok initial := by
  have exactCleanup : closeMemory afterCut = .ok initial := by cbv
  obtain ⟨committed, _, closes⟩ := cut_then_close_with_compacted_trail beforeCut []
    heap intervals 0 0 1 later rfl rfl (by decide) (by decide) (by decide) (by decide) whole_history_is_live
  change cutStep beforeCut [] = .next afterCut none at committed
  change closeMemory maintained =
    (closeMemory afterCut).map (fun recovered => {recovered with trail := (merged.take 0).flatten.toArray}) at closes
  rw [exactCleanup] at closes
  refine ⟨committed,rfl,closes.trans rfl,?_⟩
  cbv
  intro dropsUndo
  cases dropsUndo

#print axioms the_log_is_produced_by_source_writes
#print axioms both_saved_values_survive_later_writes
#print axioms an_in_bounds_but_stale_mark_restores_the_wrong_cell
#print axioms translation_accepts_marks_but_not_interior_positions
#print axioms a_stale_mark_can_hide_a_forbidden_write
#print axioms a_checked_write_adds_history_without_allocating_a_cell
#print axioms undo_record_coalescing_can_change_an_exact_unifier_budget
#print axioms cut_with_no_remaining_alternative_still_owes_query_cleanup

end Mettapedia.Logic.LP.RuntimeTrailCompactionControls
