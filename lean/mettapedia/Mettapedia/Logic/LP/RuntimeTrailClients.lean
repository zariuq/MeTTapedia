module

public import Mettapedia.Logic.LP.RuntimeQuery
public import Mettapedia.Logic.LP.RuntimeTrailCompaction

/-!
# Source choice and query checkpoints after trail maintenance

The source cut prunes alternatives but leaves the query cleanup
checkpoint alive. Undo compaction has no additional source step or
observation. A subsequent retry or cleanup reads the remapped mark.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.RuntimeTrailClients

open RuntimeTerm (Heap Memory TrailEntry)
open RuntimeProtectedUndo (withHistory)
open RuntimeTrailCompaction (checkpointAt compactIntervals mergeAfter restore_compacted_boundary
  restore_after_merging_and_compacting remapCheckpoint remap_checkpoint_at_boundary remap_checkpoint_after_merge)
open RuntimeQuery (StateCore ChoicePointCore BranchChoiceCore cutStep closeMemory resumeBranchStep
  retainBottom retainBottom_length_of_le)

universe u v
variable {σ : LPSignature} {Instruction : Type u} {SourceClause : Type v}

theorem cut_keeps_its_cleanup_checkpoint (state : StateCore σ Instruction SourceClause)
    (rest : List Instruction) (depth : state.control.cutDepth ≤ state.choices.length) :
    ∃ reached, cutStep state rest = .next reached none ∧
      reached.choices.length = state.control.cutDepth ∧
      reached.memory = state.memory ∧ reached.queryCheckpoint = state.queryCheckpoint ∧
      closeMemory reached = closeMemory state := by
  let reached := { state with
    control := {state.control with current := rest}
    choices := retainBottom state.control.cutDepth state.choices }
  refine ⟨reached, ?_, retainBottom_length_of_le depth,rfl,rfl,rfl⟩
  simp only [cutStep, dite_eq_left depth, reached]

/-- The source cut emits no observation and changes no cells. If
maintenance collapses just the bypassed suffix intervals and remaps
the query mark, its real cleanup still restores the same cells. -/
theorem cut_then_close_with_compacted_trail
    (state : StateCore σ Instruction SourceClause) (rest : List Instruction)
    (heap : Heap σ.scoped) (intervals : List (List (TrailEntry σ.scoped)))
    (survivor boundary height : Nat) (later : List (TrailEntry σ.scoped))
    (represented : state.memory = withHistory heap intervals.flatten later)
    (query : state.queryCheckpoint = checkpointAt intervals boundary height)
    (depth : state.control.cutDepth ≤ state.choices.length)
    (live : boundary ≤ survivor) (within : survivor ≤ intervals.length)
    (inside : max height state.persistentHeapFloor ≤ heap.size)
    (legal : ∀ entry ∈ intervals.flatten ++ later, entry.address < heap.size) :
    let reached := { state with
      control := {state.control with current := rest}
      choices := retainBottom state.control.cutDepth state.choices }
    let compacted := compactIntervals (mergeAfter intervals survivor)
    let maintained := { reached with
      memory := withHistory heap compacted.flatten later
      queryCheckpoint := checkpointAt compacted boundary height }
    cutStep state rest = .next reached none ∧
    remapCheckpoint (mergeAfter intervals survivor) reached.queryCheckpoint = some maintained.queryCheckpoint ∧
    closeMemory maintained = (closeMemory reached).map
      (fun recovered => {recovered with trail := (compacted.take boundary).flatten.toArray}) := by
  refine ⟨?_,?_,?_⟩
  · simp only [cutStep, dite_eq_left depth]
  · simpa only [query] using remap_checkpoint_after_merge intervals height live within
  · simpa only [closeMemory,represented,query] using
      restore_after_merging_and_compacting heap intervals survivor boundary height
        state.persistentHeapFloor later live within inside legal

/-- The successful source branch retry reinstalls the same continuation
and report-free dispatch after undoing to the remapped boundary. Any
other saved clients, including query cleanup, retain their own marks. -/
theorem resume_branch_with_compacted_trail
    (state : StateCore σ Instruction SourceClause) (alternative : BranchChoiceCore σ Instruction)
    (older movedOlder : List (ChoicePointCore σ Instruction SourceClause))
    (heap : Heap σ.scoped) (intervals : List (List (TrailEntry σ.scoped)))
    (boundary height queryBoundary queryHeight : Nat) (later : List (TrailEntry σ.scoped))
    (represented : state.memory = withHistory heap intervals.flatten later)
    (whereSaved : alternative.checkpoint = checkpointAt intervals boundary height)
    (whereQuery : state.queryCheckpoint = checkpointAt intervals queryBoundary queryHeight)
    (inside : max height state.persistentHeapFloor ≤ heap.size)
    (queryInside : max queryHeight state.persistentHeapFloor ≤ heap.size)
    (legal : ∀ entry ∈ (intervals.drop boundary).flatten ++ later, entry.address < heap.size)
    (queryLegal : ∀ entry ∈ (intervals.drop queryBoundary).flatten ++ later, entry.address < heap.size)
    (recovered : Memory σ.scoped)
    (restored : state.memory.restorePreserving state.persistentHeapFloor alternative.checkpoint = .ok recovered) :
    let compacted := compactIntervals intervals
    let maintained := { state with
      memory := withHistory heap compacted.flatten later
      queryCheckpoint := checkpointAt compacted queryBoundary queryHeight }
    let movedAlternative := {alternative with checkpoint := checkpointAt compacted boundary height}
    let movedMemory := {recovered with trail := (compacted.take boundary).flatten.toArray}
    resumeBranchStep state alternative older =
      .next {state with memory := recovered, control := alternative.control, choices := older, phase := .dispatch} none ∧
    resumeBranchStep maintained movedAlternative movedOlder =
      .next { maintained with
        memory := movedMemory
        control := alternative.control
        choices := movedOlder
        phase := .dispatch } none ∧
    remapCheckpoint intervals alternative.checkpoint = some movedAlternative.checkpoint ∧
    remapCheckpoint intervals state.queryCheckpoint = some maintained.queryCheckpoint ∧
    closeMemory maintained = (closeMemory state).map
      (fun closed => {closed with trail := (compacted.take queryBoundary).flatten.toArray}) := by
  have moved := restore_compacted_boundary heap intervals boundary height state.persistentHeapFloor later inside legal
  have old : (withHistory heap intervals.flatten later).restorePreserving state.persistentHeapFloor
      (checkpointAt intervals boundary height) = .ok recovered := by
    rw [represented,whereSaved] at restored
    exact restored
  rw [old] at moved
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [resumeBranchStep,restored]
  · simp only [resumeBranchStep,moved,Except.map]
  · simpa only [whereSaved] using remap_checkpoint_at_boundary intervals boundary height
  · simpa only [whereQuery] using remap_checkpoint_at_boundary intervals queryBoundary queryHeight
  · simpa only [closeMemory,represented,whereQuery] using
      restore_compacted_boundary heap intervals queryBoundary queryHeight state.persistentHeapFloor
        later queryInside queryLegal

#print axioms cut_keeps_its_cleanup_checkpoint
#print axioms cut_then_close_with_compacted_trail
#print axioms resume_branch_with_compacted_trail

end Mettapedia.Logic.LP.RuntimeTrailClients
