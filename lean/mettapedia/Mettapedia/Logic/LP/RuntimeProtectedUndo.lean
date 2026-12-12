module

public import Mettapedia.Logic.LP.RuntimeRetainedCheckpoint
public import Mathlib.Data.List.Basic
-- Array.all needed for kernel reduction
import all Init.Data.Array.Basic

/-!
# Conditional undo at a protected source frontier

For a known retry, the relevant cutoff is the prefix that will actually
survive it. Writes to cells outside that prefix can be omitted from
the current interval. This is not a write-time license to omit entries
when a later persistent action can enlarge the surviving prefix.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.RuntimeProtectedUndo

open RuntimeTerm (Heap Memory TrailEntry MemoryError)

variable {σ : LPSignature}

def retainedUndo (top : Nat) (recent : List (TrailEntry σ)) : List (TrailEntry σ) :=
  recent.filter fun entry => decide (entry.address < top)

def withHistory (heap : Heap σ) (older recent : List (TrailEntry σ)) : Memory σ :=
  ⟨heap,(older ++ recent).toArray⟩

protected def clip (top : Nat) (memory : Memory σ) : Memory σ :=
  ⟨memory.heap.extract 0 top,memory.trail⟩
open Mettapedia.Logic.LP.RuntimeProtectedUndo (clip)

theorem unwind_last_entry (heap : Heap σ) (older recent : List (TrailEntry σ)) (entry : TrailEntry σ)
    (live : entry.address < heap.size) :
    Memory.unwindLoop (recent ++ [entry]).length (withHistory heap older (recent ++ [entry])) =
      Memory.unwindLoop recent.length (withHistory (heap.set entry.address entry.previous live) older recent) := by
  have appended : (withHistory heap older (recent ++ [entry])).trail =
      (withHistory heap older recent).trail.push entry := by
    simp [withHistory,List.append_assoc]
  simp only [List.length_append,List.length_singleton,Memory.unwindLoop,appended,Array.back?_push,Array.pop_push]
  exact dite_eq_left live

private theorem clip_update (heap : Heap σ) (top : Nat) (entry : TrailEntry σ)
    (inside : top ≤ heap.size) (live : entry.address < heap.size) :
    (heap.set entry.address entry.previous live).extract 0 top =
      (heap.extract 0 top).setIfInBounds entry.address entry.previous := by
  have width : (heap.extract 0 top).size = top := by simp [min_eq_left inside]
  rw [Array.extract_set live]
  simp [min_eq_left inside,Array.setIfInBounds,width]

private theorem retained_append (top : Nat) (recent : List (TrailEntry σ)) (entry : TrailEntry σ) :
    retainedUndo top (recent ++ [entry]) =
      retainedUndo top recent ++ (if entry.address < top then [entry] else []) := by
  by_cases live : entry.address < top <;> simp [retainedUndo,live]

/-- The actual reverse undo loop has the same clipped result after
filtering an interval by its known surviving prefix. Older intervals
and every retained payload stay in their original order. -/
theorem clipped_unwind_with_retained_undo (top : Nat) (older recent : List (TrailEntry σ))
    (left right : Heap σ) (inside : top ≤ left.size) (size : left.size = right.size)
    (same : left.extract 0 top = right.extract 0 top)
    (legal : ∀ entry ∈ recent, entry.address < left.size) :
    (Memory.unwindLoop recent.length (withHistory left older recent)).map (clip top) =
      (Memory.unwindLoop (retainedUndo top recent).length
        (withHistory right older (retainedUndo top recent))).map (clip top) := by
  induction recent using List.reverseRecOn generalizing left right with
  | nil =>
    simp only [List.length_nil,Memory.unwindLoop,withHistory,retainedUndo,List.filter_nil,List.append_nil,
      Except.map,clip,same]
  | append_singleton recent entry ih =>
    have live : entry.address < left.size := legal entry (List.mem_append_right _ List.mem_cons_self)
    have prior : ∀ e ∈ recent, e.address < left.size :=
      fun e logged => legal e (List.mem_append_left _ logged)
    have rightInside : top ≤ right.size := size ▸ inside
    rw [unwind_last_entry left older recent entry live,retained_append]
    by_cases reachable : entry.address < top
    · rw [ite_eq_left reachable,unwind_last_entry right older (retainedUndo top recent) entry (size ▸ live)]
      apply ih
      · simpa only [Array.size_set] using inside
      · simpa only [Array.size_set] using size
      · rw [clip_update left top entry inside live,clip_update right top entry rightInside (size ▸ live),same]
      · intro e logged
        simpa only [Array.size_set] using prior e logged
    · rw [ite_eq_right reachable,List.append_nil]
      apply ih
      · simpa only [Array.size_set] using inside
      · simpa only [Array.size_set] using size
      · rw [Array.extract_set live]
        simpa only [Nat.not_lt_zero,dite_false,min_eq_left inside,dite_eq_right reachable] using same
      · intro e logged
        simpa only [Array.size_set] using prior e logged

private def checkResult (memory : Memory σ) : Except MemoryError (Memory σ) :=
  if memory.heap.checkWellFormed then
    if memory.heap.checkWellShaped then .ok memory else .error .illFormedHeap
  else .error .illFormedHeap

private theorem protected_restore_clip (heap : Heap σ) (older recent : List (TrailEntry σ)) (mark floor : Nat)
    (inside : max mark floor ≤ heap.size) :
    (withHistory heap older recent).restorePreserving floor ⟨mark,older.length⟩ =
      ((Memory.unwindLoop recent.length (withHistory heap older recent)).map
        (clip (max mark floor))).bind checkResult := by
  unfold Memory.restorePreserving Memory.restore Memory.unwindTrail
  simp [withHistory,inside]
  cases Memory.unwindLoop recent.length (⟨heap,(older ++ recent).toArray⟩ : Memory σ) <;> rfl

/-- Keep every record below the known effective cutoff of this retry.
The executable source consistency checks see the same resulting
memory, not just the same top. -/
theorem protected_restore_filters_above_the_effective_cutoff
    (heap : Heap σ) (older recent : List (TrailEntry σ)) (mark floor : Nat)
    (inside : max mark floor ≤ heap.size) (legal : ∀ entry ∈ recent, entry.address < heap.size) :
    (withHistory heap older recent).restorePreserving floor ⟨mark,older.length⟩ =
      (withHistory heap older (retainedUndo (max mark floor) recent)).restorePreserving floor
        ⟨mark,older.length⟩ := by
  rw [protected_restore_clip heap older recent mark floor inside,
    protected_restore_clip heap older (retainedUndo (max mark floor) recent) mark floor inside]
  rw [clipped_unwind_with_retained_undo (max mark floor) older recent heap heap inside rfl rfl legal]

theorem retained_undo_under_a_ceiling (recent : List (TrailEntry σ)) {needed ceiling : Nat}
    (safe : needed ≤ ceiling) :
    retainedUndo needed (retainedUndo ceiling recent) = retainedUndo needed recent := by
  unfold retainedUndo
  rw [List.filter_filter]
  apply List.filter_congr
  intro entry _
  by_cases relevant : entry.address < needed
  · simp [relevant,relevant.trans_le safe]
  · simp [relevant]

/-- A recording policy may discard writes at or above a fixed upper bound on
all supported future retry cutoffs. A lower bound on the present floor
would not justify the same filtering. -/
theorem protected_restore_respects_a_recorded_ceiling
    (heap : Heap σ) (older recent : List (TrailEntry σ)) (mark floor ceiling : Nat)
    (inside : max mark floor ≤ heap.size) (safe : max mark floor ≤ ceiling)
    (legal : ∀ entry ∈ recent, entry.address < heap.size) :
    (withHistory heap older recent).restorePreserving floor ⟨mark,older.length⟩ =
      (withHistory heap older (retainedUndo ceiling recent)).restorePreserving floor ⟨mark,older.length⟩ := by
  have all := protected_restore_filters_above_the_effective_cutoff heap older recent mark floor inside legal
  have recorded := protected_restore_filters_above_the_effective_cutoff heap older (retainedUndo ceiling recent)
    mark floor inside (fun entry read => legal entry (List.mem_filter.mp read).1)
  rw [retained_undo_under_a_ceiling recent safe] at recorded
  exact all.trans recorded.symm

theorem rewind_saved_filters_the_known_suffix
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (heap : Heap σ) (saved : Memory σ) (recent : List (TrailEntry σ)) (floor : Nat)
    (inside : max saved.heap.size floor ≤ heap.size) (legal : ∀ entry ∈ recent, entry.address < heap.size) :
    RuntimeRetainedCheckpoint.rewindSaved (withHistory heap saved.trail.toList recent) saved floor =
      RuntimeRetainedCheckpoint.rewindSaved
        (withHistory heap saved.trail.toList (retainedUndo (max saved.heap.size floor) recent)) saved floor := by
  have filtered := protected_restore_filters_above_the_effective_cutoff
    heap saved.trail.toList recent saved.heap.size floor inside legal
  have mark : (⟨saved.heap.size,saved.trail.toList.length⟩ : Memory.Checkpoint) = saved.checkpoint := by
    simp [Memory.checkpoint]
  rw [mark] at filtered
  unfold RuntimeRetainedCheckpoint.rewindSaved
  rw [filtered]

protected abbrev sig : LPSignature.{0,0,0,0} := ⟨Nat,Nat,Unit,fun _ => 1,Unit,fun _ => 1⟩
open Mettapedia.Logic.LP.RuntimeProtectedUndo (sig)
protected def initial : Memory sig := ⟨#[.const 17],#[]⟩
open Mettapedia.Logic.LP.RuntimeProtectedUndo (initial)
protected def allocated : Memory sig := ⟨#[.const 17,.var 5 none,.const 19],#[]⟩
open Mettapedia.Logic.LP.RuntimeProtectedUndo (allocated)
protected def currentHeap : Heap sig := #[.const 17,.var 5 (some 2),.const 20]
open Mettapedia.Logic.LP.RuntimeProtectedUndo (currentHeap)
protected def recent : List (TrailEntry sig) := [⟨1,.var 5 none⟩,⟨2,.const 19⟩]
open Mettapedia.Logic.LP.RuntimeProtectedUndo (recent)
protected def restored : Memory sig := ⟨#[.const 17,.var 5 none],#[]⟩
open Mettapedia.Logic.LP.RuntimeProtectedUndo (restored)

theorem the_floor_regression_uses_reached_source_writes :
    (do
      let (_,one) ← initial.allocate (.var 5 none)
      let (_,two) ← one.allocate (.const 19)
      pure two) = .ok allocated ∧
    (do
      let bound ← allocated.write 1 (.var 5 (some 2))
      bound.write 2 (.const 20)) = .ok (withHistory currentHeap [] recent) := by
  constructor <;> cbv

theorem the_saved_mark_is_not_the_protected_cutoff :
    (withHistory currentHeap [] (retainedUndo 1 recent)).restorePreserving 2 initial.checkpoint =
        .error .illFormedHeap ∧
    retainedUndo 2 recent = [⟨1,.var 5 none⟩] ∧
    (withHistory currentHeap [] (retainedUndo (max 1 2) recent)).restorePreserving 2 initial.checkpoint =
        .ok restored := by
  refine ⟨by cbv,by cbv,?_⟩
  have preserves := protected_restore_filters_above_the_effective_cutoff currentHeap [] recent 1 2
    (by decide) (by
      intro entry member
      simp [recent] at member
      rcases member with rfl | rfl <;> decide)
  change (withHistory currentHeap [] recent).restorePreserving 2 initial.checkpoint =
    (withHistory currentHeap [] (retainedUndo (max 1 2) recent)).restorePreserving 2 initial.checkpoint at preserves
  rw [← preserves]
  cbv

theorem a_filter_for_the_earlier_floor_cannot_be_reused_after_growth :
    (withHistory currentHeap [] recent).restorePreserving 1 initial.checkpoint =
      (withHistory currentHeap [] (retainedUndo 1 recent)).restorePreserving 1 initial.checkpoint ∧
    (withHistory currentHeap [] recent).restorePreserving 2 initial.checkpoint ≠
      (withHistory currentHeap [] (retainedUndo 1 recent)).restorePreserving 2 initial.checkpoint := by
  constructor
  · cbv
  · cbv
    intro impossible
    cases impossible

#print axioms clipped_unwind_with_retained_undo
#print axioms protected_restore_filters_above_the_effective_cutoff
#print axioms retained_undo_under_a_ceiling
#print axioms protected_restore_respects_a_recorded_ceiling
#print axioms rewind_saved_filters_the_known_suffix
#print axioms the_floor_regression_uses_reached_source_writes
#print axioms the_saved_mark_is_not_the_protected_cutoff
#print axioms a_filter_for_the_earlier_floor_cannot_be_reused_after_growth

end Mettapedia.Logic.LP.RuntimeProtectedUndo
