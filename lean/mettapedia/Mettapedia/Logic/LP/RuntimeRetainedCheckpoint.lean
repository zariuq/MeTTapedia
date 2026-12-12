module

public import Mettapedia.Logic.LP.RuntimeTerm

/-!
# Restoring a logical checkpoint with a retained heap suffix

The ordinary and protected restores undo the same trail. A protected
restore can keep additional cells without changing any address of the
logical checkpoint. The prefix retains cell identity, not merely a
readback up to renaming.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.RuntimeRetainedCheckpoint

open RuntimeTerm (Memory Addr Cell)

variable {σ : LPSignature}

/-- Two snapshots agree at the saved logical heap and trail, with a
possibly longer retained heap on the right. -/
structure Extends (saved retained : Memory σ) : Prop where
  heap : retained.heap.extract 0 saved.heap.size = saved.heap
  trail : retained.trail = saved.trail

theorem Extends.size_le {saved retained : Memory σ} (extendsPrefix : Extends saved retained) :
    saved.heap.size ≤ retained.heap.size := by
  have lengths := congrArg Array.size extendsPrefix.heap
  simp only [Array.size_extract, Nat.sub_zero] at lengths
  omega

theorem Extends.cell {saved retained : Memory σ} (extendsPrefix : Extends saved retained)
    (address : Addr) (live : address < saved.heap.size) :
    retained.heap[address]? = saved.heap[address]? := by
  have same := congrArg (fun cells : RuntimeTerm.Heap σ => cells[address]?) extendsPrefix.heap
  have below : address < min saved.heap.size retained.heap.size - 0 := by
    simpa only [Nat.min_eq_left extendsPrefix.size_le, Nat.sub_zero] using live
  simpa only [Array.getElem?_extract_of_lt below, Nat.zero_add,
    Array.getElem?_eq_getElem (live.trans_le extendsPrefix.size_le)] using same

theorem Extends.trans {first middle last : Memory σ} (earlier : Extends first middle)
    (later : Extends middle last) : Extends first last := by
  constructor
  · calc
      last.heap.extract 0 first.heap.size =
          (last.heap.extract 0 middle.heap.size).extract 0 first.heap.size := by
        simp [Nat.min_eq_left earlier.size_le]
      _ = first.heap := by rw [later.heap, earlier.heap]
  · exact later.trail.trans earlier.trail

theorem allocation_layout {before after : Memory σ} {cell : Cell σ} {root : Addr}
    (accepted : before.allocate cell = .ok (root, after)) :
    root = before.heap.size ∧ after.heap = before.heap.push cell ∧ after.trail = before.trail := by
  unfold Memory.allocate at accepted
  split at accepted
  · split at accepted
    · cases accepted
      exact ⟨rfl, rfl, rfl⟩
    · split at accepted <;> cases accepted
  · cases accepted

theorem allocation_extends {before after : Memory σ} {cell : Cell σ} {root : Addr}
    (accepted : before.allocate cell = .ok (root, after)) : Extends before after := by
  obtain ⟨_, heap, trail⟩ := allocation_layout accepted
  exact ⟨by simp [heap], trail⟩

private theorem restore_view {working original : Memory σ} {mark : Memory.Checkpoint}
    (accepted : working.restore mark = .ok original) :
    ∃ unwound, working.unwindTrail mark.trailSize = .ok unwound ∧
      original.heap = unwound.heap.extract 0 mark.heapSize ∧ original.trail = unwound.trail := by
  unfold Memory.restore at accepted
  split at accepted
  · split at accepted
    · contradiction
    · rename_i unwound undone
      dsimp only at accepted
      split at accepted
      · split at accepted
        · cases accepted
          exact ⟨unwound, undone, rfl, rfl⟩
        · contradiction
      · contradiction
  · contradiction

theorem protected_restore_extends_saved_snapshot {working saved retained : Memory σ}
    {mark : Memory.Checkpoint} {floor : Nat}
    (ordinary : working.restore mark = .ok saved)
    (preserving : working.restorePreserving floor mark = .ok retained) :
    Extends saved retained := by
  have ordinaryWithZero : working.restorePreserving 0 mark = .ok saved := by simpa using ordinary
  have savedSize : saved.heap.size = mark.heapSize := by
    simpa using Memory.restorePreserving_heap_size ordinaryWithZero
  obtain ⟨savedUndo, savedSteps, savedHeap, savedTrail⟩ := restore_view ordinary
  obtain ⟨keptUndo, keptSteps, keptHeap, keptTrail⟩ := restore_view (show
    working.restore { mark with heapSize := max mark.heapSize floor } = .ok retained from preserving)
  rw [savedSteps] at keptSteps
  cases keptSteps
  constructor
  · rw [savedSize, keptHeap, savedHeap, Array.extract_extract]
    simp
  · rw [keptTrail, savedTrail]

/-- Rewind the live heap, not a saved copy of the world. Accept the result
only if it agrees with the saved logical cells and the entire saved trail. -/
def rewindSaved [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (working saved : Memory σ) (floor : Nat) : Except RuntimeTerm.MemoryError { m // Extends saved m } := do
  let retained ← working.restorePreserving floor saved.checkpoint
  if found : retained.heap.extract 0 saved.heap.size = saved.heap ∧ retained.trail = saved.trail then
    pure ⟨retained, found.1, found.2⟩
  else .error .illFormedHeap

theorem rewindSaved_characterization [DecidableEq σ.vars] [DecidableEq σ.constants]
    [DecidableEq σ.functionSymbols] (working saved : Memory σ) (floor : Nat) (retained : Memory σ) :
    (rewindSaved working saved floor).map Subtype.val = .ok retained ↔
      working.restorePreserving floor saved.checkpoint = .ok retained ∧ Extends saved retained := by
  unfold rewindSaved
  cases working.restorePreserving floor saved.checkpoint with
  | error _ => simp [Bind.bind, Except.bind, Except.map]
  | ok memory =>
      simp only [Bind.bind, Except.bind]
      by_cases agrees : memory.heap.extract 0 saved.heap.size = saved.heap ∧ memory.trail = saved.trail
      · simp only [dite_eq_left agrees, Except.map, Pure.pure, Except.pure, Except.ok.injEq]
        exact ⟨fun same => ⟨same, same ▸ (show Extends saved memory from ⟨agrees.1, agrees.2⟩)⟩, And.left⟩
      · simp only [dite_eq_right agrees, Except.map, reduceCtorEq, Except.ok.injEq, false_iff]
        rintro ⟨rfl, preserves⟩
        exact agrees ⟨preserves.heap, preserves.trail⟩

end Mettapedia.Logic.LP.RuntimeRetainedCheckpoint
