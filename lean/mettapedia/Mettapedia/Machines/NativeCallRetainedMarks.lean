module

public import Mettapedia.Machines.NativeCallShadowFrames

/-!
# Reusing retired backing cells for saved branch marks

The search depth, not the allocated side array, determines which marks can
be read. Retiring a native frame leaves its cell allocated but not readable.
The next entry writes that depth before exposing it. This realizes the
logical shadow stack without requiring any new field on the native frames.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.NativeCallRetainedMarks

open NativeCallShadowFrames

/-- `depth` belongs to the native cursor. A spare physical cell is not a
saved mark for a frame that has already retired. -/
def load (cells : Array (Option Key)) (depth index : Nat) : Option Key :=
  if index < depth then cells[index]?.join else none

def view (cells : Array (Option Key)) (depth : Nat) : Shadow :=
  cells.toList.take depth

/-- A new frame overwrites the first retired cell or extends the backing
array when all existing cells are live. -/
def store (cells : Array (Option Key)) (depth : Nat) (value : Option Key) : Array (Option Key) :=
  if depth = cells.size then cells.push value else cells.setIfInBounds depth value

theorem load_view (cells : Array (Option Key)) (depth index : Nat) :
    load cells depth index = lookup (view cells depth) index := by
  by_cases live : index < depth <;> simp [load,lookup,view,live]

theorem store_size (cells : Array (Option Key)) (depth : Nat) (value : Option Key)
    (backed : depth ≤ cells.size) :
    (store cells depth value).size = max cells.size (depth + 1) := by
  by_cases atEnd : depth = cells.size
  · simp [store,atEnd]
  · have spare : depth + 1 ≤ cells.size := by omega
    simp [store,atEnd,max_eq_left spare]

theorem store_view (cells : Array (Option Key)) (depth : Nat) (value : Option Key)
    (backed : depth ≤ cells.size) :
    view (store cells depth value) (depth + 1) = view cells depth ++ [value] := by
  have size : (view cells depth).length = depth := by simp [view, min_eq_left backed]
  apply List.ext_getElem?
  intro index
  change ((store cells depth value).toList.take (depth + 1))[index]? =
    (view cells depth ++ [value])[index]?
  rw [List.getElem?_take, Array.getElem?_toList]
  by_cases earlier : index < depth
  · have contained : index < (view cells depth).length := by omega
    rw [List.getElem?_append_left contained]
    rw [view,List.getElem?_take_of_lt earlier,Array.getElem?_toList]
    have inside : index < depth + 1 := by omega
    rw [ite_eq_left inside, store]
    by_cases atEnd : depth = cells.size
    · have beforeEnd : index ≠ cells.size := by omega
      rw [ite_eq_left atEnd,Array.getElem?_push,ite_eq_right beforeEnd]
    · have spareOther : depth ≠ index := by omega
      rw [ite_eq_right atEnd, Array.getElem?_setIfInBounds_ne spareOther]
  · have past : (view cells depth).length ≤ index := by omega
    rw [List.getElem?_append_right past,size]
    by_cases atDepth : index = depth
    · subst index
      by_cases atEnd : depth = cells.size
      · simp [store,atEnd]
      · have retained : depth < cells.size := by omega
        simp [store,atEnd,Array.getElem?_setIfInBounds_self_of_lt retained]
    · have outside : ¬ index < depth + 1 := by omega
      have after : 1 ≤ index - depth := by omega
      rw [ite_eq_right outside, List.getElem?_eq_none (by simpa using after)]

/-- Discovering a retired cell costs no logical restore, and a physical
overwrite at re-entry refines a save to a fresh logical frame. -/
theorem store_keeps {cells : Array (Option Key)} {depth : Nat} {marks : Marks}
    (kept : Kept (view cells depth) marks) (backed : depth ≤ cells.size)
    (key : Key) (keep : Bool) :
    Kept (view (store cells depth (if keep then some key else none)) (depth + 1))
      (marks ++ [key]) := by
  rw [store_view _ _ _ backed]
  exact save_keeps kept key keep

/-- Shrinking the native search frontier does not need to touch the array.
Every readable mark is exactly the one at the surviving logical position. -/
theorem retire_keeps {cells : Array (Option Key)} {depth : Nat} {marks : Marks}
    (kept : Kept (view cells depth) marks) (height : Nat) (retire : height ≤ depth) :
    Kept (view cells height) (marks.take height) := by
  have eq : (view cells depth).take height = view cells height := by
    simp [view,List.take_take,min_eq_left retire]
  rw [← eq]
  exact cut_keeps kept height

open NativeCallAncestry

/-- Re-entering a retired depth changes the mark for the new frame without
changing the ancestry of a previously issued loan. The checked new mark
does not authorize resuming an old loan. -/
theorem reentry_preserves_saved_loan {Origin : Type*}
    (log later : List (Link Origin)) (loan : Key) (issued : loan ≤ log.length)
    {cells : Array (Option Key)} {depth : Nat} {marks : Marks}
    (kept : Kept (view cells depth) marks) (height : Nat)
    (retire : height ≤ depth) (backed : height ≤ cells.size) (current : Key) :
    let updated := store cells height (some current)
    Kept (view updated (height + 1)) (marks.take height ++ [current]) ∧
      load updated (height + 1) height = some current ∧
      ancestry (log ++ later) loan = ancestry log loan := by
  dsimp only
  refine ⟨store_keeps (retire_keeps kept height retire) backed current true, ?_,
    old_append log later loan issued⟩
  rw [load_view,store_view _ _ _ backed,lookup]
  have size : (view cells height).length = height := by simp [view, min_eq_left backed]
  rw [List.getElem?_append_right (by simp [size]),size]
  simp

namespace Controls

def backed : Array (Option Key) := #[some 1, some 82, some 7]

/-- Blindly indexing the retained array would restore a sibling that
retired. A new sibling at the same address sees its own saved branch. -/
theorem reentry_overwrites_retired_branch :
    backed[1]? = some (some 82) ∧ load backed 1 1 = none ∧
      load (store backed 1 (some 35)) 2 1 = some 35 ∧
      load (store backed 1 (some 35)) 2 2 = none := by
  decide_cbv

theorem fresh_push_and_reuse_have_same_live_view :
    view (store #[some 1] 1 (some 35)) 2 = view (store backed 1 (some 35)) 2 := by
  decide_cbv

end Controls
end Mettapedia.Machines.NativeCallRetainedMarks
