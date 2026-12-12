module

public import Mettapedia.Machines.CellHeapTrail
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Packing addresses and marks in the same age order

The new address of a retained cell is the number of retained cells before
it. The same map relocates each boundary, including boundaries that are not
addresses of any retained cell. A mark can move or merge with another mark;
what matters is which live cells fall on either side.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CellHeapPacking

open OrderedCellHeap CellHeapTrail

universe u
variable {Term : Type u}

def rank (retained : Finset Nat) (boundary : Nat) : Nat :=
  (retained.filter (· < boundary)).card

private theorem prefix_subset (retained : Finset Nat) {lower higher : Nat} (order : lower ≤ higher) :
    retained.filter (· < lower) ⊆ retained.filter (· < higher) := by
  intro slot member
  obtain ⟨kept, before⟩ := Finset.mem_filter.mp member
  exact Finset.mem_filter.mpr ⟨kept, Nat.lt_of_lt_of_le before order⟩

theorem rank_mono (retained : Finset Nat) {lower higher : Nat} (order : lower ≤ higher) :
    rank retained lower ≤ rank retained higher :=
  Finset.card_le_card (prefix_subset retained order)

theorem retained_rank_lt_of_lt {retained : Finset Nat} {slot boundary : Nat}
    (kept : slot ∈ retained) (before : slot < boundary) : rank retained slot < rank retained boundary := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨prefix_subset _ (Nat.le_of_lt before), ?_⟩
  intro collapsed
  have present : slot ∈ retained.filter (· < boundary) := Finset.mem_filter.mpr ⟨kept, before⟩
  rw [← collapsed] at present
  exact Nat.lt_irrefl _ (Finset.mem_filter.mp present).2

/-- Correctness of both the conditional-trail test and the cutoff used when
compacting a cut's undo log. A mark need not itself be retained. -/
theorem below_mark_iff {retained : Finset Nat} {slot boundary : Nat}
    (kept : slot ∈ retained) : rank retained slot < rank retained boundary ↔ slot < boundary := by
  refine ⟨?_, retained_rank_lt_of_lt kept⟩
  intro ranked
  apply Nat.lt_of_not_ge
  exact fun notBefore => (Nat.not_lt_of_ge (rank_mono retained notBefore)) ranked

theorem ranks_injective_on_retained {retained : Finset Nat} {first second : Nat}
    (one : first ∈ retained) (two : second ∈ retained)
    (same : rank retained first = rank retained second) : first = second := by
  rcases Nat.lt_trichotomy first second with before | equality | after
  · exact False.elim ((Nat.ne_of_lt (retained_rank_lt_of_lt one before)) same)
  · exact equality
  · exact False.elim ((Nat.ne_of_lt (retained_rank_lt_of_lt two after)) same.symm)

def relocateCell (renameTerm : (Nat → Nat) → Term → Term) (move : Nat → Nat) : Cell Term → Cell Term
  | .free => .free
  | .alias target => .alias (move target)
  | .value term => .value (renameTerm move term)

def relocateEntry (retained : Finset Nat) (renameTerm : (Nat → Nat) → Term → Term)
    (saved : Nat × Cell Term) : Nat × Cell Term :=
  (rank retained saved.1, relocateCell renameTerm (rank retained) saved.2)

/-- Relocation commutes with the actual trail filter for any live undo log.
Relocating the complete payload is separate from testing the restore slot. -/
theorem relocate_undo_filter (retained : Finset Nat) (renameTerm : (Nat → Nat) → Term → Term)
    (history : Undo Term) (mark : Nat) (live : ∀ saved ∈ history, saved.1 ∈ retained) :
    (MarkedUndoLog.retainLive (fun slot => decide (slot < mark)) history).map (relocateEntry retained renameTerm) =
      MarkedUndoLog.retainLive (fun slot => decide (slot < rank retained mark))
        (history.map (relocateEntry retained renameTerm)) := by
  induction history with
  | nil => rfl
  | cons entry remaining ih =>
    have head := below_mark_iff (boundary := mark) (live entry List.mem_cons_self)
    have tail := ih (fun saved present => live saved (List.mem_cons_of_mem _ present))
    by_cases before : entry.1 < mark
    · have after := head.mpr before
      simp [MarkedUndoLog.retainLive, relocateEntry, before, after] at tail ⊢
      exact tail
    · have after : ¬rank retained entry.1 < rank retained mark := fun ranked => before (head.mp ranked)
      simp [MarkedUndoLog.retainLive, relocateEntry, before, after] at tail ⊢
      exact tail

def originalAddress (retained : Finset Nat) : Fin retained.card ↪o Nat :=
  retained.orderEmbOfFin rfl

theorem original_kept (retained : Finset Nat) (address : Fin retained.card) :
    originalAddress retained address ∈ retained :=
  Finset.orderEmbOfFin_mem retained rfl address

theorem original_address_exists {retained : Finset Nat} {slot : Nat} (kept : slot ∈ retained) :
    ∃ address, originalAddress retained address = slot := by
  let order := retained.orderIsoOfFin (k := retained.card) rfl
  refine ⟨order.symm ⟨slot, kept⟩, ?_⟩
  change (order (order.symm ⟨slot, kept⟩)).1 = slot
  rw [order.apply_symm_apply]

/-- The inverse obtained by sorting really is inverse to the rank used on
references and choice marks. No separate forwarding map can disagree. -/
theorem rank_original_address (retained : Finset Nat) (address : Fin retained.card) :
    rank retained (originalAddress retained address) = address.val := by
  have exactImage : (Finset.Iio address).map (originalAddress retained).toEmbedding =
      retained.filter (· < originalAddress retained address) := by
    ext slot
    simp only [Finset.mem_map, Finset.mem_Iio, Finset.mem_filter]
    constructor
    · rintro ⟨i, before, rfl⟩
      exact ⟨original_kept retained i, (originalAddress retained).strictMono before⟩
    · rintro ⟨kept, before⟩
      obtain ⟨i, found⟩ := original_address_exists kept
      subst slot
      exact ⟨i, (originalAddress retained).lt_iff_lt.mp before, rfl⟩
  rw [rank, ← exactImage, Finset.card_map, Fin.card_Iio]

/-- A dense image of the retained heap. Every allocated target slot is
filled from exactly one retained source slot, in the source age order. -/
def pack (retained : Finset Nat) (renameTerm : (Nat → Nat) → Term → Term) (heap : Heap Term) : Heap Term :=
  ⟨retained.card, fun dense =>
    if live : dense < retained.card then
      relocateCell renameTerm (rank retained) (heap.cells (originalAddress retained ⟨dense, live⟩))
    else .free⟩

theorem pack_read {retained : Finset Nat} (renameTerm : (Nat → Nat) → Term → Term)
    {heap : Heap Term} {slot : Nat} {cell : Cell Term} (kept : slot ∈ retained)
    (stored : heap.read slot = some cell) :
    (pack retained renameTerm heap).read (rank retained slot) =
      some (relocateCell renameTerm (rank retained) cell) := by
  obtain ⟨address, located⟩ := original_address_exists kept
  have atRank : rank retained slot = address.val := by rw [← located, rank_original_address]
  have prior : heap.cells slot = cell := by simpa [Heap.read, heap.read_bound stored] using stored
  rw [atRank]
  simp [pack, Heap.read, address.isLt, located, prior]

/-- The retained set is closed under live cell-to-cell alias edges. Closure
under a term's children is a separate graph obligation. -/
def AliasClosed (retained : Finset Nat) (heap : Heap Term) : Prop :=
  ∀ source target, source ∈ retained → Edge heap source target → target ∈ retained

theorem kept_representative {retained : Finset Nat} {heap : Heap Term}
    (closed : AliasClosed retained heap) {slot root : Nat} (path : Resolves heap slot root)
    (kept : slot ∈ retained) : root ∈ retained := by
  induction path with
  | free _ => exact kept
  | term _ => exact kept
  | follow edge _ ih => exact ih (closed _ _ kept edge)

theorem pack_resolves {retained : Finset Nat} (renameTerm : (Nat → Nat) → Term → Term)
    {heap : Heap Term} (closed : AliasClosed retained heap) {slot root : Nat}
    (path : Resolves heap slot root) (kept : slot ∈ retained) :
    Resolves (pack retained renameTerm heap) (rank retained slot) (rank retained root) := by
  induction path with
  | free stored => exact .free (pack_read renameTerm kept stored)
  | term stored => exact .term (pack_read renameTerm kept stored)
  | follow edge _ ih => exact .follow (pack_read renameTerm kept edge) (ih (closed _ _ kept edge))

/-- When the original aliases are live and acyclic, all retained queries
resolve to precisely their old representatives at the relocated addresses. -/
theorem pack_resolves_iff {retained : Finset Nat} (renameTerm : (Nat → Nat) → Term → Term)
    {heap : Heap Term} (closed : AliasClosed retained heap) (live : LinksLive heap)
    (acyclic : Acyclic heap) {slot root : Nat} (used : slot < heap.top)
    (kept : slot ∈ retained) (targetKept : root ∈ retained) :
    Resolves (pack retained renameTerm heap) (rank retained slot) (rank retained root) ↔
      Resolves heap slot root := by
  refine ⟨fun after => ?_, fun before => pack_resolves renameTerm closed before kept⟩
  obtain ⟨_, before⟩ := resolves_of_acyclic live acyclic slot used
  have same := (pack_resolves renameTerm closed before kept).unique after
  have original := ranks_injective_on_retained (kept_representative closed before kept) targetKept same
  exact original ▸ before

private theorem rollback_image_at {retained : Finset Nat} (renameTerm : (Nat → Nat) → Term → Term)
    (history : Undo Term) (left right : Nat → Cell Term) {slot : Nat} (kept : slot ∈ retained)
    (liveUndo : ∀ entry ∈ history, entry.1 ∈ retained)
    (image : right (rank retained slot) = relocateCell renameTerm (rank retained) (left slot)) :
    MarkedUndoLog.rollback (history.map (relocateEntry retained renameTerm)) right (rank retained slot) =
      relocateCell renameTerm (rank retained) (MarkedUndoLog.rollback history left slot) := by
  induction history with
  | nil => exact image
  | cons entry tail ih =>
    by_cases hit : slot = entry.1
    · simp [MarkedUndoLog.rollback, MarkedUndoLog.restore, relocateEntry, hit]
    · have noHit : rank retained slot ≠ rank retained entry.1 := fun moved =>
        hit (ranks_injective_on_retained kept (liveUndo entry List.mem_cons_self) moved)
      simpa [MarkedUndoLog.rollback, MarkedUndoLog.restore, relocateEntry, hit, noHit] using
        ih (fun saved member => liveUndo saved (List.mem_cons_of_mem _ member))

private theorem restore_before_mark (heap : Heap Term) (history : Undo Term) {mark slot : Nat}
    (markInHeap : mark ≤ heap.top) (before : slot < mark) :
    (restore heap mark history).read slot = some (MarkedUndoLog.rollback history heap.cells slot) :=
  ite_eq_left (show slot < (restore heap mark history).top by
    change slot < min mark heap.top
    simpa only [Nat.min_eq_left markInHeap] using before)

private theorem restore_after_mark (heap : Heap Term) (history : Undo Term) {mark slot : Nat}
    (notBefore : ¬slot < mark) : (restore heap mark history).read slot = none :=
  ite_eq_right fun inside => notBefore (Nat.lt_of_lt_of_le inside (Nat.min_le_left mark heap.top))

/-- Relocating the complete undo history and the allocation mark commutes
with restoring every retained cell. This includes the reclaimed suffix,
where both observations return no cell. -/
theorem restore_after_pack {retained : Finset Nat} (renameTerm : (Nat → Nat) → Term → Term)
    (heap : Heap Term) (history : Undo Term) {mark slot : Nat}
    (markInHeap : mark ≤ heap.top) (kept : slot ∈ retained)
    (liveUndo : ∀ entry ∈ history, entry.1 ∈ retained) :
    (restore (pack retained renameTerm heap) (rank retained mark)
        (history.map (relocateEntry retained renameTerm))).read (rank retained slot) =
      ((restore heap mark history).read slot).map (relocateCell renameTerm (rank retained)) := by
  have packedMark : rank retained mark ≤ (pack retained renameTerm heap).top :=
    Finset.card_le_card (Finset.filter_subset _ _)
  by_cases before : slot < mark
  · have beforePacked := (below_mark_iff kept).mpr before
    rw [restore_before_mark _ _ packedMark beforePacked, restore_before_mark _ _ markInHeap before]
    apply congrArg some
    apply rollback_image_at renameTerm history heap.cells (pack retained renameTerm heap).cells kept liveUndo
    have current : heap.read slot = some (heap.cells slot) := ite_eq_left (Nat.lt_of_lt_of_le before markInHeap)
    have relocated := pack_read renameTerm kept current
    have packedBound := (pack retained renameTerm heap).read_bound relocated
    simpa [Heap.read, packedBound] using relocated
  · have afterPacked : ¬rank retained slot < rank retained mark := fun new => before ((below_mark_iff kept).mp new)
    rw [restore_after_mark _ _ afterPacked, restore_after_mark _ _ before]
    rfl

def relocateChoice (retained : Finset Nat) (renameTerm : (Nat → Nat) → Term → Term)
    (choice : ChoicePoint Term) : ChoicePoint Term :=
  ⟨rank retained choice.heapMark, choice.undo.map (relocateEntry retained renameTerm)⟩

def packMachine (retained : Finset Nat) (renameTerm : (Nat → Nat) → Term → Term)
    (machine : Machine Term) : Machine Term :=
  ⟨pack retained renameTerm machine.heap, machine.choices.map (relocateChoice retained renameTerm)⟩

theorem trail_relocated (retained : Finset Nat) (renameTerm : (Nat → Nat) → Term → Term)
    (choices : List (ChoicePoint Term)) :
    trail (choices.map (relocateChoice retained renameTerm)) =
      (trail choices).map (relocateEntry retained renameTerm) := by
  induction choices with
  | nil => rfl
  | cons choice older ih =>
    simp only [List.map_cons, trail_cons, ih, List.map_append, relocateChoice]

/-- At every choice selected for backtracking, the same saved payload is
observed at the relocated address. No model of a native storage layout is
required to transport the whole chronological trail. -/
theorem backtrack_after_pack {retained : Finset Nat} (renameTerm : (Nat → Nat) → Term → Term)
    (machine : Machine Term) {choice : ChoicePoint Term} {depth slot : Nat}
    (selected : machine.choices[depth]? = some choice) (markInHeap : choice.heapMark ≤ machine.heap.top)
    (kept : slot ∈ retained) (liveUndo : ∀ entry ∈ trail (machine.choices.take (depth + 1)), entry.1 ∈ retained) :
    ((packMachine retained renameTerm machine).backtrackTo depth).map (fun next => next.heap.read (rank retained slot)) =
      (machine.backtrackTo depth).map (fun next => (next.heap.read slot).map (relocateCell renameTerm (rank retained))) := by
  simp only [Machine.backtrackTo, packMachine, List.getElem?_map, selected, Option.map_some,
    ← List.map_take, trail_relocated, relocateChoice, Option.some.injEq]
  exact restore_after_pack renameTerm machine.heap (trail (machine.choices.take (depth + 1))) markInHeap kept liveUndo

namespace Examples

def retained : Finset Nat := {0, 2, 4}

theorem a_gap_in_the_heap_is_removed_from_the_mark :
    rank retained 3 = 2 ∧ rank retained 2 = 1 ∧ rank retained 4 = 2 := by
  decide +kernel

theorem keeping_the_old_numeric_mark_misclassifies_a_retained_cell :
    ¬4 < 3 ∧ rank retained 4 < 3 ∧ ¬rank retained 4 < rank retained 3 := by
  decide +kernel

theorem packing_keeps_a_reference_across_a_gap :
    let heap : Heap Nat := Heap.empty.allocate.allocate.allocate |>.write 2 (.alias 0)
    let packed := pack {0, 2} (fun _ value => value) heap
    packed.top = 2 ∧ packed.read 1 = some (.alias 0) ∧ derefFuel packed 2 1 = some 0 := by
  dsimp only
  let heap : Heap Nat := Heap.empty.allocate.allocate.allocate |>.write 2 (.alias 0)
  let slots : Finset Nat := {0, 2}
  let packed := pack slots (fun _ value => value) heap
  change packed.top = 2 ∧ packed.read 1 = some (.alias 0) ∧ derefFuel packed 2 1 = some 0
  have top : packed.top = 2 := rfl
  have location₀ : rank slots 0 = 0 := by decide +kernel
  have location₂ : rank slots 2 = 1 := by decide +kernel
  have old₂ : heap.read 2 = some (.alias 0) := rfl
  have old₀ : heap.read 0 = some .free := rfl
  have new₀ := pack_read (retained := slots) (fun _ value => value) (by decide +kernel) old₀
  have new₂ := pack_read (retained := slots) (fun _ value => value) (by decide +kernel) old₂
  change packed.read (rank slots 0) = some .free at new₀
  change packed.read (rank slots 2) = some (.alias (rank slots 0)) at new₂
  rw [location₀] at new₀
  rw [location₀, location₂] at new₂
  exact ⟨top, new₂, by simp only [derefFuel, new₂, new₀]⟩

theorem relocated_undo_restores_a_value_below_the_new_mark :
    let start : Machine Nat := ⟨Heap.empty.allocate.allocate.allocate.write 0 (.value 4), []⟩
    let changed := start.push.allocate.write 0 (.value 9)
    let kept : Finset Nat := {0, 3}
    ((packMachine kept (fun _ value => value) changed).backtrackTo 0).map (fun next => next.heap.read 0) =
      some (some (.value 4)) := by
  dsimp only
  let start : Machine Nat := ⟨Heap.empty.allocate.allocate.allocate.write 0 (.value 4), []⟩
  let changed := start.push.allocate.write 0 (.value 9)
  let kept : Finset Nat := {0, 3}
  have index : rank kept 0 = 0 := by decide +kernel
  have retainedOld : 0 ∈ kept := by decide +kernel
  let chosen : ChoicePoint Nat := ⟨3, [(0, .value 4)]⟩
  have atChoice : changed.choices[0]? = some chosen := rfl
  have below : chosen.heapMark ≤ changed.heap.top := by decide +kernel
  have preserved : ∀ entry ∈ trail (changed.choices.take (0 + 1)), entry.1 ∈ kept := by
    intro entry saved
    change entry ∈ [(0, .value 4)] at saved
    obtain rfl := List.mem_singleton.mp saved
    exact retainedOld
  have restored := backtrack_after_pack (fun _ value => value) changed atChoice below retainedOld preserved
  rw [index] at restored
  exact restored

end Examples

#print axioms below_mark_iff
#print axioms ranks_injective_on_retained
#print axioms relocate_undo_filter
#print axioms rank_original_address
#print axioms pack_read
#print axioms pack_resolves_iff
#print axioms restore_after_pack
#print axioms backtrack_after_pack
#print axioms Examples.relocated_undo_restores_a_value_below_the_new_mark
#print axioms Examples.keeping_the_old_numeric_mark_misclassifies_a_retained_cell

end Mettapedia.Machines.CellHeapPacking
