module

public import Mettapedia.Machines.CellHeapPacking
public import Mettapedia.Machines.CellHeapReachability
public import Mettapedia.Machines.MovingCollectionHolders

/-!
# Moving a collection of logical cells

Minor collection retains the old generation and its young frontier;
major collection retains only the graph reached from semantic roots.
They share the same order-preserving placement of cells and choice marks.
Collection preserves a held answer at its relocated address. Survival
across a later reset still requires ownership outside the reset interval.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CellHeapCollection

open OrderedCellHeap CellHeapTrail CellHeapReachability CellHeapPacking RememberedSetTrace

/-- Compound term nodes have an observable label and an ordered vector of
cell references; relocation changes only the references. -/
structure TermNode (Label : Type) where
  label : Label
  children : List Nat

variable {Label : Type}

def TermNode.relocate (address : Nat → Nat) (node : TermNode Label) : TermNode Label :=
  ⟨node.label, node.children.map address⟩

inductive CellLabel (Label : Type) where
  | free
  | reference
  | compound (label : Label)

def label : Cell (TermNode Label) → CellLabel Label
  | .free => .free
  | .alias _ => .reference
  | .value term => .compound term.label

abbrev HeapGraph (Label : Type) := MovingCollectionHolders.Heap Nat (CellLabel Label)

def asGraph (heap : Heap (TermNode Label)) : HeapGraph Label :=
  fun slot => (heap.read slot).map fun cell => (label cell, references TermNode.children cell)

theorem relocated_label (address : Nat → Nat) (cell : Cell (TermNode Label)) :
    label (relocateCell TermNode.relocate address cell) = label cell := by
  cases cell <;> rfl

theorem relocated_references (address : Nat → Nat) (cell : Cell (TermNode Label)) :
    references TermNode.children (relocateCell TermNode.relocate address cell) =
      (references TermNode.children cell).map address := by
  cases cell <;> rfl

def GraphClosed (retained : Finset Nat) (heap : Heap (TermNode Label)) : Prop :=
  ∀ source target, source ∈ retained → graph TermNode.children heap source target → target ∈ retained

def ReferencesLive (heap : Heap (TermNode Label)) : Prop :=
  ∀ source target, graph TermNode.children heap source target → target < heap.top

theorem GraphClosed.aliases {retained : Finset Nat} {heap : Heap (TermNode Label)}
    (closed : GraphClosed retained heap) : AliasClosed retained heap :=
  fun source target kept edge => closed source target kept (alias_is_a_reference edge)

/-- Moving to the dense address preserves every finite unfolding of a
compound term, including child order, repeated references and labels. -/
theorem unfold_packed {retained : Finset Nat} {heap : Heap (TermNode Label)}
    (closed : GraphClosed retained heap) (allocated : ∀ slot ∈ retained, slot < heap.top)
    (depth slot : Nat) (kept : slot ∈ retained) :
    MovingCollectionHolders.unfold (asGraph (pack retained TermNode.relocate heap)) depth (rank retained slot) =
      MovingCollectionHolders.unfold (asGraph heap) depth slot := by
  induction depth generalizing slot with
  | zero => rfl
  | succ lower ih =>
    have before : heap.read slot = some (heap.cells slot) := ite_eq_left (allocated slot kept)
    have after := pack_read TermNode.relocate kept before
    simp only [MovingCollectionHolders.unfold, asGraph, before, after, Option.map_some,
      relocated_label, relocated_references, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro child followed
    exact ih child (closed slot child kept ⟨_, before, followed⟩)

inductive Mode where
  | minor
  | major

def Mode.keeps (mode : Mode) (state : Generations (TermNode Label)) (roots : Roots) : Nat → Prop :=
  match mode with
  | .minor => minorSurvivor (graph TermNode.children state.machine.heap)
      (· < state.oldLimit) (· ∈ state.remembered) (roots.all TermNode.children state.machine)
  | .major => fullSurvivor (graph TermNode.children state.machine.heap) (roots.all TermNode.children state.machine)

/-- The finite retention specification. This chooses the logical survivor
set; traversal order and work bounds are separate from correctness. -/
noncomputable def Mode.retained (mode : Mode) (state : Generations (TermNode Label)) (roots : Roots) : Finset Nat := by
  classical
  exact (Finset.range state.machine.heap.top).filter (mode.keeps state roots)

theorem Mode.retained_iff (mode : Mode) (state : Generations (TermNode Label)) (roots : Roots) (slot : Nat) :
    slot ∈ mode.retained state roots ↔ slot < state.machine.heap.top ∧ mode.keeps state roots slot := by
  classical
  simp [retained]

private theorem reach_append_edge {edge : Edges Nat} {first last target : Nat}
    (reached : Reach edge first last) (onward : edge last target) : Reach edge first target := by
  induction reached with
  | refl => exact .step onward (.refl _)
  | step step _ ih => exact .step step (ih onward)

private theorem young_append_edge {edge : Edges Nat} {old : Nat → Prop} {first last target : Nat}
    (reached : YoungReach edge old first last) (onward : edge last target) (young : ¬old target) :
    YoungReach edge old first target := by
  induction reached with
  | refl => exact .step onward young (.refl _)
  | step step intoYoung _ ih => exact .step step intoYoung (ih onward)

theorem Mode.keeps_closed (mode : Mode) (state : Generations (TermNode Label)) (roots : Roots)
    (remembered : state.valid TermNode.children) {source target : Nat}
    (kept : mode.keeps state roots source) (edge : graph TermNode.children state.machine.heap source target) :
    mode.keeps state roots target := by
  cases mode with
  | major =>
    obtain ⟨root, fromRoot, path⟩ := kept
    exact ⟨root, fromRoot, reach_append_edge path edge⟩
  | minor =>
    by_cases old : target < state.oldLimit
    · exact Or.inl old
    · rcases kept with older | ⟨root, fromRoot, path⟩
      · exact Or.inr ⟨source, Or.inr (remembered source target edge older old), .step edge old (.refl _)⟩
      · exact Or.inr ⟨root, fromRoot, young_append_edge path edge old⟩

theorem Mode.closed (mode : Mode) (state : Generations (TermNode Label)) (roots : Roots)
    (remembered : state.valid TermNode.children) (live : ReferencesLive state.machine.heap) :
    GraphClosed (mode.retained state roots) state.machine.heap := by
  intro source target kept edge
  have fromSource := (mode.retained_iff state roots source).mp kept
  exact (mode.retained_iff state roots target).mpr
    ⟨live source target edge, mode.keeps_closed state roots remembered fromSource.2 edge⟩

theorem Mode.reachable_kept (mode : Mode) (state : Generations (TermNode Label)) (roots : Roots)
    (remembered : state.valid TermNode.children) {slot : Nat} (allocated : slot < state.machine.heap.top)
    (reachable : fullSurvivor (graph TermNode.children state.machine.heap)
      (roots.all TermNode.children state.machine) slot) : slot ∈ mode.retained state roots := by
  refine (mode.retained_iff state roots slot).mpr ⟨allocated, ?_⟩
  cases mode with
  | major => exact reachable
  | minor => exact minor_keeps_reachable state TermNode.children remembered roots slot reachable

def Roots.relocate (roots : Roots) (address : Nat → Nat) : Roots :=
  ⟨roots.goals.map address, roots.alternatives.map address, roots.held.map address⟩

structure Collection (Label : Type) where
  retained : Finset Nat
  state : Generations (TermNode Label)
  roots : Roots

/-- Publish a packed heap and relocated observer roots together. The
survivors are promoted; the next allocation begins a new young region. -/
noncomputable def collect (mode : Mode) (state : Generations (TermNode Label)) (roots : Roots) : Collection Label :=
  let retained := mode.retained state roots
  ⟨retained, ⟨packMachine retained TermNode.relocate state.machine, retained.card, ∅⟩,
    Roots.relocate roots (rank retained)⟩

theorem collect_frontier (mode : Mode) (state : Generations (TermNode Label)) (roots : Roots) :
    (collect mode state roots).state.machine.heap.top = (mode.retained state roots).card := rfl

/-- Every reference in the packed heap still points to an allocated cell.
This covers compound references as well as variable links. -/
theorem collect_references_live (mode : Mode) (state : Generations (TermNode Label)) (roots : Roots)
    (barrier : state.valid TermNode.children) (live : ReferencesLive state.machine.heap) :
    ReferencesLive (collect mode state roots).state.machine.heap := by
  let retained := mode.retained state roots
  have closed := mode.closed state roots barrier live
  intro source target ⟨payload, stored, referenced⟩
  change (pack retained TermNode.relocate state.machine.heap).read source = some payload at stored
  let index : Fin retained.card := ⟨source, Heap.read_bound stored⟩
  let original := originalAddress retained index
  have kept : original ∈ retained := original_kept retained index
  have before : state.machine.heap.read original = some (state.machine.heap.cells original) :=
    ite_eq_left ((mode.retained_iff state roots original).mp kept).1
  have moved := pack_read TermNode.relocate kept before
  rw [show rank retained original = source from rank_original_address retained index] at moved
  have same := Option.some.inj (stored.symm.trans moved)
  rw [same, relocated_references] at referenced
  obtain ⟨child, edge, pointsTo⟩ := List.mem_map.mp referenced
  have childKept := closed original child kept ⟨_, before, edge⟩
  obtain ⟨dense, found⟩ := original_address_exists childKept
  change target < retained.card
  rw [← pointsTo, ← found, rank_original_address]
  exact dense.isLt

theorem collect_keeps_held_views (mode : Mode) (state : Generations (TermNode Label)) (roots : Roots)
    (remembered : state.valid TermNode.children) (live : ReferencesLive state.machine.heap)
    (rootLive : ∀ slot, roots.all TermNode.children state.machine slot → slot < state.machine.heap.top)
    (depth : Nat) :
    let next := collect mode state roots
    next.roots.held.map (MovingCollectionHolders.unfold (asGraph next.state.machine.heap) depth) =
      roots.held.map (MovingCollectionHolders.unfold (asGraph state.machine.heap) depth) := by
  simp only [collect, Roots.relocate, packMachine, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro slot held
  have root : roots.all TermNode.children state.machine slot := Or.inl (by simp [Roots.current, held])
  have belongs := mode.reachable_kept state roots remembered (rootLive slot root) ⟨slot, root, .refl _⟩
  exact unfold_packed (mode.closed state roots remembered live)
    (fun n member => ((mode.retained_iff state roots n).mp member).1) depth slot belongs

theorem collect_keeps_undo_slots (mode : Mode) (state : Generations (TermNode Label)) (roots : Roots)
    (remembered : state.valid TermNode.children)
    (rootLive : ∀ slot, roots.all TermNode.children state.machine slot → slot < state.machine.heap.top)
    (entry : Nat × Cell (TermNode Label)) (saved : entry ∈ trail state.machine.choices) :
    entry.1 ∈ (collect mode state roots).retained := by
  have root := saved_slot_is_a_root roots TermNode.children state.machine saved
  exact mode.reachable_kept state roots remembered (rootLive entry.1 root) ⟨entry.1, root, .refl _⟩

/-- A minor or major collection can be inserted before an existing
choice's rollback, with exactly the same restored contents on retained
cells and relocated references. -/
theorem collect_backtrack (mode : Mode) (state : Generations (TermNode Label)) (roots : Roots)
    (remembered : state.valid TermNode.children)
    (rootLive : ∀ slot, roots.all TermNode.children state.machine slot → slot < state.machine.heap.top)
    {choice : ChoicePoint (TermNode Label)} {depth slot : Nat}
    (selected : state.machine.choices[depth]? = some choice)
    (markInHeap : choice.heapMark ≤ state.machine.heap.top) (kept : slot ∈ mode.retained state roots) :
    let next := collect mode state roots
    let address := rank next.retained
    (next.state.machine.backtrackTo depth).map (fun restored => restored.heap.read (address slot)) =
      (state.machine.backtrackTo depth).map (fun restored =>
        (restored.heap.read slot).map (relocateCell TermNode.relocate address)) := by
  refine backtrack_after_pack TermNode.relocate state.machine selected markInHeap kept ?_
  intro entry saved
  apply collect_keeps_undo_slots mode state roots remembered rootLive entry
  have whole := trail_append (state.machine.choices.take (depth + 1)) (state.machine.choices.drop (depth + 1))
  rw [List.take_append_drop] at whole
  rw [whole]
  exact List.mem_append_right _ saved

namespace Examples

def original : Heap (TermNode Nat) :=
  Heap.empty.allocate.allocate.allocate |>.write 0 (.value ⟨10, [2, 2]⟩)

def state : Generations (TermNode Nat) := ⟨⟨original, []⟩, 2, {0}⟩
def holding : Roots := ⟨[], [], [0]⟩

private theorem reference_iff (source target : Nat) :
    graph TermNode.children original source target ↔ source = 0 ∧ target = 2 := by
  constructor
  · rintro ⟨cell, stored, there⟩
    have within := original.read_bound stored
    change source < 3 at within
    have possible : source = 0 ∨ source = 1 ∨ source = 2 := by omega
    rcases possible with rfl | rfl | rfl
    · have actual : original.read 0 = some (.value ⟨10, [2, 2]⟩) := rfl
      rw [actual] at stored
      obtain rfl := (Option.some.inj stored).symm
      exact ⟨rfl, by simpa [references] using there⟩
    · have actual : original.read 1 = some .free := rfl
      rw [actual] at stored
      obtain rfl := (Option.some.inj stored).symm
      exact (List.not_mem_nil there).elim
    · have actual : original.read 2 = some .free := rfl
      rw [actual] at stored
      obtain rfl := (Option.some.inj stored).symm
      exact (List.not_mem_nil there).elim
  · rintro ⟨rfl, rfl⟩
    exact ⟨.value ⟨10, [2, 2]⟩, rfl, by simp [references]⟩

theorem actual_minor_collection_preserves_the_held_compound (depth : Nat) :
    let next := collect .minor state holding
    next.roots.held.map (MovingCollectionHolders.unfold (asGraph next.state.machine.heap) depth) =
      holding.held.map (MovingCollectionHolders.unfold (asGraph original) depth) := by
  apply collect_keeps_held_views .minor state holding
  · intro source target edge _ _
    obtain ⟨rfl, _⟩ := (reference_iff source target).mp edge
    decide +kernel
  · intro source target edge
    obtain ⟨_, rfl⟩ := (reference_iff source target).mp edge
    decide +kernel
  · intro slot root
    change slot ∈ [0] ∨ slot ∈ [] at root
    obtain rfl : slot = 0 := by simpa using root
    decide +kernel

theorem minor_can_keep_an_unreachable_old_cell_that_major_removes :
    1 ∈ Mode.minor.retained state holding ∧ 1 ∉ Mode.major.retained state holding := by
  refine ⟨(Mode.minor.retained_iff state holding 1).mpr ⟨by decide, Or.inl (by decide)⟩, ?_⟩
  intro survived
  obtain ⟨root, observed, path⟩ := ((Mode.major.retained_iff state holding 1).mp survived).2
  change root ∈ [0] ∨ root ∈ [] at observed
  obtain rfl : root = 0 := by simpa using observed
  cases path with
  | step reached later =>
    obtain ⟨_, same⟩ := (reference_iff _ _).mp reached
    subst_vars
    cases later with
    | step impossible _ => exact (by decide : ¬ 2 = 0) ((reference_iff _ _).mp impossible).1

end Examples

#print axioms unfold_packed
#print axioms Mode.closed
#print axioms Mode.reachable_kept
#print axioms collect_keeps_held_views
#print axioms collect_keeps_undo_slots
#print axioms collect_backtrack
#print axioms Examples.actual_minor_collection_preserves_the_held_compound
#print axioms Examples.minor_can_keep_an_unreachable_old_cell_that_major_removes

end Mettapedia.Machines.CellHeapCollection
