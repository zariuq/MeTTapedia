module

public import Mettapedia.Machines.CellHeapTrail
public import Mettapedia.Machines.RememberedSetTrace
public import Mathlib.Data.Finset.Basic

/-!
# Current and saved references in a logical cell heap

Collection follows alias targets and references in compound terms. The
current graph is not sufficient for undo: an interval's saved payload may
name a cell absent from that graph's reachable part. Conversely, changing
the current graph can require a generational barrier even with no choices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CellHeapReachability

open OrderedCellHeap CellHeapTrail RememberedSetTrace

universe u
variable {Term : Type u}

def references (termReferences : Term → List Nat) : Cell Term → List Nat
  | .free => []
  | .alias child => [child]
  | .value term => termReferences term

def graph (termReferences : Term → List Nat) (heap : Heap Term) : Edges Nat :=
  fun source target => ∃ cell, heap.read source = some cell ∧ target ∈ references termReferences cell

theorem alias_is_a_reference {termReferences : Term → List Nat} {heap : Heap Term} {source target : Nat}
    (aliasEdge : OrderedCellHeap.Edge heap source target) : graph termReferences heap source target :=
  ⟨.alias target, aliasEdge, by simp [references]⟩

structure Roots where
  goals : List Nat
  alternatives : List Nat
  held : List Nat

def Roots.current (roots : Roots) : Nat → Prop :=
  fun slot => slot ∈ roots.goals ++ roots.alternatives ++ roots.held

def trailRoots (termReferences : Term → List Nat) (machine : Machine Term) : List Nat :=
  (trail machine.choices).flatMap fun entry => entry.1 :: references termReferences entry.2

def Roots.all (roots : Roots) (termReferences : Term → List Nat) (machine : Machine Term) : Nat → Prop :=
  fun slot => roots.current slot ∨ slot ∈ trailRoots termReferences machine

theorem saved_slot_is_a_root (roots : Roots) (termReferences : Term → List Nat) (machine : Machine Term)
    {entry : Nat × Cell Term} (saved : entry ∈ trail machine.choices) :
    roots.all termReferences machine entry.1 :=
  Or.inr (List.mem_flatMap.mpr ⟨entry, saved, List.mem_cons_self⟩)

theorem saved_payload_reference_is_a_root (roots : Roots) (termReferences : Term → List Nat)
    (machine : Machine Term) {entry : Nat × Cell Term} {child : Nat}
    (saved : entry ∈ trail machine.choices) (referenced : child ∈ references termReferences entry.2) :
    roots.all termReferences machine child :=
  Or.inr (List.mem_flatMap.mpr ⟨entry, saved, List.mem_cons_of_mem _ referenced⟩)

structure Generations (Term : Type u) where
  machine : Machine Term
  oldLimit : Nat
  remembered : Finset Nat

def Generations.valid (state : Generations Term) (termReferences : Term → List Nat) : Prop :=
  Barrier (graph termReferences state.machine.heap) (· < state.oldLimit) (· ∈ state.remembered)

/-- Record a conservative set of modified old cells. The test does not
inspect the choice stack. Edges are examined only at tracing time. -/
def Generations.write (state : Generations Term) (slot : Nat) (next : Cell Term) : Generations Term :=
  match state.machine.heap.read slot with
  | none => state
  | some _ =>
    let remembered := if slot < state.oldLimit then insert slot state.remembered else state.remembered
    ⟨state.machine.write slot next, state.oldLimit, remembered⟩

theorem Generations.write_preserves_barrier (state : Generations Term) (termReferences : Term → List Nat)
    (before : state.valid termReferences) (slot : Nat) (next : Cell Term) :
    (state.write slot next).valid termReferences := by
  cases stored : state.machine.heap.read slot with
  | none => simpa only [write, stored] using before
  | some prior =>
    simp only [write, stored, valid, Barrier, Machine.write]
    intro source target afterEdge old young
    by_cases changed : source = slot
    · subst source
      simp [old]
    · obtain ⟨cell, readout, present⟩ := afterEdge
      rw [Heap.read_write_other _ _ changed] at readout
      have already := before source target ⟨cell, readout, present⟩ old young
      by_cases oldSlot : slot < state.oldLimit <;> simp [oldSlot, already]

def Generations.cut (state : Generations Term) (bypass : Nat) : Generations Term :=
  { state with machine := state.machine.cut bypass }

theorem Generations.cut_preserves_barrier (state : Generations Term) (termReferences : Term → List Nat)
    (before : state.valid termReferences) (bypass : Nat) : (state.cut bypass).valid termReferences := by
  simpa only [cut, valid, cut_keeps_current_cells] using before

/-- A minor trace retains all fully reachable cells, including those required
by a saved payload. Keeping the old generation can retain additional cells. -/
theorem minor_keeps_reachable (state : Generations Term) (termReferences : Term → List Nat)
    (barrier : state.valid termReferences) (roots : Roots) (target : Nat)
    (reached : fullSurvivor (graph termReferences state.machine.heap) (roots.all termReferences state.machine) target) :
    minorSurvivor (graph termReferences state.machine.heap) (· < state.oldLimit) (· ∈ state.remembered)
      (roots.all termReferences state.machine) target := by
  by_cases old : target < state.oldLimit
  · exact Or.inl old
  · exact Or.inr (minor_trace_complete _ barrier old reached)

namespace Examples

def two : Machine (List Nat) := ⟨Heap.empty.allocate.allocate, []⟩
def observeFirst : Roots := ⟨[0], [], []⟩

def writtenAfterCut : Generations (List Nat) :=
  let entered : Generations (List Nat) := ⟨two.push, 1, ∅⟩
  (entered.cut 1).write 0 (.value [1])

theorem write_after_cut_needs_a_remembered_entry :
    trail writtenAfterCut.machine.choices = [] ∧
    0 ∈ writtenAfterCut.remembered ∧
    minorSurvivor (graph id writtenAfterCut.machine.heap) (· < writtenAfterCut.oldLimit)
      (· ∈ writtenAfterCut.remembered) (observeFirst.all id writtenAfterCut.machine) 1 := by
  have remembered : 0 ∈ writtenAfterCut.remembered := by decide +kernel
  refine ⟨rfl, remembered, Or.inr ⟨0, Or.inr remembered, ?_⟩⟩
  exact .step ⟨.value [1], rfl, by simp [references]⟩ (by decide) (.refl _)

theorem the_trail_cannot_substitute_for_the_remembered_set :
    ¬minorSurvivor (graph id writtenAfterCut.machine.heap) (· < writtenAfterCut.oldLimit)
      (fun slot => slot ∈ (trail writtenAfterCut.machine.choices).map Prod.fst)
      (observeFirst.all id writtenAfterCut.machine) 1 := by
  rintro (old | ⟨source, fromRoot, _⟩)
  · exact (by decide : ¬ 1 < writtenAfterCut.oldLimit) old
  · rcases fromRoot with ⟨current, young⟩ | fromTrail
    · change source ∈ [0] ∨ source ∈ [] at current
      obtain rfl : source = 0 := by simpa using current
      exact young (by decide)
    · change source ∈ [] at fromTrail
      exact List.not_mem_nil fromTrail

def afterOverwrite : Machine (List Nat) :=
  (two.write 0 (.value [1])).push.write 0 (.value [])

theorem a_saved_payload_can_be_the_only_root_of_an_undo_dependency :
    fullSurvivor (graph id afterOverwrite.heap) (observeFirst.all id afterOverwrite) 1 ∧
    ¬fullSurvivor (graph id afterOverwrite.heap) observeFirst.current 1 ∧
    ((afterOverwrite.backtrackTo 0).map fun restored => restored.heap.read 0) = some (some (.value [1])) := by
  refine ⟨⟨1, saved_payload_reference_is_a_root observeFirst id afterOverwrite
    (entry := (0, .value [1])) (by decide +kernel) (by simp [references]), .refl _⟩, ?_, rfl⟩
  rintro ⟨source, fromRoot, reaches⟩
  change source ∈ [0] at fromRoot
  obtain rfl := List.mem_singleton.mp fromRoot
  cases reaches with
  | step edge _ =>
    obtain ⟨cell, stored, found⟩ := edge
    have cleared : afterOverwrite.heap.read 0 = some (.value []) := rfl
    rw [cleared] at stored
    obtain rfl := (Option.some.inj stored).symm
    exact List.not_mem_nil found

end Examples

#print axioms Generations.write_preserves_barrier
#print axioms Generations.cut_preserves_barrier
#print axioms minor_keeps_reachable
#print axioms Examples.write_after_cut_needs_a_remembered_entry
#print axioms Examples.the_trail_cannot_substitute_for_the_remembered_set
#print axioms Examples.a_saved_payload_can_be_the_only_root_of_an_undo_dependency

end Mettapedia.Machines.CellHeapReachability
