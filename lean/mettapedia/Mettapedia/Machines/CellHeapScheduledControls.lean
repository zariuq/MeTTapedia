module

public import Mettapedia.Machines.CellHeapScheduledExecution

/-! An answer is held twice by occurrence, but copied once by cell. The
producer loses its unrelated cell at a minor checkpoint and its remaining
cell on undo. The held answers remain readable after a major checkpoint. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CellHeapScheduledControls

open OrderedCellHeap CellHeapTrail CellHeapReachability CellHeapCollection CellHeapPacking
open CellHeapHeldAnswers CellHeapEnvironment CellHeapScheduledExecution RememberedSetTrace
open CellHeapCollectionSchedule (State Limits Within atCheckpoint restoredGeneration)
open CellHeapHeadroom (heldCells)

abbrev Node := TermNode Nat

def value : Node := ⟨7, []⟩
def producer : Machine Node := (Machine.mk Heap.empty []).push.allocate.allocate.write 1 (.value value)
def initial : State Nat := ⟨⟨producer, 0, ∅⟩, ⟨[1], [], []⟩, [], 0, 2⟩
def reference : Reference Nat := ⟨⟨[.openClass 0, .bound value], [[]]⟩, []⟩
def limits : Limits := ⟨1, 2, 1⟩

theorem initial_agrees : Agrees initial reference := by
  have comparison := CellHeapReportedExecution.run_simulates CellHeapCollectedExecution.Examples.initial_exact
    [.enter, .edit .allocate, .edit .allocate, .edit (.assign 1 value)]
  change Option.Rel CellHeapReportedExecution.RunRelated (some (producer, [[], [], [], []]))
    (some (reference.env, [[], [], [], []])) at comparison
  cases comparison with
  | some paired => exact ⟨paired.1, rfl⟩

private theorem edge_absent (source target : Nat) : ¬graph TermNode.children producer.heap source target := by
  rintro ⟨cell, stored, member⟩
  have live := producer.heap.read_bound stored
  change source < 2 at live
  have positions : source = 0 ∨ source = 1 := by omega
  rcases positions with rfl | rfl
  · have actual : producer.heap.read 0 = some .free := rfl
    have same := Option.some.inj (stored.symm.trans actual)
    subst cell
    exact List.not_mem_nil member
  · have actual : producer.heap.read 1 = some (.value value) := rfl
    have same := Option.some.inj (stored.symm.trans actual)
    subst cell
    exact List.not_mem_nil member

private theorem singleton_support (mode : Mode) (roots : Roots)
    (root : ∀ slot, roots.all TermNode.children initial.generation.machine slot ↔ slot = 1) :
    mode.retained initial.generation roots = {1} := by
  ext slot
  rw [Mode.retained_iff, Finset.mem_singleton]
  have noBar : initial.generation.valid TermNode.children := fun _ _ edge _ _ => (edge_absent _ _ edge).elim
  constructor
  · rintro ⟨_, retained⟩
    cases mode with
    | major =>
      obtain ⟨source, h, path⟩ := retained
      cases path with
      | refl => exact (root _).mp h
      | step edge _ => exact (edge_absent _ _ edge).elim
    | minor =>
      rcases retained with old | ⟨source, starts, path⟩
      · exact (Nat.not_lt_zero _ old).elim
      · rcases starts with ⟨h, _⟩ | remembered
        · cases path with
          | refl => exact (root _).mp h
          | step edge _ _ => exact (edge_absent _ _ edge).elim
        · exact (Finset.notMem_empty _ remembered).elim
  · rintro rfl
    exact (mode.retained_iff _ _ _).mp
      (mode.reachable_kept initial.generation roots noBar (by decide +kernel) ⟨1, (root 1).mpr rfl, .refl _⟩)

private theorem detaches_one : Mode.major.retained (answerSource producer.heap) (answerRoots [1, 1]) = {1} := by
  ext slot
  rw [Mode.retained_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, source, root, path⟩
    cases path with
    | refl =>
      change slot ∈ [1, 1] ∨ slot ∈ [] at root
      simpa using root
    | step edge _ => exact (edge_absent _ _ edge).elim
  · rintro rfl
    refine ⟨by decide +kernel, 1, ?_, .refl _⟩
    change 1 ∈ [1, 1] ∨ 1 ∈ []
    exact Or.inl List.mem_cons_self

noncomputable def packet : Holder Nat := detach producer.heap [1, 1]
noncomputable def holding : State Nat := {initial with holders := [packet]}
noncomputable def minor : State Nat := atCheckpoint .minor holding

private theorem minor_keeps_one : Mode.minor.retained holding.generation holding.roots = {1} := by
  apply singleton_support
  intro slot
  change slot ∈ [1] ∨ slot ∈ [] ↔ slot = 1
  simp

theorem two_occurrences_fit_one_cell : heldCells [packet] = 1 ∧
    heldCells [freeze producer.heap [1, 1]] = 2 := by
  simp [heldCells, packet, detached_cell_count, detaches_one, freeze]
  rfl

theorem minor_compacts_the_actual_producer : minor.generation.machine.heap.top = 1 := by
  change (Mode.minor.retained holding.generation holding.roots).card = 1
  simp [minor_keeps_one]

def expected : Packet Nat := [some (.bound value), some (.bound value)]

theorem packet_has_both_occurrences : holderRead packet = expected := by
  change holderRead (detach initial.generation.machine.heap [1, 1]) = expected
  rw [detached_packet_exact initial_agrees.1.current _ (fun _ _ edge => (edge_absent _ _ edge).elim)]
  change mapPacket reference.env.current [1, 1] (Mode.major.retained (answerSource producer.heap) (answerRoots [1, 1])) = expected
  have kept : 1 ∈ Mode.major.retained (answerSource producer.heap) (answerRoots [1, 1]) := by simp [detaches_one]
  unfold mapPacket expected
  simp only [List.map_cons, List.map_nil, CellHeapEnvironmentPacking.restrict_read TermNode.relocate _ kept
    (show reference.env.current[1]? = some (.bound value) from rfl)]
  rfl

noncomputable def reset : Machine Node := ⟨restore minor.generation.machine.heap 0 [], []⟩
noncomputable def undone : State Nat :=
  {minor with generation := restoredGeneration minor.generation reset, roots := ⟨[], [], []⟩}
noncomputable def final : State Nat := atCheckpoint .major undone

private theorem can_undo : minor.generation.machine.backtrackTo 0 = some reset := by
  have mark : rank (Mode.minor.retained holding.generation holding.roots) 0 = 0 := by simp [rank]
  unfold Machine.backtrackTo
  change (some (⟨rank (Mode.minor.retained holding.generation holding.roots) 0, []⟩ : ChoicePoint Node)).map _ = _
  simp only [Option.map_some, mark]
  rfl

private theorem reset_empty : reset.heap.top = 0 := by
  change min 0 minor.generation.machine.heap.top = 0
  exact Nat.zero_min _

private theorem major_empty : Mode.major.retained undone.generation undone.roots = ∅ := by
  ext slot
  rw [Mode.retained_iff]
  change (slot < reset.heap.top ∧ _) ↔ slot ∈ (∅ : Finset Nat)
  simp [reset_empty]

noncomputable def instructions : List (Instruction Nat) :=
  [.hold [1, 1] (Mode.major.retained (answerSource producer.heap) (answerRoots [1, 1])),
    .checkpoint .minor (Mode.minor.retained holding.generation holding.roots), .readHolder 0,
    .backtrack 0 undone.roots, .checkpoint .major (Mode.major.retained undone.generation undone.roots),
    .ordinary (.read [0]), .readHolder 0]

theorem repeated_collection_with_held_answer : Run limits initial instructions [expected, [], [none], expected] final := by
  have rootOnly : ∀ slot, holding.roots.all TermNode.children holding.generation.machine slot → slot = 1 := by
    intro slot root
    change slot ∈ [1] ∨ slot ∈ [] at root
    simpa using root
  have noGroundRoots : ∀ slot, undone.roots.all TermNode.children undone.generation.machine slot →
      slot < undone.generation.machine.heap.top := by
    intro slot root
    change slot ∈ [] ∨ slot ∈ [] at root
    simp at root
  have readReset : Step limits final (.ordinary (.read [0])) (some [none]) final := by
    have empty : final.generation.machine.heap.top = 0 := by
      change (Mode.major.retained undone.generation undone.roots).card = 0
      simp [major_empty]
    have missing : observe final.generation.machine.heap 0 = none := by simp [observe, empty, derefFuel]
    simpa only [List.map_cons, List.map_nil, missing] using (Step.read (limits := limits) (state := final) (slots := [0]))
  rw [← packet_has_both_occurrences]
  refine .cons (.hold (fun _ _ edge => (edge_absent _ _ edge).elim) ?_ ?_) <|
    .cons (.checkpoint .minor (fun _ _ edge _ _ => (edge_absent _ _ edge).elim)
      (fun _ _ edge => (edge_absent _ _ edge).elim) ?_) <|
    .cons (.readHolder (holder := packet) rfl) <| .cons (.backtrack can_undo) <|
    .cons (.checkpoint (.major (by simp [major_empty])) (CellHeapCollectionSchedule.restored_generation_has_barrier _ _)
      ?_ noGroundRoots) <| .cons readReset <| .cons (.readHolder (holder := packet) rfl) (.nil _)
  · intro slot present
    have : slot = 1 := by simpa using present
    subst slot
    decide +kernel
  · exact two_occurrences_fit_one_cell.1.le
  · intro slot present
    have equality := rootOnly slot present
    subst slot
    decide +kernel
  · rintro source target ⟨cell, stored, _⟩
    have outside := reset.heap.read_bound stored
    simp [reset_empty] at outside

/-- The live heap is empty, but the previously detached answer still has
both of its occurrences. There are four logical ticks, not seven. -/
theorem exact_observations_through_repeated_collection :
    (refRun reference instructions).map Prod.snd = some [expected, [], [none], expected] ∧ final.occupied = 1 := by
  obtain ⟨finished, execution, _⟩ := run_simulates initial_agrees repeated_collection_with_held_answer
  refine ⟨by rw [execution, Option.map_some], ?_⟩
  change (Mode.major.retained undone.generation undone.roots).card + heldCells [packet] = 1
  simp [major_empty, two_occurrences_fit_one_cell.1]

theorem a_missing_holder_is_not_a_successful_empty_read :
    refStep reference (.readHolder 0) = none ∧
      ¬∃ frame after, Step limits initial (.readHolder 0) frame after := by
  refine ⟨rfl, ?_⟩
  rintro ⟨_, _, read⟩
  cases read with
  | readHolder lookup => simp [initial] at lookup

end Mettapedia.Machines.CellHeapScheduledControls
