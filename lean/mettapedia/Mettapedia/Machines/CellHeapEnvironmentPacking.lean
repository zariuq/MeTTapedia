module

public import Mettapedia.Machines.CellHeapControlState
public import Mettapedia.Machines.CellHeapCollection

/-!
# Collection transports a finite environment

Compact only the retained keys of the reference map and rename its direct
readings. The physical collector instead packs cells and moves alias edges.
Closure of the retained set is what makes these operations agree.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CellHeapEnvironmentPacking

open OrderedCellHeap CellHeapTrail CellHeapEnvironment CellHeapPacking
open FiniteBindingEnvironment
open CellHeapReachability CellHeapControlState

universe u
variable {Term : Type u}

def relocateReading (renameTerm : (Nat → Nat) → Term → Term) (address : Nat → Nat) : Reading Term → Reading Term
  | .openClass representative => .openClass (address representative)
  | .bound payload => .bound (renameTerm address payload)

/-- The reference operation only traverses the finite map. It does not
look at the shape, lengths, or representatives of physical alias chains. -/
def restrict (env : FiniteEnv Term) (retained : Finset Nat)
    (renameTerm : (Nat → Nat) → Term → Term) (address : Nat → Nat) : FiniteEnv Term :=
  List.ofFn fun slot : Fin retained.card =>
    ((env[originalAddress retained slot]?).map (relocateReading renameTerm address)).getD (.openClass slot)

theorem restrict_read {env : FiniteEnv Term} {retained : Finset Nat} {slot : Nat} {reading : Reading Term}
    (renameTerm : (Nat → Nat) → Term → Term) (address : Nat → Nat)
    (kept : slot ∈ retained) (known : env[slot]? = some reading) :
    (restrict env retained renameTerm address)[rank retained slot]? = some (relocateReading renameTerm address reading) := by
  obtain ⟨dense, before⟩ := original_address_exists kept
  have after : rank retained slot = dense.val := by rw [← before, rank_original_address]
  rw [after]
  simp [restrict, dense.isLt, before, known]

theorem pack_denotes {heap : Heap Term} {retained : Finset Nat} {slot : Nat} {reading : Reading Term}
    (renameTerm : (Nat → Nat) → Term → Term) (closed : AliasClosed retained heap) (kept : slot ∈ retained)
    (denotation : Denotes heap slot reading) :
    Denotes (pack retained renameTerm heap) (rank retained slot)
      (relocateReading renameTerm (rank retained) reading) := by
  obtain ⟨root, path, terminalRead⟩ := denotation
  have keptRoot := kept_representative closed path kept
  refine ⟨rank retained root, pack_resolves renameTerm closed path kept, ?_⟩
  rcases path.terminal with free | ⟨value, bound⟩
  · have identified : reading = .openClass root := by simpa [terminal, free] using terminalRead.symm
    subst reading
    simp [terminal, pack_read renameTerm keptRoot free, relocateCell, relocateReading]
  · have identified : reading = .bound value := by simpa [terminal, bound] using terminalRead.symm
    subst reading
    simp [terminal, pack_read renameTerm keptRoot bound, relocateCell, relocateReading]

/-- Dense packing realizes exact restriction of the independently stored
substitution, with the same logical representative map. -/
theorem pack_represents_restriction {heap : Heap Term} {env : FiniteEnv Term} {retained : Finset Nat}
    (renameTerm : (Nat → Nat) → Term → Term) (related : Represents heap env)
    (allocated : ∀ slot ∈ retained, slot < heap.top) (closed : AliasClosed retained heap) :
    Represents (pack retained renameTerm heap) (restrict env retained renameTerm (rank retained)) := by
  refine Represents.of_sound (by simp [restrict, pack]) ?_
  intro newSlot reading found
  have within : newSlot < (restrict env retained renameTerm (rank retained)).length :=
    (List.getElem?_eq_some_iff.mp found).choose
  simp only [restrict, List.length_ofFn] at within
  let origin := originalAddress retained ⟨newSlot, within⟩
  have live := original_kept retained ⟨newSlot, within⟩
  have mapped : rank retained origin = newSlot := rank_original_address retained ⟨newSlot, within⟩
  have valid : origin < env.length := by rw [related.width]; exact allocated origin live
  have oldRead := List.getElem?_eq_getElem valid
  have relocated := restrict_read renameTerm (rank retained) live oldRead
  have derived := pack_denotes renameTerm closed live ((related.read origin env[origin]).mp oldRead)
  rw [mapped, found] at relocated
  exact (Option.some.inj relocated).symm ▸ (mapped ▸ derived)

theorem pack_preserves_alias_order {heap : Heap Term} {retained : Finset Nat}
    (renameTerm : (Nat → Nat) → Term → Term) (ordered : Backwards heap)
    (allocated : ∀ slot ∈ retained, slot < heap.top) (closed : AliasClosed retained heap) :
    Backwards (pack retained renameTerm heap) := by
  intro source target ref
  have inside := (pack retained renameTerm heap).read_bound ref
  let origin := originalAddress retained ⟨source, inside⟩
  have kept := original_kept retained ⟨source, inside⟩
  have mapped : rank retained origin = source := rank_original_address retained ⟨source, inside⟩
  have stored : heap.read origin = some (heap.cells origin) := ite_eq_left (allocated origin kept)
  have read := pack_read renameTerm kept stored
  rw [mapped, ref] at read
  cases cell : heap.cells origin with
  | free => simp [cell, relocateCell] at read
  | value value => simp [cell, relocateCell] at read
  | «alias» child =>
    have same : target = rank retained child := by simpa [cell, relocateCell] using read
    rw [same, ← mapped]
    have old : Edge heap origin child := stored.trans (congrArg some cell)
    exact retained_rank_lt_of_lt (closed origin child kept old) (ordered origin child old)

open CellHeapCollection (Mode TermNode ReferencesLive collect)

theorem collection_refines_live_map {Label : Type} (mode : Mode) (state : Generations (TermNode Label))
    (roots : Roots) (env : FiniteEnv (TermNode Label)) (related : HeapMatches state.machine.heap env)
    (barrier : state.valid TermNode.children) (live : ReferencesLive state.machine.heap) :
    let next := collect mode state roots
    HeapMatches next.state.machine.heap (restrict env next.retained TermNode.relocate (rank next.retained)) := by
  let retained := mode.retained state roots
  have allocated : ∀ slot ∈ retained, slot < state.machine.heap.top :=
    fun slot kept => ((mode.retained_iff state roots slot).mp kept).1
  have closed := (mode.closed state roots barrier live).aliases
  exact ⟨pack_preserves_alias_order TermNode.relocate related.1 allocated closed,
    pack_represents_restriction TermNode.relocate related.2 allocated closed⟩

namespace Examples

def danglingIfPruned : Heap Nat := Heap.empty.allocate.allocate.allocate |>.write 2 (.alias 1)
def retained : Finset Nat := {0, 2}

/-- Removing the target of a live alias can even create a self-cycle, not
just omit a free variable. The old address `2` and the removed address
`1` have the same packed rank. -/
theorem overlooking_an_alias_target_can_create_a_cycle :
    let packed := pack retained (fun _ value => value) danglingIfPruned
    derefFuel danglingIfPruned 3 2 = some 1 ∧ packed.read 1 = some (.alias 1) ∧
      derefFuel packed 2 1 = none := by
  dsimp only
  let packed := pack retained (fun _ (value : Nat) => value) danglingIfPruned
  have source : rank retained 2 = 1 := by decide +kernel
  have removed : rank retained 1 = 1 := by decide +kernel
  have original : danglingIfPruned.read 2 = some (.alias 1) := rfl
  have moved := pack_read (retained := retained) (fun _ value => value) (by decide +kernel) original
  change packed.read (rank retained 2) = some (.alias (rank retained 1)) at moved
  rw [source, removed] at moved
  refine ⟨rfl, moved, ?_⟩
  change derefFuel packed 2 1 = none
  simp only [derefFuel, moved]

end Examples

#print axioms restrict_read
#print axioms pack_represents_restriction
#print axioms pack_preserves_alias_order
#print axioms collection_refines_live_map
#print axioms Examples.overlooking_an_alias_target_can_create_a_cycle

end Mettapedia.Machines.CellHeapEnvironmentPacking
