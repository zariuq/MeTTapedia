module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeObserverTape

@[expose] public section

/-!
# Memory outside the observation tape

During observation, solver trials and collection masks use
separate regions. The following footprint argument applies
to any held word, including the next continuation's inputs
and the old publication root.
-/

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeObservationFrame

open NativeArenaGeometry (Region)
open NativeBindingSelection (Separated)
open NativeBindingRootMemory (Covered External)
open NativeSolverStep (Writes)
open NativeObserverInstruction (Banks)
open NativeObserverTape (MaskWrites)
open X86PlacedMemory (footprint)

def Outside {n : ℕ} (kept : Finset ℕ) (region : Region n) : Prop :=
  ∀ i : Fin n, Disjoint kept (footprint ((region.wordCell i).cell 0).address)

theorem Outside.of_regions {n m : ℕ} {left : Region n} {right : Region m} {kept : Finset ℕ}
    (separated : Separated left right) (located : Covered left kept) : Outside kept right :=
  fun field => Covered.separate separated located (Covered.word right field)

theorem Outside.disjoint {n : ℕ} {region : Region n} {kept bytes : Finset ℕ}
    (outside : Outside kept region) (covers : Covered region bytes) : Disjoint kept bytes := by
  apply Finset.disjoint_left.mpr
  intro byte held touched
  obtain ⟨field, member⟩ := covers byte touched
  exact Finset.disjoint_left.mp (outside field) held member

variable {nc ec mc ac tc b oc : ℕ}
variable {term : NativeTermArena.Layout nc ec} {map : Region mc} {layout : NativeObserverScratch.Layout}
variable {agenda : NativeAgendaRecords.Layout ac} {trail : NativeAgendaRecords.Layout tc}
variable {banks : Banks b oc} {used : List (Fin b)}

/-- The scratch prefix may sit inside a larger region; only its covered
    bytes need to be out of reach of the held word. -/
structure Protected (term : NativeTermArena.Layout nc ec) (map : Region mc) (layout : NativeObserverScratch.Layout)
    (agenda : NativeAgendaRecords.Layout ac) (trail : NativeAgendaRecords.Layout tc)
    (banks : Banks b oc) (used : List (Fin b)) (kept : Finset ℕ) : Prop where
  nodes : Outside kept term.nodes
  edges : Outside kept term.edges
  map : Outside kept map
  scratch : ∀ {bytes}, Covered layout.region bytes → Disjoint kept bytes
  agenda : Outside kept agenda.words
  trail : Outside kept trail.words
  masks : ∀ i ∈ used, Outside kept (banks i)

theorem Protected.of_regions {n : ℕ} {region : Region n} {kept : Finset ℕ}
    (located : Covered region kept) (outside : External region term map agenda trail)
    (scratch : Separated region layout.region) (masks : ∀ i ∈ used, Separated region (banks i)) :
    Protected term map layout agenda trail banks used kept :=
  ⟨.of_regions outside.nodes located, .of_regions outside.edges located, .of_regions outside.map located,
    fun covered => Covered.separate scratch located covered, .of_regions outside.agenda located,
    .of_regions outside.trail located, fun i inUse => .of_regions (masks i inUse) located⟩

private theorem lengths (layout : NativeObserverScratch.Layout) :
    Covered layout.region (NativeSubstitutionFrame.mutableBytes layout.guard.solver.substitution) := by
  rw [← NativeGuardWorkspace.activeLengths_eq]
  exact (NativeObserverStep.descriptor layout 3).union (NativeObserverStep.descriptor layout 4)

theorem Protected.solver {kept work : Finset ℕ} (safe : Protected term map layout agenda trail banks used kept)
    (writes : Writes term map layout.guard.solver agenda trail work) : Disjoint kept work :=
  NativeGuardWorkspace.Avoids.kept (frame := layout.guard)
    ⟨fun i j => safe.nodes.disjoint (Covered.node term i j), fun i => safe.edges.disjoint (Covered.edge term i),
      fun i => safe.map.disjoint (Covered.word map i),
      NativeGuardWorkspace.activeLengths_eq layout.guard ▸ safe.scratch (lengths layout),
      fun i j => safe.agenda.disjoint (Covered.record agenda i j), fun i j => safe.trail.disjoint (Covered.record trail i j),
      safe.agenda.disjoint (Covered.header agenda), safe.trail.disjoint (Covered.header trail)⟩ writes

theorem Protected.preserved {kept work header marks : Finset ℕ}
    (safe : Protected term map layout agenda trail banks used kept)
    (writes : Writes term map layout.guard.solver agenda trail work)
    (localWrites : Covered layout.region header) (collections : MaskWrites banks used marks) :
    Disjoint kept ((work ∪ header) ∪ marks) := by
  refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨safe.solver writes, safe.scratch localWrites⟩, ?_⟩
  apply Finset.disjoint_left.mpr
  intro byte held wrote
  obtain ⟨bank, active, slot, hit⟩ := collections byte wrote
  exact Finset.disjoint_left.mp (safe.masks bank active slot) held hit

theorem Protected.resolution {rc : ℕ} {roots : Region rc} {kept work rootWrites : Finset ℕ}
    (safe : Protected term map layout agenda trail banks used kept) (rootAway : Outside kept roots)
    (writes : Writes term map layout.rootDescriptor.solver agenda trail work) (rooted : Covered roots rootWrites) :
    Disjoint kept (work ∪ rootWrites) := by
  have same : layout.rootDescriptor.solver = layout.guard.solver := NativeGuardInstall.root_solver layout.rootDescriptor
  exact Finset.disjoint_union_right.mpr ⟨safe.solver (same ▸ writes), rootAway.disjoint rooted⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeObservationFrame

end
