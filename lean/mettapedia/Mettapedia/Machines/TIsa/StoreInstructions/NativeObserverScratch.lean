module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeObserverSelect
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeMaskOutput

@[expose] public section

/-!
# The collection output word lies beyond the held roots

All observer layouts share the same prefix. The writable
mask pointer is in the first word beyond that prefix; no
other descriptor coordinate aliases it.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeObserverScratch

open _root_.X86Registers X86RegisterRefinement
open X86PlacedMemory (Cell footprint)
open NativeArenaGeometry (Region)
open NativeBindingSelection (Separated)
open NativeBindingRootMemory (Covered External)
open NativeObserverSelect (Ready Mode)
open NativeGuardInstall (guardFrame slotBytes)
open NativeGuardState (Stable)
open NativeLiveRootEntry (Descriptor Held)
open NativeRootSlices (View)
open MemoryBinding (Native)

abbrev Layout := WordRegion.Region 19

def Layout.region (layout : Layout) : Region 19 := ⟨layout.pointer, layout.aligned, layout.area⟩

def Layout.rootDescriptor (layout : Layout) : Descriptor := layout.region.slice 0 18 (by decide) (by decide) (by decide)
abbrev Layout.guard (layout : Layout) := guardFrame layout.rootDescriptor

theorem Layout.descriptor_slot (layout : Layout) (i : Fin 18) :
    (layout.rootDescriptor.cell i).address = (layout.cell ⟨i.val, i.isLt.trans (by decide)⟩).address := by
  rw [Layout.rootDescriptor, Region.slice_address, Nat.zero_add]
  rfl

theorem Layout.guard_slot (layout : Layout) (i : Fin 16) :
    (layout.guard.cell i).address = (layout.cell ⟨i.val, i.isLt.trans (by decide)⟩).address := by
  rw [show layout.guard = guardFrame layout.rootDescriptor from rfl, NativeGuardInstall.guard_field, layout.descriptor_slot]

theorem Layout.guard_ptr (layout : Layout) : layout.guard.pointer = layout.pointer := by
  exact (NativeGuardInstall.guard_pointer layout.rootDescriptor).trans (BitVec.add_zero _)

def Layout.output (layout : Layout) : Cell layout.guard.pointer NativeMaskOutput.displacement :=
  ⟨(layout.cell 18).address, by rw [layout.guard_ptr]; exact (layout.cell 18).effective,
    (layout.cell 18).upper, (layout.cell 18).aligned⟩

theorem Layout.covered (layout : Layout) : Covered layout.region (footprint layout.output.address) := by
  have same : (((layout.region.slice 0 19 (by decide) (by decide) (by decide)).cell 18).address) = layout.output.address := by
    rw [Region.slice_address, Nat.zero_add]
    rfl
  rw [← same]
  exact Covered.cell _ 0 19 (by decide) (by decide) (by decide) 18

theorem Layout.output_guard_apart (layout : Layout) (i : Fin 16) :
    Disjoint (slotBytes layout.guard i) (footprint layout.output.address) := by
  rw [slotBytes, layout.guard_slot]
  refine layout.separate_words ?_
  intro same
  have coordinate : i.val = 18 := congrArg (fun j : Fin 19 => j.val) same
  have inside := i.isLt
  omega

theorem Layout.output_root_apart (layout : Layout) (i : Fin 18) :
    Disjoint (footprint (layout.rootDescriptor.cell i).address) (footprint layout.output.address) := by
  rw [layout.descriptor_slot]
  refine layout.separate_words ?_
  intro same
  have coordinate : i.val = 18 := congrArg (fun j : Fin 19 => j.val) same
  have inside := i.isLt
  omega

theorem Layout.output_select_apart (layout : Layout) (mode : Mode) :
    Disjoint (footprint layout.output.address) (mode.writes layout.guard) := by
  cases mode
  · exact Finset.disjoint_union_right.mpr ⟨
      Finset.disjoint_union_right.mpr ⟨(layout.output_guard_apart 11).symm, (layout.output_guard_apart 12).symm⟩,
      Finset.disjoint_union_right.mpr ⟨(layout.output_guard_apart 8).symm,
        Finset.disjoint_union_right.mpr ⟨(layout.output_guard_apart 9).symm, (layout.output_guard_apart 13).symm⟩⟩⟩
  · exact (layout.output_guard_apart 11).symm

variable {nc ec mc ac tc rc cap : ℕ}
variable {term : NativeTermArena.Layout nc ec} {map : Region mc} {layout : Layout}
variable {agenda : NativeAgendaRecords.Layout ac} {trail : NativeAgendaRecords.Layout tc}
variable {roots : Region rc} {table : Region cap} {terms : PackedTerms.Arena}
variable {all : Array Word} {limit : all.size ≤ rc} {before after : Native}

structure Geometry (layout : Layout) (term : NativeTermArena.Layout nc ec) (map : Region mc)
    (agenda : NativeAgendaRecords.Layout ac) (trail : NativeAgendaRecords.Layout tc) (roots : Region rc) (table : Region cap) : Prop where
  memory : External layout.region term map agenda trail
  roots : Separated layout.region roots
  table : Separated layout.region table

abbrev effects (layout : Layout) (before after : Native) :=
  X86StateFrame.Frame NativeMaskOutput.clobbers (footprint layout.output.address) before after

theorem Geometry.keep_roots (space : Geometry layout term map agenda trail roots table)
    (held : Held layout.rootDescriptor roots all before) (run : effects layout before after) :
    Held layout.rootDescriptor roots all after :=
  ⟨held.descriptor.kept run (layout.output_root_apart 16) (layout.output_root_apart 17),
    held.words.kept run (fun i => Covered.separate space.roots.symm (Covered.word roots i) layout.covered)⟩

private theorem Geometry.graph (space : Geometry layout term map agenda trail roots table)
    (held : NativeTermArena.Ready term terms before) (run : effects layout before after) : NativeTermArena.Ready term terms after :=
  held.kept run (fun i j => Covered.separate space.memory.nodes.symm (Covered.node term i j) layout.covered)
    (fun i => Covered.separate space.memory.edges.symm (Covered.edge term i) layout.covered)

theorem Geometry.keep_stable (space : Geometry layout term map agenda trail roots table) {needle : Word} {words : Array Word}
    (held : Stable term map layout.guard agenda trail table terms needle words before) (run : effects layout before after) :
    Stable term map layout.guard agenda trail table terms needle words after :=
  ⟨⟨space.graph held.scratch.sourceReady run, (run.lookup 4 (by decide)).trans held.scratch.stack,
    fun i n e => (held.scratch.saved i n e).preserved run (layout.output_guard_apart _),
    held.scratch.pool.preserved run (Covered.separate space.memory.agenda.symm (Covered.metadata agenda 1) layout.covered),
    held.scratch.agendaLimit.preserved run (Covered.separate space.memory.agenda.symm (Covered.metadata agenda 2) layout.covered),
    held.scratch.trailLimit.preserved run (Covered.separate space.memory.trail.symm (Covered.metadata trail 2) layout.covered),
    (run.lookup 12 (by decide)).trans held.scratch.zero, (run.lookup 13 (by decide)).trans held.scratch.one⟩,
   ⟨held.directory.pattern.preserved run (layout.output_guard_apart 11),
    held.directory.pointer.preserved run (layout.output_guard_apart 12),
    held.directory.count.preserved run (layout.output_guard_apart 13),
    held.directory.occurrences.kept run (fun i => Covered.separate space.table.symm (Covered.word table i) layout.covered)⟩⟩

theorem Geometry.select_stack {view : View all} {mode : Mode}
    (held : Ready term map layout.rootDescriptor agenda trail roots all limit terms view before mode) :
    lookup before 4 = some layout.guard.pointer := by
  cases held with
  | first h =>
    have a := layout.rootDescriptor.solver.substitution_pointer
    have b := layout.rootDescriptor.solver_pointer
    have c := NativeGuardInstall.guard_pointer layout.rootDescriptor
    exact ((a.trans b).trans c.symm) ▸ h.staging.pointer
  | reuse _ _ h => exact h.scratch.stack

theorem Geometry.keep_select {view : View all} {mode : Mode}
    (space : Geometry layout term map agenda trail roots (view.region roots limit))
    (held : Ready term map layout.rootDescriptor agenda trail roots all limit terms view before mode)
    (run : effects layout before after) :
    Ready term map layout.rootDescriptor agenda trail roots all limit terms view after mode := by
  cases held with
  | first h =>
    have staged := h.staging.kept run (by decide) (fun i => by
      rw [layout.rootDescriptor.solver.substitution_cell, layout.rootDescriptor.cell_of_solver]
      exact layout.output_root_apart _)
    have aux := h.aux
    have last := aux.trailPtr
    rw [layout.rootDescriptor.cell_of_solver] at last
    exact .first ⟨h.sameFrame, space.graph h.graphReady run, space.keep_roots h.roots run, staged,
      ⟨aux.pool.preserved run (Covered.separate space.memory.agenda.symm (Covered.metadata agenda 1) layout.covered),
        aux.agendaLimit.preserved run (Covered.separate space.memory.agenda.symm (Covered.metadata agenda 2) layout.covered),
        aux.trailLimit.preserved run (Covered.separate space.memory.trail.symm (Covered.metadata trail 2) layout.covered),
        by rw [layout.rootDescriptor.cell_of_solver]; exact last.preserved run (layout.output_root_apart _)⟩,
      h.savedAgenda.preserved run (layout.output_guard_apart 10),
      (run.lookup 12 (by decide)).trans h.zero, (run.lookup 13 (by decide)).trans h.one⟩
  | reuse old roots stable => exact .reuse old (space.keep_roots roots run) (space.keep_stable stable run)

end Mettapedia.Machines.TIsa.StoreInstructions.NativeObserverScratch

end
