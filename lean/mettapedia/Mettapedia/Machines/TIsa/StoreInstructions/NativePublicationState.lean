module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeObservationFrame
public import Mettapedia.Machines.TIsa.StoreInstructions.NativePublicationInputs
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeWorldPublication

@[expose] public section

/-!
# Publication state outside the trial's writable areas

The public root, original occurrence snapshot, held
equation tapes, and private continuation inputs are separate
read obligations. They can be carried across either phase
by showing where the phase writes.
-/

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePublicationState

open _root_.X86Registers X86RegisterRefinement
open X86PlacedMemory (footprint)
open NativeArenaGeometry (Region)
open NativeBindingRootMemory (External)
open NativeBindingSelection (Separated)
open NativeObservationFrame (Protected Outside)
open NativePublicationInputs (Bank Values)
open NativeObserverInstruction (Banks)
open NativePreparation (AddressMap Represents Native)
open NativeWorldPublication (Snapshot Catalog ReadsWorld KeepsRecords)
local instance : MemoryPrimitives := X86Memory.ordinary

variable {oldBase : Word} {oldCap newCap : ℕ} {old : AddressMap oldBase}
variable {oldEq : NativeAgendaRecords.Layout oldCap} {newEq : NativeAgendaRecords.Layout newCap}
variable {root : BitVec 48} {before target : Snapshot} {catalog : Catalog} {bank : Bank} {values : Values}

structure Addresses (old : AddressMap oldBase) (root : BitVec 48) (oldEq : NativeAgendaRecords.Layout oldCap)
    (newEq : NativeAgendaRecords.Layout newCap) (safe : BitVec 48 → Prop) : Prop where
  root : safe root
  original : ∀ slot, safe (old.addr slot)
  oldCount : safe (oldEq.header.cell 0).address
  oldRecords : ∀ i j, safe ((oldEq.record i).cell j).address
  newCount : safe (newEq.header.cell 0).address
  newRecords : ∀ i j, safe ((newEq.record i).cell j).address

theorem Addresses.map {safe next : BitVec 48 → Prop}
    (addresses : Addresses old root oldEq newEq safe) (preserve : ∀ address, safe address → next address) :
    Addresses old root oldEq newEq next :=
  ⟨preserve _ addresses.root, fun slot => preserve _ (addresses.original slot),
    preserve _ addresses.oldCount, fun i j => preserve _ (addresses.oldRecords i j),
    preserve _ addresses.newCount, fun i j => preserve _ (addresses.newRecords i j)⟩

structure Resident (bank : Bank) (values : Values) (old : AddressMap oldBase) (root : BitVec 48)
    (oldEq : NativeAgendaRecords.Layout oldCap) (newEq : NativeAgendaRecords.Layout newCap)
    (catalog : Catalog) (before target : Snapshot) (state : Native) : Prop where
  inputs : NativePublicationInputs.Resident bank values state
  data : Represents old state before.data
  visible : ReadsWorld catalog state root before
  oldKnowledge : NativeAgendaRecords.Ready oldEq before.equations.storage state
  newKnowledge : NativeAgendaRecords.Ready newEq target.equations.storage state

theorem Resident.preserved {start stop : Native} {regs : Finset Register} {bytes : Finset ℕ}
    (resident : Resident bank values old root oldEq newEq catalog before target start)
    (frame : X86StateFrame.Frame regs bytes start stop)
    (same : Addresses old root oldEq newEq (fun address => Disjoint (footprint address) bytes))
    (inputSpace : ∀ i : Fin 24, 19 ≤ i.val → Disjoint (footprint (bank.cell i).address) bytes) :
    Resident bank values old root oldEq newEq catalog before target stop := by
  have readRoot : ReadsWorld catalog stop root before := by
    obtain ⟨handle, read, selected⟩ := resident.visible
    exact ⟨handle, read.preserved frame same.root, selected⟩
  exact ⟨resident.inputs.kept frame inputSpace,
    fun slot value read => (resident.data slot value read).preserved frame (same.original slot), readRoot,
    KeepsRecords.preserved ⟨same.oldCount, same.oldRecords⟩ frame resident.oldKnowledge,
    KeepsRecords.preserved ⟨same.newCount, same.newRecords⟩ frame resident.newKnowledge⟩

variable {nc ec mc ac tc b n : ℕ}
variable {term : NativeTermArena.Layout nc ec} {map : Region mc}
variable {agenda : NativeAgendaRecords.Layout ac} {trail : NativeAgendaRecords.Layout tc}
variable {banks : Banks b n} {used : List (Fin b)}

theorem input_protected (bank : Bank) (outside : External bank.region term map agenda trail)
    (masks : ∀ i ∈ used, Separated bank.region (banks i)) (i : Fin 24) (kept : 19 ≤ i.val) :
    Protected term map bank.scratch agenda trail banks used (footprint (bank.cell i).address) := by
  have here := bank.slot_covered i
  exact ⟨Outside.of_regions outside.nodes here, Outside.of_regions outside.edges here, Outside.of_regions outside.map here,
    fun covered => bank.prefix_away covered i kept, Outside.of_regions outside.agenda here, Outside.of_regions outside.trail here,
    fun j active => Outside.of_regions (masks j active) here⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativePublicationState

end
