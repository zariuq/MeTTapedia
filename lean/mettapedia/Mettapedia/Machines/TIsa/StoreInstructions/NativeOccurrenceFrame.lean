module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePackedOccurrence

/-!
# The occurrence snapshot survives premise writes

The directory layout is static across the premise tape.
Read evidence for that layout is transported across each
private write. A subsequent MATCH therefore uses the
same occurrence snapshot, without requiring an independent
copy or another initialization of the occurrence banks.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeOccurrenceFrame

open _root_.X86Registers
open X86PlacedMemory (Reads footprint)
open NativePackedOccurrence (Prepared Bank wordAt)
open MemoryBinding (Native)

variable {packed : PackedOccurrences.Layout}

structure Placement (packed : PackedOccurrences.Layout) where
  header : NativeCandidateLookup.Layout packed.occurrences.size
  banks : Fin packed.occurrences.size → Bank

def placement {before : Native} (prepared : Prepared packed before) : Placement packed :=
  ⟨prepared.lookupCode, prepared.banks⟩

structure Placement.Ready (layout : Placement packed) (state : Native) : Prop where
  directory : layout.header.Represents (fun i => (layout.banks i).pointer) state
  identity : ∀ i, Reads state (wordAt (layout.banks i) 0).cell.address (packed.occurrences[i.val]).1
  term : ∀ i, Reads state (wordAt (layout.banks i) 1).cell.address (packed.occurrences[i.val]).2

def Placement.Prepared {before : Native} (layout : Placement packed) (held : layout.Ready before) :
    Prepared packed before :=
  ⟨layout.header, layout.banks, held.directory, held.identity, held.term⟩

theorem Placement.agrees {before : Native} (layout : Placement packed) (held : layout.Ready before) :
    placement (layout.Prepared held) = layout := by cases layout; rfl

theorem prepared {before : Native} (snapshot : Prepared packed before) : (placement snapshot).Ready before :=
  ⟨snapshot.resident, snapshot.identity, snapshot.term⟩

structure Placement.Apart (layout : Placement packed) (bytes : Finset ℕ) : Prop where
  count : Disjoint (footprint layout.header.countCell.address) bytes
  directory : ∀ i, Disjoint (footprint (layout.header.directory.cell i).address) bytes
  identity : ∀ i, Disjoint (footprint (wordAt (layout.banks i) 0).cell.address) bytes
  term : ∀ i, Disjoint (footprint (wordAt (layout.banks i) 1).cell.address) bytes

theorem Placement.Apart.mono {layout : Placement packed} {a b : Finset ℕ}
    (separate : layout.Apart b) (within : a ⊆ b) : layout.Apart a :=
  ⟨separate.count.mono_right within, fun i => (separate.directory i).mono_right within,
    fun i => (separate.identity i).mono_right within, fun i => (separate.term i).mono_right within⟩

theorem Placement.Ready.kept {layout : Placement packed} {before after : Native}
    {regs : Finset Register} {bytes : Finset ℕ}
    (ready : layout.Ready before) (frame : X86StateFrame.Frame regs bytes before after) (safe : layout.Apart bytes) :
    layout.Ready after :=
  ⟨⟨ready.directory.countRead.preserved frame safe.count,
      fun i => (ready.directory.pointerRead i).preserved frame (safe.directory i)⟩,
    fun i => (ready.identity i).preserved frame (safe.identity i),
    fun i => (ready.term i).preserved frame (safe.term i)⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeOccurrenceFrame
