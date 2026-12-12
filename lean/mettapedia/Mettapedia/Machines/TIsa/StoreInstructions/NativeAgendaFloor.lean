module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeBindingMemory

/-!
# A live equation prefix is not solver scratch

An agenda count is mutable. The records below a saved
extent are not: preparation and solving may extend the
arena and move a cursor, but a suspended alternative
can still read its own prefix afterward.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeAgendaFloor

open _root_.X86Registers (Register)
open X86PlacedMemory (footprint)
open NativeArenaGeometry (Region)
open NativeAgendaRecords (Records)
open NativeAgendaRecords renaming Layout → PackedLayout
open NativeBindingSelection (Separated)
open NativeSubstitutionMemory (Includes)
open MemoryBinding (Native)

variable {capacity : ℕ} {layout : PackedLayout capacity} {floor ceiling : ℕ} {bytes : Finset ℕ}

def Keeps (layout : PackedLayout capacity) (floor : ℕ) (bytes : Finset ℕ) : Prop :=
  ∀ (index : Fin capacity), index.val < floor → ∀ field : Fin 3,
    Disjoint (footprint ((layout.record index).cell field).address) bytes

theorem Keeps.weaken (kept : Keeps layout ceiling bytes) (bound : floor ≤ ceiling) : Keeps layout floor bytes :=
  fun i below j => kept i (below.trans_le bound) j

theorem Keeps.empty (layout : PackedLayout capacity) (floor : ℕ) : Keeps layout floor ∅ :=
  by intro; simp

theorem Keeps.union {more : Finset ℕ} (first : Keeps layout floor bytes) (second : Keeps layout floor more) :
    Keeps layout floor (bytes ∪ more) :=
  fun i before j => Finset.disjoint_union_right.mpr ⟨first i before j, second i before j⟩

theorem saved {arena : PackedEquations.Arena} {before after : Native} {registers : Finset Register}
    (records : Records layout arena before) (frame : X86StateFrame.Frame registers bytes before after)
    (kept : Keeps layout arena.size bytes) : Records layout arena after :=
  ⟨records.fits, fun i j => (records.node i j).preserved frame (kept ⟨i.val, i.isLt.trans_le records.fits⟩ i.isLt j)⟩

theorem pending (staged : NativeAgendaLoop.Within layout floor ceiling bytes) :
    Keeps layout floor bytes := by
  intro i before j
  exact NativePendingFill.Within.separate staged _ (fun k field lo _ => layout.records_apart i k (before.trans_le lo) j field)

theorem header (layout : PackedLayout capacity) (floor : ℕ) :
    Keeps layout floor (NativeBindingPublish.header layout) :=
  fun i _ j => (layout.header_apart i j).symm

variable {trailCapacity : ℕ} {trail : PackedLayout trailCapacity}

theorem trail_header (apart : Separated layout.words trail.words) :
    Keeps layout floor (NativeBindingPublish.header trail) :=
  fun i _ j => NativeBindingMemory.record_header_apart apart i j

theorem headers (apart : Separated layout.words trail.words) :
    Keeps layout floor (NativeBindingPublish.written layout trail) :=
  (trail_header apart).union (header layout floor)

theorem trail_records {lo hi : ℕ} (apart : Separated layout.words trail.words)
    (written : NativeAgendaLoop.Within trail lo hi bytes) : Keeps layout floor bytes := by
  intro index _ field
  apply NativePendingFill.Within.separate written
  intro k j _ _
  exact layout.words.separate_arenas trail.words apart (3 * (index.val + 1)) 3 (3 * (k.val + 1)) 3
    (by decide) (by decide) (by have := index.isLt; omega) (by have := k.isLt; omega)
    (by decide) (by decide) field j

theorem graph {nc ec mc : ℕ} {term : NativeTermArena.Layout nc ec} {map : Region mc}
    {frame : NativeTrailReserve.Descriptor} {image : NativeImage.View} {base : BitVec 48}
    (space : NativeBindingMemory.Geometry term map frame layout trail image base)
    (written : Includes term map frame.substitution bytes) :
    Keeps layout floor bytes := by
  intro index _ field
  have bound := index.isLt
  exact space.substitute.agenda_slice_apart (3 * (index.val + 1)) 3 (by decide) (by omega) (by decide) field written

end Mettapedia.Machines.TIsa.StoreInstructions.NativeAgendaFloor
