module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePortScope
public import Mettapedia.Machines.TIsa.StoreInstructions.NativePostingOpen

/-!
# Enter a new depth without reusing its old cursor

The child entry initializes its own cursor from the
indexed directory, not from the previous sibling's
position. It keeps the new local match and the existing
arena prefix. Return uses the parent's separate header.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePortEnter

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Reads Controls CodeApart footprint)
open X86PlacedScalar (Code)
open NativeArenaGeometry (Region)
open NativePortScope (Port Ready)
open NativePostingOpen (Directory Pair pairAt)
open NativePostingWindow (Resident)
open PackedEquations (Arena)
open FiringPremiseTape (Entry)
open NativeEquationAppend (Represents location)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

variable {packed : PackedOccurrences.Layout} {index : PackedIndex.Layout}
variable {queryKey postsCap dirCap capacity : ℕ} {arena : Arena} {slot : Word}
variable {port : Port packed index queryKey postsCap slot capacity arena}
variable {σ : LPSignature}

theorem key_fits {directory : Region dirCap} {state : Native} (ready : Directory directory index state)
    (port : Port packed index queryKey postsCap slot capacity arena) : 2 * queryKey + 2 ≤ dirCap := by
  have live := (Array.getElem?_eq_some_iff.mp port.window.located).1
  have fits := ready.fits
  omega

def setup (port : Port packed index queryKey postsCap slot capacity arena) (entry : Pair) : List NativeRegisterLiterals.Literal :=
  [⟨6, port.header.pointer⟩, ⟨7, entry.pointer⟩, ⟨2, port.postings.pointer⟩, ⟨12, 0⟩, ⟨13, 1⟩]

def emit (port : Port packed index queryKey postsCap slot capacity arena) (entry : Pair) : List ℕ :=
  NativeRegisterLiterals.emit (setup port entry) ++ NativePostingOpen.emit

theorem emit_size (port : Port packed index queryKey postsCap slot capacity arena) (entry : Pair) :
    (emit port entry).length = 89 := rfl

def bytes (port : Port packed index queryKey postsCap slot capacity arena) : Finset ℕ :=
  NativeStores.written (NativePostingOpen.writes port.header port.postings port.window)

abbrev firstRegisters : Finset Register := {.rsi, .rdi, .rdx, .r12, .r13, .rip}
abbrev clobbers := firstRegisters ∪ NativePostingOpen.clobbers
theorem clobbers_data : clobbers ⊆ dataRegisters :=
  Finset.union_subset (by decide) NativePostingOpen.clobbers_data
noncomputable abbrev handlers := X86IndexedAddress.handlers

structure Earlier (port : Port packed index queryKey postsCap slot capacity arena) (entry : Entry σ)
    (parent : Word) (before : Native) : Prop where
  head : Reads before port.body.previous.cell.address parent
  uses : port.body.uses.Represents before entry
  records : Represents port.body.bank arena before
  snapshot : port.body.placement.Ready before
  postings : Resident port.postings index before

structure Apart (port : Port packed index queryKey postsCap slot capacity arena) : Prop where
  head : Disjoint (footprint port.body.previous.cell.address) (bytes port)
  uses : ∀ spot ∈ port.body.uses.taken ++ port.body.uses.read, Disjoint (footprint spot.cell.address) (bytes port)
  records : ∀ i : Fin capacity, i.val < arena.size → ∀ field,
    Disjoint (footprint (location port.body.bank i field)) (bytes port)
  snapshot : port.body.placement.Apart (bytes port)
  postings : ∀ i : Fin postsCap, Disjoint (footprint ((port.postings.wordCell i).cell 0).address) (bytes port)

theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start : ℕ} {before : Native}
    (port : Port packed index queryKey postsCap slot capacity arena) (area : Region dirCap)
    (ready : Directory area index before)
    (entry : Entry σ) (parent : Word) (earlier : Earlier port entry parent before) (outside : Apart port)
    (point : At image before base start) (controls : Controls before) (extent : start + 89 ≤ image.size)
    (code : Code image start (emit port (pairAt area queryKey (key_fits ready port))))
    (safe : CodeApart image base (bytes port)) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 11).run before = .ok () after ∧
      X86StateFrame.Frame clobbers (bytes port) before after ∧ Ready port entry parent 0 after ∧
      lookup after 6 = some port.header.pointer ∧ lookup after 13 = some 1 ∧ Nonempty (At image after base (start + 89)) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  let pair := pairAt area queryKey (key_fits ready port)
  obtain ⟨_, directoryOffset, count⟩ := ready.entry port.window
  obtain ⟨opening, portBytes⟩ := NativeWords.code_append (show Code image start
    (NativeRegisterLiterals.emit (setup port pair) ++ NativePostingOpen.emit) from code)
  have installed : NativePostingOpen.Placed image (start + 50) :=
    NativePostingOpen.placed_of_emitted image (start + 50) extent portBytes
  obtain ⟨restored, read, frame, values, ⟨atOpen⟩⟩ :=
    NativeRegisterLiterals.fetched other extra vector point (setup port pair) (show start + 50 ≤ image.size by omega)
      opening (fun _ => none) (NativeRegisterCopies.Ready.empty before)
  have allowed : NativeRegisterLiterals.clobbers (setup port pair) ⊆ firstRegisters := by
    simp only [setup, NativeRegisterLiterals.clobbers, X86Immediate32.writes, Finset.union_subset_iff, Finset.empty_subset, and_true]
    decide
  have first := frame.mono allowed (Finset.Subset.refl _)
  have fresh : Resident port.postings index restored := earlier.postings.kept first (by intro; simp)
  obtain ⟨after, ran, effect, cursor, endpoint⟩ :=
    NativePostingOpen.fetched other extra vector port.window port.postings pair port.header atOpen
      (controls.transport first (by decide)) installed (values 7 _ rfl) (values 6 _ rfl) (values 2 _ rfl) (values 12 _ rfl)
      (directoryOffset.preserved first (by simp)) (count.preserved first (by simp)) fresh safe outside.postings
  have whole : X86StateFrame.Frame clobbers (bytes port) before after := by
    have together := first.trans effect
    rw [Finset.empty_union] at together
    exact together
  exact ⟨after, X86FuelPrefix.fetches_then 5 6 before restored after read ran, whole,
    ⟨cursor, earlier.snapshot.kept whole outside.snapshot, earlier.head.preserved whole outside.head,
      NativeRoleGate.Ports.preserved earlier.uses whole outside.uses,
      ⟨earlier.records.1, fun i node known field =>
        (earlier.records.2 i node known field).preserved whole (outside.records i (Array.getElem?_eq_some_iff.mp known).1 field)⟩⟩,
    (effect.lookup 6 (by decide)).trans (values 6 _ rfl),
    (effect.lookup 13 (by decide)).trans (values 13 _ rfl), endpoint⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativePortEnter
