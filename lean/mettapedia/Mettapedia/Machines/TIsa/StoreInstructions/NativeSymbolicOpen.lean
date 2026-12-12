module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeEquationAgenda
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeRoleGate
public import Mettapedia.Machines.TIsa.X86IndexedAddress

/-!
# OPEN starts a fresh local chain

Opening a level clears its equation handle, not the
equation arena. Other levels can keep their handles.
There are no selected occurrences in the new level.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeSymbolicOpen

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls CodeApart Reads footprint)
open X86PlacedScalar (Code)
open NativeRoleGate (Ports WordAt)
open PackedEquations (Arena)
open NativeEquationAppend (Bank Represents)
open MemoryBinding (Native storeEncoding)
local instance : MemoryPrimitives := X86Memory.ordinary

def emit (offset : BitVec 32) : List ℕ := storeEncoding.bytes 12 offset

theorem emit_size (offset : BitVec 32) : (emit offset).length = 7 := rfl

abbrev clobbers : Finset Register := {.rip}
theorem clobbers_data : clobbers ⊆ dataRegisters := by decide
noncomputable abbrev handlers := X86IndexedAddress.handlers

def emptyUses (slot : Word) : Ports slot := ⟨[], []⟩

universe u p
variable {σ : LPSignature.{u,u,p,u}} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start : ℕ} {before : Native} {slot : Word} {capacity : ℕ}
    (first : WordAt slot) (bank : Bank capacity) (arena : Arena)
    (records : Represents bank arena before)
    (separate : ∀ i j, Disjoint (footprint (NativeEquationAppend.location bank i j)) (footprint first.cell.address))
    (codeApart : CodeApart image base (footprint first.cell.address))
    (point : At image before base start) (controls : Controls before)
    (slotRead : lookup before 6 = some slot) (zero : lookup before 12 = some 0)
    (extent : start + 7 ≤ image.size) (code : Code image start (emit first.offset))
    (knowledge : SymbolicExecution.Equations σ) (st : SymbolicExecution.Frame σ) (level : ℕ) :
    let next := st.setLevel level (SymbolicExecution.initial σ)
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 1).run before = .ok () after ∧
      X86StateFrame.Frame clobbers (footprint first.cell.address) before after ∧
      executeInstructionWith (SymbolicExecution.profile knowledge).step st (.transform (.open level)) = .ok next ∧
      Represents bank arena after ∧ Reads after first.cell.address 0 ∧
      (emptyUses slot).Represents after (next.levels level) ∧ Nonempty (At image after base (start + 7)) := by
  obtain ⟨after, wrote, frame, root, ⟨next⟩⟩ :=
    X86PlacedMemory.stores (handlers other extra) vector point controls storeEncoding 12 first.offset
      slot 0 first.cell slotRead zero extent code codeApart
  refine ⟨after, wrote, frame, rfl, records.preserved frame separate, root, ?_, ⟨next⟩⟩
  simp only [StoreInstructions.State.setLevel, Function.update_self, emptyUses, SymbolicExecution.initial,
    NativeRoleGate.Ports.Represents, NativeRoleGate.resident]
  exact ⟨.nil, .nil⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeSymbolicOpen
