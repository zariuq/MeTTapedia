module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeCollectMemory

@[expose] public section

/-!
# Set the private destination of one collection

Each collection can be assigned a different mask bank. Only
the pointer is overwritten. A previous mask remains readable
without consulting this pointer again.
-/

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeMaskOutput

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls Reads CodeApart Cell Encoding footprint)
open X86PlacedScalar (Code)
open NativeArenaGeometry (Region)
open NativeGuardWorkspace (Frame)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

def displacement : BitVec 32 := 144
def encoding : Encoding := .direct 6 (by decide) (by decide)
private def wire : NativeWords.Wiring := ⟨6, by decide, by decide, encoding, 0, by decide, by decide⟩

def emit (base : Word) : List ℕ :=
  NativeGuardOperands.stackCode ++ (X86PlacedWideImmediate.bytes 0 base ++ encoding.bytes 0 displacement)

theorem emit_size (base : Word) : (emit base).length = 20 := rfl

structure Placed (image : NativeImage.View) (start : ℕ) (output : Word) : Prop where
  extent : start + 20 ≤ image.size
  stack : Code image start NativeGuardOperands.stackCode
  output : Code image (start + 3) (X86PlacedWideImmediate.bytes 0 output)
  stores : Code image (start + 13) (encoding.bytes 0 displacement)

theorem placed_of_emitted (image : NativeImage.View) (start : ℕ) (output : Word)
    (extent : start + 20 ≤ image.size) (code : Code image start (emit output)) : Placed image start output := by
  obtain ⟨stack, rest⟩ := NativeWords.code_append (show Code image start (NativeGuardOperands.stackCode ++ _) from code)
  obtain ⟨output, stores⟩ := NativeWords.code_append rest
  exact ⟨extent, stack, output, stores⟩

noncomputable abbrev handlers := X86IndexedAddress.handlers
abbrev clobbers : Finset Register := {.rax, .rsi, .rip}
theorem clobbers_data : clobbers ⊆ dataRegisters := by decide

theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start : ℕ} {before : Native} {frame : Frame}
    (pointer : Cell frame.pointer displacement) (output : Word)
    (code : Placed image start output) (point : At image before base start) (controls : Controls before)
    (stack : lookup before 4 = some frame.pointer) (safe : CodeApart image base (footprint pointer.address)) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 3).run before = .ok () after ∧
      X86StateFrame.Frame clobbers (footprint pointer.address) before after ∧
      Reads after pointer.address output ∧ Nonempty (At image after base (start + 20)) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  have extent := code.extent
  obtain ⟨a, opened, moved, address, ⟨atValue⟩⟩ := X86PlacedRegisterMove.executes
    (handlers other extra) vector point (by omega) 4 6 frame.pointer stack code.stack
  have prior := X86StateFrame.registerOnly moved
  obtain ⟨b, emitted, valueFrame, known, ⟨atStore⟩⟩ := (NativeWords.Source.literal (oldBase := frame.pointer) output).fetch
    (handlers other extra) vector wire output atValue (controls.transport prior (by decide)) address rfl
    (show start + 13 ≤ image.size by omega) code.output
  have ready := prior.trans valueFrame
  have linked : NativeWords.handlers (handlers other extra) = handlers other extra := rfl
  rw [linked] at emitted
  obtain ⟨after, wrote, wroteFrame, saved, endpoint⟩ := X86PlacedMemory.stores
    (handlers other extra) vector (show At image b base (start + 13) from atStore)
    (controls.transport ready (by decide)) encoding 0 displacement frame.pointer output pointer
    ((valueFrame.lookup 6 (by decide)).trans address) known extent code.stores safe
  have exact : X86StateFrame.Frame clobbers (footprint pointer.address) before after :=
    (ready.trans wroteFrame).mono (by decide) (by simp)
  exact ⟨after, X86FuelPrefix.fetches_then 2 1 before b after
    (X86FuelPrefix.fetches_then 1 1 before a b opened emitted) wrote, exact, saved, endpoint⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeMaskOutput

end
