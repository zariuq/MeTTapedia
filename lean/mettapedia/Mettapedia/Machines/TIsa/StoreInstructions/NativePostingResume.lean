module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePostingCursor
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeRegisterLiterals
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeResolveTest

/-!
# The native back edge to a saved posting cursor

The return reinstalls the cursor pointer and unit register.
The header's position is already the next posting. No
store is needed to get back to the parent.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePostingResume

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedScalar (Code)
open NativePostingCursor (Header)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

def emit (header : Header) (start next : ℕ) : List ℕ :=
  X86PlacedWideImmediate.bytes 6 header.pointer ++ NativeResolveTest.returnCode 13 1 (start + 10) next

theorem emit_size (header : Header) (start next : ℕ) : (emit header start next).length = 21 := rfl

structure Placed (header : Header) (image : NativeImage.View) (start next : ℕ) : Prop where
  restoreFits : start + 10 ≤ image.size
  restore : Code image start (X86PlacedWideImmediate.bytes 6 header.pointer)
  jump : NativeResolveTest.ReturnPlaced image 13 1 (start + 10) next

theorem placed_of_emitted (header : Header) (image : NativeImage.View) (start next : ℕ)
    (extent : start + 21 ≤ image.size) (target : next ≤ image.size) (short : image.size < 2 ^ 31)
    (code : Code image start (emit header start next)) : Placed header image start next := by
  obtain ⟨put, rest⟩ := NativeWords.code_append (show Code image start
    (X86PlacedWideImmediate.bytes 6 header.pointer ++ _) from code)
  exact ⟨by omega, put, NativeResolveTest.return_placed image 13 1 (start + 10) next extent target short rest⟩

abbrev clobbers : Finset Register := {.rsi, .r13, .rip}
theorem clobbers_data : clobbers ⊆ dataRegisters := by decide
noncomputable abbrev handlers := X86IndexedAddress.handlers

theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start next : ℕ} {before : Native}
    (header : Header) (point : At image before base start) (code : Placed header image start next) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 3).run before = .ok () after ∧ X86StateFrame.Frame clobbers ∅ before after ∧
      lookup after 6 = some header.pointer ∧ lookup after 13 = some 1 ∧ Nonempty (At image after base next) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨loaded, tore, first, visible, ⟨onward⟩⟩ :=
    NativeRegisterLiterals.fetched other extra vector point [⟨6, header.pointer⟩] code.restoreFits code.restore
      (fun _ => none) (NativeRegisterCopies.Ready.empty before)
  obtain ⟨after, jumped, second, one, point⟩ :=
    NativeResolveTest.fetched_return other extra vector onward 13 1 code.jump
  have allowed : NativeRegisterLiterals.clobbers [⟨6, header.pointer⟩] ∪ NativeResolveTest.returnClobbers 13 ⊆ clobbers := by
    change (({Register.rsi, Register.rip} : Finset Register) ∪ ∅) ∪ {.r13, .rip} ⊆ clobbers
    decide
  have combined : X86StateFrame.Frame clobbers ∅ before after :=
    (first.trans second).mono allowed (by simp)
  exact ⟨after, X86FuelPrefix.fetches_then 1 2 before loaded after tore jumped, combined,
    (second.lookup 6 (by decide)).trans (visible 6 _ rfl), one, point⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativePostingResume
