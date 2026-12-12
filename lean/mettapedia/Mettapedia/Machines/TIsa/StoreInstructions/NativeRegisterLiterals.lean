module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeRegisterCopies

/-!
# Fetched initialization of a continuation's registers

Instructions may clobber the addresses their successors
need. Literal initialization installs those inputs without
relying on their earlier register values. Later writes to
the same register take precedence, exactly as in the image.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeRegisterLiterals

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedScalar (Code)
open NativeRegisterCopies (Native Ready Values)
local instance : MemoryPrimitives := X86Memory.ordinary

structure Literal where
  register : Fin 16
  value : Word

def emit : List Literal → List ℕ
  | [] => []
  | item :: later => X86PlacedWideImmediate.bytes item.register item.value ++ emit later

theorem emit_size (items : List Literal) : (emit items).length = 10 * items.length := by
  induction items with
  | nil => rfl
  | cons item later ih =>
    simp only [emit, List.length_append, show (X86PlacedWideImmediate.bytes item.register item.value).length = 10 from rfl,
      ih, List.length_cons]
    omega

def install : List Literal → Values → Values
  | [], values => values
  | item :: later, values => install later (Function.update values item.register (some item.value))

def clobbers : List Literal → Finset Register
  | [] => ∅
  | item :: later => X86Immediate32.writes item.register ∪ clobbers later

theorem clobbers_data (items : List Literal) : clobbers items ⊆ dataRegisters := by
  induction items with
  | nil => exact Finset.empty_subset _
  | cons item later ih => exact Finset.union_subset (X86Immediate32.writes_data item.register) ih

noncomputable abbrev handlers := X86IndexedAddress.handlers

private theorem general_register_not_pointer (register : Fin 16) : key register ≠ Register.rip := by
  revert register
  decide +kernel

theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start : ℕ} {before : Native}
    (point : At image before base start) (items : List Literal) (extent : start + 10 * items.length ≤ image.size)
    (code : Code image start (emit items)) (values : Values) (known : Ready values before) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches items.length).run before = .ok () after ∧
      X86StateFrame.Frame (clobbers items) ∅ before after ∧ Ready (install items values) after ∧
      Nonempty (At image after base (start + 10 * items.length)) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  induction items generalizing start before values with
  | nil =>
    exact ⟨before, X86FuelPrefix.fetches_zero _, X86StateFrame.Frame.refl _ _ _, known, ⟨by simpa using point⟩⟩
  | cons item later ih =>
    obtain ⟨head, tail⟩ := NativeWords.code_append (show Code image start
      (X86PlacedWideImmediate.bytes item.register item.value ++ emit later) from code)
    have available : start + 10 + 10 * later.length ≤ image.size := by
      rw [List.length_cons, Nat.mul_add, Nat.mul_one] at extent
      omega
    obtain ⟨middle, loaded, changed, read, ⟨next⟩⟩ :=
      X86PlacedWideImmediate.materializes (X86FrameLoad.linkedHandlers (handlers other extra))
        vector point (by omega) item.register item.value head
    have linked : X86FrameStore.linkedHandlers (X86FrameLoad.linkedHandlers (handlers other extra)) = handlers other extra := rfl
    rw [linked] at loaded
    have first := X86StateFrame.registerOnly changed
    have nextValues : Ready (Function.update values item.register (some item.value)) middle := by
      intro r word dec
      by_cases same : r = item.register
      · subst r
        rw [Function.update_self] at dec
        exact Option.some.inj dec ▸ read
      · rw [Function.update_of_ne same] at dec
        have outside : key r ∉ X86Immediate32.writes item.register := by
          simp only [X86Immediate32.writes, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun equal => same (key_injective equal), general_register_not_pointer r⟩
        exact (first.lookup r outside).trans (known r word dec)
    obtain ⟨after, more, framed, settled, endpoint⟩ := ih next available tail _ nextValues
    have all : X86StateFrame.Frame (clobbers (item :: later)) ∅ before after :=
      (first.trans framed).mono (Finset.Subset.refl _) (by simp)
    refine ⟨after, ?_, all, settled, ?_⟩
    · simpa only [List.length_cons, Nat.add_comm] using X86FuelPrefix.fetches_then 1 later.length before middle after loaded more
    · simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using endpoint

end Mettapedia.Machines.TIsa.StoreInstructions.NativeRegisterLiterals
