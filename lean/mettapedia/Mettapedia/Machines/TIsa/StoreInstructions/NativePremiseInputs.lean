module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseStep

/-!
# A register allocation for successive premise instructions

The candidate directory and its header need not survive an
instruction. Reloading them is distinct from preserving
the selected equations and use records. The equation
destination, new handle, and local level survive the
lookup, role test, and operand loads.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseInputs

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedScalar (Code)
open X86PlacedMemory (Reads)
open PackedEquations (Arena)
open NativeEquationAppend (Bank)
open NativeEquationEffect (Destination)
open NativeRoleGate (WordAt)
open NativeRegisterLiterals (Literal)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

variable {capacity : ℕ} {arena : Arena} {slot candidate : Word}

def destination (bank : Bank capacity) (room : arena.size < capacity) (target : WordAt slot) : Destination capacity arena :=
  ⟨bank, room, .direct 11 (by decide) (by decide), slot, .direct 6 (by decide) (by decide),
    ⟨3, target.offset, target.cell, PackedEquations.next arena⟩, rfl⟩

/-- The same bindings prepare TELL and the equation part of MATCH. -/
def equation (slot candidate bank head : Word) : List Literal :=
  [⟨6, slot⟩, ⟨7, candidate⟩, ⟨11, bank⟩, ⟨3, head⟩]

def selection (slot header table ordinal bank head : Word) : List Literal :=
  equation slot header bank head ++ [⟨2, table⟩, ⟨10, ordinal⟩]

theorem independent_destinations (localBase header table ordinal bank head : Word) :
    ((selection localBase header table ordinal bank head).map Literal.register).Nodup := by
  change ([6, 7, 11, 3, 2, 10] : List (Fin 16)).Nodup
  decide +kernel

structure Prepared (slot candidate bank head : Word) (state : Native) : Prop where
  slot : lookup state 6 = some slot
  candidate : lookup state 7 = some candidate
  bank : lookup state 11 = some bank
  head : lookup state 3 = some head

structure Selected (slot header table ordinal bank head : Word) (state : Native) : Prop where
  equation : Prepared slot header bank head state
  table : lookup state 2 = some table
  ordinal : lookup state 10 = some ordinal

theorem Prepared.destination {target : WordAt slot} {bank : Bank capacity} {room : arena.size < capacity} {state : Native}
    (registers : Prepared slot candidate bank.pointer (PackedEquations.next arena) state)
    (records : NativeEquationAppend.Represents bank arena state) :
    (destination bank room target).Ready state :=
  ⟨records, registers.bank, registers.slot, registers.head,
    by change Register.r11 ∉ NativeEquationInputs.clobbers; decide,
    by change Register.rsi ∉ NativeEquationInputs.clobbers; decide,
    by change Register.rbx ∉ NativeEquationInputs.clobbers; decide⟩

noncomputable abbrev handlers := X86IndexedAddress.handlers

private theorem equation_writes (slot candidate bank head : Word) :
    NativeRegisterLiterals.clobbers (equation slot candidate bank head) ⊆
      ({.rsi, .rdi, .r11, .rbx, .rip} : Finset Register) := by
  simp only [equation, NativeRegisterLiterals.clobbers, X86Immediate32.writes, Finset.union_subset_iff, Finset.empty_subset, and_true]
  decide

theorem fetched_equation (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start : ℕ} {before : Native}
    (point : At image before base start) (slot candidate bank head : Word)
    (extent : start + 40 ≤ image.size) (code : Code image start (NativeRegisterLiterals.emit (equation slot candidate bank head))) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 4).run before = .ok () after ∧
      X86StateFrame.Frame {.rsi, .rdi, .r11, .rbx, .rip} ∅ before after ∧
      Prepared slot candidate bank head after ∧ Nonempty (At image after base (start + 40)) := by
  obtain ⟨after, ran, frame, read, endpoint⟩ := NativeRegisterLiterals.fetched other extra vector point
    (equation slot candidate bank head) extent code (fun _ => none) (NativeRegisterCopies.Ready.empty before)
  exact ⟨after, ran, frame.mono (equation_writes _ _ _ _) (Finset.Subset.refl _),
    ⟨read 6 _ rfl, read 7 _ rfl, read 11 _ rfl, read 3 _ rfl⟩, endpoint⟩

theorem fetched_selection (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start : ℕ} {before : Native}
    (point : At image before base start) (slot header table ordinal bank head : Word)
    (extent : start + 60 ≤ image.size)
    (code : Code image start (NativeRegisterLiterals.emit (selection slot header table ordinal bank head))) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 6).run before = .ok () after ∧
      X86StateFrame.Frame {.rsi, .rdi, .r11, .rbx, .rdx, .r10, .rip} ∅ before after ∧
      Selected slot header table ordinal bank head after ∧ Nonempty (At image after base (start + 60)) := by
  obtain ⟨after, ran, frame, read, endpoint⟩ := NativeRegisterLiterals.fetched other extra vector point
    (selection slot header table ordinal bank head) extent code (fun _ => none) (NativeRegisterCopies.Ready.empty before)
  have registers : NativeRegisterLiterals.clobbers (selection slot header table ordinal bank head) ⊆
      ({.rsi, .rdi, .r11, .rbx, .rdx, .r10, .rip} : Finset Register) := by
    simp only [selection, equation, List.cons_append, List.nil_append, NativeRegisterLiterals.clobbers, X86Immediate32.writes,
      Finset.union_subset_iff, Finset.empty_subset, and_true]
    decide
  exact ⟨after, ran, frame.mono registers (Finset.Subset.refl _),
    ⟨⟨read 6 _ rfl, read 7 _ rfl, read 11 _ rfl, read 3 _ rfl⟩, read 2 _ rfl, read 10 _ rfl⟩, endpoint⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseInputs
