module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeSymbolicEmission
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeSymbolicLookup

/-!
# Emitting symbolic premises into a contiguous image

An accepted MATCH falls through to the next instruction.
All role refusals can share a single false-return endpoint.
An invalid ordinal has its own endpoint, before any
candidate memory is read. TELL has only a continuation.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseBytes

open Derivation (Role)
open X86PlacedScalar (Code)
open PackedEquations (Arena Node)
open NativeEquationInputs (Operands)
open NativeEquationEffect (Destination)

variable {slot candidate : Word} {capacity : ℕ} {arena : Arena}

namespace Match

open NativeSymbolicEmission (rememberAt)

def bodyAt (start : ℕ) : ℕ := start + 30

def finishAt (layout : NativeSymbolicPremise.Layout slot candidate capacity arena) (role : Role) (start : ℕ) : ℕ :=
  layout.finish (rememberAt layout role (bodyAt start)) + 6

def emit (layout : NativeSymbolicPremise.Layout slot candidate capacity arena) (node : Node) (role : Role)
    (source result : Fin 16) (field : BitVec 32) (start refused invalid : ℕ) : List ℕ :=
  NativeCandidateLookup.emit source field start invalid ++
    NativeSymbolicEmission.emit layout node role (bodyAt start) refused result

theorem emit_end (layout : NativeSymbolicPremise.Layout slot candidate capacity arena) (node : Node) (role : Role)
    (source result : Fin 16) (field : BitVec 32) (start refused invalid : ℕ) :
    start + (emit layout node role source result field start refused invalid).length = finishAt layout role start := by
  simp only [emit, List.length_append, ← Nat.add_assoc, NativeCandidateLookup.emit_size]
  exact NativeSymbolicEmission.size layout node role (bodyAt start) refused result

structure Placed (layout : NativeSymbolicPremise.Layout slot candidate capacity arena) (node : Node) (role : Role)
    (image : NativeImage.View) (source result : Fin 16) (field : BitVec 32) (start refused invalid : ℕ) : Prop where
  lookup : NativeCandidateLookup.Checked image start invalid source field
  body : layout.Placed node role image (bodyAt start) (rememberAt layout role (bodyAt start)) refused result

theorem placed_of_emitted (layout : NativeSymbolicPremise.Layout slot candidate capacity arena) (node : Node) (role : Role)
    (image : NativeImage.View) (source result : Fin 16) (field : BitVec 32) (start refused invalid : ℕ)
    (extent : finishAt layout role start ≤ image.size) (deny : refused + 6 ≤ image.size)
    (bad : invalid ≤ image.size) (short : image.size < 2 ^ 31)
    (code : Code image start (emit layout node role source result field start refused invalid))
    (refusal : Code image refused (NativeSymbolicEmission.refuse result)) :
    Placed layout node role image source result field start refused invalid := by
  obtain ⟨lookup, body⟩ := NativeWords.code_append (show Code image start
    (NativeCandidateLookup.emit source field start invalid ++
      NativeSymbolicEmission.emit layout node role (bodyAt start) refused result) from code)
  rw [NativeCandidateLookup.emit_size] at body
  have afterLookup : start + 30 ≤ image.size := by
    unfold finishAt NativeSymbolicPremise.Layout.finish rememberAt bodyAt at extent
    omega
  exact ⟨NativeCandidateLookup.checked_of_emitted image source field start invalid afterLookup bad short lookup,
    NativeSymbolicEmission.checked_of_emitted layout node role image (bodyAt start) refused result
      ((NativeSymbolicEmission.size layout node role (bodyAt start) refused result).symm ▸ extent) deny short body refusal⟩

end Match

namespace Tell

def finishAt (operands : Operands slot candidate) (layout : Destination capacity arena) (start : ℕ) : ℕ :=
  start + operands.width + layout.width + 6

def emit (operands : Operands slot candidate) (layout : Destination capacity arena) (node : Node)
    (result : Fin 16) : List ℕ :=
  NativeEquationEmission.emit operands layout node ++ X86Immediate32.code result 1

theorem emit_end (operands : Operands slot candidate) (layout : Destination capacity arena) (node : Node)
    (result : Fin 16) (start : ℕ) :
    start + (emit operands layout node result).length = finishAt operands layout start := by
  simp only [emit, List.length_append, NativeEquationEmission.size, X86Immediate32.code_length, finishAt, Nat.add_assoc]

structure Placed (operands : Operands slot candidate) (layout : Destination capacity arena) (node : Node)
    (image : NativeImage.View) (result : Fin 16) (start : ℕ) : Prop where
  input : operands.Checked image start
  append : layout.Placed node image (start + operands.width)
  result : Code image (start + operands.width + layout.width) (X86Immediate32.code result 1)

theorem placed_of_emitted (operands : Operands slot candidate) (layout : Destination capacity arena) (node : Node)
    (image : NativeImage.View) (result : Fin 16) (start : ℕ) (extent : finishAt operands layout start ≤ image.size)
    (code : Code image start (emit operands layout node result)) : Placed operands layout node image result start := by
  obtain ⟨effect, done⟩ := NativeWords.code_append (show Code image start
    (NativeEquationEmission.emit operands layout node ++ X86Immediate32.code result 1) from code)
  rw [NativeEquationEmission.size, ← Nat.add_assoc] at done
  have effectFits : start + (NativeEquationEmission.emit operands layout node).length ≤ image.size := by
    rw [NativeEquationEmission.size, ← Nat.add_assoc]
    exact (Nat.le_add_right _ 6).trans extent
  obtain ⟨input, append⟩ := NativeEquationEmission.checked_of_emitted operands layout node image start effectFits effect
  exact ⟨input, append, done⟩

end Tell

end Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseBytes
