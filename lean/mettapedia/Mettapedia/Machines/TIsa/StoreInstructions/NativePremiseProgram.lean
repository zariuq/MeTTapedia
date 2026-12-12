module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseBytes
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeSymbolicOpen
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeAgendaEntrySeal
public import Mettapedia.Machines.TIsa.StoreInstructions.PackedPremiseTape
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeRegisterLiterals

/-!
# One image for OPEN, selected MATCH/TELL, and entry to resolution

The instruction list has one occurrence snapshot. A MATCH
uses the original unsigned ordinal for its bounded lookup.
Successful instructions fall through; all use refusals
branch to the same return block. The sealed local chain
flows into the following resolver, rather than a second
encoding of the rule's premises.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseProgram

open Mettapedia.Logic.LP
open Derivation (Role)
open X86PlacedScalar (Code)
open PackedEquations (Arena Node)
open NativeEquationInputs (Operands)
open NativeEquationEffect (Destination)
open NativeAgendaEntrySeal (Mode)
open NativeResolveTest (ReturnPlaced returnCode)

universe u p
variable {σ : LPSignature.{u,u,p,u}} {capacity : ℕ}

/-- A prepared instruction records a position and its physical
    destination. The encoded candidate value itself is not used
    by the MATCH emitter, which reads it from the selected bank. -/
inductive Operation (σ : LPSignature) (capacity : ℕ) where
  | select {slot candidate : Word} {arena : Arena}
      (layout : NativeSymbolicPremise.Layout slot candidate capacity arena) (node : Node)
      (role : Role) (pattern : Term σ) (ordinal : ℕ) (register : Fin 16) (countOffset : BitVec 32)
  | tell {slot candidate : Word} {arena : Arena}
      (operands : Operands slot candidate) (layout : Destination capacity arena) (node : Node) (lhs rhs : Term σ)

def Operation.source : Operation σ capacity → FiringPremiseTape.Op σ
  | .select _ _ role pattern ordinal _ _ => .select role pattern ordinal
  | .tell _ _ _ lhs rhs => .tell (lhs, rhs)

def Operation.finish (instruction : Operation σ capacity) (start : ℕ) : ℕ :=
  match instruction with
  | .select layout _ role _ _ _ _ => NativePremiseBytes.Match.finishAt layout role start
  | .tell operands layout _ _ _ => NativePremiseBytes.Tell.finishAt operands layout start

def flag : Fin 16 := X86BoundedLoad.physical SymbolicPortCode.passReg

def Operation.emit (instruction : Operation σ capacity) (start refused invalid : ℕ) : List ℕ :=
  match instruction with
  | .select layout node role _ _ register countOffset =>
    NativePremiseBytes.Match.emit layout node role register flag countOffset start refused invalid
  | .tell operands layout node _ _ => NativePremiseBytes.Tell.emit operands layout node flag

theorem Operation.emit_size (instruction : Operation σ capacity) (start refused invalid : ℕ) :
    start + (instruction.emit start refused invalid).length = instruction.finish start := by
  cases instruction
  · exact NativePremiseBytes.Match.emit_end _ _ _ _ _ _ _ _ _
  · exact NativePremiseBytes.Tell.emit_end _ _ _ _ _

def Operation.Placed (instruction : Operation σ capacity) (image : NativeImage.View) (start refused invalid : ℕ) : Prop :=
  match instruction with
  | .select layout node role _ _ register countOffset =>
    NativePremiseBytes.Match.Placed layout node role image register flag countOffset start refused invalid
  | .tell operands layout node _ _ => NativePremiseBytes.Tell.Placed operands layout node image flag start

theorem Operation.placed_of_emitted (instruction : Operation σ capacity) (image : NativeImage.View)
    (start refused invalid : ℕ) (extent : instruction.finish start ≤ image.size)
    (denied : refused + 6 ≤ image.size) (bad : invalid ≤ image.size) (short : image.size < 2 ^ 31)
    (code : Code image start (instruction.emit start refused invalid))
    (ret : Code image refused (NativeSymbolicEmission.refuse flag)) :
    instruction.Placed image start refused invalid := by
  cases instruction
  · exact NativePremiseBytes.Match.placed_of_emitted _ _ _ image _ _ _ _ _ _ extent denied bad short code ret
  · exact NativePremiseBytes.Tell.placed_of_emitted _ _ _ image _ start extent code

structure Instruction (σ : LPSignature) (capacity : ℕ) where
  inputs : List NativeRegisterLiterals.Literal
  operation : Operation σ capacity

def Instruction.source (instruction : Instruction σ capacity) : FiringPremiseTape.Op σ := instruction.operation.source
def Instruction.bodyAt (instruction : Instruction σ capacity) (start : ℕ) : ℕ := start + 10 * instruction.inputs.length
def Instruction.finish (instruction : Instruction σ capacity) (start : ℕ) : ℕ := instruction.operation.finish (instruction.bodyAt start)

def Instruction.emit (instruction : Instruction σ capacity) (start refused invalid : ℕ) : List ℕ :=
  NativeRegisterLiterals.emit instruction.inputs ++ instruction.operation.emit (instruction.bodyAt start) refused invalid

theorem Instruction.emit_size (instruction : Instruction σ capacity) (start refused invalid : ℕ) :
    start + (instruction.emit start refused invalid).length = instruction.finish start := by
  simp only [Instruction.emit, List.length_append, ← Nat.add_assoc, NativeRegisterLiterals.emit_size]
  exact instruction.operation.emit_size (instruction.bodyAt start) refused invalid

theorem Instruction.forward (instruction : Instruction σ capacity) (start : ℕ) : start ≤ instruction.finish start := by
  rw [← instruction.emit_size start 0 0]
  exact Nat.le_add_right _ _

structure Instruction.Placed (instruction : Instruction σ capacity) (image : NativeImage.View) (start refused invalid : ℕ) : Prop where
  load : Code image start (NativeRegisterLiterals.emit instruction.inputs)
  operation : instruction.operation.Placed image (instruction.bodyAt start) refused invalid

theorem Instruction.placed_of_emitted (instruction : Instruction σ capacity) (image : NativeImage.View)
    (start refused invalid : ℕ) (extent : instruction.finish start ≤ image.size)
    (denied : refused + 6 ≤ image.size) (bad : invalid ≤ image.size) (short : image.size < 2 ^ 31)
    (code : Code image start (instruction.emit start refused invalid))
    (ret : Code image refused (NativeSymbolicEmission.refuse flag)) :
    instruction.Placed image start refused invalid := by
  obtain ⟨setup, body⟩ := NativeWords.code_append (show Code image start
    (NativeRegisterLiterals.emit instruction.inputs ++ instruction.operation.emit (instruction.bodyAt start) refused invalid) from code)
  rw [NativeRegisterLiterals.emit_size] at body
  exact ⟨setup, instruction.operation.placed_of_emitted image (instruction.bodyAt start) refused invalid extent denied bad short body ret⟩

def tapeEnd : List (Instruction σ capacity) → ℕ → ℕ
  | [], start => start
  | first :: rest, start => tapeEnd rest (first.finish start)

def tape (refused invalid : ℕ) : List (Instruction σ capacity) → ℕ → List ℕ
  | [], _ => []
  | first :: rest, start => first.emit start refused invalid ++ tape refused invalid rest (first.finish start)

theorem tape_end (ops : List (Instruction σ capacity)) (start refused invalid : ℕ) :
    start + (tape refused invalid ops start).length = tapeEnd ops start := by
  induction ops generalizing start with
  | nil => rfl
  | cons first rest ih =>
    simp only [tape, tapeEnd, List.length_append, ← Nat.add_assoc, first.emit_size, ih]

theorem tape_forward (ops : List (Instruction σ capacity)) (start : ℕ) : start ≤ tapeEnd ops start := by
  rw [← tape_end ops start 0 0]
  exact Nat.le_add_right _ _

inductive PlacedTape (image : NativeImage.View) (refused invalid : ℕ) : ℕ → List (Instruction σ capacity) → Prop
  | done (start : ℕ) : PlacedTape image refused invalid start []
  | next {start : ℕ} {first : Instruction σ capacity} {rest : List (Instruction σ capacity)} :
      first.Placed image start refused invalid → PlacedTape image refused invalid (first.finish start) rest →
      PlacedTape image refused invalid start (first :: rest)

theorem tape_placed (ops : List (Instruction σ capacity)) (image : NativeImage.View) (start refused invalid : ℕ)
    (extent : tapeEnd ops start ≤ image.size) (denied : refused + 6 ≤ image.size) (bad : invalid ≤ image.size)
    (short : image.size < 2 ^ 31) (code : Code image start (tape refused invalid ops start))
    (ret : Code image refused (NativeSymbolicEmission.refuse flag)) :
    PlacedTape image refused invalid start ops := by
  induction ops generalizing start with
  | nil => exact .done start
  | cons first rest ih =>
    obtain ⟨head, tail⟩ := NativeWords.code_append (show Code image start
      (first.emit start refused invalid ++ tape refused invalid rest (first.finish start)) from code)
    rw [first.emit_size] at tail
    exact .next (first.placed_of_emitted image start refused invalid ((tape_forward rest (first.finish start)).trans extent)
      denied bad short head ret) (ih _ extent tail)

structure Script (σ : LPSignature) (capacity : ℕ) where
  opening : BitVec 32
  localRoot : BitVec 32
  sharedRoot : BitVec 32
  instructions : List (Instruction σ capacity)
  resolverInputs : List NativeRegisterLiterals.Literal

def Script.mode (script : Script σ capacity) : Mode := if script.instructions.isEmpty then .unchanged else .appended
def Script.setupAt (script : Script σ capacity) (start : ℕ) : ℕ := tapeEnd script.instructions (start + 7)
def Script.sealAt (script : Script σ capacity) (start : ℕ) : ℕ := script.setupAt start + 10 * script.resolverInputs.length
def Script.refuseAt (script : Script σ capacity) (start : ℕ) : ℕ := script.sealAt start + script.mode.size
def Script.endAt (script : Script σ capacity) (start : ℕ) : ℕ := script.refuseAt start + 11

def Script.emit (script : Script σ capacity) (start refused invalid : ℕ) : List ℕ :=
  NativeSymbolicOpen.emit script.opening ++
    (tape (script.refuseAt start) invalid script.instructions (start + 7) ++
      (NativeRegisterLiterals.emit script.resolverInputs ++
        (NativeAgendaEntrySeal.emit script.mode script.localRoot script.sharedRoot (script.sealAt start) (script.endAt start) ++
          returnCode flag 0 (script.refuseAt start) refused)))

theorem Script.emit_end (script : Script σ capacity) (start refused invalid : ℕ) :
    start + (script.emit start refused invalid).length = script.endAt start := by
  simp only [Script.emit, List.length_append, ← Nat.add_assoc, NativeSymbolicOpen.emit_size, tape_end,
    NativeRegisterLiterals.emit_size, NativeAgendaEntrySeal.emit_size, NativeResolveTest.return_size, Script.endAt,
    Script.refuseAt, Script.sealAt, Script.setupAt]

structure Script.Placed (script : Script σ capacity) (image : NativeImage.View) (start refused invalid : ℕ) : Prop where
  opening : Code image start (NativeSymbolicOpen.emit script.opening)
  instructions : PlacedTape image (script.refuseAt start) invalid (start + 7) script.instructions
  setup : Code image (script.setupAt start) (NativeRegisterLiterals.emit script.resolverInputs)
  entry : NativeAgendaEntrySeal.Placed image (script.sealAt start) (script.endAt start) script.localRoot script.sharedRoot script.mode
  refusal : ReturnPlaced image flag 0 (script.refuseAt start) refused

theorem Script.placed_of_emitted (script : Script σ capacity) (image : NativeImage.View) (start refused invalid : ℕ)
    (extent : script.endAt start ≤ image.size) (denied : refused ≤ image.size) (bad : invalid ≤ image.size)
    (short : image.size < 2 ^ 31) (code : Code image start (script.emit start refused invalid)) :
    script.Placed image start refused invalid := by
  obtain ⟨openBytes, rest⟩ := NativeWords.code_append (show Code image start (NativeSymbolicOpen.emit script.opening ++ _) from code)
  rw [NativeSymbolicOpen.emit_size] at rest
  obtain ⟨instructions, endpoints⟩ := NativeWords.code_append rest
  rw [tape_end] at endpoints
  obtain ⟨setup, endpoints⟩ := NativeWords.code_append endpoints
  rw [NativeRegisterLiterals.emit_size] at endpoints
  obtain ⟨entryBytes, refusedBytes⟩ := NativeWords.code_append endpoints
  rw [NativeAgendaEntrySeal.emit_size] at refusedBytes
  have atRefuse : script.refuseAt start ≤ image.size := (Nat.le_add_right _ 11).trans extent
  have beforeRefuse : script.sealAt start ≤ image.size := (Nat.le_add_right _ _).trans atRefuse
  have beforeSetup : script.setupAt start ≤ image.size := (Nat.le_add_right _ _).trans beforeRefuse
  have returnCode := NativeResolveTest.return_placed image flag 0 (script.refuseAt start) refused extent denied short refusedBytes
  exact ⟨openBytes, tape_placed _ image _ _ _ beforeSetup returnCode.room bad short instructions returnCode.bytes,
    setup, NativeAgendaEntrySeal.placed_of_emitted image _ _ _ _ _ atRefuse extent short entryBytes, returnCode⟩

theorem Script.mode_exact (script : Script σ capacity) {rules : Derivation.SymbolicFiring.Rules σ}
    {world : Derivation.SymbolicFiring.LiveWorld σ} (trial : Derivation.SymbolicFiring.Attempt rules world)
    (instructions : script.instructions.map Instruction.source = FiringPremiseTape.compile trial) :
    script.mode = PackedPremiseTape.mode trial := by
  simp [Script.mode, PackedPremiseTape.mode, ← instructions]

end Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseProgram
