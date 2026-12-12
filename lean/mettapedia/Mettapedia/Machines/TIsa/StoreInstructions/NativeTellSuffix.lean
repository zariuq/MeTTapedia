module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseRun
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeBacktrackArena

/-!
# Append the rule's tell equations to a selected premise history

A tell suffix is independent of which occurrences filled the
premises. Its operands are resolved term handles for the opened
rule, while the older link is read from the actual branch.
The emitted operations are the ordinary t-ISA TELL operations.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeTellSuffix

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls)
open X86PlacedScalar (Code)
open MemoryBinding (Native)
open FiringPremiseTape (Entry)
open NativePremisePlan (Context Cursor Tell Step Tape)
open NativePremiseProgram (Instruction PlacedTape)
open PackedEquations (Arena)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}} {cap : ℕ} {slot : Word}
variable {context : Context σ cap} {first : Cursor σ slot}

structure Encoded (context : Context σ cap) where
  equation : Term σ × Term σ
  left : Word
  right : Word
  lhs : context.codes.decode left = some equation.1
  rhs : context.codes.decode right = some equation.2

def Encoded.atTip (eqn : Encoded context) (first : Cursor σ slot) (room : first.arena.size < cap) : Tell context first :=
  ⟨eqn.equation.1, eqn.equation.2, eqn.left, eqn.right, room, eqn.lhs, eqn.rhs⟩

def lower (context : Context σ cap) (first : Cursor σ slot) (suffix : List (Encoded context))
    (room : first.arena.size + suffix.length ≤ cap) : Σ last, Tape context first last :=
  match suffix with
  | [] => ⟨first, .done first⟩
  | eqn :: rest =>
    have fit : first.arena.size < cap := by simp only [List.length_cons] at room; omega
    let op := eqn.atTip first fit
    have space : op.result.arena.size + rest.length ≤ cap := by
      have one := Step.arena_size (Step.tell op)
      simp only [List.length_cons] at room
      omega
    let later := lower context op.result rest space
    ⟨later.1, .next (.tell op) later.2⟩

theorem instructions_source (context : Context σ cap) (first : Cursor σ slot) (suffix : List (Encoded context))
    (room : first.arena.size + suffix.length ≤ cap) :
    ((lower context first suffix room).2.instructions.map Instruction.source) =
      suffix.map (fun eqn => FiringPremiseTape.Op.tell eqn.equation) := by
  induction suffix generalizing first with
  | nil => rfl
  | cons a rest ih =>
    rw [lower]
    simp only [Tape.instructions, List.map_cons]
    rw [ih]
    rfl

theorem length_arena (context : Context σ cap) (first : Cursor σ slot) (suffix : List (Encoded context))
    (room : first.arena.size + suffix.length ≤ cap) :
    (lower context first suffix room).1.arena.size = first.arena.size + suffix.length := by
  induction suffix generalizing first with
  | nil => simp [lower]
  | cons head rest ih =>
    rw [lower]
    dsimp only
    rw [ih]
    change (first.arena.push _).size + rest.length = _
    simp only [Array.size_push, List.length_cons]
    omega

theorem scope (context : Context σ cap) (first : Cursor σ slot) (suffix : List (Encoded context))
    (room : first.arena.size + suffix.length ≤ cap) :
    let endAt := (lower context first suffix room).1
    endAt.rootCell = first.rootCell ∧ endAt.uses = first.uses ∧ endAt.level = first.level := by
  induction suffix generalizing first with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons head rest ih =>
    rw [lower]
    exact ih _ _

theorem branch (context : Context σ cap) (first : Cursor σ slot) (suffix : List (Encoded context))
    (room : first.arena.size + suffix.length ≤ cap)
    {initial : Arena} {tip : Word} (parent : NativeBacktrackArena.Branch initial tip first.arena first.head) :
    let finish := (lower context first suffix room).1
    NativeBacktrackArena.Branch initial tip finish.arena finish.head := by
  induction suffix generalizing first with
  | nil => exact parent
  | cons head rest ih =>
    rw [lower]
    apply ih
    exact parent.push _

theorem entry_exact (context : Context σ cap) (first : Cursor σ slot) (suffix : List (Encoded context))
    (room : first.arena.size + suffix.length ≤ cap) :
    (lower context first suffix room).1.entry = SymbolicTestCode.afterTells first.entry (suffix.map Encoded.equation) := by
  have source := (lower context first suffix room).2.source
  rw [instructions_source, ← show (suffix.map Encoded.equation).map FiringPremiseTape.Op.tell =
    suffix.map (fun eqn => FiringPremiseTape.Op.tell eqn.equation) from List.map_map, FiringPremiseTape.tells_exact] at source
  exact (Prod.mk.inj ((Option.some.inj source).symm)).1

def emit (context : Context σ cap) (first : Cursor σ slot) (suffix : List (Encoded context))
    (room : first.arena.size + suffix.length ≤ cap) : List ℕ :=
  NativePremiseProgram.tape 0 0 (lower context first suffix room).2.instructions 0

private theorem step_code (context : Context σ cap) (left right : Cursor σ slot) (eqn : Encoded context)
    (fits₁ : left.arena.size < cap) (fits₂ : right.arena.size < cap) (same : left.arena.size = right.arena.size)
    (sameRoot : left.rootCell = right.rootCell) (start deny bad later denied err : ℕ) :
    (eqn.atTip left fits₁).instruction.emit start deny bad =
      (eqn.atTip right fits₂).instruction.emit later denied err := by
  unfold NativePremisePlan.Tell.instruction NativePremiseProgram.Instruction.emit NativePremiseInstruction.tell
  change NativeRegisterLiterals.emit (NativePremiseInputs.equation slot 0 context.bank.pointer (PackedEquations.next left.arena)) ++ _ =
    NativeRegisterLiterals.emit (NativePremiseInputs.equation slot 0 context.bank.pointer (PackedEquations.next right.arena)) ++ _
  have sharedTip : PackedEquations.next left.arena = PackedEquations.next right.arena := by rw [PackedEquations.next, PackedEquations.next, same]
  have index : (⟨left.arena.size, fits₁⟩ : Fin cap) = ⟨right.arena.size, fits₂⟩ := Fin.ext same
  rw [sharedTip]
  congr 1
  simp only [NativePremiseProgram.Operation.emit, NativePremiseBytes.Tell.emit, NativeEquationEmission.emit,
    NativeEquationEmission.loads, NativeEquationEmission.stores, NativePremisePlan.Tell.operands,
    NativePremisePlan.Tell.node, Encoded.atTip,
    NativeEquationEffect.Destination.moves, NativePremiseInputs.destination, index]
  rw [sameRoot]
  congr 1

theorem emission (context : Context σ cap) (left right : Cursor σ slot) (suffix : List (Encoded context))
    (a : left.arena.size + suffix.length ≤ cap) (b : right.arena.size + suffix.length ≤ cap)
    (same : left.arena.size = right.arena.size) (sameRoot : left.rootCell = right.rootCell)
    (start deny bad dest refused invalid : ℕ) :
    NativePremiseProgram.tape deny bad (lower context left suffix a).2.instructions start =
      NativePremiseProgram.tape refused invalid (lower context right suffix b).2.instructions dest := by
  induction suffix generalizing left right start dest with
  | nil => rfl
  | cons first later ih =>
    simp only [lower, Tape.instructions, Step.instruction, NativePremiseProgram.tape]
    apply congrArg₂ List.append
    · exact step_code context left right first _ _ same sameRoot _ _ _ _ _ _
    · apply ih
      · change (left.arena.push _).size = (right.arena.push _).size
        simp only [Array.size_push, same]
      · exact sameRoot

theorem memory (context : Context σ cap) (left right : Cursor σ slot) (suffix : List (Encoded context))
    (a : left.arena.size + suffix.length ≤ cap) (b : right.arena.size + suffix.length ≤ cap)
    (same : left.arena.size = right.arena.size) (sameRoot : left.rootCell = right.rootCell) :
    (lower context left suffix a).2.writes = (lower context right suffix b).2.writes := by
  induction suffix generalizing left right with
  | nil => rfl
  | cons head tail ih =>
    simp only [lower, Tape.writes, Step.writes]
    apply congrArg₂ (fun a b : Finset ℕ => a ∪ b)
    · have pos : (⟨left.arena.size, by simp only [List.length_cons] at a; omega⟩ : Fin cap) =
          ⟨right.arena.size, by simp only [List.length_cons] at b; omega⟩ := Fin.ext same
      change NativeStores.written (NativeEquationAppend.instructions context.bank
        ⟨left.arena.size, by simp only [List.length_cons] at a; omega⟩ NativeEquationInputs.registers
        ⟨left.head, head.left, head.right⟩) ∪ X86PlacedMemory.footprint left.rootCell.cell.address =
        NativeStores.written (NativeEquationAppend.instructions context.bank
          ⟨right.arena.size, by simp only [List.length_cons] at b; omega⟩ NativeEquationInputs.registers
          ⟨right.head, head.left, head.right⟩) ∪ X86PlacedMemory.footprint right.rootCell.cell.address
      rw [pos, sameRoot]
      rfl
    · apply ih
      · change (left.arena.push _).size = (right.arena.push _).size
        simp only [Array.size_push, same]
      · exact sameRoot

theorem registers (context : Context σ cap) (left right : Cursor σ slot) (suffix : List (Encoded context))
    (a : left.arena.size + suffix.length ≤ cap) (b : right.arena.size + suffix.length ≤ cap) :
    (lower context left suffix a).2.clobbers = (lower context right suffix b).2.clobbers := by
  induction suffix generalizing left right with
  | nil => rfl
  | cons head tail ih =>
    simp only [lower, Tape.clobbers, Step.clobbers]
    rw [ih]

theorem placed (context : Context σ cap) (first : Cursor σ slot) (suffix : List (Encoded context))
    (room : first.arena.size + suffix.length ≤ cap)
    (image : NativeImage.View) (start refused invalid : ℕ)
    (extent : NativePremiseProgram.tapeEnd (lower context first suffix room).2.instructions start ≤ image.size)
    (code : Code image start (NativePremiseProgram.tape refused invalid (lower context first suffix room).2.instructions start)) :
    PlacedTape image refused invalid start (lower context first suffix room).2.instructions := by
  induction suffix generalizing first start with
  | nil => exact .done _
  | cons head rest ih =>
    simp only [lower, Tape.instructions, Step.instruction, NativePremiseProgram.tape] at code
    obtain ⟨stepBytes, tailBytes⟩ := NativeWords.code_append code
    let op := (head.atTip first (by simp only [List.length_cons] at room; omega)).instruction
    have atTail := op.emit_size start refused invalid
    change Code image (start + (op.emit start refused invalid).length) _ at tailBytes
    rw [atTail] at tailBytes
    have tailExtent : NativePremiseProgram.tapeEnd _ (op.finish start) ≤ image.size := extent
    have headExtent := (NativePremiseProgram.tape_forward _ (op.finish start)).trans tailExtent
    obtain ⟨loaded, body⟩ := NativeWords.code_append (show Code image start
      (NativeRegisterLiterals.emit op.inputs ++ op.operation.emit (op.bodyAt start) refused invalid) from stepBytes)
    rw [NativeRegisterLiterals.emit_size] at body
    have firstPlaced : op.Placed image start refused invalid :=
      ⟨loaded, NativePremiseBytes.Tell.placed_of_emitted _ _ _ image _ (op.bodyAt start) headExtent body⟩
    exact .next firstPlaced (ih _ _ (op.finish start) tailExtent tailBytes)

open NativePremiseRun (Resident)

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

/-- A single image, installed using any same-sized prototype, executes
the fixed tell suffix at the actual branch. No previously observed
occurrence is visited again. -/
theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (context : Context σ cap) (prototype first : Cursor σ slot) (suffix : List (Encoded context))
    (protoFits : prototype.arena.size + suffix.length ≤ cap) (room : first.arena.size + suffix.length ≤ cap)
    (same : prototype.arena.size = first.arena.size) (sameRoot : prototype.rootCell = first.rootCell)
    (knowledge : SymbolicExecution.Equations σ) (machine : WordExecution.State)
    {image : NativeImage.View} {base : BitVec 48} {start : ℕ} {before : Native}
    (point : At image before base start) (controls : Controls before)
    (extent : start + (emit context prototype suffix protoFits).length ≤ image.size)
    (code : Code image start (emit context prototype suffix protoFits))
    (space : Tape.Geometry context image base (lower context first suffix room).2)
    (separate : context.snapshot.Apart (lower context first suffix room).2.writes)
    (ready : Resident context first before) :
    let result := lower context first suffix room
    letI : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after steps, (X86FuelPrefix.fetches steps).run before = .ok () after ∧
      X86StateFrame.Frame result.2.clobbers result.2.writes before after ∧
      Resident context result.1 after ∧
      Nonempty (At image after base (start + (emit context prototype suffix protoFits).length)) := by
  have sameBytes : emit context prototype suffix protoFits =
      NativePremiseProgram.tape 0 0 (lower context first suffix room).2.instructions start :=
    emission context prototype first suffix protoFits room same sameRoot 0 0 0 start 0 0
  have finalOffset := NativePremiseProgram.tape_end (lower context first suffix room).2.instructions start 0 0
  have limit := (sameBytes.trans rfl) ▸ extent
  have roomAtEnd := finalOffset ▸ limit
  have whereItRuns := placed context first suffix room image start 0 0 roomAtEnd (sameBytes ▸ code)
  obtain ⟨after, steps, ran, frame, next, endpoint⟩ :=
    NativePremiseRun.fetched other extra vector knowledge machine (lower context first suffix room).2 point controls
      roomAtEnd whereItRuns space separate ready
  exact ⟨after, steps, ran, frame, next, (congrArg (fun bytes : List ℕ => start + bytes.length) sameBytes |>.trans finalOffset).symm ▸ endpoint⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeTellSuffix
