module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePremisePlan

/-!
# Fetched execution of the linked premise tape

Readiness advances from the effect of one instruction.
No intermediate native image, register assignment, or
packed equation chain is supplied by the caller.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseRun

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls Reads)
open MemoryBinding (Native)
open NativePremisePlan (Context Cursor Step Tape)
open NativePremiseProgram (Instruction PlacedTape tapeEnd)
open PackedEquations (CanAppend)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}} {capacity : ℕ} {slot : Word}
variable {context : Context σ capacity} {first last : Cursor σ slot}
variable {image : NativeImage.View} {base : BitVec 48}

structure Resident (context : Context σ capacity) (cursor : Cursor σ slot) (state : Native) : Prop where
  snapshot : context.snapshot.Ready state
  records : NativeEquationAppend.Represents context.bank cursor.arena state
  head : Reads state cursor.rootCell.cell.address cursor.head
  history : PackedEquations.Symbolic.Represents context.codes cursor.arena cursor.head cursor.entry.bindings
  uses : cursor.uses.Represents state cursor.entry

theorem Resident.can_append {state : Native} (here : Resident context first state) (room : first.arena.size < capacity) :
    CanAppend first.arena first.head := by
  refine ⟨PackedEquations.read_bound context.codes _ _ here.history.1, ?_⟩
  have bound := context.short
  omega

def logical (store : Derivation.Store (Term σ)) (cursor : Cursor σ slot) (machine : WordExecution.State)
    (index : Word) : SymbolicExecution.Frame σ :=
  (⟨machine, store, fun _ => SymbolicExecution.initial σ⟩ : SymbolicExecution.Frame σ).setLevel cursor.level cursor.entry
    |>.write SymbolicPortCode.indexReg index

@[simp] theorem logical_level (store : Derivation.Store (Term σ)) (cursor : Cursor σ slot)
    (machine : WordExecution.State) (index : Word) :
    (logical store cursor machine index).levels cursor.level = cursor.entry := by
  simp [logical, StoreInstructions.State.setLevel, StoreInstructions.State.write]

@[simp] theorem logical_index (store : Derivation.Store (Term σ)) (cursor : Cursor σ slot)
    (machine : WordExecution.State) (index : Word) :
    (logical store cursor machine index).machine.registers SymbolicPortCode.indexReg = index := by
  simp [logical, StoreInstructions.State.setLevel, StoreInstructions.State.write, WordExecution.State.write]

noncomputable abbrev handlers := X86IndexedAddress.handlers

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

theorem step (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (knowledge : SymbolicExecution.Equations σ) (machine : WordExecution.State) (instruction : Step context first last)
    {start refused invalid : ℕ} {before : Native}
    (point : At image before base start) (controls : Controls before)
    (extent : instruction.instruction.finish start ≤ image.size)
    (code : instruction.instruction.Placed image start refused invalid)
    (space : instruction.Geometry image base) (privateWrites : context.snapshot.Apart instruction.writes)
    (resident : Resident context first before) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after steps, (X86FuelPrefix.fetches steps).run before = .ok () after ∧
      X86StateFrame.Frame instruction.clobbers instruction.writes before after ∧
      Resident context last after ∧ Nonempty (At image after base (instruction.instruction.finish start)) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  cases instruction with
  | select op =>
    let st := logical context.store first machine (BitVec.ofNat 64 op.ordinal.val)
    let offered := context.snapshot.Prepared resident.snapshot
    have within : op.ordinal.val < 2 ^ 64 := by
      have span := context.snapshot.header.directory.shortOffset
      have live := op.ordinal.isLt
      omega
    have coordinate : op.ordinal.val = (st.machine.registers SymbolicPortCode.indexReg).toNat := by
      rw [show st.machine.registers SymbolicPortCode.indexReg = BitVec.ofNat 64 op.ordinal.val from logical_index _ _ _ _,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt within]
    have entry : st.levels first.level = first.entry := logical_level _ _ _ _
    have body : op.instruction.Placed image start refused invalid := code
    have prepared : (NativePremiseInstruction.select (NativeOccurrenceFrame.placement offered) op.ordinal first.uses
        op.useCell first.rootCell op.target (.literal op.left) context.bank op.room op.node op.role op.pattern).Placed
        image start refused invalid := body
    obtain ⟨after, steps, ran, written, _, _, result, _, endpoint⟩ :=
      NativePremiseInstruction.fetched_select other extra vector point controls knowledge context.codes st context.formed
        op.role op.pattern op.atom first.level op.identity offered op.ordinal coordinate op.offered
        (by rw [entry]; exact op.allowed) first.uses op.useCell first.rootCell op.target (.literal op.left)
        context.bank op.room op.node rfl (resident.can_append op.room) (by rw [entry]; exact resident.uses)
        resident.head rfl resident.records prepared space (by rw [entry]; exact resident.history.1)
        op.patternRead context.agenda context.positive context.short rfl
    rw [NativeSymbolicPremise.extended, entry] at result
    have remains : Resident context op.result after :=
      ⟨resident.snapshot.kept written privateWrites,
        (NativeEquationAgenda.records_iff context.agenda context.positive context.short _ _).mpr result.records,
        result.root, result.equations, result.occurrences⟩
    exact ⟨after, steps, ran, written, remains, endpoint⟩
  | tell op =>
    let st := logical context.store first machine 0
    have entry : st.levels first.level = first.entry := logical_level _ _ _ _
    have geometry : Step.TellSpace op image base := space
    have body : op.instruction.Placed image start refused invalid := code
    obtain ⟨after, ran, written, _, _, result, _, endpoint⟩ :=
      NativePremiseInstruction.fetched_tell other extra vector point controls knowledge context.codes st first.level
        op.lhs op.rhs op.operands context.bank op.room op.node (resident.can_append op.room)
        ⟨resident.head, rfl, rfl⟩ resident.records body extent geometry.equations
        (by rw [entry]; exact resident.history.1) op.lhsRead op.rhsRead first.uses
        (by rw [entry]; exact resident.uses) geometry.uses context.agenda context.positive context.short rfl
    rw [entry] at result
    have remains : Resident context op.result after :=
      ⟨resident.snapshot.kept written privateWrites,
        (NativeEquationAgenda.records_iff context.agenda context.positive context.short _ _).mpr result.records,
        result.root, result.equations, result.occurrences⟩
    exact ⟨after, 12, ran, written, remains, endpoint⟩

theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (knowledge : SymbolicExecution.Equations σ) (machine : WordExecution.State) (tape : Tape context first last)
    {start refused invalid : ℕ} {before : Native}
    (point : At image before base start) (controls : Controls before)
    (extent : tapeEnd tape.instructions start ≤ image.size)
    (code : PlacedTape image refused invalid start tape.instructions) (space : Tape.Geometry context image base tape)
    (privateWrites : context.snapshot.Apart tape.writes) (resident : Resident context first before) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after steps, (X86FuelPrefix.fetches steps).run before = .ok () after ∧
      X86StateFrame.Frame tape.clobbers tape.writes before after ∧ Resident context last after ∧
      Nonempty (At image after base (tapeEnd tape.instructions start)) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  induction tape generalizing start before with
  | done => exact ⟨before, 0, X86FuelPrefix.fetches_zero before, X86StateFrame.Frame.refl _ _ _, resident, ⟨point⟩⟩
  | next head rest ih =>
    cases code with
    | next firstBytes remaining =>
      cases space with
      | next headSpace remainingSpace =>
        have headExtent := (NativePremiseProgram.tape_forward rest.instructions (head.instruction.finish start)).trans extent
        obtain ⟨middle, cost, ran, frame, ready, ⟨atNext⟩⟩ := step other extra vector knowledge machine head
          point controls headExtent firstBytes headSpace (privateWrites.mono Finset.subset_union_left) resident
        obtain ⟨after, later, advanced, finalFrame, retained, endpoint⟩ := ih atNext
          (controls.transport frame head.clobbers_data) extent remaining remainingSpace
          (privateWrites.mono Finset.subset_union_right) ready
        exact ⟨after, cost + later, X86FuelPrefix.fetches_then cost later before middle after ran advanced, frame.trans finalFrame,
          retained, endpoint⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseRun
