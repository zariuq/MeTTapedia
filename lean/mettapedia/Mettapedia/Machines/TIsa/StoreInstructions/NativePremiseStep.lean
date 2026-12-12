module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseProgram

/-!
# Executing an emitted premise against the shared arena

The premise effect is one persistent equation and the
correct new local state. It does not run the solver or
change the occurrence snapshot. A successful MATCH
additionally records which occurrence it used.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseStep

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls Reads footprint)
open PackedEquations (Arena Node)
open PackedOccurrences (Codes)
open Derivation (Role)
open FiringPremiseTape (Entry Op)
open NativePremiseProgram (flag)
open NativeRoleGate (Ports WordAt)
open NativeEquationInputs (Operands)
open NativeEquationEffect (Destination)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}}
variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
variable {capacity : ℕ} {arena : Arena} {slot candidate : Word}
variable {image : NativeImage.View} {base : BitVec 48} {before : Native}

def advance (st : SymbolicExecution.Frame σ) (level : ℕ) (next : Entry σ) : SymbolicExecution.Frame σ :=
  (st.setLevel level next).write SymbolicPortCode.passReg 1

structure Recorded (codes : Codes (Term σ)) (memory : NativeAgendaRecords.Layout capacity) (arena : Arena)
    (rootAddress : BitVec 48) (head : Word) (uses : Ports slot) (next : Entry σ) (state : Native) : Prop where
  records : NativeAgendaRecords.Records memory arena state
  root : Reads state rootAddress head
  equations : PackedEquations.Symbolic.Represents codes arena head next.bindings
  occurrences : uses.Represents state next

noncomputable abbrev handlers := X86IndexedAddress.handlers

theorem selected (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {start refused invalid : ℕ} (point : At image before base start) (controls : Controls before)
    (knowledge : SymbolicExecution.Equations σ) (codes : Codes (Term σ))
    (st : SymbolicExecution.Frame σ) {packed : PackedOccurrences.Layout}
    (packedStore : PackedOccurrences.pack codes st.store = some packed)
    (role : Role) (pattern atom : Term σ) (level identity : ℕ) (ordinalRegister : Fin 16)
    (offered : PackedOccurrences.at? codes packed (st.machine.registers SymbolicPortCode.indexReg).toNat = some (identity, atom))
    (allowed : role.allows (st.levels level) identity = true)
    (ready : NativePackedOccurrence.Prepared packed before)
    (header : lookup before 7 = some ready.lookupCode.header) (directory : lookup before 2 = some ready.lookupCode.directory.pointer)
    (ordinalSafe : ordinalRegister ≠ 14) (ordinalRead : lookup before ordinalRegister = some (st.machine.registers SymbolicPortCode.indexReg))
    (ordinal : Fin packed.occurrences.size) (exactOrdinal : ordinal.val = (st.machine.registers SymbolicPortCode.indexReg).toNat)
    (layout : NativeSymbolicPremise.Layout slot (ready.banks ordinal).pointer capacity arena)
    (identityPlace : layout.identity = NativePackedOccurrence.identity (ready.banks ordinal))
    (termPlace : layout.value = NativePackedOccurrence.termCode (ready.banks ordinal))
    (node : Node) (rawTerm : node.right = (packed.occurrences[ordinal.val]).2) (fitHead : PackedEquations.CanAppend arena node.older)
    (context : NativeSymbolicLookup.Context layout node (st.levels level) before)
    (placed : NativePremiseBytes.Match.Placed layout node role image ordinalRegister flag ready.lookupCode.countOffset start refused invalid)
    (geometry : layout.Geometry node image base)
    (older : PackedEquations.read codes arena node.older = some (st.levels level).bindings.newer)
    (lhs : codes.decode node.left = some pattern)
    (memory : NativeAgendaRecords.Layout capacity) (positive : 0 < capacity) (short : 24 * capacity ≤ 2 ^ 31)
    (same : layout.destination.bank = NativeEquationAgenda.bank memory positive short) :
    let next := NativeSymbolicPremise.extended st role pattern level identity atom
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after steps,
      (X86FuelPrefix.fetches steps).run before = .ok () after ∧
      X86StateFrame.Frame (NativeSymbolicLookup.clobbers SymbolicPortCode.passReg) (layout.writes node) before after ∧
      executeInstructionWith (SymbolicExecution.profile knowledge).step st
        (.transform (.premise role pattern level SymbolicPortCode.indexReg SymbolicPortCode.passReg)) =
        .ok (advance st (level + 1) next) ∧
      (Op.select role pattern ordinal.val).record st.store (st.levels level) = some (next, (pattern, atom)) ∧
      Recorded codes memory (arena.push node) layout.destination.root.cell.address (PackedEquations.next arena)
        (layout.uses.add layout.record role) next after ∧
      lookup after flag = some 1 ∧ Nonempty (At image after base (NativePremiseBytes.Match.finishAt layout role start)) := by
  let next := NativeSymbolicPremise.extended st role pattern level identity atom
  obtain ⟨after, steps, abstract, ran, writes, native, bit, route⟩ :=
    NativeSymbolicLookup.fetched other extra vector point controls knowledge codes st packedStore role pattern level
      SymbolicPortCode.indexReg SymbolicPortCode.passReg identity atom offered ready header directory ordinalRegister ordinalSafe
      ordinalRead placed.lookup ordinal exactOrdinal layout identityPlace termPlace node rawTerm fitHead context placed.body geometry older lhs
  rw [if_pos allowed] at writes route
  have source := NativeSymbolicPremise.source knowledge codes st packedStore role pattern level SymbolicPortCode.indexReg
    SymbolicPortCode.passReg identity atom offered
  rw [if_pos allowed] at source
  have abstractExact : abstract = advance st (level + 1) next := Except.ok.inj (native.symm.trans source)
  subst abstract
  obtain ⟨records, root, bindings, uses, _, endpoint⟩ := route
  have atLevel : (advance st (level + 1) next).levels (level + 1) = next := by
    simp [advance, StoreInstructions.State.setLevel, StoreInstructions.State.write]
  rw [atLevel] at bindings uses
  have selected := (PackedOccurrences.at_exact codes packedStore _) ▸ offered
  rw [← exactOrdinal] at selected
  refine ⟨after, steps, ran, writes, native, ?_,
    ⟨(NativeEquationAgenda.records_iff memory positive short _ _).mp (same ▸ records), root, bindings, uses⟩, ?_, endpoint⟩
  · simp only [Op.record, selected, Option.bind_some, SymbolicExecution.propose, if_pos allowed, Option.map_some,
      NativeSymbolicPremise.extended]
  · simpa [flag, advance, StoreInstructions.State.setLevel, StoreInstructions.State.write, WordExecution.State.write] using bit

theorem told (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {start : ℕ} (point : At image before base start) (controls : Controls before)
    (knowledge : SymbolicExecution.Equations σ) (codes : Codes (Term σ))
    (st : SymbolicExecution.Frame σ) (level : ℕ) (lhs rhs : Term σ)
    (operands : Operands slot candidate) (layout : Destination capacity arena) (node : Node)
    (code : NativePremiseBytes.Tell.Placed operands layout node image flag start)
    (fitHead : PackedEquations.CanAppend arena node.older) (read : operands.Ready before node)
    (slotRead : lookup before 6 = some slot) (candidateRead : lookup before 7 = some candidate)
    (prepared : layout.Ready before) (geometry : layout.Geometry node image base)
    (levelRoot : layout.root.cell.address = operands.previous.cell.address)
    (old : PackedEquations.read codes arena node.older = some (st.levels level).bindings.newer)
    (l : codes.decode node.left = some lhs) (r : codes.decode node.right = some rhs)
    (fits : NativePremiseBytes.Tell.finishAt operands layout start ≤ image.size)
    (uses : Ports slot) (selected : uses.Represents before (st.levels level))
    (keepsUses : ∀ spot ∈ uses.taken ++ uses.read, Disjoint (footprint spot.cell.address) (layout.writes node))
    (memory : NativeAgendaRecords.Layout capacity) (positive : 0 < capacity) (short : 24 * capacity ≤ 2 ^ 31)
    (same : layout.bank = NativeEquationAgenda.bank memory positive short) :
    let next := {st.levels level with bindings := (st.levels level).bindings.extend (lhs, rhs)}
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after,
      (X86FuelPrefix.fetches 8).run before = .ok () after ∧
      X86StateFrame.Frame (NativeEquationInputs.clobbers ∪ X86Immediate32.writes flag) (layout.writes node) before after ∧
      executeInstructionWith (SymbolicExecution.profile knowledge).step st
        (.transform (.test (.perform (.tell lhs rhs)) level SymbolicPortCode.passReg)) = .ok (advance st level next) ∧
      (Op.tell (lhs, rhs)).record st.store (st.levels level) = some (next, (lhs, rhs)) ∧
      Recorded codes memory (arena.push node) operands.previous.cell.address (PackedEquations.next arena) uses next after ∧
      lookup after flag = some 1 ∧ Nonempty (At image after base (NativePremiseBytes.Tell.finishAt operands layout start)) := by
  let next := {st.levels level with bindings := (st.levels level).bindings.extend (lhs, rhs)}
  obtain ⟨after, abstract, ran, native, records, root, bindings, flagRead, frame, endpoint⟩ :=
    NativeEquationEffect.tell (X86PlacedFrameAddress.nativeBase other) extra vector point controls operands code.input node fitHead read
      slotRead candidateRead layout prepared code.append geometry levelRoot codes knowledge st level SymbolicPortCode.passReg lhs rhs
      old l r fits code.result
  have exactExecution :
      executeInstructionWith (SymbolicExecution.profile knowledge).step st
        (.transform (.test (.perform (.tell lhs rhs)) level SymbolicPortCode.passReg)) = .ok (advance st level next) := rfl
  have abstractExact : abstract = advance st level next := Except.ok.inj (native.symm.trans exactExecution)
  subst abstract
  have atLevel : (advance st level next).levels level = next := by
    simp [advance, StoreInstructions.State.setLevel, StoreInstructions.State.write]
  rw [atLevel] at bindings
  refine ⟨after, ran, frame, exactExecution, rfl,
    ⟨(NativeEquationAgenda.records_iff memory positive short _ _).mp (same ▸ records), root, bindings,
      NativeRoleGate.Ports.preserved selected frame keepsUses⟩, ?_, endpoint⟩
  simpa [flag, advance, StoreInstructions.State.setLevel, StoreInstructions.State.write, WordExecution.State.write] using flagRead

end Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseStep
