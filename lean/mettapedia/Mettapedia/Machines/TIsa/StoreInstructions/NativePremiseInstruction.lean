module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseInputs
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeOccurrenceFrame

/-!
# A complete emitted selected MATCH instruction

Setup and MATCH are one fetched execution. In particular,
neither the old directory register nor the old header
register is used as evidence for the next lookup.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseInstruction

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls Reads)
open PackedEquations (Arena Node)
open NativeEquationAppend (Bank)
open NativeRoleGate (Ports WordAt)
open NativePremiseProgram (Instruction flag)
open NativePremiseStep (Recorded advance)
open NativePremiseInputs (selection destination)
open NativeOccurrenceFrame (Placement placement)
open NativeEquationInputs (Operands)
open Derivation (Role)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}} {capacity : ℕ} {arena : Arena} {slot : Word}

def layout {packed : PackedOccurrences.Layout} (ready : Placement packed)
    (ordinal : Fin packed.occurrences.size) (uses : Ports slot) (record previous target : WordAt slot)
    (patternSource : NativeWords.Source (ready.banks ordinal).pointer) (bank : Bank capacity) (room : arena.size < capacity) :
    NativeSymbolicPremise.Layout slot (ready.banks ordinal).pointer capacity arena where
  identity := NativePackedOccurrence.identity (ready.banks ordinal)
  value := NativePackedOccurrence.termCode (ready.banks ordinal)
  uses := uses
  record := record
  operands := ⟨previous, patternSource, (NativePackedOccurrence.termCode (ready.banks ordinal)).source⟩
  readsValue := rfl
  destination := destination bank room target

def select {packed : PackedOccurrences.Layout} (snapshot : Placement packed)
    (ordinal : Fin packed.occurrences.size) (uses : Ports slot) (record previous target : WordAt slot)
    (patternSource : NativeWords.Source (snapshot.banks ordinal).pointer) (bank : Bank capacity) (room : arena.size < capacity)
    (node : Node) (role : Role) (pattern : Term σ) : Instruction σ capacity :=
  ⟨selection slot snapshot.header.header snapshot.header.directory.pointer (BitVec.ofNat 64 ordinal.val)
    bank.pointer (PackedEquations.next arena),
    .select (layout snapshot ordinal uses record previous target patternSource bank room) node role pattern ordinal.val
      10 snapshot.header.countOffset⟩

abbrev setupRegisters : Finset Register := {.rsi, .rdi, .r11, .rbx, .rdx, .r10, .rip}
abbrev clobbers := setupRegisters ∪ NativeSymbolicLookup.clobbers SymbolicPortCode.passReg
noncomputable abbrev handlers := X86IndexedAddress.handlers

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

theorem fetched_select (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start refused invalid : ℕ} {before : Native}
    (point : At image before base start) (controls : Controls before)
    (knowledge : SymbolicExecution.Equations σ) (codes : PackedOccurrences.Codes (Term σ))
    (st : SymbolicExecution.Frame σ) {packed : PackedOccurrences.Layout}
    (packedStore : PackedOccurrences.pack codes st.store = some packed)
    (role : Role) (pattern atom : Term σ) (level identity : ℕ)
    (snapshot : NativePackedOccurrence.Prepared packed before) (ordinal : Fin packed.occurrences.size)
    (coordinate : ordinal.val = (st.machine.registers SymbolicPortCode.indexReg).toNat)
    (offered : PackedOccurrences.at? codes packed ordinal.val = some (identity, atom))
    (allowed : role.allows (st.levels level) identity = true)
    (uses : Ports slot) (record previous target : WordAt slot)
    (patternSource : NativeWords.Source (snapshot.banks ordinal).pointer) (bank : Bank capacity) (room : arena.size < capacity)
    (node : Node) (rawTerm : node.right = (packed.occurrences[ordinal.val]).2) (fitHead : PackedEquations.CanAppend arena node.older)
    (usesRead : uses.Represents before (st.levels level)) (prior : Reads before previous.cell.address node.older)
    (patternRead : patternSource.Ready before node.left) (equations : NativeEquationAppend.Represents bank arena before)
    (code : (select (placement snapshot) ordinal uses record previous target patternSource bank room node role pattern).Placed image start refused invalid)
    (geometry : (layout (placement snapshot) ordinal uses record previous target patternSource bank room).Geometry node image base)
    (older : PackedEquations.read codes arena node.older = some (st.levels level).bindings.newer)
    (lhs : codes.decode node.left = some pattern)
    (memory : NativeAgendaRecords.Layout capacity) (positive : 0 < capacity) (short : 24 * capacity ≤ 2 ^ 31)
    (same : bank = NativeEquationAgenda.bank memory positive short) :
    let op := select (placement snapshot) ordinal uses record previous target patternSource bank room node role pattern
    let next := NativeSymbolicPremise.extended st role pattern level identity atom
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after steps,
      (X86FuelPrefix.fetches steps).run before = .ok () after ∧
      X86StateFrame.Frame clobbers ((layout (placement snapshot) ordinal uses record previous target patternSource bank room).writes node) before after ∧
      executeInstructionWith (SymbolicExecution.profile knowledge).step st
        (.transform (.premise role pattern level SymbolicPortCode.indexReg SymbolicPortCode.passReg)) =
        .ok (advance st (level + 1) next) ∧
      op.source.record st.store (st.levels level) = some (next, (pattern, atom)) ∧
      Recorded codes memory (arena.push node) target.cell.address (PackedEquations.next arena) (uses.add record role) next after ∧
      lookup after flag = some 1 ∧ Nonempty (At image after base (op.finish start)) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  let present := layout (placement snapshot) ordinal uses record previous target patternSource bank room
  have body : NativePremiseBytes.Match.Placed present node role image 10 flag snapshot.lookupCode.countOffset
      (start + 60) refused invalid := code.operation
  have extent : start + 60 ≤ image.size := (Nat.le_add_right _ 30).trans body.lookup.extent
  obtain ⟨middle, setup, frame, selected, ⟨atMatch⟩⟩ := NativePremiseInputs.fetched_selection other extra vector
    point slot snapshot.lookupCode.header snapshot.lookupCode.directory.pointer (BitVec.ofNat 64 ordinal.val)
    bank.pointer (PackedEquations.next arena) extent code.load
  have ordinalRead : lookup middle 10 = some (st.machine.registers SymbolicPortCode.indexReg) := by
    simpa only [coordinate, BitVec.ofNat_toNat, BitVec.setWidth_eq] using selected.ordinal
  let available := snapshot.after_registers frame
  have input : NativeSymbolicLookup.Context present node (st.levels level) middle :=
    ⟨selected.equation.slot, NativeRoleGate.Ports.preserved usesRead frame (by intro _ _; simp),
      prior.preserved frame (by simp), patternSource.ready_preserved patternRead frame (by simp),
      selected.equation.destination (equations.preserved frame (by intro _ _; simp)),
      by change Register.r11 ∉ NativeCandidateLookup.clobbers; decide,
      by change Register.rsi ∉ NativeCandidateLookup.clobbers; decide,
      by change Register.rbx ∉ NativeCandidateLookup.clobbers; decide,
      by change Register.r11 ∉ NativeRoleGate.clobbers; decide,
      by change Register.rsi ∉ NativeRoleGate.clobbers; decide,
      by change Register.rbx ∉ NativeRoleGate.clobbers; decide⟩
  obtain ⟨after, steps, ran, writes, abstract, recorded, result, bit, endpoint⟩ :=
    NativePremiseStep.selected other extra vector atMatch (controls.transport frame (by decide)) knowledge codes st packedStore
      role pattern atom level identity 10 (coordinate ▸ offered) allowed available selected.equation.candidate selected.table
      (by decide) ordinalRead ordinal coordinate present rfl rfl node rawTerm fitHead input body geometry older lhs memory positive short same
  have trace := @X86FuelPrefix.fetches_then (handlers other extra) vector 6 steps before middle after setup ran
  have combined := frame.trans writes
  rw [Finset.empty_union] at combined
  exact ⟨after, 6 + steps, trace, combined, abstract, recorded, result, bit, endpoint⟩

def tell {candidate : Word} (operands : Operands slot candidate) (bank : Bank capacity)
    (room : arena.size < capacity) (node : Node) (lhs rhs : Term σ) : Instruction σ capacity :=
  ⟨NativePremiseInputs.equation slot candidate bank.pointer (PackedEquations.next arena),
    .tell operands (destination bank room operands.previous) node lhs rhs⟩

abbrev tellRegisters : Finset Register :=
  ({.rsi, .rdi, .r11, .rbx, .rip} : Finset Register) ∪ (NativeEquationInputs.clobbers ∪ X86Immediate32.writes flag)

theorem fetched_tell (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start refused invalid : ℕ} {before : Native}
    (point : At image before base start) (controls : Controls before)
    (knowledge : SymbolicExecution.Equations σ) (codes : PackedOccurrences.Codes (Term σ))
    (st : SymbolicExecution.Frame σ) (level : ℕ) (lhs rhs : Term σ)
    {candidate : Word} (operands : Operands slot candidate) (bank : Bank capacity) (room : arena.size < capacity)
    (node : Node) (fitHead : PackedEquations.CanAppend arena node.older)
    (read : operands.Ready before node) (equations : NativeEquationAppend.Represents bank arena before)
    (code : (tell operands bank room node lhs rhs).Placed image start refused invalid)
    (extent : (tell operands bank room node lhs rhs).finish start ≤ image.size)
    (geometry : (destination bank room operands.previous).Geometry node image base)
    (old : PackedEquations.read codes arena node.older = some (st.levels level).bindings.newer)
    (l : codes.decode node.left = some lhs) (r : codes.decode node.right = some rhs)
    (uses : Ports slot) (used : uses.Represents before (st.levels level))
    (keepsUses : ∀ spot ∈ uses.taken ++ uses.read, Disjoint (X86PlacedMemory.footprint spot.cell.address)
      ((destination bank room operands.previous).writes node))
    (memory : NativeAgendaRecords.Layout capacity) (positive : 0 < capacity) (short : 24 * capacity ≤ 2 ^ 31)
    (same : bank = NativeEquationAgenda.bank memory positive short) :
    let op := tell operands bank room node lhs rhs
    let next := {st.levels level with bindings := (st.levels level).bindings.extend (lhs, rhs)}
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after,
      (X86FuelPrefix.fetches 12).run before = .ok () after ∧
      X86StateFrame.Frame tellRegisters ((destination bank room operands.previous).writes node) before after ∧
      executeInstructionWith (SymbolicExecution.profile knowledge).step st
        (.transform (.test (.perform (.tell lhs rhs)) level SymbolicPortCode.passReg)) = .ok (advance st level next) ∧
      op.source.record st.store (st.levels level) = some (next, (lhs, rhs)) ∧
      Recorded codes memory (arena.push node) operands.previous.cell.address (PackedEquations.next arena) uses next after ∧
      lookup after flag = some 1 ∧ Nonempty (At image after base (op.finish start)) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  let dest := destination bank room operands.previous
  have endRoom : NativePremiseBytes.Tell.finishAt operands dest (start + 40) ≤ image.size := extent
  have fits : start + 40 ≤ image.size := by unfold NativePremiseBytes.Tell.finishAt at endRoom; omega
  obtain ⟨middle, setup, frame, prepared, ⟨atBody⟩⟩ := NativePremiseInputs.fetched_equation other extra vector
    point slot candidate bank.pointer (PackedEquations.next arena) fits code.load
  have ready : operands.Ready middle node :=
    ⟨read.previous.preserved frame (by simp), operands.left.ready_preserved read.left frame (by simp),
      operands.right.ready_preserved read.right frame (by simp)⟩
  obtain ⟨after, ran, written, abstract, recorded, result, bit, endpoint⟩ :=
    NativePremiseStep.told other extra vector atBody (controls.transport frame (by decide)) knowledge codes st level lhs rhs
      operands dest node code.operation fitHead ready prepared.slot prepared.candidate
      (prepared.destination (equations.preserved frame (by intro _ _; simp))) geometry rfl old l r endRoom
      uses (NativeRoleGate.Ports.preserved used frame (by intro _ _; simp)) keepsUses memory positive short same
  have trace := @X86FuelPrefix.fetches_then (handlers other extra) vector 4 8 before middle after setup ran
  have combined := frame.trans written
  rw [Finset.empty_union] at combined
  exact ⟨after, trace, combined, abstract, recorded, result, bit, endpoint⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseInstruction
