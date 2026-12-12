module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePostingVisit
public import Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseInstruction

/-!
# Reuse a MATCH body for a cursor's actual candidate

Candidate addresses and the candidate's term word are
operands, not part of this body. The cursor already
selected the bank; the body does not repeat the lookup.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePostingMatch

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls Reads)
open X86PlacedScalar (Code)
open NativeOccurrenceFrame (Placement)
open NativePostingVisit (Observation)
open NativeRoleGate (Ports WordAt)
open NativePremiseInstruction (layout)
open NativePremiseProgram (flag)
open NativeEquationAppend (Bank)
open PackedEquations (Arena Node)
open PackedOccurrences (Codes)
open Derivation (Role)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

variable {packed : PackedOccurrences.Layout} {slot : Word} {capacity : ℕ} {arena : Arena}

def arguments (slot bank head : Word) : List NativeRegisterLiterals.Literal :=
  [⟨6, slot⟩, ⟨11, bank⟩, ⟨3, head⟩]

def chosen (placement : Placement packed) (ordinal : Fin packed.occurrences.size)
    (uses : Ports slot) (mark previous target : WordAt slot) (pattern : Word)
    (bank : Bank capacity) (room : arena.size < capacity) :
    NativeSymbolicPremise.Layout slot (placement.banks ordinal).pointer capacity arena :=
  layout placement ordinal uses mark previous target (.literal pattern) bank room

def emit (placement : Placement packed) (ordinal : Fin packed.occurrences.size)
    (uses : Ports slot) (mark previous target : WordAt slot) (pattern : Word)
    (bank : Bank capacity) (room : arena.size < capacity) (node : Node) (role : Role)
    (start refused : ℕ) : List ℕ :=
  NativeRegisterLiterals.emit (arguments slot bank.pointer (PackedEquations.next arena)) ++
    NativeSymbolicEmission.emit (chosen placement ordinal uses mark previous target pattern bank room)
      node role (start + 30) refused flag

theorem same_body (placement : Placement packed) (left right : Fin packed.occurrences.size)
    (uses : Ports slot) (mark previous target : WordAt slot) (pattern : Word)
    (bank : Bank capacity) (room : arena.size < capacity) (a b : Node) (role : Role) (start refused : ℕ) :
    emit placement left uses mark previous target pattern bank room a role start refused =
      emit placement right uses mark previous target pattern bank room b role start refused := by
  unfold emit
  rw [NativeSymbolicEmission.same_body_for_other_equation _ a b]
  rfl

theorem emit_end (placement : Placement packed) (ordinal : Fin packed.occurrences.size)
    (uses : Ports slot) (mark previous target : WordAt slot) (pattern : Word)
    (bank : Bank capacity) (room : arena.size < capacity) (node : Node) (role : Role)
    (start refused : ℕ) :
    start + (emit placement ordinal uses mark previous target pattern bank room node role start refused).length =
      (chosen placement ordinal uses mark previous target pattern bank room).finish
        (NativeSymbolicEmission.rememberAt (chosen placement ordinal uses mark previous target pattern bank room) role (start + 30)) + 6 := by
  simp only [emit, List.length_append, ← Nat.add_assoc, NativeRegisterLiterals.emit_size, arguments,
    List.length_cons, List.length_nil]
  exact NativeSymbolicEmission.size _ _ _ _ _ _

abbrev argumentRegisters : Finset Register := {.rsi, .r11, .rbx, .rip}
abbrev clobbers := argumentRegisters ∪ NativeSymbolicPremise.clobbers SymbolicPortCode.passReg
theorem clobbers_data : clobbers ⊆ dataRegisters :=
  Finset.union_subset (by decide) (NativeSymbolicPremise.clobbers_data SymbolicPortCode.passReg)
noncomputable abbrev handlers := X86IndexedAddress.handlers

universe u p
variable {σ : LPSignature.{u,u,p,u}} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

/-- Enter the same body using the bank and word actually
    produced by the cursor, including its native refusal path. -/
theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start refused : ℕ} {before : Native}
    (point : At image before base start) (controls : Controls before)
    (knowledge : SymbolicExecution.Equations σ) (codes : Codes (Term σ))
    (st : SymbolicExecution.Frame σ) (forms : PackedOccurrences.pack codes st.store = some packed)
    (role : Role) (pattern atom : Term σ) (level identity : ℕ) (ordinal : Word)
    (placement : Placement packed) (reference : Fin packed.occurrences.size)
    (seen : Observation codes placement ordinal before identity atom)
    (sourceOrdinal : st.machine.registers SymbolicPortCode.indexReg = ordinal)
    (uses : Ports slot) (mark previous target : WordAt slot) (patternWord : Word)
    (bank : Bank capacity) (room : arena.size < capacity) (parent : Word)
    (seenUses : uses.Represents before (st.levels level)) (held : Reads before previous.cell.address parent)
    (records : NativeEquationAppend.Represents bank arena before)
    (older : PackedEquations.read codes arena parent = some (st.levels level).bindings.newer)
    (fit : PackedEquations.CanAppend arena parent) (lhs : codes.decode patternWord = some pattern)
    (referenceNode : Node)
    (geometry : ∀ i : Fin packed.occurrences.size,
      (chosen placement i uses mark previous target patternWord bank room).Geometry
        ⟨parent, patternWord, packed.occurrences[i.val].2⟩ image base)
    (extent : start + (emit placement reference uses mark previous target patternWord bank room referenceNode role start refused).length ≤ image.size)
    (denied : refused + 6 ≤ image.size) (short : image.size < 2 ^ 31)
    (code : Code image start (emit placement reference uses mark previous target patternWord bank room referenceNode role start refused))
    (refusal : Code image refused (NativeSymbolicEmission.refuse flag)) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after cost abstract,
      (X86FuelPrefix.fetches cost).run before = .ok () after ∧
      executeInstructionWith (SymbolicExecution.profile knowledge).step st
        (.transform (.premise role pattern level SymbolicPortCode.indexReg SymbolicPortCode.passReg)) = .ok abstract ∧
      lookup after flag = some (abstract.machine.registers SymbolicPortCode.passReg) ∧
      if role.allows (st.levels level) identity then
        ∃ i : Fin packed.occurrences.size, i.val = ordinal.toNat ∧
          X86StateFrame.Frame clobbers
            ((chosen placement i uses mark previous target patternWord bank room).writes
              ⟨parent, patternWord, packed.occurrences[i.val].2⟩) before after ∧
          NativeEquationAppend.Represents bank (arena.push ⟨parent, patternWord, packed.occurrences[i.val].2⟩) after ∧
          Reads after target.cell.address (PackedEquations.next arena) ∧
          PackedEquations.Symbolic.Represents codes (arena.push ⟨parent, patternWord, packed.occurrences[i.val].2⟩)
            (PackedEquations.next arena) (abstract.levels (level + 1)).bindings ∧
          (uses.add mark role).Represents after (abstract.levels (level + 1)) ∧ Reads after previous.cell.address parent ∧
          Nonempty (At image after base (start + (emit placement reference uses mark previous target patternWord bank room
            referenceNode role start refused).length))
      else X86StateFrame.Frame clobbers ∅ before after ∧ Nonempty (At image after base (refused + 6)) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨i, coordinate, candidate, offered, term, rhs⟩ := seen.read
  let current := chosen placement i uses mark previous target patternWord bank room
  let node : Node := ⟨parent, patternWord, packed.occurrences[i.val].2⟩
  have same := same_body placement reference i uses mark previous target patternWord bank room referenceNode node role start refused
  rw [same] at extent code
  obtain ⟨setup, body⟩ := NativeWords.code_append (show Code image start
    (NativeRegisterLiterals.emit (arguments slot bank.pointer (PackedEquations.next arena)) ++
      NativeSymbolicEmission.emit current node role (start + 30) refused flag) from code)
  have endBound : start + 30 + (NativeSymbolicEmission.emit current node role (start + 30) refused flag).length ≤ image.size := by
    simpa only [emit, List.length_append, ← Nat.add_assoc, NativeRegisterLiterals.emit_size, arguments, List.length_cons,
      List.length_nil] using extent
  have placed := NativeSymbolicEmission.checked_of_emitted current node role image (start + 30) refused flag endBound denied short body refusal
  obtain ⟨setupDone, reloaded, setupFrame, fields, ⟨atBody⟩⟩ := NativeRegisterLiterals.fetched other extra vector point
    (arguments slot bank.pointer (PackedEquations.next arena)) (show start + 30 ≤ image.size by omega) setup (fun _ => none)
    (NativeRegisterCopies.Ready.empty before)
  have registers : NativeRegisterLiterals.clobbers (arguments slot bank.pointer (PackedEquations.next arena)) ⊆ argumentRegisters := by
    simp only [arguments, NativeRegisterLiterals.clobbers, X86Immediate32.writes, Finset.union_subset_iff, Finset.empty_subset, and_true]
    decide
  have initialized := setupFrame.mono registers (Finset.Subset.refl _)
  have preparation : NativePremiseInputs.Prepared slot (placement.banks i).pointer bank.pointer (PackedEquations.next arena) setupDone :=
    ⟨fields 6 _ rfl, (initialized.lookup 7 (by decide)).trans candidate, fields 11 _ rfl, fields 3 _ rfl⟩
  have ready : current.Ready node (st.levels level) identity setupDone :=
    ⟨preparation.candidate, preparation.slot, ⟨offered.1, offered.2.preserved initialized (by simp)⟩,
      NativeRoleGate.Ports.preserved seenUses initialized (by intro _ _; simp),
      ⟨held.preserved initialized (by simp), rfl, term.preserved initialized (by simp)⟩,
      preparation.destination (records.preserved initialized (by intro _ _; simp)),
      by change Register.r11 ∉ NativeRoleGate.clobbers; decide,
      by change Register.rsi ∉ NativeRoleGate.clobbers; decide,
      by change Register.rbx ∉ NativeRoleGate.clobbers; decide⟩
  obtain ⟨after, steps, abstract, ran, written, stepExact, result, outcome⟩ :=
    NativeSymbolicPremise.fetched (X86PlacedFrameAddress.nativeBase other) extra vector atBody
      (controls.transport initialized (by decide)) knowledge codes st forms role pattern level SymbolicPortCode.indexReg
      SymbolicPortCode.passReg identity atom (by rw [sourceOrdinal]; exact seen.atOrdinal)
      current node fit ready placed (geometry i) older lhs rhs
  rw [NativeCandidateLookup.match_handlers] at ran
  refine ⟨after, 3 + steps, abstract, X86FuelPrefix.fetches_then 3 steps before setupDone after reloaded ran, stepExact, result, ?_⟩
  by_cases allowed : role.allows (st.levels level) identity
  · rw [if_pos allowed] at written outcome ⊢
    have joined := initialized.trans written
    rw [Finset.empty_union] at joined
    refine ⟨i, coordinate, joined, outcome.1, outcome.2.1, outcome.2.2.1, outcome.2.2.2.1, outcome.2.2.2.2.1, ?_⟩
    rw [same, emit_end]
    exact outcome.2.2.2.2.2
  · rw [if_neg allowed] at written outcome ⊢
    exact ⟨by simpa only [Finset.empty_union] using initialized.trans written, outcome.2.2⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativePostingMatch
