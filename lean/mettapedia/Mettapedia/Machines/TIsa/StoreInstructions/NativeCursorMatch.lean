module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePostingMatch

/-!
# An indexed posting drives the native MATCH body

The posted ordinal supplies the abstract index register
and the native occurrence lookup together. The emitted
body is unchanged when a different ordinal arrives, and
both MATCH exits leave the advanced posting cursor usable.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeCursorMatch

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls CodeApart Reads footprint)
open X86PlacedScalar (Code)
open NativeArenaGeometry (Region)
open NativePostingWindow (Window)
open NativePostingCursor (Header Ready positionBytes)
open NativeOccurrenceFrame (Placement)
open NativeRoleGate (Ports WordAt)
open NativeEquationAppend (Bank)
open PackedEquations (Arena Node)
open PackedOccurrences (Codes)
open Derivation (Role)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

variable {packed : PackedOccurrences.Layout} {index : PackedIndex.Layout} {queryKey postsCap capacity : ℕ}
variable {slot : Word} {arena : Arena}

structure Body (packed : PackedOccurrences.Layout) (slot : Word) (capacity : ℕ) (arena : Arena) where
  placement : Placement packed
  reference : Fin packed.occurrences.size
  uses : Ports slot
  mark : WordAt slot
  previous : WordAt slot
  target : WordAt slot
  pattern : Word
  bank : Bank capacity
  room : arena.size < capacity
  referenceNode : Node
  role : Role

def Body.native (body : Body packed slot capacity arena) (start refused : ℕ) : List ℕ :=
  NativePostingMatch.emit body.placement body.reference body.uses body.mark body.previous body.target body.pattern body.bank
    body.room body.referenceNode body.role start refused

def Body.emit (body : Body packed slot capacity arena) (start done invalid refused : ℕ) : List ℕ :=
  NativePostingVisit.emitOffer body.placement start done invalid ++ body.native (start + 104) refused

theorem Body.endAt (body : Body packed slot capacity arena) (start done invalid refused : ℕ) :
    start + (body.emit start done invalid refused).length = start + 104 + (body.native (start + 104) refused).length := by
  simp only [Body.emit, List.length_append, ← Nat.add_assoc, NativePostingVisit.offer_size]

def Body.node (body : Body packed slot capacity arena) (parent : Word) (i : Fin packed.occurrences.size) : Node :=
  ⟨parent, body.pattern, packed.occurrences[i.val].2⟩

def Body.chosen (body : Body packed slot capacity arena) (i : Fin packed.occurrences.size) :=
  NativePostingMatch.chosen body.placement i body.uses body.mark body.previous body.target body.pattern body.bank body.room

def Body.writes (body : Body packed slot capacity arena) (parent : Word) (i : Fin packed.occurrences.size) : Finset ℕ :=
  (body.chosen i).writes (body.node parent i)

noncomputable abbrev handlers := X86IndexedAddress.handlers
abbrev clobbers := NativePostingVisit.clobbers ∪ NativePostingMatch.clobbers
theorem clobbers_data : clobbers ⊆ dataRegisters :=
  Finset.union_subset NativePostingVisit.clobbers_data NativePostingMatch.clobbers_data

universe u p
variable {σ : LPSignature.{u,u,p,u}} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start done invalid refused pos : ℕ} {before : Native}
    (body : Body packed slot capacity arena) (window : Window index queryKey) (region : Region postsCap) (header : Header)
    (knowledge : SymbolicExecution.Equations σ) (codes : Codes (Term σ)) (state : SymbolicExecution.Frame σ)
    (forms : PackedOccurrences.pack codes state.store = some packed)
    (pattern atom : Term σ) (level identity : ℕ) (parent : Word) (inside : pos < window.count)
    (offered : PackedOccurrences.at? codes packed (window.entries[pos]'(window.length.symm ▸ inside)).toNat = some (identity, atom))
    (point : At image before base start) (controls : Controls before)
    (cursor : lookup before 6 = some header.pointer) (one : lookup before 13 = some 1)
    (ready : Ready header region window pos before) (snapshot : body.placement.Ready before)
    (safe : CodeApart image base (positionBytes header))
    (outside : ∀ i : Fin postsCap, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header))
    (separate : body.placement.Apart (positionBytes header))
    (uses : body.uses.Represents before (state.levels level)) (head : Reads before body.previous.cell.address parent)
    (records : NativeEquationAppend.Represents body.bank arena before)
    (keepUses : ∀ cell ∈ body.uses.taken ++ body.uses.read, Disjoint (footprint cell.cell.address) (positionBytes header))
    (keepHead : Disjoint (footprint body.previous.cell.address) (positionBytes header))
    (keepRecords : ∀ i j, Disjoint (footprint (NativeEquationAppend.location body.bank i j)) (positionBytes header))
    (older : PackedEquations.read codes arena parent = some (state.levels level).bindings.newer)
    (fit : PackedEquations.CanAppend arena parent) (lhs : codes.decode body.pattern = some pattern)
    (geometry : ∀ i, (body.chosen i).Geometry (body.node parent i) image base)
    (cursorFields : ∀ i (field : Fin 3), Disjoint (footprint (header.cell field).address) (body.writes parent i))
    (cursorPostings : ∀ i (field : Fin postsCap), Disjoint (footprint ((region.wordCell field).cell 0).address) (body.writes parent i))
    (occurrenceSpace : ∀ i, body.placement.Apart (body.writes parent i))
    (extent : start + (body.emit start done invalid refused).length ≤ image.size)
    (finished : done ≤ image.size) (bad : invalid ≤ image.size) (deny : refused + 6 ≤ image.size) (short : image.size < 2 ^ 31)
    (code : Code image start (body.emit start done invalid refused))
    (refusal : Code image refused (NativeSymbolicEmission.refuse NativePremiseProgram.flag)) :
    let ordinal := window.entries[pos]'(window.length.symm ▸ inside)
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after steps abstract,
      (X86FuelPrefix.fetches steps).run before = .ok () after ∧
      executeInstructionWith (SymbolicExecution.profile knowledge).step (state.write SymbolicPortCode.indexReg ordinal)
        (.transform (.premise body.role pattern level SymbolicPortCode.indexReg SymbolicPortCode.passReg)) = .ok abstract ∧
      lookup after NativePremiseProgram.flag = some (abstract.machine.registers SymbolicPortCode.passReg) ∧
      Ready header region window (pos + 1) after ∧ body.placement.Ready after ∧
      if body.role.allows (state.levels level) identity then
        ∃ i : Fin packed.occurrences.size, i.val = ordinal.toNat ∧
          X86StateFrame.Frame clobbers
            (positionBytes header ∪ body.writes parent i) before after ∧
          NativeEquationAppend.Represents body.bank (arena.push (body.node parent i)) after ∧
          Reads after body.target.cell.address (PackedEquations.next arena) ∧
          PackedEquations.Symbolic.Represents codes (arena.push (body.node parent i))
            (PackedEquations.next arena) (abstract.levels (level + 1)).bindings ∧
          (body.uses.add body.mark body.role).Represents after (abstract.levels (level + 1)) ∧
          Reads after body.previous.cell.address parent ∧
          Nonempty (At image after base (start + (body.emit start done invalid refused).length))
      else X86StateFrame.Frame clobbers (positionBytes header) before after ∧
        Nonempty (At image after base (refused + 6)) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  let ordinal := window.entries[pos]'(window.length.symm ▸ inside)
  let indexed := state.write SymbolicPortCode.indexReg ordinal
  have endAt := body.endAt start done invalid refused
  rw [endAt] at extent
  obtain ⟨select, bodyBytes⟩ := NativeWords.code_append (show Code image start
    (NativePostingVisit.emitOffer body.placement start done invalid ++ body.native (start + 104) refused) from code)
  rw [NativePostingVisit.offer_size] at bodyBytes
  have selected := NativePostingVisit.offered_of_emitted body.placement image start done invalid
    ((Nat.le_add_right _ _).trans extent) finished bad short select
  obtain ⟨atMatch, visiting, cursorFrame, seen, _, advanced, readyData, ⟨pointMatch⟩⟩ :=
    NativePostingVisit.fetched_offer codes other extra vector header region window body.placement point controls selected
      cursor one ready snapshot safe outside separate inside identity atom offered
  have indexReg : indexed.machine.registers SymbolicPortCode.indexReg = ordinal := by
    simp [indexed, StoreInstructions.State.write, WordExecution.State.write]
  obtain ⟨after, steps, abstract, ran, executed, flag, outcome⟩ :=
    NativePostingMatch.fetched other extra vector pointMatch (controls.transport cursorFrame NativePostingVisit.clobbers_data)
      knowledge codes indexed forms body.role pattern atom level identity ordinal body.placement body.reference seen indexReg
      body.uses body.mark body.previous body.target body.pattern body.bank body.room parent
      (NativeRoleGate.Ports.preserved uses cursorFrame keepUses) (head.preserved cursorFrame keepHead)
      (records.preserved cursorFrame keepRecords) older fit lhs body.referenceNode geometry extent deny short bodyBytes refusal
  change (if body.role.allows (state.levels level) identity then _ else _) at outcome
  have execution := X86FuelPrefix.fetches_then 18 steps before atMatch after visiting ran
  by_cases taken : body.role.allows (state.levels level) identity
  · rw [if_pos taken] at outcome
    obtain ⟨i, coordinate, changed, arena, root, bindings, consumed, prior, endpoint⟩ := outcome
    refine ⟨after, 18 + steps, abstract, execution, executed, flag,
      advanced.kept changed (cursorFields i) (cursorPostings i), readyData.kept changed (occurrenceSpace i), ?_⟩
    rw [if_pos taken]
    refine ⟨i, coordinate, cursorFrame.trans changed, arena, root, bindings, consumed, prior, ?_⟩
    rw [endAt]
    exact endpoint
  · rw [if_neg taken] at outcome
    obtain ⟨unchanged, endpoint⟩ := outcome
    have frame := cursorFrame.trans unchanged
    rw [Finset.union_empty] at frame
    refine ⟨after, 18 + steps, abstract, execution, executed, flag,
      advanced.kept unchanged (by intro; simp) (by intro; simp), readyData.kept unchanged
        (separate.mono (Finset.empty_subset _)), ?_⟩
    rw [if_neg taken]
    exact ⟨frame, endpoint⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeCursorMatch
