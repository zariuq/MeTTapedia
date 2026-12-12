module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeCursorMatch
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeBacktrackArena
public import Mettapedia.Machines.TIsa.StoreInstructions.NativePostingResume

/-!
# Native port scopes and their retained parent data

The selected occurrence promotes one new local level.
The preceding level still owns its equation prefix and
use cells and keeps its already-advanced posting cursor.
This is the data needed after a recursive child returns.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePortScope

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls Reads CodeApart footprint)
open X86PlacedScalar (Code)
open NativeArenaGeometry (Region)
open NativeOccurrenceFrame (Placement)
open NativePostingWindow (Window)
open NativePostingCursor (Header positionBytes)
open NativeCursorMatch (Body)
open NativeRoleGate (Ports WordAt)
open PackedOccurrences (Codes)
open PackedEquations (Arena)
open NativeEquationAppend (Represents location)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}} {packed : PackedOccurrences.Layout} {index : PackedIndex.Layout}
variable {queryKey postsCap capacity : ℕ} {arena : Arena} {slot : Word}

structure Port (packed : PackedOccurrences.Layout) (index : PackedIndex.Layout) (queryKey postsCap : ℕ)
    (slot : Word) (capacity : ℕ) (arena : Arena) where
  window : Window index queryKey
  postings : Region postsCap
  header : Header
  body : Body packed slot capacity arena

variable {port : Port packed index queryKey postsCap slot capacity arena}

def Port.position (port : Port packed index queryKey postsCap slot capacity arena) : Finset ℕ :=
  positionBytes port.header

def Port.trialBytes (port : Port packed index queryKey postsCap slot capacity arena) (parent : Word) : Finset ℕ :=
  port.position ∪ port.body.writes parent port.body.reference

theorem Body.uniform_writes (body : Body packed slot capacity arena) (parent : Word)
    (i j : Fin packed.occurrences.size) : body.writes parent i = body.writes parent j := by
  rfl

structure Ready (port : Port packed index queryKey postsCap slot capacity arena)
    (entry : FiringPremiseTape.Entry σ) (parent : Word) (pos : ℕ) (state : Native) : Prop where
  cursor : NativePostingCursor.Ready port.header port.postings port.window pos state
  snapshot : port.body.placement.Ready state
  head : Reads state port.body.previous.cell.address parent
  uses : port.body.uses.Represents state entry
  records : Represents port.body.bank arena state

structure Apart (port : Port packed index queryKey postsCap slot capacity arena) (bytes : Finset ℕ) : Prop where
  header : ∀ i : Fin 3, Disjoint (footprint (port.header.cell i).address) bytes
  postings : ∀ i : Fin postsCap, Disjoint (footprint ((port.postings.wordCell i).cell 0).address) bytes
  snapshot : port.body.placement.Apart bytes
  head : Disjoint (footprint port.body.previous.cell.address) bytes
  uses : ∀ spot ∈ port.body.uses.taken ++ port.body.uses.read, Disjoint (footprint spot.cell.address) bytes
  records : ∀ i : Fin capacity, i.val < arena.size → ∀ field, Disjoint (footprint (location port.body.bank i field)) bytes

theorem Apart.mono {a b : Finset ℕ} (outside : Apart port b) (contained : a ⊆ b) : Apart port a :=
  ⟨fun i => (outside.header i).mono_right contained, fun i => (outside.postings i).mono_right contained,
    outside.snapshot.mono contained, outside.head.mono_right contained, fun spot used => (outside.uses spot used).mono_right contained,
    fun i old field => (outside.records i old field).mono_right contained⟩

theorem Ready.kept {entry : FiringPremiseTape.Entry σ} {parent : Word} {pos : ℕ} {before after : Native}
    {regs : Finset Register} {bytes : Finset ℕ} (ready : Ready port entry parent pos before)
    (frame : X86StateFrame.Frame regs bytes before after) (outside : Apart port bytes) :
    Ready port entry parent pos after :=
  ⟨ready.cursor.kept frame outside.header outside.postings, ready.snapshot.kept frame outside.snapshot,
    ready.head.preserved frame outside.head, NativeRoleGate.Ports.preserved ready.uses frame outside.uses,
    ⟨ready.records.1, fun i node old field => (ready.records.2 i node old field).preserved frame
      (outside.records i (Array.getElem?_eq_some_iff.mp old).1 field)⟩⟩

theorem empty_apart (port : Port packed index queryKey postsCap slot capacity arena) : Apart port ∅ :=
  ⟨by simp, by simp, ⟨by simp, by simp, by simp, by simp⟩, by simp, by simp, by simp⟩

structure Geometry (port : Port packed index queryKey postsCap slot capacity arena) (parent : Word)
    (image : NativeImage.View) (base : BitVec 48) : Prop where
  cursorCode : CodeApart image base port.position
  cursorPostings : ∀ i : Fin postsCap, Disjoint (footprint ((port.postings.wordCell i).cell 0).address) port.position
  cursorSnapshot : port.body.placement.Apart port.position
  cursorUses : ∀ cell ∈ port.body.uses.taken ++ port.body.uses.read, Disjoint (footprint cell.cell.address) port.position
  cursorHead : Disjoint (footprint port.body.previous.cell.address) port.position
  cursorRecords : ∀ i j, Disjoint (footprint (location port.body.bank i j)) port.position
  candidates : ∀ i, (port.body.chosen i).Geometry (port.body.node parent i) image base
  header : ∀ i (field : Fin 3), Disjoint (footprint (port.header.cell field).address) (port.body.writes parent i)
  postings : ∀ i (field : Fin postsCap), Disjoint (footprint ((port.postings.wordCell field).cell 0).address) (port.body.writes parent i)
  occurrences : ∀ i, port.body.placement.Apart (port.body.writes parent i)

theorem Geometry.records {parent : Word} {image : NativeImage.View} {base : BitVec 48}
    (geometry : Geometry port parent image base) (choice : Fin packed.occurrences.size)
    (i : Fin capacity) (live : i.val < arena.size) (field : Fin 3) :
    Disjoint (footprint (location port.body.bank i field)) (port.trialBytes parent) := by
  have chosen := geometry.candidates choice
  rw [Port.trialBytes, Body.uniform_writes port.body parent port.body.reference choice]
  refine Finset.disjoint_union_right.mpr ⟨geometry.cursorRecords i field, ?_⟩
  refine Finset.disjoint_union_right.mpr ⟨chosen.priorArena i field, ?_⟩
  refine Finset.disjoint_union_right.mpr ⟨?_, chosen.append.root i field⟩
  exact (NativeBacktrackArena.Suffix.cell port.body.bank ⟨arena.size, port.body.room⟩
    NativeEquationInputs.registers (port.body.node parent choice)).apart i live field

noncomputable abbrev handlers := X86IndexedAddress.handlers

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

/-- Recover the native facts about the parent after
    trying one candidate. The child, when reached, also
    has its own exact local match and packed equation tip. -/
theorem attempt (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start done invalid refused pos : ℕ} {before : Native}
    (port : Port packed index queryKey postsCap slot capacity arena)
    (knowledge : SymbolicExecution.Equations σ) (codes : Codes (Term σ)) (state : SymbolicExecution.Frame σ)
    (forms : PackedOccurrences.pack codes state.store = some packed)
    (pattern atom : Term σ) (level identity : ℕ) (parent : Word) (inside : pos < port.window.count)
    (offered : PackedOccurrences.at? codes packed (port.window.entries[pos]'(port.window.length.symm ▸ inside)).toNat =
      some (identity, atom))
    (point : At image before base start) (controls : Controls before)
    (cursor : lookup before 6 = some port.header.pointer) (one : lookup before 13 = some 1)
    (ready : Ready port (state.levels level) parent pos before)
    (older : PackedEquations.read codes arena parent = some (state.levels level).bindings.newer)
    (fit : PackedEquations.CanAppend arena parent) (lhs : codes.decode port.body.pattern = some pattern)
    (geometry : Geometry port parent image base)
    (extent : start + (port.body.emit start done invalid refused).length ≤ image.size)
    (finished : done ≤ image.size) (bad : invalid ≤ image.size) (deny : refused + 6 ≤ image.size) (short : image.size < 2 ^ 31)
    (code : Code image start (port.body.emit start done invalid refused))
    (refusal : Code image refused (NativeSymbolicEmission.refuse NativePremiseProgram.flag)) :
    let ordinal := port.window.entries[pos]'(port.window.length.symm ▸ inside)
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after steps abstract,
      (X86FuelPrefix.fetches steps).run before = .ok () after ∧
      X86StateFrame.Frame NativeCursorMatch.clobbers (port.trialBytes parent) before after ∧
      Ready port (state.levels level) parent (pos + 1) after ∧
      executeInstructionWith (SymbolicExecution.profile knowledge).step (state.write SymbolicPortCode.indexReg ordinal)
        (.transform (.premise port.body.role pattern level SymbolicPortCode.indexReg SymbolicPortCode.passReg)) = .ok abstract ∧
      if port.body.role.allows (state.levels level) identity then
        ∃ i : Fin packed.occurrences.size, i.val = ordinal.toNat ∧
          Represents port.body.bank (arena.push (port.body.node parent i)) after ∧
          Reads after port.body.target.cell.address (PackedEquations.next arena) ∧
          PackedEquations.Symbolic.Represents codes (arena.push (port.body.node parent i))
            (PackedEquations.next arena) (abstract.levels (level + 1)).bindings ∧
          (port.body.uses.add port.body.mark port.body.role).Represents after (abstract.levels (level + 1)) ∧
          Nonempty (At image after base (start + (port.body.emit start done invalid refused).length))
      else Nonempty (At image after base (refused + 6)) := by
  obtain ⟨after, steps, abstract, ran, exactStep, _, nextCursor, snapshot, outcome⟩ :=
    NativeCursorMatch.fetched other extra vector port.body port.window port.postings port.header
      knowledge codes state forms pattern atom level identity parent inside offered point controls cursor one
      ready.cursor ready.snapshot geometry.cursorCode geometry.cursorPostings geometry.cursorSnapshot ready.uses
      ready.head ready.records geometry.cursorUses geometry.cursorHead geometry.cursorRecords older fit lhs geometry.candidates
      geometry.header geometry.postings geometry.occurrences extent finished bad deny short code refusal
  by_cases allowed : port.body.role.allows (state.levels level) identity
  · rw [if_pos allowed] at outcome
    obtain ⟨i, coordinate, frame, extended, childRoot, equations, selection, prior, endpoint⟩ := outcome
    have written : X86StateFrame.Frame NativeCursorMatch.clobbers (port.trialBytes parent) before after := by
      rw [Port.trialBytes, Body.uniform_writes port.body parent port.body.reference i]
      exact frame
    have records : Represents port.body.bank arena after :=
      ⟨ready.records.1, fun i' node selected field =>
        (ready.records.2 i' node selected field).preserved written
          (geometry.records i i' (Array.getElem?_eq_some_iff.mp selected).1 field)⟩
    have uses := NativeRoleGate.Ports.preserved ready.uses frame (fun spot present =>
      Finset.disjoint_union_right.mpr ⟨geometry.cursorUses spot present, (geometry.candidates i).priorUses spot present⟩)
    exact ⟨after, steps, abstract, ran, written, ⟨nextCursor, snapshot, prior, uses, records⟩, exactStep, by
      rw [if_pos allowed]
      exact ⟨i, coordinate, extended, childRoot, equations, selection, endpoint⟩⟩
  · rw [if_neg allowed] at outcome
    obtain ⟨frame, endpoint⟩ := outcome
    exact ⟨after, steps, abstract, ran, frame.mono (Finset.Subset.refl _) Finset.subset_union_left,
      ⟨nextCursor, snapshot, ready.head.preserved frame geometry.cursorHead,
        NativeRoleGate.Ports.preserved ready.uses frame geometry.cursorUses, ready.records.preserved frame geometry.cursorRecords⟩,
      exactStep, by rwa [if_neg allowed]⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativePortScope
