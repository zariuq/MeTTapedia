module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseHandoff

@[expose] public section

/-!
# From native OPEN to the resolver entry

The emitted prefix opens a local level, runs the entire
premise tape, reinstalls the resolver argument registers,
and passes the actual selected chain to resolution. This
does not require a second packing of the selected equations.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseScriptRun

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Reads Controls CodeApart footprint)
open NativeArenaGeometry (Region)
open NativeLiveRootEntry (Descriptor)
open NativeOccurrenceFrame (Placement)
open NativeRoleGate (WordAt)
open NativePremisePlan (Context Cursor Tape heldRegisters)
open NativePremiseProgram (Instruction Script)
open NativePremiseHandoff (HeldData Apart restore restoredRegisters)
open NativePremiseSeed (packed)
open PackedEquations (Arena readWords)
open PackedPremiseTape (mode)
open NativeObservationEntry (Encoded)
open FiringResolutionInput (operands pending)
open NativeSolverResources (Budget)
open Derivation.SymbolicFiring (Attempt Rules LiveWorld)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}} {rules : Rules σ} {world : LiveWorld σ}
variable {nc ec mc ac tc rc : ℕ} {term : NativeTermArena.Layout nc ec} {map : Region mc} {d : Descriptor}
variable {trail : NativeAgendaRecords.Layout tc} {roots : Region rc}
variable {context : Context σ ac} {slot : Word} {shared : WordAt slot}
variable {prior oldTrail : Arena} {first : WordAt slot} {last : Cursor σ slot}
variable {image : NativeImage.View} {base : BitVec 48}

def lower (tape : Tape context (Cursor.opened prior first) last) (shared : WordAt slot)
    (term : NativeTermArena.Layout nc ec) (terms : PackedTerms.Arena) : Script σ ac :=
  ⟨first.offset, last.rootCell.offset, shared.offset, tape.instructions, restore slot term context.agenda terms⟩

def premiseBytes (tape : Tape context (Cursor.opened prior first) last) : Finset ℕ :=
  footprint first.cell.address ∪ tape.writes

def prefixRegisters (tape : Tape context (Cursor.opened prior first) last) : Finset Register :=
  (NativeSymbolicOpen.clobbers ∪ tape.clobbers) ∪ restoredRegisters

theorem prefix_data (tape : Tape context (Cursor.opened prior first) last) : prefixRegisters tape ⊆ dataRegisters :=
  Finset.union_subset (Finset.union_subset NativeSymbolicOpen.clobbers_data tape.clobbers_data) NativePremiseHandoff.restored_data

theorem prefix_held (tape : Tape context (Cursor.opened prior first) last) :
    Disjoint heldRegisters (prefixRegisters tape) :=
  Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨by decide, tape.held⟩, by decide⟩

noncomputable abbrev handlers := X86IndexedAddress.handlers

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {start refused invalid : ℕ} {before : Native} (trial : Attempt rules world)
    (tape : Tape context (Cursor.opened prior first) last)
    (store : context.store = SymbolicExecution.storeOf world)
    (compiled : tape.instructions.map Instruction.source = FiringPremiseTape.compile trial)
    (machine : WordExecution.State) (symbols : UnifierHeaders.Symbols σ) (terms : PackedTerms.Arena)
    {interned : Array (Term σ)} (termRead : PackedTerms.decode symbols terms = some interned)
    (codes : context.codes = PackedTerms.codebook interned)
    (point : At image before base start) (controls : Controls before)
    (extent : (lower tape shared term terms).endAt start ≤ image.size)
    (placed : (lower tape shared term terms).Placed image start refused invalid)
    (space : Tape.Geometry context image base tape)
    (snapshot : context.snapshot.Ready before) (separate : context.snapshot.Apart (premiseBytes tape))
    (oldRecords : NativeEquationAppend.Represents context.bank prior before)
    (openingSafe : ∀ i j, Disjoint (footprint (NativeEquationAppend.location context.bank i j)) (footprint first.cell.address))
    (openCode : CodeApart image base (footprint first.cell.address))
    (slotRead : lookup before 6 = some slot) (zero : lookup before 12 = some 0) (one : lookup before 13 = some 1)
    (baseRoot : Word) (sourceRoots : Array Word)
    (held : HeldData term map d context.agenda trail roots terms prior oldTrail sourceRoots shared baseRoot before)
    (kept : Apart term d context.agenda trail roots shared (premiseBytes tape))
    (solver : NativeBindingMemory.Geometry term map d.solver context.agenda trail image base)
    (rootSpace : NativeBindingRootMemory.Geometry roots d term map context.agenda trail image base)
    (baseWords : PackedWorklist.Words) (baseChain : readWords prior baseRoot = some baseWords.reverse)
    (baseRead : PackedWorklist.readEquations symbols terms baseWords = some world.state.knowledge)
    (emptyTrail : readWords oldTrail (NativeBindingTrail.root oldTrail) = some [])
    (readRoots : PackedRootedMeaning.roots symbols terms sourceRoots = some (operands trial))
    (fuel : ℕ) (wordBudget : PackedWorklist.Reserve fuel terms.nodes.size terms.children.size)
    (needed : Budget)
    (plan : NativeSolverResources.planned fuel ((packed last).arena.size + ((packed last).newer.length + baseWords.length)) oldTrail.size
      (.working ⟨terms, baseWords ++ (packed last).newer.reverse, []⟩) = some needed)
    (fits : needed.Within ⟨nc, ec, mc, ac, tc⟩) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after steps, (X86FuelPrefix.fetches steps).run before = .ok () after ∧
      X86StateFrame.Frame (prefixRegisters tape ∪ NativeAgendaEntrySeal.clobbers)
        (premiseBytes tape ∪ NativeAgendaEntrySeal.bytes context.agenda (mode trial)) before after ∧
      Nonempty (Encoded term map d context.agenda trail roots symbols world.state.knowledge
        (pending trial machine) (SymbolicPrepared.level trial) (operands trial) after) ∧
      Nonempty (At image after base ((lower tape shared term terms).endAt start)) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  let script := lower tape shared term terms
  have endAt : script.sealAt start + script.mode.size + 11 ≤ image.size := extent
  have restoreRoom : script.setupAt start + 40 ≤ image.size := by
    change script.setupAt start + 40 + script.mode.size + 11 ≤ image.size at endAt
    omega
  have tapeRoom : NativePremiseProgram.tapeEnd tape.instructions (start + 7) ≤ image.size :=
    (Nat.le_add_right _ 40).trans restoreRoom
  let initial : SymbolicExecution.Frame σ := ⟨machine, context.store, fun _ => SymbolicExecution.initial σ⟩
  obtain ⟨opened, openRan, openFrame, _, arena, root, noUses, ⟨atTape⟩⟩ :=
    NativeSymbolicOpen.fetched other extra vector first context.bank prior oldRecords openingSafe openCode
      point controls slotRead zero ((NativePremiseProgram.tape_forward tape.instructions (start + 7)).trans tapeRoom)
      placed.opening world.state.knowledge initial 0
  have fresh : NativePremiseRun.Resident context (Cursor.opened prior first) opened :=
    ⟨snapshot.kept openFrame (separate.mono Finset.subset_union_left), arena, root,
      ⟨PackedEquations.read_empty context.codes prior, rfl⟩, by
        simpa only [initial, StoreInstructions.State.setLevel, Function.update_self, Cursor.opened] using noUses⟩
  obtain ⟨done, cost, recorded, tapeFrame, resident, ⟨atSetup⟩⟩ :=
    NativePremiseRun.fetched other extra vector world.state.knowledge machine tape atTape
      (controls.transport openFrame NativeSymbolicOpen.clobbers_data) tapeRoom placed.instructions space
      (separate.mono Finset.subset_union_right) fresh
  have shape := NativePremiseSeed.shape trial prior first tape store compiled resident
  obtain ⟨setup, loadRan, loadFrame, installed, ⟨atResolver⟩⟩ :=
    NativePremiseHandoff.fetched (term := term) (agenda := context.agenda) (terms := terms)
      other extra vector atSetup slot restoreRoom placed.setup
  have writes : X86StateFrame.Frame (prefixRegisters tape) (premiseBytes tape) before setup := by
    have joined := (openFrame.trans tapeFrame).trans loadFrame
    rw [Finset.union_empty] at joined
    exact joined
  have retain (r : Fin 16) (inside : key r ∈ heldRegisters) : lookup setup r = lookup before r :=
    writes.lookup r (fun overwritten => Finset.disjoint_left.mp (prefix_held tape) inside overwritten)
  have preserved := held.kept writes
    (fun overwritten => Finset.disjoint_left.mp (prefix_held tape) (by decide : key (4 : Fin 16) ∈ heldRegisters) overwritten) kept
  have support : NativeAgendaBindingEntry.Support term map d.solver context.agenda trail terms oldTrail setup :=
    ⟨preserved.termsReady, preserved.stage, preserved.trailReady, preserved.aux, installed.agendaBase,
      installed.termBase, installed.termCount, (retain 12 (by decide)).trans zero, (retain 13 (by decide)).trans one⟩
  have modeHere : script.mode = mode trial := script.mode_exact trial compiled
  have entryBytes := placed.entry
  change NativeAgendaEntrySeal.Placed image (script.sealAt start) (script.endAt start)
    last.rootCell.offset shared.offset script.mode at entryBytes
  rw [modeHere] at entryBytes
  obtain ⟨after, entered, extentFrame, encoded, endpoint⟩ :=
    NativePremiseToResolve.fetched other extra vector last.rootCell shared baseRoot trial machine symbols terms prior oldTrail
      (packed last) termRead (codes ▸ shape) context.positive context.short atResolver
      (controls.transport writes (prefix_data tape)) entryBytes installed.slotPointer
      (resident.head.preserved loadFrame (by simp)) preserved.sharedRead
      (resident.records.preserved loadFrame (by intro _ _; simp)) preserved.oldCount
      support solver rootSpace baseWords baseChain baseRead emptyTrail sourceRoots preserved.liveRoots readRoots preserved.savedAgenda
      fuel wordBudget needed plan fits
  have throughTape := X86FuelPrefix.fetches_then 1 cost before opened done openRan recorded
  have throughSetup := X86FuelPrefix.fetches_then (1 + cost) 4 before done setup throughTape loadRan
  exact ⟨after, (1 + cost + 4) + (mode trial).steps,
    X86FuelPrefix.fetches_then (1 + cost + 4) (mode trial).steps before setup after throughSetup entered,
    writes.trans extentFrame, encoded, endpoint⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseScriptRun

end
