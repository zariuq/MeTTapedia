module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeNestedSearch
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeAgendaBindingEntry
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeRootedResolution
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeEquationAgenda

/-!
# Resolve at a search leaf

The selected leaf already holds the local equation tip.
Entering resolution installs the register view and declares
the agenda extent, then launches the rooted solver with
the existing shared and local histories. Its writes leave
those histories resident, even when it reports a conflict.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeResolveLeaf

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls Reads footprint)
open X86PlacedScalar (Code)
open NativeArenaGeometry (Region)
open NativeRoleGate (WordAt Ports)
open NativeAgendaEntrySeal (Mode Pending)
open NativeNestedPlan (Shared Local)
open NativeLiveRootEntry (Descriptor Held)
open NativeBindingRootMemory (Covered)
open PackedEquations (Arena readWords)
open PackedWorklist (Words)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

def setup (slot agenda terms size : Word) : List NativeRegisterLiterals.Literal :=
  [⟨6, slot⟩, ⟨5, agenda⟩, ⟨3, terms⟩, ⟨15, size⟩, ⟨12, 0⟩, ⟨13, 1⟩]

def solveAt (mode : Mode) (start : ℕ) : ℕ := start + 60 + mode.size

def emit {slot : Word} (localTip sharedTip : WordAt slot) (agenda terms size : Word)
    (mode : Mode) (start retry exhausted malformed : ℕ) : List ℕ :=
  NativeRegisterLiterals.emit (setup slot agenda terms size) ++
    (NativeAgendaEntrySeal.emit mode localTip.offset sharedTip.offset (start + 60) (solveAt mode start) ++
      NativeRootedResolution.emit (solveAt mode start) retry exhausted malformed)

theorem emit_end {slot : Word} (localTip sharedTip : WordAt slot) (agenda terms size : Word)
    (mode : Mode) (start retry exhausted malformed : ℕ) :
    start + (emit localTip sharedTip agenda terms size mode start retry exhausted malformed).length =
      NativeRootedResolution.endAt (solveAt mode start) := by
  simp only [emit, List.length_append, NativeRegisterLiterals.emit_size,
    show (setup slot agenda terms size).length = 6 from rfl, NativeAgendaEntrySeal.emit_size, ← Nat.add_assoc]
  exact NativeRootedResolution.extent _ _ _ _

structure Placed {slot : Word} (localTip sharedTip : WordAt slot) (agenda terms size : Word) (mode : Mode)
    (image : NativeImage.View) (start retry exhausted malformed : ℕ) : Prop where
  setupFits : start + 60 ≤ image.size
  regs : Code image start (NativeRegisterLiterals.emit (setup slot agenda terms size))
  entryCode : NativeAgendaEntrySeal.Placed image (start + 60) (solveAt mode start) localTip.offset sharedTip.offset mode
  solve : NativeRootedResolution.Placed image (solveAt mode start) retry exhausted malformed

theorem placed_of_emitted {slot : Word} (localTip sharedTip : WordAt slot) (agenda terms size : Word) (mode : Mode)
    (image : NativeImage.View) (start retry exhausted malformed : ℕ)
    (extent : NativeRootedResolution.endAt (solveAt mode start) ≤ image.size)
    (next : retry ≤ image.size) (lack : exhausted ≤ image.size) (bad : malformed ≤ image.size)
    (short : image.size < 2 ^ 31) (bytes : Code image start (emit localTip sharedTip agenda terms size mode start retry exhausted malformed)) :
    Placed localTip sharedTip agenda terms size mode image start retry exhausted malformed := by
  obtain ⟨regs, rest⟩ := NativeWords.code_append (show Code image start
    (NativeRegisterLiterals.emit (setup slot agenda terms size) ++ _) from bytes)
  change Code image (start + 60) _ at rest
  obtain ⟨extentCode, solve⟩ := NativeWords.code_append rest
  rw [NativeAgendaEntrySeal.emit_size] at solve
  have fit : solveAt mode start ≤ image.size := by
    have endBound := extent
    unfold NativeRootedResolution.endAt NativeRootedResolution.atRefuse NativeRootedResolution.atAccept
      NativeRootedResolution.atSolver NativeSolverImage.finishRooted NativeBindingRoots.endAt NativeBindingRoots.atTail
      NativeBindingRoots.atLoop NativeBindingRoots.atRoots NativeSolverImage.bindingAt NativeSolverImage.shared NativeSolverImage.expandAt
      at endBound
    omega
  exact ⟨by unfold solveAt at fit; omega, regs,
    NativeAgendaEntrySeal.placed_of_emitted image mode localTip.offset sharedTip.offset (start + 60)
      (solveAt mode start) fit fit short extentCode,
    NativeRootedResolution.placed_of_emitted image _ _ _ _ extent next lack bad short solve⟩

universe u p
variable {σ : LPSignature.{u,u,p,u}} {slot : Word} {nc ec mc ac tc rc postCap dirCap : ℕ}
variable {term : NativeTermArena.Layout nc ec} {map : Region mc} {d : Descriptor} {roots : Region rc}
variable {agenda : NativeAgendaRecords.Layout ac} {trail : NativeAgendaRecords.Layout tc}
variable {image : NativeImage.View} {base : BitVec 48}
variable {shared : Shared σ ac postCap dirCap} {localTip commonTip : WordAt slot} {uses : Ports slot}
variable {arena oldTrail : Arena} {terms : PackedTerms.Arena} {parent common : Word} {before : Native}
variable {entry : FiringPremiseTape.Entry σ}

theorem pending (mode : Mode) (leaf : Local shared localTip uses arena parent entry before)
    (capacity : 0 < ac) (short : 24 * ac ≤ 2 ^ 31) (bank : shared.bank = NativeEquationAgenda.bank agenda capacity short)
    (extent : match mode with
      | .unchanged => Reads before (agenda.header.cell 0).address (BitVec.ofNat 64 arena.size)
      | .appended => parent = BitVec.ofNat 64 arena.size) :
    Pending agenda arena parent before mode := by
  have records := (NativeEquationAgenda.records_iff agenda capacity short arena before).mp (bank ▸ leaf.records)
  cases mode with
  | unchanged => exact .unchanged ⟨records.fits, extent, records.node⟩
  | appended => exact .appended records extent

/-- A nonempty native search supplies both solver chains.
    The shared chain is read at the original snapshot,
    and the local chain is read at the branch's actual tip. -/
theorem chains_at_observation {size : ℕ} {root : WordAt slot} {startUses : Ports slot}
    (plan : NativeNestedPlan.Plan shared size root startUses) (same : arena.size = size)
    (nonempty : 0 < plan.depth) (observed : plan.observes arena parent entry before)
    (baseWords : Words) (baseChain : readWords arena common = some baseWords.reverse)
    (positive : 0 < ac) (short : 24 * ac ≤ 2 ^ 31) (bank : shared.bank = NativeEquationAgenda.bank agenda positive short) :
    ∃ selected tip localWords, Local shared plan.lastRoot plan.lastUses selected tip entry before ∧
      Pending agenda selected tip before .appended ∧
      readWords selected tip = some localWords ∧ readWords selected common = some baseWords.reverse := by
  obtain ⟨selected, tip, longer, newest, leaf⟩ := plan.observed_tip same nonempty observed
  have direct := leaf.binding.1
  rw [← PackedEquations.read_words_exact] at direct
  obtain ⟨localWords, readLocal, _⟩ := Option.bind_eq_some_iff.mp direct
  have baseBound := PackedEquations.read_bound PackedEquations.wordCodes arena common baseChain
  exact ⟨selected, tip, localWords, leaf, pending .appended leaf positive short bank newest, readLocal,
    (longer.read PackedEquations.wordCodes baseBound).trans baseChain⟩

private theorem pending_preserved {mode : Mode} (live : Pending agenda arena parent before mode) {after : Native}
    {regs : Finset Register} (frame : X86StateFrame.Frame regs ∅ before after) :
    Pending agenda arena parent after mode := by
  cases live with
  | unchanged ready => exact .unchanged (ready.preserved frame)
  | appended records length =>
    exact .appended (NativeAgendaFloor.saved records frame (NativeAgendaFloor.Keeps.empty _ _)) length

structure Scratch (term : NativeTermArena.Layout nc ec) (map : Region mc) (d : Descriptor)
    (agenda : NativeAgendaRecords.Layout ac) (trail : NativeAgendaRecords.Layout tc) (roots : Region rc)
    (terms : PackedTerms.Arena) (oldTrail : Arena) (values : Array Word) (state : Native) : Prop where
  graph : NativeTermArena.Ready term terms state
  stage : NativeSubstitutionFrame.Ready term map d.solver.substitution terms state
  bindings : NativeAgendaRecords.Ready trail oldTrail state
  auxiliary : NativeBindingStep.Aux term d.solver agenda trail state
  operands : Held d roots values state

abbrev initialRegs := NativeRegisterLiterals.clobbers (setup 0 0 0 0)
abbrev clobbers := (initialRegs ∪ NativeAgendaEntrySeal.clobbers) ∪ NativeRootedResolution.clobbers

theorem clobbers_data : clobbers ⊆ dataRegisters :=
  Finset.union_subset
    (Finset.union_subset (NativeRegisterLiterals.clobbers_data _) NativeAgendaEntrySeal.clobbers_data)
    (Finset.union_subset (Finset.union_subset NativeResolvePrepare.clobbers_data NativeSolverStep.clobbers_data) (by decide))

theorem clobbers_stack : key (4 : Fin 16) ∉ clobbers := by decide +kernel

private theorem setup_clobbers (s a t n : Word) : NativeRegisterLiterals.clobbers (setup s a t n) = initialRegs := rfl
private theorem setup_stack : key (4 : Fin 16) ∉ initialRegs := by decide

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {start retry exhausted malformed : ℕ} (mode : Mode)
    (placement : Placed localTip commonTip agenda.words.pointer term.nodes.pointer (BitVec.ofNat 64 terms.nodes.size)
      mode image start retry exhausted malformed)
    (point : At image before base start) (controls : Controls before)
    (space : NativeBindingMemory.Geometry term map d.solver agenda trail image base)
    (rootSpace : NativeBindingRootMemory.Geometry roots d term map agenda trail image base)
    (leaf : Local shared localTip uses arena parent entry before) (pending : Pending agenda arena parent before mode)
    (commonRead : Reads before commonTip.cell.address common)
    (symbols : UnifierHeaders.Symbols σ) {interned : Array (Term σ)}
    (decode : PackedTerms.decode symbols terms = some interned) (codebook : shared.codes = PackedTerms.codebook interned)
    (localWords baseWords : Words) (localChain : readWords arena parent = some localWords)
    (baseChain : readWords arena common = some baseWords.reverse)
    (trailEmpty : readWords oldTrail (NativeBindingTrail.root oldTrail) = some [])
    (facts : SymbolicExecution.Equations σ) (baseRead : PackedWorklist.readEquations symbols terms baseWords = some facts)
    (machine : WordExecution.State) (target : SourceSyntax.Reg)
    (values : Array Word) (original : List (Term σ)) (scratch : Scratch term map d agenda trail roots terms oldTrail values before)
    (readRoots : PackedRootedMeaning.roots symbols terms values = some original)
    (fuel : ℕ) (wordBudget : PackedWorklist.Reserve fuel terms.nodes.size terms.children.size)
    (needed : NativeSolverResources.Budget)
    (plan : NativeSolverResources.planned fuel (arena.size + (localWords.length + baseWords.length)) oldTrail.size
      (.working ⟨terms, baseWords ++ localWords.reverse, []⟩) = some needed)
    (available : needed.Within ⟨nc, ec, mc, ac, tc⟩) :
    letI : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after cost writes rootedWrites,
      (X86FuelPrefix.fetches cost).run before = .ok () after ∧
      X86StateFrame.Frame clobbers (NativeAgendaEntrySeal.bytes agenda mode ∪ (writes ∪ rootedWrites)) before after ∧
      NativeSolverStep.Writes term map d.solver agenda trail writes ∧ Covered roots rootedWrites ∧
      NativeAgendaFloor.Keeps agenda arena.size (NativeAgendaEntrySeal.bytes agenda mode ∪ (writes ∪ rootedWrites)) ∧
      NativeAgendaRecords.Records agenda arena after ∧
      NativeTermArena.Ready term terms after ∧
      lookup after 12 = some 0 ∧
      NativeRootedResolution.Answer symbols d roots term map agenda trail original terms after (unifyTotal (entry.bindings.problem facts)) ∧
      Nonempty (At image after base retry) := by
  let : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
  let : VectorOpcodeHandlers := vector
  let items := setup slot agenda.words.pointer term.nodes.pointer (BitVec.ofNat 64 terms.nodes.size)
  obtain ⟨a, installed, regFrame, registers, ⟨atSeal⟩⟩ :=
    NativeRegisterLiterals.fetched other extra vector point items placement.setupFits placement.regs
      (fun _ => none) (NativeRegisterCopies.Ready.empty before)
  rw [setup_clobbers] at regFrame
  have support : NativeAgendaBindingEntry.Support term map d.solver agenda trail terms oldTrail a :=
    ⟨scratch.graph.preserved regFrame, scratch.stage.preserved regFrame setup_stack, scratch.bindings.preserved regFrame,
      scratch.auxiliary.preserved regFrame, registers 5 _ rfl, registers 3 _ rfl, registers 15 _ rfl,
      registers 12 _ rfl, registers 13 _ rfl⟩
  have stableRegisters : initialRegs ⊆ dataRegisters := NativeRegisterLiterals.clobbers_data _
  have privateHold : Pending agenda arena parent a mode := pending_preserved pending regFrame
  obtain ⟨b, sealed, headerFrame, live, baseHere, ⟨atSolve⟩⟩ :=
    NativeAgendaBindingEntry.fetched other extra vector localTip commonTip parent common mode placement.entryCode atSeal
      (controls.transport regFrame stableRegisters) (registers 6 _ rfl) (leaf.head.preserved regFrame (by simp))
      (commonRead.preserved regFrame (by simp)) privateHold support space
  have headerEffect : NativeSolverStep.Writes term map d.solver agenda trail (NativeAgendaEntrySeal.bytes agenda mode) := by
    cases mode with
    | unchanged => exact .idle
    | appended => exact .header
  have keptRoots := NativeRootedSolverStep.held_after rootSpace
    ⟨scratch.operands.descriptor.kept regFrame (by simp) (by simp), scratch.operands.words.preserved regFrame⟩
    headerFrame headerEffect
  let source : SymbolicExecution.Frame σ := ⟨machine, shared.store, fun _ => entry⟩
  have typed : PackedEquations.read (PackedTerms.codebook interned) arena parent =
      some (source.levels 0).bindings.newer := codebook ▸ leaf.binding.1
  have preparedFrame := regFrame.trans headerFrame
  have entered := X86FuelPrefix.fetches_then 6 mode.steps before a b installed sealed
  obtain ⟨after, cost, writes, rootWrites, ran, solved, touches, keeps, rootTouched, graph, answer, _, result⟩ :=
    NativeRootedResolution.fetched other extra vector placement.solve atSolve
      (controls.transport preparedFrame (Finset.union_subset stableRegisters NativeAgendaEntrySeal.clobbers_data)) space rootSpace
      symbols terms arena oldTrail parent common localWords baseWords live baseHere localChain baseChain trailEmpty facts source 0 target
      decode baseRead typed values original keptRoots readRoots fuel wordBudget needed plan available
  have keptHeader : NativeAgendaFloor.Keeps agenda arena.size (NativeAgendaEntrySeal.bytes agenda mode) := by
    cases mode with
    | unchanged => exact NativeAgendaFloor.Keeps.empty _ _
    | appended => exact NativeAgendaFloor.header _ _
  have combined := preparedFrame.trans solved
  rw [Finset.empty_union] at combined
  exact ⟨after, 6 + mode.steps + cost, writes, rootWrites, X86FuelPrefix.fetches_then _ _ before b after entered ran,
    combined, touches, rootTouched, keptHeader.union keeps, NativeAgendaFloor.saved live.dispatch.agendaReady.records solved keeps,
    graph, (solved.lookup 12 (by decide +kernel)).trans live.dispatch.zero, answer, result⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeResolveLeaf
