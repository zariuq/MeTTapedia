module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeSolvedSearch
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeLeafObserver

import all Mettapedia.Machines.TIsa.StoreInstructions.NativeSolvedSearch
import all Mettapedia.Machines.TIsa.StoreInstructions.NativeLeafObserver
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# A native search leaf resolves, observes, and returns

The resolver runs on the branch's equations. Its success
edge borrows a separate probe agenda for the guard tape.
All three decisions (inconsistent, guard-refused, checked)
rejoin the same retry; only a checked branch supplies
physical collection masks to its caller.
-/

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeAdmittedSearch

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedScalar (Code CompareBranch)
open X86PlacedMemory (Controls Reads footprint)
open NativeArenaGeometry (Region)
open NativeRoleGate (WordAt Ports)
open NativeNestedPlan (Shared Closing)
open NativeLeafReset (Workspace)
open NativeLeafObserver (Checked native operands)
open NativeLeafObserver renaming Program → ObservationProgram
open NativeObserverInstruction (Banks count)
open NativeObserverTape (Persistent Fitted Claims banksUsed)
open NativeBindingSelection (Separated)
open NativeObservationEntry (Routed branchAt observerAt)
open PackedEquations (Arena readWords)
open PackedWorklist (Words)
open FiringPremiseTape (Entry)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}} {slot : Word} {nc ec mc ac pc tc rc postCap dirCap : ℕ}
variable {w : Workspace nc ec mc ac tc rc} {layout : NativeObserverScratch.Layout}
variable {probe : NativeAgendaRecords.Layout pc}
variable {shared : Shared σ ac postCap dirCap} {origin : Arena} {firstTip : Word}
variable {tip common : WordAt slot} {uses : Ports slot} {image : NativeImage.View} {base : BitVec 48}

def emit (w : Workspace nc ec mc ac tc rc) (short : 8 * rc ≤ 2 ^ 31)
    (tip common : WordAt slot) (program : ObservationProgram σ) (store : Derivation.Store (Term σ))
    (banks : Banks (count program.operations) store.occurrences.length) (start retry exhausted malformed : ℕ) : List ℕ :=
  let setup := NativeSolvedSearch.solverAt w short start
  NativeSolvedSearch.emit w short tip common start (branchAt setup) exhausted malformed ++
    (NativeDecisions.compareBytes .notEqual 0 12 (branchAt setup) retry ++
      NativeObserverCode.emit banks program.roots.length store.occurrences.length retry retry exhausted malformed
        (native program) .first (observerAt setup))

structure Placed (w : Workspace nc ec mc ac tc rc) (short : 8 * rc ≤ 2 ^ 31)
    (tip common : WordAt slot) (program : ObservationProgram σ) (store : Derivation.Store (Term σ))
    (banks : Banks (count program.operations) store.occurrences.length)
    (image : NativeImage.View) (start retry exhausted malformed : ℕ) : Prop where
  resolve : NativeSolvedSearch.Placed w short tip common image start (branchAt (NativeSolvedSearch.solverAt w short start))
    exhausted malformed
  branch : CompareBranch image (branchAt (NativeSolvedSearch.solverAt w short start)) retry .notEqual 0 12
  observe : NativeObserverCode.Placed image banks program.roots.length store.occurrences.length retry retry exhausted malformed
    (native program) .first (observerAt (NativeSolvedSearch.solverAt w short start))

theorem placed_of_emitted (w : Workspace nc ec mc ac tc rc) (short : 8 * rc ≤ 2 ^ 31)
    (tip common : WordAt slot) (program : ObservationProgram σ) (store : Derivation.Store (Term σ))
    (banks : Banks (count program.operations) store.occurrences.length)
    (image : NativeImage.View) (start retry exhausted malformed : ℕ)
    (extent : start + (emit w short tip common program store banks start retry exhausted malformed).length ≤ image.size)
    (returns : retry ≤ image.size) (lack : exhausted ≤ image.size) (bad : malformed ≤ image.size)
    (near : image.size < 2 ^ 31) (placed : Code image start (emit w short tip common program store banks start retry exhausted malformed)) :
    Placed w short tip common program store banks image start retry exhausted malformed := by
  let setup := NativeSolvedSearch.solverAt w short start
  obtain ⟨resolve, rest⟩ := NativeWords.code_append (show Code image start
    (NativeSolvedSearch.emit w short tip common start (branchAt setup) exhausted malformed ++ _) from placed)
  rw [NativeSolvedSearch.emit_end] at rest
  change Code image (branchAt setup) _ at rest
  obtain ⟨branch, observe⟩ := NativeWords.code_append rest
  rw [NativeDecisions.compare_size] at observe
  change Code image (observerAt setup) _ at observe
  have endFits := extent
  simp only [emit, List.length_append, ← Nat.add_assoc, NativeSolvedSearch.emit_end, NativeDecisions.compare_size] at endFits
  change observerAt setup + (NativeObserverCode.emit banks program.roots.length store.occurrences.length retry retry exhausted malformed
      (native program) .first (observerAt setup)).length ≤ image.size at endFits
  rw [NativeObserverCode.emit_end] at endFits
  have observerFits := (NativeObserverCode.start_le_end (native program) .first (observerAt setup)).trans endFits
  have branchFits : branchAt setup ≤ image.size := (Nat.le_add_right _ 9).trans observerFits
  have resolveFits := NativeSolvedSearch.emit_end w short tip common start (branchAt setup) exhausted malformed
  exact ⟨NativeSolvedSearch.placed_of_emitted w short tip common image start (branchAt setup) exhausted malformed
      (resolveFits.symm ▸ branchFits) branchFits lack bad near resolve,
    NativeDecisions.compare_placed image _ _ _ _ _ observerFits returns near branch,
    NativeObserverCode.placed_of_emitted image banks _ _ _ _ _ _ _ _ _ endFits returns returns lack bad near observe⟩

def Ambient (w : Workspace nc ec mc ac tc rc) (layout : NativeObserverScratch.Layout)
    (probe : NativeAgendaRecords.Layout pc) (common : WordAt slot) (baseRoot : Word) (native : Native) : Prop :=
  NativeSolvedSearch.Ambient w common baseRoot native ∧ Persistent w.term layout probe w.terms native

structure KeepsAmbient (w : Workspace nc ec mc ac tc rc) (layout : NativeObserverScratch.Layout)
    (probe : NativeAgendaRecords.Layout pc) (common : WordAt slot) (effects : Finset ℕ) : Prop where
  nodes : ∀ i j, Disjoint (footprint ((w.term.record i).cell j).address) effects
  edges : ∀ i, Disjoint (footprint ((w.term.child i).cell 0).address) effects
  baseRoot : Disjoint (footprint common.cell.address) effects
  guardPool : Disjoint (footprint (probe.metadata.cell 1).address) effects
  guardLimit : Disjoint (footprint (probe.metadata.cell 2).address) effects
  guardSaved : Disjoint (footprint (layout.guard.cell 10).address) effects

theorem Ambient.kept {baseRoot : Word} {before after : Native} {effects : Finset ℕ} {regs : Finset Register}
    (initial : Ambient w layout probe common baseRoot before)
    (frame : X86StateFrame.Frame regs effects before after) (stack : key (4 : Fin 16) ∉ regs)
    (apart : KeepsAmbient w layout probe common effects) : Ambient w layout probe common baseRoot after :=
  let input := initial.1.1.kept frame stack apart.nodes apart.edges
  ⟨⟨input, initial.1.2.preserved frame apart.baseRoot⟩, ⟨input.graph, initial.2.pool.preserved frame apart.guardPool,
    initial.2.limit.preserved frame apart.guardLimit, initial.2.saved.preserved frame apart.guardSaved⟩⟩

def observes (program : ObservationProgram σ) (store : Derivation.Store (Term σ))
    (banks : Banks (count program.operations) store.occurrences.length) (choice : Checked σ) (state : Native) : Prop :=
  lookup state 0 = some 1 ∧ Claims banks (store.occurrences.map Prod.fst) state (banksUsed (native program)) choice.claims

abbrev clobbers := NativeSolvedSearch.clobbers ∪ NativeObserverStep.clobbers
theorem clobbers_data : clobbers ⊆ dataRegisters :=
  Finset.union_subset NativeSolvedSearch.clobbers_data NativeObserverStep.clobbers_data

private theorem branch_regs : ({Register.rflags, Register.rip} : Finset Register) ⊆ NativeObserverStep.clobbers := by
  decide +kernel

def writable (w : Workspace nc ec mc ac tc rc) (short : 8 * rc ≤ 2 ^ 31) (layout : NativeObserverScratch.Layout)
    (probe : NativeAgendaRecords.Layout pc) (program : ObservationProgram σ) (store : Derivation.Store (Term σ))
    (banks : Banks (count program.operations) store.occurrences.length) : Finset ℕ :=
  NativeResolverFootprint.closing w short ∪ NativeLeafObserver.writable w.term w.map layout probe w.trail banks

structure Geometry (w : Workspace nc ec mc ac tc rc) (short : 8 * rc ≤ 2 ^ 31) (layout : NativeObserverScratch.Layout)
    (probe : NativeAgendaRecords.Layout pc) (tip common : WordAt slot) (uses : Ports slot)
    (program : ObservationProgram σ) (store : Derivation.Store (Term σ)) (banks : Banks (count program.operations) store.occurrences.length)
    (image : NativeImage.View) (base : BitVec 48) : Prop where
  solver : NativeSolvedSearch.Geometry w short tip common uses image base
  descriptor : w.desk = layout.rootDescriptor
  guardPool : Disjoint (footprint (probe.metadata.cell 1).address) (NativeResolverFootprint.closing w short)
  guardLimit : Disjoint (footprint (probe.metadata.cell 2).address) (NativeResolverFootprint.closing w short)
  guardSaved : Disjoint (footprint (layout.guard.cell 10).address) (NativeResolverFootprint.closing w short)
  commonObserved : Disjoint (footprint common.cell.address) (NativeLeafObserver.writable w.term w.map layout probe w.trail banks)

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

theorem closing (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (short : 8 * rc ≤ 2 ^ 31) (program : ObservationProgram σ)
    (banks : Banks (count program.operations) shared.store.occurrences.length)
    {leaf retry exhausted malformed : ℕ}
    (code : Placed w short tip common program shared.store banks image leaf retry exhausted malformed)
    (geometry : Geometry w short layout probe tip common uses program shared.store banks image base)
    (positive : 0 < ac) (agendaExtent : 24 * ac ≤ 2 ^ 31)
    (bank : shared.bank = NativeEquationAgenda.bank w.agenda positive agendaExtent)
    (machine : WordExecution.State) (target : SourceSyntax.Reg)
    (symbols : UnifierHeaders.Symbols σ) {interned : Array (Term σ)}
    (decode : PackedTerms.decode symbols w.terms = some interned) (codebook : shared.codes = PackedTerms.codebook interned)
    (readRoots : PackedRootedMeaning.roots symbols w.terms w.values = some (operands program shared.store))
    (facts : SymbolicExecution.Equations σ) (baseRoot : Word) (baseWords : Words)
    (inherited : readWords origin baseRoot = some baseWords.reverse)
    (baseRead : PackedWorklist.readEquations symbols w.terms baseWords = some facts)
    (room : ∀ (arena : Arena) (root : Word) (newer : Words) (entry : Entry σ),
      arena.size = w.agendaSize → NativeBacktrackArena.Branch origin firstTip arena root →
      PackedEquations.Symbolic.Represents shared.codes arena root entry.bindings →
      readWords arena root = some newer → NativeSolvedSearch.Fitted w baseWords newer)
    (bankFrame : ∀ i, Separated (banks i) layout.region) (apart : ∀ i j, i ≠ j → Separated (banks i) (banks j))
    (guardRoom : 0 < pc)
    (probePlan :
      ∀ (entry : Entry σ) (answer : Subst σ) (graph : PackedTerms.Arena) (words : Array Word) (fit : words.size ≤ rc)
        (size : words.size = program.roots.length + shared.store.occurrences.length),
        PackedRootedMeaning.roots symbols graph words = some ((operands program shared.store).map answer.applyTerm) →
        let src := NativeLeafObserver.source program shared.store facts machine entry answer
        NativeObserverStep.Geometry src words size w.term w.map layout probe w.trail w.roots fit banks image base ∧
          Fitted (NativeObserverStep.Plan src size graph nc ec mc pc tc) src.report (native program)) :
    Closing other extra vector shared image base (fun _ => leaf) retry clobbers (writable w short layout probe program shared.store banks)
      origin firstTip w.agendaSize tip uses (fun entry => (NativeLeafObserver.check program shared.store facts entry).toList)
      (observes program shared.store banks) (Ambient w layout probe common baseRoot) := by
  let : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
  let : VectorOpcodeHandlers := vector
  intro arena root entry before size history _ ready matched point controls
  obtain ⟨solved, first, ran, solverWrites, zero, answer, reuse, ⟨atBranch⟩⟩ :=
    NativeSolvedSearch.reaches other extra vector short code.resolve geometry.solver positive agendaExtent bank machine target
      symbols decode codebook (operands program shared.store) readRoots facts baseRoot baseWords inherited baseRead room size history
      ready.1 matched point controls
  have scratch : Persistent w.term layout probe w.terms solved :=
    ⟨reuse.1.graph, ready.2.pool.preserved solverWrites geometry.guardPool,
      ready.2.limit.preserved solverWrites geometry.guardLimit, ready.2.saved.preserved solverWrites geometry.guardSaved⟩
  have changedDesk : NativeRootedResolution.Answer symbols layout.rootDescriptor w.roots w.term w.map w.agenda w.trail
      (operands program shared.store) w.terms solved (unifyTotal (entry.bindings.problem facts)) := geometry.descriptor ▸ answer
  obtain ⟨observed, branched, branchWrites, routed⟩ :=
    NativeObservationEntry.routeBorrowed other extra vector code.branch atBranch symbols (operands program shared.store)
      w.terms (unifyTotal (entry.bindings.problem facts)) changedDesk zero scratch.saved
      (fun aux => ⟨scratch.pool, scratch.limit, aux.trailLimit, aux.trailPtr⟩)
  have throughBranch := X86FuelPrefix.fetches_then first 2 before solved observed ran branched
  have fixed : X86StateFrame.Frame clobbers (NativeResolverFootprint.closing w short) before observed := by
    have joined := (solverWrites.trans branchWrites).mono
      (Finset.union_subset_union (Finset.Subset.refl _) branch_regs) (Finset.Subset.refl _)
    rw [Finset.union_empty] at joined
    exact joined
  have pool := scratch.preserved branchWrites
  have commonAt : Reads observed common.cell.address baseRoot := reuse.2.preserved branchWrites (by simp)
  have stackAt : lookup observed 4 = some w.desk.solver.substitution.pointer :=
    (branchWrites.lookup 4 (by decide)).trans reuse.1.stack
  have controlled := controls.transport fixed clobbers_data
  cases result : unifyTotal (entry.bindings.problem facts) with
  | none =>
    rw [result] at routed
    simp only [NativeLeafObserver.check, result, Option.bind_none, Option.toList_none]
    exact ⟨observed, first + 2, [], throughBranch, fixed.mono (Finset.Subset.refl _) Finset.subset_union_left,
      .nil, ⟨⟨⟨pool.graphReady, stackAt⟩, commonAt⟩, pool⟩, routed.2⟩
  | some answer =>
    rw [result] at routed
    obtain ⟨after, last, ranLast, frame, resident, verdict⟩ :=
      NativeLeafObserver.from_routed other extra vector program shared.store facts machine entry answer symbols banks
        routed controlled code.observe bankFrame apart guardRoom (probePlan entry answer)
    have finalFrame : X86StateFrame.Frame clobbers (writable w short layout probe program shared.store banks) before after := by
      have both := fixed.trans frame
      exact both.mono (Finset.union_subset (Finset.Subset.refl _) Finset.subset_union_right) (Finset.Subset.refl _)
    have settled : Ambient w layout probe common baseRoot after :=
      ⟨⟨⟨resident.graphReady, (frame.lookup 4 NativeLeafObserver.clobbers_stack).trans stackAt⟩,
        commonAt.preserved frame geometry.commonObserved⟩, resident⟩
    let cost := first + 2 + last
    have ranAll := X86FuelPrefix.fetches_then (first + 2) last before observed after throughBranch ranLast
    cases readout : NativeLeafObserver.outcome program shared.store answer with
    | none =>
      rw [readout] at verdict
      simp only [NativeLeafObserver.check, result, Option.bind_some, readout, Option.map_none, Option.toList_none]
      exact ⟨after, cost, [], ranAll, finalFrame, .nil, settled, verdict.2⟩
    | some claims =>
      rw [readout] at verdict
      simp only [NativeLeafObserver.check, result, Option.bind_some, readout, Option.map_some, Option.toList_some]
      exact ⟨after, cost, [(cost, after)], ranAll, finalFrame,
        .cons ⟨Nat.le_refl _, ranAll, ⟨verdict.1, verdict.2.1⟩⟩ .nil, settled, verdict.2.2⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeAdmittedSearch

end
