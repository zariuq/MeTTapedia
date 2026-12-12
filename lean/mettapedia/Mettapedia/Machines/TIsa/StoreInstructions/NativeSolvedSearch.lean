module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeResolverFootprint
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeIndexedSearchMeaning

import all Mettapedia.Machines.TIsa.StoreInstructions.NativeResolverFootprint
import all Mettapedia.Machines.TIsa.StoreInstructions.NativeIndexedSearchMeaning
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
# Run the rooted resolver on every leaf of one native search

Each leaf reads its own pending equations and the original
shared chain. The emitted reset restores the private
scratch view, not the occurrence snapshot or the live
equation prefix. Branches that refute emit no solved match.
-/

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeSolvedSearch

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls Reads CodeApart footprint)
open X86PlacedScalar (Code)
open NativeRoleGate (WordAt Ports)
open NativeNestedPlan (Shared Local Plan Closing)
open NativeLeafReset (Workspace)
open PackedEquations (Arena readWords)
open PackedWorklist (Words)
open FiringPremiseTape (Entry)
open NativeChoiceTrace (Trace Witnesses)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}} {slot : Word} {nc ec mc ac tc rc postCap dirCap : ℕ}
variable {w : Workspace nc ec mc ac tc rc}

abbrev Solution (σ : LPSignature) := Entry σ × Subst σ

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

def solve (facts : SymbolicExecution.Equations σ) (choice : Entry σ) : Option (Solution σ) :=
  (unifyTotal (choice.bindings.problem facts)).map (choice, ·)

theorem solve_sound (facts : SymbolicExecution.Equations σ) (choice : Entry σ) (found : Solution σ)
    (solved : solve facts choice = some found) : ∃ subst : Subst σ, Unifies subst choice.bindings.newer := by
  obtain ⟨subst, finished, _⟩ := Option.map_eq_some_iff.mp solved
  refine ⟨subst, fun equation localEquation => ?_⟩
  have known := unifyTotal_sound _ _ finished
  exact known equation (List.mem_append_right _ (List.mem_reverse.mpr localEquation))

def observes (w : Workspace nc ec mc ac tc rc) (symbols : UnifierHeaders.Symbols σ) (original : List (Term σ))
    (answer : Solution σ) (state : Native) : Prop :=
  NativeRootedResolution.Answer symbols w.desk w.roots w.term w.map w.agenda w.trail original w.terms state (some answer.2)

def emit (w : Workspace nc ec mc ac tc rc) (short : 8 * rc ≤ 2 ^ 31) (tip common : WordAt slot)
    (start returnAt exhausted malformed : ℕ) : List ℕ :=
  w.emit short ++ NativeResolveLeaf.emit tip common w.agenda.words.pointer w.term.nodes.pointer
    (BitVec.ofNat 64 w.terms.nodes.size) .unchanged (start + (w.emit short).length) returnAt exhausted malformed

def solverAt (w : Workspace nc ec mc ac tc rc) (short : 8 * rc ≤ 2 ^ 31) (start : ℕ) : ℕ :=
  NativeResolveLeaf.solveAt .unchanged (start + (w.emit short).length)

theorem emit_end (w : Workspace nc ec mc ac tc rc) (short : 8 * rc ≤ 2 ^ 31) (tip common : WordAt slot)
    (start returnAt exhausted malformed : ℕ) :
    start + (emit w short tip common start returnAt exhausted malformed).length = NativeRootedResolution.endAt (solverAt w short start) := by
  simp only [emit, List.length_append, ← Nat.add_assoc, NativeResolveLeaf.emit_end, solverAt]

structure Placed (w : Workspace nc ec mc ac tc rc) (short : 8 * rc ≤ 2 ^ 31) (tip common : WordAt slot)
    (image : NativeImage.View) (start returnAt exhausted malformed : ℕ) : Prop where
  extent : start + (w.emit short).length ≤ image.size
  reset : Code image start (w.emit short)
  resolve : NativeResolveLeaf.Placed tip common w.agenda.words.pointer w.term.nodes.pointer (BitVec.ofNat 64 w.terms.nodes.size)
    .unchanged image (start + (w.emit short).length) returnAt exhausted malformed

theorem placed_of_emitted (w : Workspace nc ec mc ac tc rc) (short : 8 * rc ≤ 2 ^ 31) (tip common : WordAt slot)
    (image : NativeImage.View) (start returnAt exhausted malformed : ℕ)
    (extent : start + (emit w short tip common start returnAt exhausted malformed).length ≤ image.size)
    (returns : returnAt ≤ image.size) (lack : exhausted ≤ image.size) (bad : malformed ≤ image.size)
    (near : image.size < 2 ^ 31) (code : Code image start (emit w short tip common start returnAt exhausted malformed)) :
    Placed w short tip common image start returnAt exhausted malformed := by
  let entry := start + (w.emit short).length
  obtain ⟨first, body⟩ := NativeWords.code_append code
  simp only [emit, List.length_append, ← Nat.add_assoc] at extent
  have bound := NativeResolveLeaf.emit_end tip common w.agenda.words.pointer w.term.nodes.pointer
    (BitVec.ofNat 64 w.terms.nodes.size) .unchanged entry returnAt exhausted malformed
  exact ⟨(Nat.le_add_right _ _).trans extent, first,
    NativeResolveLeaf.placed_of_emitted tip common _ _ _ .unchanged image entry returnAt exhausted malformed
      (bound ▸ extent) returns lack bad near body⟩

def Ambient (w : Workspace nc ec mc ac tc rc) (common : WordAt slot) (baseRoot : Word) (state : Native) : Prop :=
  w.Input state ∧ Reads state common.cell.address baseRoot

abbrev clobbers := NativeLiteralBlock.clobbers ∪ NativeResolveLeaf.clobbers
theorem clobbers_data : clobbers ⊆ dataRegisters :=
  Finset.union_subset NativeLiteralBlock.clobbers_data NativeResolveLeaf.clobbers_data
theorem clobbers_stack : key (4 : Fin 16) ∉ clobbers := by
  exact fun h => (Finset.mem_union.mp h).elim (by decide) NativeResolveLeaf.clobbers_stack

structure Geometry (w : Workspace nc ec mc ac tc rc) (short : 8 * rc ≤ 2 ^ 31) (tip common : WordAt slot)
    (uses : Ports slot) (image : NativeImage.View) (base : BitVec 48) : Prop where
  solver : NativeBindingMemory.Geometry w.term w.map w.desk.solver w.agenda w.trail image base
  roots : NativeBindingRootMemory.Geometry w.roots w.desk w.term w.map w.agenda w.trail image base
  resetCode : CodeApart image base (w.bytes short)
  tipReset : Disjoint (footprint tip.cell.address) (w.bytes short)
  marksReset : ∀ used ∈ uses.taken ++ uses.read, Disjoint (footprint used.cell.address) (w.bytes short)
  commonKept : Disjoint (footprint common.cell.address) (NativeResolverFootprint.closing w short)

def Fitted (w : Workspace nc ec mc ac tc rc) (baseWords : Words) (newer : Words) : Prop :=
  ∃ fuel needed, PackedWorklist.Reserve fuel w.terms.nodes.size w.terms.children.size ∧
    NativeSolverResources.planned fuel (w.agendaSize + (newer.length + baseWords.length)) 0
      (.working ⟨w.terms, baseWords ++ newer.reverse, []⟩) = some needed ∧
    needed.Within ⟨nc, ec, mc, ac, tc⟩

variable {shared : Shared σ ac postCap dirCap} {origin : Arena} {firstTip : Word}
variable {root common : WordAt slot} {uses : Ports slot}
variable {image : NativeImage.View} {base : BitVec 48}

/-- Execute the emitted reset and resolver at an actual branch.
The result describes both outcomes before any observer consumes
the rooted operands. -/
theorem reaches (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (short : 8 * rc ≤ 2 ^ 31) {leaf returnAt exhausted malformed : ℕ}
    (code : Placed w short root common image leaf returnAt exhausted malformed)
    (geometry : Geometry w short root common uses image base)
    (positive : 0 < ac) (agendaExtent : 24 * ac ≤ 2 ^ 31)
    (bank : shared.bank = NativeEquationAgenda.bank w.agenda positive agendaExtent)
    (machine : WordExecution.State) (target : SourceSyntax.Reg)
    (symbols : UnifierHeaders.Symbols σ) {interned : Array (Term σ)}
    (decode : PackedTerms.decode symbols w.terms = some interned) (codebook : shared.codes = PackedTerms.codebook interned)
    (original : List (Term σ)) (readRoots : PackedRootedMeaning.roots symbols w.terms w.values = some original)
    (facts : SymbolicExecution.Equations σ) (baseRoot : Word) (baseWords : Words)
    (inherited : readWords origin baseRoot = some baseWords.reverse)
    (baseRead : PackedWorklist.readEquations symbols w.terms baseWords = some facts)
    (room : ∀ (arena : Arena) (tip : Word) (newer : Words) (entry : Entry σ),
      arena.size = w.agendaSize → NativeBacktrackArena.Branch origin firstTip arena tip →
      PackedEquations.Symbolic.Represents shared.codes arena tip entry.bindings →
      readWords arena tip = some newer → Fitted w baseWords newer)
    {arena : Arena} {tip : Word} {entry : Entry σ} {native : Native}
    (size : arena.size = w.agendaSize) (history : NativeBacktrackArena.Branch origin firstTip arena tip)
    (initial : Ambient w common baseRoot native) (localMatch : Local shared root uses arena tip entry native)
    (point : At image native base leaf) (controls : Controls native) :
    letI : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after cost, (X86FuelPrefix.fetches cost).run native = .ok () after ∧
      X86StateFrame.Frame clobbers (NativeResolverFootprint.closing w short) native after ∧
      lookup after 12 = some 0 ∧
      NativeRootedResolution.Answer symbols w.desk w.roots w.term w.map w.agenda w.trail original w.terms
        after (unifyTotal (entry.bindings.problem facts)) ∧
      Ambient w common baseRoot after ∧ Nonempty (At image after base returnAt) := by
  let : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
  let : VectorOpcodeHandlers := vector
  have included := PackedEquations.read_bound PackedEquations.wordCodes origin baseRoot inherited
  have older : readWords arena baseRoot = some baseWords.reverse :=
    (history.history.read PackedEquations.wordCodes included).trans inherited
  have typed := localMatch.binding.1
  rw [← PackedEquations.read_words_exact] at typed
  obtain ⟨newer, localWords, _⟩ := Option.bind_eq_some_iff.mp typed
  obtain ⟨fuel, needed, words, plan, fits⟩ := room arena tip newer entry size history localMatch.binding localWords
  obtain ⟨prepared, resetRun, resetFrame, scratch, header, ⟨ready⟩⟩ :=
    NativeLeafReset.fetched other extra vector w short geometry.solver geometry.roots initial.1 point controls
      code.extent code.reset geometry.resetCode
  have holds : NativeAgendaRecords.Records w.agenda arena native :=
    (NativeEquationAgenda.records_iff w.agenda positive agendaExtent arena native).mp (bank ▸ localMatch.records)
  have retained := NativeAgendaFloor.saved holds resetFrame (w.keeps_agenda short arena.size geometry.solver geometry.roots)
  have kept : Local shared root uses arena tip entry prepared :=
    ⟨localMatch.head.preserved resetFrame geometry.tipReset,
      NativeRoleGate.Ports.preserved localMatch.uses resetFrame geometry.marksReset,
      bank.symm ▸ (NativeEquationAgenda.records_iff w.agenda positive agendaExtent arena prepared).mpr retained,
      localMatch.binding⟩
  have pending : NativeAgendaEntrySeal.Pending w.agenda arena tip prepared .unchanged :=
    .unchanged ⟨retained.fits, size.symm ▸ header, retained.node⟩
  obtain ⟨after, solveCost, wrote, rootsWritten, solved, solveFrame, effects, rooted, keptArena, _, oldTerms, zero, answer, endpoint⟩ :=
    NativeResolveLeaf.fetched other extra vector .unchanged code.resolve ready
      (controls.transport resetFrame NativeLiteralBlock.clobbers_data) geometry.solver geometry.roots kept pending
      (initial.2.preserved resetFrame (geometry.commonKept.mono_right Finset.subset_union_left))
      symbols decode codebook newer baseWords localWords older rfl facts baseRead machine target w.values original scratch readRoots
      fuel words needed (by simpa only [size, Array.size_empty] using plan) fits
  simp only [NativeAgendaEntrySeal.bytes, Finset.empty_union, size] at keptArena solveFrame
  have bounded : wrote ∪ rootsWritten ⊆
      NativeResolverFootprint.solver w.term w.map w.desk.solver w.agenda w.trail w.agendaSize ∪ NativeResolverFootprint.slab w.roots :=
    Finset.union_subset ((NativeResolverFootprint.solver_subset effects
      (fun i old col => (keptArena i old col).mono_right Finset.subset_union_left)).trans Finset.subset_union_left)
      ((NativeResolverFootprint.covered_subset rooted).trans Finset.subset_union_right)
  have effect : X86StateFrame.Frame clobbers (NativeResolverFootprint.closing w short) native after :=
    (resetFrame.trans solveFrame).mono (Finset.Subset.refl _) (Finset.union_subset_union (Finset.Subset.refl _) bounded)
  have nextReady : Ambient w common baseRoot after :=
    ⟨⟨oldTerms, (effect.lookup 4 clobbers_stack).trans initial.1.stack⟩, initial.2.preserved effect geometry.commonKept⟩
  let total := w.steps short + solveCost
  have run := X86FuelPrefix.fetches_then (w.steps short) solveCost native prepared after resetRun solved
  exact ⟨after, total, run, effect, zero, answer, nextReady, endpoint⟩

/-- The same resolver closing can be used as a stand-alone solved
iterator. A conflict contributes no answer to that iterator. -/
theorem closing (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (short : 8 * rc ≤ 2 ^ 31) {leaf returnAt exhausted malformed : ℕ}
    (code : Placed w short root common image leaf returnAt exhausted malformed)
    (geometry : Geometry w short root common uses image base)
    (positive : 0 < ac) (agendaExtent : 24 * ac ≤ 2 ^ 31)
    (bank : shared.bank = NativeEquationAgenda.bank w.agenda positive agendaExtent)
    (machine : WordExecution.State) (target : SourceSyntax.Reg)
    (symbols : UnifierHeaders.Symbols σ) {interned : Array (Term σ)}
    (decode : PackedTerms.decode symbols w.terms = some interned) (codebook : shared.codes = PackedTerms.codebook interned)
    (original : List (Term σ)) (readRoots : PackedRootedMeaning.roots symbols w.terms w.values = some original)
    (facts : SymbolicExecution.Equations σ) (baseRoot : Word) (baseWords : Words)
    (inherited : readWords origin baseRoot = some baseWords.reverse)
    (baseRead : PackedWorklist.readEquations symbols w.terms baseWords = some facts)
    (room : ∀ (arena : Arena) (tip : Word) (newer : Words) (entry : Entry σ),
      arena.size = w.agendaSize → NativeBacktrackArena.Branch origin firstTip arena tip →
      PackedEquations.Symbolic.Represents shared.codes arena tip entry.bindings →
      readWords arena tip = some newer → Fitted w baseWords newer) :
    Closing other extra vector shared image base (fun _ => leaf) returnAt clobbers (NativeResolverFootprint.closing w short)
      origin firstTip w.agendaSize root uses (fun entry => (solve facts entry).toList) (observes w symbols original)
      (Ambient w common baseRoot) := by
  let : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
  let : VectorOpcodeHandlers := vector
  intro arena tip entry native size history _ initial localMatch point controls
  obtain ⟨after, total, run, effect, _, answer, nextReady, endpoint⟩ :=
    reaches other extra vector short code geometry positive agendaExtent bank machine target symbols decode codebook original readRoots
      facts baseRoot baseWords inherited baseRead room size history initial localMatch point controls
  cases result : unifyTotal (entry.bindings.problem facts) with
  | none =>
    have noLeaf : (solve facts entry).toList = [] := by simp [solve, result]
    simp only [noLeaf]
    exact ⟨after, total, [], run, effect, .nil, nextReady, endpoint⟩
  | some subst =>
    have oneLeaf : (solve facts entry).toList = [(entry, subst)] := by simp [solve, result]
    simp only [oneLeaf]
    rw [result] at answer
    exact ⟨after, total, [(total, after)], run, effect, .cons ⟨Nat.le_refl _, run, answer⟩ .nil, nextReady, endpoint⟩

open Derivation.FirstOrderTerms (Head)

/-- Both halves execute in the same image. The observed list is in
native posting order; its multiset agrees with solving the plain
scan over the original snapshot. -/
theorem fetched {K : Type*} [BEq K] [Hashable K] [LawfulBEq K]
    (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {size : ℕ} {start done invalid leaf exhausted : ℕ}
    (plan : Plan shared size root uses) (short : 8 * rc ≤ 2 ^ 31)
    (placed : NativeNestedPlan.PlacedTo (fun _ => leaf) image invalid plan start done)
    (leafCode : Placed w short plan.lastRoot common image leaf (plan.leafReturn start done) exhausted invalid)
    (geometry : Geometry w short plan.lastRoot common plan.lastUses image base)
    (space : NativeNestedPlan.SpaceWith (NativeResolverFootprint.closing w short) image base plan)
    (snapshotApart : shared.Apart (plan.writesWith (NativeResolverFootprint.closing w short)))
    (keepNodes : ∀ i j, Disjoint (footprint ((w.term.record i).cell j).address) plan.writes)
    (keepEdges : ∀ i, Disjoint (footprint ((w.term.child i).cell 0).address) plan.writes)
    (keepCommon : Disjoint (footprint common.cell.address) plan.writes)
    (keepStack : key (4 : Fin 16) ∉ plan.clobbers)
    (sized : w.agendaSize = plan.finalSize) (same : origin.size = size)
    (positive : 0 < ac) (agendaExtent : 24 * ac ≤ 2 ^ 31)
    (bank : shared.bank = NativeEquationAgenda.bank w.agenda positive agendaExtent)
    (machine : WordExecution.State) (target : SourceSyntax.Reg)
    (symbols : UnifierHeaders.Symbols σ) {interned : Array (Term σ)}
    (decode : PackedTerms.decode symbols w.terms = some interned) (codebook : shared.codes = PackedTerms.codebook interned)
    (original : List (Term σ)) (readRoots : PackedRootedMeaning.roots symbols w.terms w.values = some original)
    (facts : SymbolicExecution.Equations σ) (baseRoot : Word) (baseWords : Words)
    (inherited : readWords origin baseRoot = some baseWords.reverse)
    (baseRead : PackedWorklist.readEquations symbols w.terms baseWords = some facts)
    (room : ∀ (arena : Arena) (tip : Word) (newer : Words) (entry : Entry σ),
      arena.size = w.agendaSize → NativeBacktrackArena.Branch origin firstTip arena tip →
      PackedEquations.Symbolic.Represents shared.codes arena tip entry.bindings →
      readWords arena tip = some newer → Fitted w baseWords newer)
    (headKey : Head σ → K) (width : ℕ) {queries : List (Term σ)}
    (index : IndexedPremisePostings.pack headKey width shared.store queries = some shared.index)
    (requests : plan.IndexedBy queries)
    {entry : Entry σ} {before : Native} (snapshot : shared.Resident before)
    (localMatch : Local shared root uses origin firstTip entry before) (ambient : Ambient w common baseRoot before)
    (point : At image before base start) (controls : Controls before) :
    letI : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after steps trace answers,
      (X86FuelPrefix.fetches steps).run before = .ok () after ∧
      X86StateFrame.Frame (plan.clobbersWith clobbers)
        (plan.writesWith (NativeResolverFootprint.closing w short)) before after ∧
      Witnesses (observes w symbols original) before steps trace answers ∧
      answers.Perm ((NativeNestedPlan.enumerate (fun _ => shared.store.occurrences) plan.premises entry).filterMap (solve facts)) ∧
      Ambient w common baseRoot after ∧ Nonempty (At image after base done) := by
  have closer := closing (shared := shared) (origin := origin) (firstTip := firstTip)
    other extra vector short leafCode geometry positive agendaExtent bank machine target symbols decode codebook original readRoots
    facts baseRoot baseWords inherited baseRead room
  rw [sized] at closer
  exact NativeNestedPlan.fetchedFiltered other extra vector facts machine plan placed clobbers_data space snapshotApart
    (solve facts) (observes w symbols original) (solve_sound facts) (Ambient w common baseRoot)
    (fun frame ready => ⟨ready.1.kept frame keepStack keepNodes keepEdges, ready.2.preserved frame keepCommon⟩)
    closer headKey width index requests same snapshot localMatch ambient point controls

end Mettapedia.Machines.TIsa.StoreInstructions.NativeSolvedSearch

end
