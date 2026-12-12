module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeObservationEntry

/-!
# From encoded equations to one complete collection

This is a linked native region: resolution, its refusal
branch, and the first collection share one image. A successful
resolution supplies the meaning and bounds of the physical
occurrence window. The collection does not read or work around a
failed resolution.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeFirstCollect

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls Reads Cell CodeApart footprint)
open X86PlacedScalar (Code)
open NativeArenaGeometry (Region)
open NativeBindingSelection (Separated)
open NativeLiveRootEntry (Descriptor Held)
open NativeGuardInstall (guardFrame)
open NativeGuardState (counters)
open NativeBindingStep (Live)
open NativeBindingRootMemory (Covered Geometry)
open NativeObservationEntry (observerAt sourceResult)
open NativeSolverStep (Writes)
open NativeGuardLoop (CanProbe)
open SolverGuardTrichotomy (specification)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

def endAt (start : ℕ) : ℕ := NativeCollectRegion.endAt (observerAt start + 104)

def emit (pattern offset count start next refused exhausted malformed : ℕ) : List ℕ :=
  NativeObservationEntry.emit start refused exhausted malformed ++
    NativeObserverBlock.emit .first pattern offset count .collect (observerAt start) next exhausted malformed

theorem emit_end (pattern offset count start next refused exhausted malformed : ℕ) :
    start + (emit pattern offset count start next refused exhausted malformed).length = endAt start := by
  simp only [emit, List.length_append, ← Nat.add_assoc, NativeObservationEntry.emit_end, NativeObserverBlock.emit_end]
  rfl

structure Placed (image : NativeImage.View) (pattern offset count start next refused exhausted malformed : ℕ) : Prop where
  entry : NativeObservationEntry.Placed image start refused exhausted malformed
  collect : NativeObserverBlock.Placed image .first pattern offset count .collect (observerAt start) next exhausted malformed

theorem placed_of_emitted (image : NativeImage.View) (pattern offset count start next refused exhausted malformed : ℕ)
    (extent : endAt start ≤ image.size) (target : next ≤ image.size) (denied : refused ≤ image.size)
    (lack : exhausted ≤ image.size) (bad : malformed ≤ image.size) (short : image.size < 2 ^ 31)
    (code : Code image start (emit pattern offset count start next refused exhausted malformed)) :
    Placed image pattern offset count start next refused exhausted malformed := by
  obtain ⟨startup, body⟩ := NativeWords.code_append (show Code image start
    (NativeObservationEntry.emit start refused exhausted malformed ++ _) from code)
  rw [NativeObservationEntry.emit_end] at body
  have finalExtent : NativeObserverBlock.Observer.endAt .collect (observerAt start + 104) ≤ image.size := extent
  have space := ((Nat.le_add_right (observerAt start) 104).trans
    (NativeObserverBlock.Observer.start_le_end .collect _)).trans finalExtent
  exact ⟨NativeObservationEntry.placed_of_emitted image _ _ _ _ space denied lack bad short startup,
    NativeObserverBlock.placed_of_emitted image _ _ _ _ _ _ _ _ _ extent target lack bad short body⟩

noncomputable abbrev handlers := X86IndexedAddress.handlers
abbrev clobbers := NativeObservationEntry.clobbers ∪ NativeObserverBlock.clobbers

universe u p
variable {σ : LPSignature.{u,u,p,u}} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

structure Source (σ : LPSignature.{u,u,p,u}) where
  state : SymbolicExecution.Frame σ
  facts : SymbolicExecution.Equations σ
  level : ℕ
  resolution : SourceSyntax.Reg
  destination : SourceSyntax.Reg
  patterns : List (Term σ)
  pattern : Fin patterns.length

def Source.atoms (src : Source σ) : List (SymbolicExecution.Atom σ) := src.state.store.occurrences
def Source.operands (src : Source σ) : List (Term σ) := RootedObserverLayout.operands src.patterns src.atoms
def Source.needle (src : Source σ) : Term σ := src.patterns[src.pattern]

def Source.entered (src : Source σ) (answer : Subst σ) : NativeObserverBlock.Request σ :=
  ⟨sourceResult src.state src.level src.resolution (some answer), src.facts, src.patterns, src.pattern, src.level, src.destination,
    answer, NativeObservationEntry.source_resolved src.state src.level src.resolution answer⟩

def Source.solution (src : Source σ) := unifyTotal ((src.state.levels src.level).bindings.problem src.facts)

variable {nc ec mc ac tc rc cap : ℕ}
variable {term : NativeTermArena.Layout nc ec} {map : Region mc} {d : Descriptor}
variable {agenda : NativeAgendaRecords.Layout ac} {trail : NativeAgendaRecords.Layout tc}
variable {rootRegion : Region rc} {storage : Region cap} {pointer : Cell (guardFrame d).pointer 144}
variable {image : NativeImage.View} {base : BitVec 48}

abbrev Problem (term : NativeTermArena.Layout nc ec) (map : Region mc) (d : Descriptor)
    (agenda : NativeAgendaRecords.Layout ac) (trail : NativeAgendaRecords.Layout tc)
    (rootRegion : Region rc) (symbols : UnifierHeaders.Symbols σ) (src : Source σ) (before : Native) :=
  NativeObservationEntry.Encoded term map d agenda trail rootRegion symbols src.facts src.state src.level src.operands before

def Observed (src : Source σ) (d : Descriptor) (storage : Region cap) (pointer : Cell (guardFrame d).pointer 144)
    (image : NativeImage.View) (base : BitVec 48) (next refused : ℕ) (native : Native) : Option (Subst σ) → Prop
  | none => lookup native 0 = some 0 ∧ Nonempty (At image native base refused)
  | some answer =>
    let request := src.entered answer
    let result := SymbolicExecution.collect answer src.atoms src.needle
    NativeCollectRegion.Answer (guardFrame d) storage pointer (src.atoms.map Prod.fst) native result ∧
      executeInstructionWith (SymbolicExecution.profile src.facts).step request.state
        (.transform (.test (.perform (.collect src.needle)) src.level src.destination)) =
        .ok (NativeCollectRegion.applyResult request.state src.level src.destination result) ∧
      Nonempty (At image native base next)

private theorem collectEffects (a b c g m o : Finset ℕ) :
    (a ∪ b) ∪ (g ∪ ((c ∪ m) ∪ o)) ⊆ ((a ∪ c) ∪ b) ∪ ((m ∪ o) ∪ g) := by
  intro byte member
  simp only [Finset.mem_union] at member ⊢
  tauto

/-- The same installed bytes either refuse the equations
or compute the source collection from the resolved view.
The caller supplies capacity and per-probe resource bounds,
not an independently normalized array. -/
theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {start next refused exhausted malformed : ℕ} {before : Native} (src : Source σ) (symbols : UnifierHeaders.Symbols σ)
    (code : Placed image src.pattern.val src.patterns.length src.atoms.length start next refused exhausted malformed)
    (point : At image before base start) (controls : Controls before)
    (problem : Problem term map d agenda trail rootRegion symbols src before)
    (solveSpace : NativeBindingMemory.Geometry term map d.solver agenda trail image base)
    (rootSpace : Geometry rootRegion d term map agenda trail image base)
    (windowRoom : src.patterns.length + src.atoms.length ≤ rc)
    (observeSpace : NativeCollectMemory.Geometry term map (guardFrame d) agenda trail
      (NativeRootSlices.window rootRegion src.patterns.length src.atoms.length windowRoom) storage pointer image base)
    (apart : Separated rootRegion (guardFrame d).region)
    (codeApart : CodeApart image base (NativeGuardInstall.descriptorBytes (guardFrame d)))
    (keepAll : Separated rootRegion storage) (keepDescriptor : Separated d.region storage)
    (privateBase : Reads before pointer.address (storage.atWord 0))
    (outsideRoots : ∀ i : Fin rc, Disjoint (footprint pointer.address) (footprint ((rootRegion.wordCell i).cell 0).address))
    (outsideSelect : Disjoint (footprint pointer.address) (NativeGuardInstall.descriptorBytes (guardFrame d)))
    (seed : 0 < ac) (slots : src.atoms.length ≤ cap)
    (probe : ∀ (answer : Subst σ) (graph : PackedTerms.Arena) (roots : Array Word) (shape : roots.size = src.patterns.length + src.atoms.length),
      let v := RootedObserverLayout.view src.patterns src.atoms roots shape src.pattern
      PackedRootedMeaning.roots symbols graph roots = some (src.operands.map answer.applyTerm) →
      NativeCollectLoop.Plan (fun i => specification (answer.applyTerm src.needle)
        (NativeGuardRegion.operand answer src.atoms v.size i))
        (fun i => CanProbe nc ec mc ac tc graph v.needle v.occurrences[i.val]) 0) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after steps work rootWrites marks,
      (X86FuelPrefix.fetches steps).run before = .ok () after ∧
      X86StateFrame.Frame clobbers ((work ∪ rootWrites) ∪ ((marks ∪ counters (guardFrame d)) ∪
        NativeGuardInstall.descriptorBytes (guardFrame d))) before after ∧
      Writes term map d.solver agenda trail work ∧ Covered rootRegion rootWrites ∧ Covered storage marks ∧
      executeInstructionWith (SymbolicExecution.profile src.facts).step src.state
        (.transform (.test .resolve src.level src.resolution)) =
        .ok (sourceResult src.state src.level src.resolution src.solution) ∧
      Observed src d storage pointer image base next refused after src.solution := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨middle, first, scratch, rootWrites, ran, resolveFrame, changed, rooted, _, source, arrived⟩ :=
    NativeObservationEntry.fetched_encoded other extra vector code.entry point controls solveSpace rootSpace symbols
      src.facts src.state src.level src.resolution src.operands problem
  have shared : d.solver = (guardFrame d).solver := NativeGuardInstall.root_solver d
  have known := privateBase.preserved resolveFrame (Finset.disjoint_union_right.mpr
    ⟨observeSpace.pointerTrial.kept (shared ▸ changed), by
      apply Finset.disjoint_left.mpr
      intro byte read written
      obtain ⟨i, touched⟩ := rooted byte written
      exact Finset.disjoint_left.mp (outsideRoots i) read touched⟩)
  change NativeObservationEntry.Routed symbols d rootRegion term map agenda trail image base start refused src.operands
    problem.terms middle src.solution at arrived
  cases verdict : src.solution with
  | none =>
    rw [verdict] at arrived
    have all : X86StateFrame.Frame clobbers ((scratch ∪ rootWrites) ∪ ((∅ ∪ counters (guardFrame d)) ∪
        NativeGuardInstall.descriptorBytes (guardFrame d))) before middle :=
      resolveFrame.mono Finset.subset_union_left Finset.subset_union_left
    change executeInstructionWith _ _ _ = .ok (sourceResult src.state src.level src.resolution src.solution) at source
    rw [verdict] at source
    exact ⟨middle, first, scratch, rootWrites, ∅, ran, all, changed, rooted, Covered.empty _, source, arrived⟩
  | some answer =>
    rw [verdict] at arrived
    obtain ⟨graph, roots, input, decoded, -, ⟨atBody⟩⟩ := arrived
    have shape : roots.size = src.patterns.length + src.atoms.length :=
      RootedObserverLayout.read_width symbols graph roots src.patterns src.atoms answer decoded
    let request := src.entered answer
    have space : NativeCollectMemory.Geometry term map (guardFrame d) agenda trail
        ((request.view roots shape).region rootRegion input.roots.words.fits) storage pointer image base := observeSpace
    obtain ⟨after, steps, work, marks, ranBody, framed, writes, marked, _, _, outcome, test, endpoint⟩ :=
      NativeObserverBlock.fetched_collect other extra vector request .first symbols shape decoded code.collect atBody
        (controls.transport resolveFrame NativeObservationEntry.clobbers_data) (.first input) space rootSpace apart codeApart
        keepAll keepDescriptor known outsideSelect seed slots (probe _ _ _ shape decoded)
    have all : X86StateFrame.Frame clobbers (((scratch ∪ work) ∪ rootWrites) ∪
        ((marks ∪ counters (guardFrame d)) ∪ NativeGuardInstall.descriptorBytes (guardFrame d))) before after := by
      exact (resolveFrame.trans framed).mono (Finset.Subset.refl _) (collectEffects _ _ _ _ _ _)
    change executeInstructionWith _ _ _ = .ok (sourceResult src.state src.level src.resolution src.solution) at source
    rw [verdict] at source
    exact ⟨after, first + steps, scratch ∪ work, rootWrites, marks, X86FuelPrefix.fetches_then _ _ before middle after ran ranBody,
      all, .union changed (shared.symm ▸ writes), rooted, marked, source, outcome, test, endpoint⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeFirstCollect

end
