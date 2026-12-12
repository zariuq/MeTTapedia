module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeObserverTape
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeObservationEntry
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeResolverFootprint

@[expose] public section

/-!
# Observe a selected branch on a borrowed guard agenda

The same compiled tape runs after any solved branch of
the rule. It uses the normalized operand vector, but its
probe agenda is distinct from the search's live equation
prefix. A successful tape leaves its claims in the mask
banks; a refused tape publishes none.
-/

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeLeafObserver

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls Reads footprint)
open NativeArenaGeometry (Region)
open NativeBindingSelection (Separated)
open NativeBindingRootMemory (Covered)
open NativeObserverInstruction (Instruction Banks count allocate)
open NativeObserverTape (Entry Persistent Fitted Result MaskWrites banksUsed)
open NativeObservationEntry (Routed)
open NativeResolverFootprint (slab)
open ObserverTape (Claim Tape)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}}

abbrev Program (σ : LPSignature) := Tape (Term σ)
abbrev Branch (σ : LPSignature) := FiringPremiseTape.Entry σ

def native (program : Program σ) : List (Instruction program.roots.length (count program.operations)) :=
  allocate program.operations 0 (by simp)

theorem native_exact (program : Program σ) : (native program).map Instruction.op = program.operations :=
  NativeObserverInstruction.allocate_exact _ _ _

def operands (program : Program σ) (store : Derivation.Store (Term σ)) : List (Term σ) :=
  RootedObserverLayout.operands program.roots store.occurrences

def source (program : Program σ) (store : Derivation.Store (Term σ)) (facts : SymbolicExecution.Equations σ)
    (machine : WordExecution.State) (entry : Branch σ) (answer : Subst σ) : NativeObserverStep.Source σ :=
  ⟨⟨machine, store, fun _ => {entry with bindings := {entry.bindings with answer := some answer}}⟩,
    facts, answer, 0, SymbolicPortCode.passReg, rfl, program.roots⟩

structure Checked (σ : LPSignature) where
  selected : Branch σ
  solution : Subst σ
  claims : List Claim

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

def outcome (program : Program σ) (store : Derivation.Store (Term σ)) (answer : Subst σ) : Option (List Claim) :=
  ObserverTape.observe (patterns := program.roots) answer store.occurrences program.operations

def check (program : Program σ) (store : Derivation.Store (Term σ)) (facts : SymbolicExecution.Equations σ)
    (entry : Branch σ) : Option (Checked σ) :=
  (unifyTotal (entry.bindings.problem facts)).bind fun answer =>
    (outcome program store answer).map (Checked.mk entry answer)

theorem check_sound (program : Program σ) (store : Derivation.Store (Term σ)) (facts : SymbolicExecution.Equations σ)
    (entry : Branch σ) (accepted : Checked σ) (checked : check program store facts entry = some accepted) :
    ∃ subst : Subst σ, Unifies subst entry.bindings.newer := by
  obtain ⟨answer, solved, _⟩ := Option.bind_eq_some_iff.mp checked
  exact ⟨answer, fun equation given => unifyTotal_sound _ _ solved equation
    (List.mem_append_right _ (List.mem_reverse.mpr given))⟩

theorem observes_source (tasks : List (ObserverTape.Task (Term σ))) (store : Derivation.Store (Term σ))
    (facts : SymbolicExecution.Equations σ) (machine : WordExecution.State) (entry : Branch σ) (answer : Subst σ) :
    let src := source (ObserverTape.compile tasks) store facts machine entry answer
    SymbolicTestCode.apply facts store (tasks.map (fun task => .perform task.goal)) (src.frame.levels src.level) =
      (outcome (ObserverTape.compile tasks) store answer).map
        (fun claims => {src.frame.levels src.level with seen := (src.frame.levels src.level).seen ++ claims}) := by
  dsimp only
  let program := ObserverTape.compile tasks
  let src := source program store facts machine entry answer
  have exact := ObserverTape.observe_exact (patterns := program.roots) program.operations answer facts store
    (src.frame.levels src.level) src.resolved
  have mapped := congrArg (List.map (SymbolicExecution.Goal.perform (σ := σ))) (ObserverTape.compile_exact tasks)
  simp only [ObserverTape.Tape.goals, List.map_map, Function.comp_def] at mapped
  rw [mapped] at exact
  exact exact

variable {nc ec mc ac tc rc b oc : ℕ}
variable {term : NativeTermArena.Layout nc ec} {map : Region mc} {layout : NativeObserverScratch.Layout}
variable {probe : NativeAgendaRecords.Layout ac} {trail : NativeAgendaRecords.Layout tc} {roots : Region rc}
variable {image : NativeImage.View} {base : BitVec 48}

def maskRegion (banks : Banks b oc) : Finset ℕ :=
  Finset.univ.biUnion fun i : Fin b => slab (banks i)

theorem mask_subset {banks : Banks b oc} {used : List (Fin b)} {bytes : Finset ℕ}
    (written : MaskWrites banks used bytes) : bytes ⊆ maskRegion banks := by
  intro byte hit
  obtain ⟨bank, _, slot, stored⟩ := written byte hit
  exact Finset.mem_biUnion.mpr ⟨bank, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨slot, Finset.mem_univ _, stored⟩⟩

def writable (term : NativeTermArena.Layout nc ec) (map : Region mc) (layout : NativeObserverScratch.Layout)
    (probe : NativeAgendaRecords.Layout ac) (trail : NativeAgendaRecords.Layout tc) (banks : Banks b oc) : Finset ℕ :=
  (NativeResolverFootprint.solver term map layout.guard.solver probe trail 0 ∪ slab layout.region) ∪ maskRegion banks

theorem writable_subset {banks : Banks b oc} {used : List (Fin b)} {work header marks : Finset ℕ}
    (works : NativeSolverStep.Writes term map layout.guard.solver probe trail work)
    (framed : Covered layout.region header) (masked : MaskWrites banks used marks) :
    (work ∪ header) ∪ marks ⊆ writable term map layout probe trail banks :=
  Finset.union_subset_union (Finset.union_subset_union
    (NativeResolverFootprint.solver_subset works (by intro _ impossible; omega))
    (NativeResolverFootprint.covered_subset framed)) (mask_subset masked)

theorem clobbers_stack : key (4 : Fin 16) ∉ NativeObserverStep.clobbers := by decide +kernel

/-- Reusing the search's starting address for a probe is
not a valid allocation when there is a live record. -/
theorem probe_seed_aliases_live_prefix {cap floor : ℕ} (agenda : NativeAgendaRecords.Layout cap)
    (room : 0 < cap) (kept : 0 < floor) :
    ¬ NativeAgendaFloor.Keeps agenda floor (NativeGuardTrial.seedBytes agenda room) := by
  intro apart
  let first := ((agenda.record ⟨0, room⟩).cell 0).address
  have member := X86PlacedMemory.footprint_byte first 0 (by decide)
  have overlap : X86WriteWords.physicalAddress first 0 ∈ NativeGuardTrial.seedBytes agenda room :=
    Finset.mem_union_left _ (Finset.mem_union_left _ member)
  exact Finset.disjoint_left.mp (apart ⟨0, room⟩ kept 0) member overlap

theorem separate_probe_seed {cap floor : ℕ} (agenda : NativeAgendaRecords.Layout cap)
    (scratch : NativeAgendaRecords.Layout ac) (room : 0 < ac) (apart : Separated agenda.words scratch.words) :
    NativeAgendaFloor.Keeps agenda floor (NativeGuardTrial.seedBytes scratch room) := by
  have seed : Covered scratch.words (NativeGuardTrial.seedBytes scratch room) :=
    ((Covered.record scratch ⟨0, room⟩ 0).union
      ((Covered.record scratch ⟨0, room⟩ 1).union (Covered.record scratch ⟨0, room⟩ 2))).union (Covered.header scratch)
  exact fun i _ col => Covered.separate apart (Covered.record agenda i col) seed

theorem from_routed (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (program : Program σ) (store : Derivation.Store (Term σ)) (facts : SymbolicExecution.Equations σ)
    (machine : WordExecution.State) (entry : Branch σ) (answer : Subst σ) (symbols : UnifierHeaders.Symbols σ)
    (banks : Banks (count program.operations) store.occurrences.length)
    {atSolver retry exhausted malformed : ℕ} {original : PackedTerms.Arena} {before : Native}
    (routed : Routed symbols layout.rootDescriptor roots term map probe trail image base atSolver retry
      (operands program store) original before (some answer)) (controls : Controls before)
    (code : NativeObserverCode.Placed image banks program.roots.length store.occurrences.length retry retry exhausted malformed
      (native program) .first (NativeObservationEntry.observerAt atSolver))
    (bankFrame : ∀ i, Separated (banks i) layout.region) (apart : ∀ i j, i ≠ j → Separated (banks i) (banks j))
    (positive : 0 < ac)
    (probePlan :
      ∀ (graph : PackedTerms.Arena) (words : Array Word) (fit : words.size ≤ rc)
        (size : words.size = program.roots.length + store.occurrences.length),
        PackedRootedMeaning.roots symbols graph words = some ((operands program store).map answer.applyTerm) →
        let src := source program store facts machine entry answer
        NativeObserverStep.Geometry src words size term map layout probe trail roots fit banks image base ∧
          Fitted (NativeObserverStep.Plan src size graph nc ec mc ac tc) src.report (native program)) :
    letI : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after steps,
      (X86FuelPrefix.fetches steps).run before = .ok () after ∧
      X86StateFrame.Frame NativeObserverStep.clobbers (writable term map layout probe trail banks) before after ∧
      Persistent term layout probe original after ∧
      Result banks (store.occurrences.map Prod.fst) (banksUsed (native program)) image base retry retry after (outcome program store answer) := by
  let src := source program store facts machine entry answer
  obtain ⟨graph, words, physical, read, extension, ⟨point⟩⟩ := routed
  have size := RootedObserverLayout.read_width symbols graph words program.roots store.occurrences answer read
  have fit := physical.roots.words.fits
  obtain ⟨space, plans⟩ := probePlan graph words fit size read
  have input : Entry src size term map layout probe trail roots fit graph before (native program) .first := by
    cases native program with
    | nil => exact ⟨physical.roots, physical.zero, physical.one, Persistent.fromInput physical⟩
    | cons first rest => exact .first physical
  have unique : (banksUsed (native program)).Nodup := NativeObserverTape.allocated_distinct program.operations 0 (by simp)
  obtain ⟨after, steps, work, header, marks, ran, frame, writes, localWrites, masked, _, _, _, kept, result, _⟩ :=
    NativeObserverTape.fetched other extra vector src symbols banks size read space bankFrame apart positive (native program)
      unique plans .first (NativeObservationEntry.observerAt atSolver) code point controls input
  have sourceOutcome :
      ObserverTape.observe (patterns := program.roots) answer store.occurrences ((native program).map Instruction.op) =
        outcome program store answer := by rw [native_exact]; rfl
  change Result banks (store.occurrences.map Prod.fst) (banksUsed (native program)) image base retry retry after
    (ObserverTape.observe (patterns := program.roots) answer store.occurrences ((native program).map Instruction.op)) at result
  rw [sourceOutcome] at result
  exact ⟨after, steps, ran, frame.mono (Finset.Subset.refl _) (writable_subset writes localWrites masked),
    ⟨NativeRemapSnapshot.ready_restrict extension kept.graphReady, kept.pool, kept.limit, kept.saved⟩, result⟩

namespace Examples

abbrev signature : LPSignature where
  vars := ℕ
  constants := Bool
  relationSymbols := Empty
  relationArity := nofun
  functionSymbols := Empty
  functionArity := nofun

private instance : DecidableEq signature.vars := inferInstanceAs (DecidableEq ℕ)
private instance : DecidableEq signature.constants := inferInstanceAs (DecidableEq Bool)
private instance : DecidableEq signature.functionSymbols := inferInstanceAs (DecidableEq Empty)

def atom : Term signature := .const false
def equalAtoms : Derivation.Store (Term signature) := ⟨[(7, atom), (9, atom)], 10⟩
def openAtom : Derivation.Store (Term signature) := ⟨[(7, atom), (9, .var 3)], 10⟩

private theorem empty_resolves :
    unifyTotal ((SymbolicExecution.initial signature).bindings.problem []) = some (Subst.id signature) := by
  change unifyTotal ([] : SymbolicExecution.Equations signature) = _
  simp only [unifyTotal.eq_def]

theorem equal_values_keep_both_collected_occurrences :
    ((check (ObserverTape.compile [.collect atom]) equalAtoms [] (SymbolicExecution.initial signature)).map
      (fun decided => decided.claims.map Finset.card)) = some [2] := by
  unfold check
  rw [empty_resolves, Option.bind_some]
  decide +kernel

theorem a_successful_resolution_does_not_make_an_uncertain_count_certain :
    (SymbolicExecution.resolve [] (SymbolicExecution.initial signature)).isSome = true ∧
    (check (ObserverTape.compile [.check (.count atom 1)]) openAtom [] (SymbolicExecution.initial signature)).isNone = true := by
  constructor
  · rw [SymbolicExecution.resolve_exact (σ := signature) [] (SymbolicExecution.initial signature), empty_resolves]
    rfl
  · unfold check
    rw [empty_resolves, Option.bind_some]
    decide +kernel

end Examples

end Mettapedia.Machines.TIsa.StoreInstructions.NativeLeafObserver

end
