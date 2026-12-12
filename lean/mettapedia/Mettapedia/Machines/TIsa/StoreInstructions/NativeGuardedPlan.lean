module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeAdmittedSearch
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeTellContinuation

/-!
# Run an indexed rule through MATCH, TELL, resolution and observation

The guard/collection tape is attached once at the leaf.
The plain reference uses the same snapshot, takes and
reads the same occurrences, and sees the same successful
answers, with all occurrence multiplicities.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeGuardedPlan

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls)
open X86PlacedScalar (Code)
open NativeRoleGate (WordAt Ports)
open NativeNestedPlan (Shared Plan Local)
open NativeLeafReset (Workspace)
open NativeLeafObserver (Checked operands check)
open NativeLeafObserver renaming Program → ObservationProgram
open NativeAdmittedSearch (Ambient KeepsAmbient)
open NativeObserverInstruction (Banks count)
open NativeObserverTape (Fitted)
open NativeBindingSelection (Separated)
open NativeChoiceTrace (Witnesses)
open NativeTellSuffix (Encoded lower)
open NativePremisePlan (Cursor Tape)
open Derivation.FirstOrderTerms (Head)
open PackedEquations (Arena readWords)
open PackedWorklist (Words)
open FiringPremiseTape (Entry)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}} {slot : Word} {nc ec mc ac pc tc rc postCap dirCap : ℕ}
variable {w : Workspace nc ec mc ac tc rc} {layout : NativeObserverScratch.Layout} {probe : NativeAgendaRecords.Layout pc}
variable {shared : Shared σ ac postCap dirCap} {origin : Arena} {firstTip : Word}
variable {root common : WordAt slot} {uses : Ports slot} {image : NativeImage.View} {base : BitVec 48}
variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

def accepted (program : ObservationProgram σ) (store : Derivation.Store (Term σ)) (facts : SymbolicExecution.Equations σ)
    (tells : SymbolicExecution.Equations σ) (entry : Entry σ) : Option (Checked σ) :=
  check program store facts (SymbolicTestCode.afterTells entry tells)

theorem accepted_sound (program : ObservationProgram σ) (store : Derivation.Store (Term σ)) (facts : SymbolicExecution.Equations σ)
    (tells : SymbolicExecution.Equations σ) (entry : Entry σ) (output : Checked σ)
    (found : accepted program store facts tells entry = some output) :
    ∃ subst : Subst σ, Unifies subst entry.bindings.newer := by
  obtain ⟨subst, solved⟩ := NativeLeafObserver.check_sound program store facts _ _ found
  refine ⟨subst, fun equation member => solved equation ?_⟩
  cases tells with
  | nil => exact member
  | cons first rest => exact List.mem_append_right _ member

def effects {size : ℕ} (_plan : Plan shared size root uses) (short : 8 * rc ≤ 2 ^ 31)
    (positive : 0 < ac) (agendaExtent : 24 * ac ≤ 2 ^ 31)
    (proto : Cursor σ slot) (tells : List (Encoded (NativeTellContinuation.context shared w.agenda positive agendaExtent)))
    (probeFits : proto.arena.size + tells.length ≤ ac)
    (program : ObservationProgram σ) (banks : Banks (count program.operations) shared.store.occurrences.length) (probeMeta : NativeObserverScratch.Layout)
    (probeAgenda : NativeAgendaRecords.Layout pc) : Finset ℕ :=
  (lower _ proto tells probeFits).2.writes ∪ NativeAdmittedSearch.writable w short probeMeta probeAgenda program shared.store banks

omit [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem stack_unchanged {size : ℕ} (plan : Plan shared size root uses) : key (4 : Fin 16) ∉ plan.clobbers := by
  induction plan with
  | leaf =>
    change key (4 : Fin 16) ∉ ({Register.rip} : Finset Register) ∪ ∅
    decide +kernel
  | next _ tail retained =>
    change key (4 : Fin 16) ∉ NativePortEnter.clobbers ∪ ((NativeCursorMatch.clobbers ∪ tail.clobbers) ∪ NativePostingResume.clobbers)
    simp only [Finset.mem_union, not_or]
    exact ⟨by decide +kernel, ⟨⟨by decide +kernel, retained⟩, by decide +kernel⟩⟩

theorem fetched {K : Type*} [BEq K] [Hashable K] [LawfulBEq K]
    (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {size start done invalid leaf exhausted : ℕ} (plan : Plan shared size root uses) (short : 8 * rc ≤ 2 ^ 31)
    (positive : 0 < ac) (agendaExtent : 24 * ac ≤ 2 ^ 31)
    (bank : shared.bank = NativeEquationAgenda.bank w.agenda positive agendaExtent)
    (proto : Cursor σ slot) (protoSize : proto.arena.size = plan.finalSize) (cell : proto.rootCell = plan.lastRoot)
    (tells : List (Encoded (NativeTellContinuation.context shared w.agenda positive agendaExtent)))
    (fit : plan.finalSize + tells.length ≤ ac) (probeFits : proto.arena.size + tells.length ≤ ac)
    (program : ObservationProgram σ) (banks : Banks (count program.operations) shared.store.occurrences.length)
    (placed : NativeNestedPlan.PlacedTo (fun _ => leaf) image invalid plan start done)
    (tellFit : leaf + (NativeTellSuffix.emit _ proto tells probeFits).length ≤ image.size)
    (tellCode : Code image leaf (NativeTellSuffix.emit _ proto tells probeFits))
    (tail : NativeAdmittedSearch.Placed w short plan.lastRoot common program shared.store banks image
      (leaf + (NativeTellSuffix.emit _ proto tells probeFits).length) (plan.leafReturn start done) exhausted invalid)
    (observerSpace : NativeAdmittedSearch.Geometry w short layout probe plan.lastRoot common plan.lastUses program shared.store banks image base)
    (tellSpace : ∀ (branch : Cursor σ slot) (sized : branch.arena.size = plan.finalSize),
      branch.rootCell = plan.lastRoot → branch.uses = plan.lastUses →
      Tape.Geometry (NativeTellContinuation.context shared w.agenda positive agendaExtent) image base
        (lower _ branch tells (by rw [sized]; exact fit)).2)
    (space : NativeNestedPlan.SpaceWith (effects (w := w) plan short positive agendaExtent proto tells probeFits program banks layout probe)
      image base plan)
    (untouched : shared.Apart (plan.writesWith (effects (w := w) plan short positive agendaExtent proto tells probeFits program banks layout probe)))
    (guardApart : shared.Apart (lower _ proto tells probeFits).2.writes)
    (keepSearch : KeepsAmbient w layout probe common plan.writes)
    (keepTell : KeepsAmbient w layout probe common (lower _ proto tells probeFits).2.writes)
    (same : origin.size = size) (fitsAgenda : w.agendaSize = plan.finalSize + tells.length)
    (machine : WordExecution.State) (target : SourceSyntax.Reg) (symbols : UnifierHeaders.Symbols σ)
    {interned : Array (Term σ)} (decode : PackedTerms.decode symbols w.terms = some interned)
    (codebook : shared.codes = PackedTerms.codebook interned)
    (readRoots : PackedRootedMeaning.roots symbols w.terms w.values = some (operands program shared.store))
    (facts : SymbolicExecution.Equations σ) (baseRoot : Word) (baseWords : Words)
    (inherited : readWords origin baseRoot = some baseWords.reverse)
    (baseRead : PackedWorklist.readEquations symbols w.terms baseWords = some facts)
    (room : ∀ (arena : Arena) (head : Word) (newer : Words) (entry : Entry σ),
      arena.size = w.agendaSize → NativeBacktrackArena.Branch origin firstTip arena head →
      PackedEquations.Symbolic.Represents shared.codes arena head entry.bindings →
      readWords arena head = some newer → NativeSolvedSearch.Fitted w baseWords newer)
    (bankFrame : ∀ i, Separated (banks i) layout.region) (apart : ∀ i j, i ≠ j → Separated (banks i) (banks j))
    (guardRoom : 0 < pc)
    (probePlan :
      ∀ (entry : Entry σ) (answer : Subst σ) (graph : PackedTerms.Arena) (words : Array Word) (fit : words.size ≤ rc)
        (size : words.size = program.roots.length + shared.store.occurrences.length),
        PackedRootedMeaning.roots symbols graph words = some ((operands program shared.store).map answer.applyTerm) →
        let src := NativeLeafObserver.source program shared.store facts machine entry answer
        NativeObserverStep.Geometry src words size w.term w.map layout probe w.trail w.roots fit banks image base ∧
          Fitted (NativeObserverStep.Plan src size graph nc ec mc pc tc) src.report (NativeLeafObserver.native program))
    (headKey : Head σ → K) (width : ℕ) {queries : List (Term σ)}
    (index : IndexedPremisePostings.pack headKey width shared.store queries = some shared.index) (requests : plan.IndexedBy queries)
    {entry : Entry σ} {before : Native} (snapshot : shared.Resident before) (localMatch : Local shared root uses origin firstTip entry before)
    (ambient : Ambient w layout probe common baseRoot before)
    (point : At image before base start) (controls : Controls before) :
    letI : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after steps trace answers,
      (X86FuelPrefix.fetches steps).run before = .ok () after ∧
      X86StateFrame.Frame (plan.clobbersWith ((lower _ proto tells probeFits).2.clobbers ∪ NativeAdmittedSearch.clobbers))
        (plan.writesWith (effects (w := w) plan short positive agendaExtent proto tells probeFits program banks layout probe)) before after ∧
      Witnesses (NativeAdmittedSearch.observes program shared.store banks) before steps trace answers ∧
      answers.Perm ((NativeNestedPlan.enumerate (fun _ => shared.store.occurrences) plan.premises entry).filterMap
        (accepted program shared.store facts (tells.map Encoded.equation))) ∧
      Ambient w layout probe common baseRoot after ∧ Nonempty (At image after base done) := by
  have observation := NativeAdmittedSearch.closing (origin := origin) (firstTip := firstTip) other extra vector short program banks
    tail observerSpace positive agendaExtent bank machine target symbols decode codebook readRoots facts baseRoot baseWords inherited
    baseRead room bankFrame apart guardRoom probePlan
  rw [fitsAgenda] at observation
  have tell_regs : key (4 : Fin 16) ∉ (lower _ proto tells probeFits).2.clobbers :=
    fun hit => Finset.disjoint_left.mp (lower _ proto tells probeFits).2.held (by decide) hit
  have closingProof := NativeTellContinuation.prepend other extra vector w.agenda positive agendaExtent bank facts machine
    proto protoSize cell tells fit probeFits tellFit tellCode guardApart tellSpace
    (fun e => (check program shared.store facts e).toList) (NativeAdmittedSearch.observes program shared.store banks)
    (Ambient w layout probe common baseRoot) (fun frame status => status.kept frame tell_regs keepTell) observation
  exact NativeNestedPlan.fetchedFiltered other extra vector facts machine plan placed
    (Finset.union_subset (lower _ proto tells probeFits).2.clobbers_data NativeAdmittedSearch.clobbers_data) space untouched
    (accepted program shared.store facts (tells.map Encoded.equation)) (NativeAdmittedSearch.observes program shared.store banks)
    (accepted_sound program shared.store facts _) (Ambient w layout probe common baseRoot)
    (fun frame status => status.kept frame (stack_unchanged plan) keepSearch) closingProof headKey width index requests same
    snapshot localMatch ambient point controls

end Mettapedia.Machines.TIsa.StoreInstructions.NativeGuardedPlan
