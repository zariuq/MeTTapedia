module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeFiringImage
public import Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseScriptRun

@[expose] public section

/-!
# A fetched run of a selected firing, from OPEN to publication

The local premise writes create the solver input. Resolver
scratch and observation are private, until the funded
publication path installs the exact new world. Conflict,
refusal and lack of allowance keep the old published world.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeFiringRun

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Cell Controls CodeApart footprint)
open X86PlacedScalar (Code)
open NativeArenaGeometry (Region)
open NativeBindingRootMemory (Covered External)
open NativeBindingSelection (Separated)
open NativePremisePlan (Context Cursor Tape heldRegisters)
open NativePremiseProgram (Instruction)
open NativePremiseScriptRun (lower premiseBytes prefixRegisters)
open NativePremiseSeed (packed)
open NativePremiseHandoff (HeldData Apart)
open NativeOccurrenceFrame (Placement)
open NativeRoleGate (WordAt)
open NativeFiringImage (Program)
open NativeFiringObservation (source bankCount)
open FiringResolutionInput (operands)
open FiringObserverProgram (compile native)
open NativeObservationFrame (Protected Outside)
open NativeObserverInstruction (Banks)
open NativeObserverTape (Fitted MaskWrites banksUsed)
open NativeSolverStep (Writes)
open NativeSolverResources (Budget)
open NativePublicationInputs (Bank wiring)
open NativePublicationState (Addresses Resident)
open NativePreparation (AddressMap Native Geometry skeleton)
open NativeWorldPublication (Snapshot Catalog KeepsRecords)
open NativeFiringGate (decideFiring)
open Derivation.SymbolicFiring (Attempt LiveWorld Rules evaluateInferred)
open SymbolicExecution (storeOf)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}} {rules : Rules σ} {world : LiveWorld σ}
variable {nc ec mc ac tc rc : ℕ} {term : NativeTermArena.Layout nc ec} {map : Region mc}
variable {trail : NativeAgendaRecords.Layout tc} {roots : Region rc}
variable {context : Context σ ac} {slot : Word} {shared first : WordAt slot}
variable {prior oldTrail : PackedEquations.Arena} {last : Cursor σ slot}
variable {image : NativeImage.View} {base : BitVec 48}
variable {keys oldCap newCap : ℕ} {oldBase newBase : Word}
variable {oldEq : NativeAgendaRecords.Layout oldCap} {newEq : NativeAgendaRecords.Layout newCap}

def program (trial : Attempt rules world) (tape : Tape context (Cursor.opened prior first) last)
    (compiled : tape.instructions.map Instruction.source = FiringPremiseTape.compile trial) (shared : WordAt slot)
    (term : NativeTermArena.Layout nc ec) (terms : PackedTerms.Arena) : Program trial ac :=
  ⟨lower tape shared term terms, compiled⟩

def preparationBytes (trial : Attempt rules world) (tape : Tape context (Cursor.opened prior first) last) : Finset ℕ :=
  premiseBytes tape ∪ NativeAgendaEntrySeal.bytes context.agenda (PackedPremiseTape.mode trial)

abbrev argumentRegisters (tape : Tape context (Cursor.opened prior first) last) :=
  prefixRegisters tape ∪ NativeAgendaEntrySeal.clobbers

theorem preparation_data (tape : Tape context (Cursor.opened prior first) last) : argumentRegisters tape ⊆ dataRegisters :=
  Finset.union_subset (NativePremiseScriptRun.prefix_data tape) NativeAgendaEntrySeal.clobbers_data

theorem preparation_stack (tape : Tape context (Cursor.opened prior first) last) :
    key (4 : Fin 16) ∉ argumentRegisters tape := by
  intro overwritten
  rcases Finset.mem_union.mp overwritten with part | part
  · exact Finset.disjoint_left.mp (NativePremiseScriptRun.prefix_held tape) (by decide : key (4 : Fin 16) ∈ heldRegisters) part
  · exact (by decide : key (4 : Fin 16) ∉ NativeAgendaEntrySeal.clobbers) part

noncomputable abbrev handlers := X86IndexedAddress.handlers

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {start refused exhausted malformed : ℕ} {state : Native} (trial : Attempt rules world)
    (tape : Tape context (Cursor.opened prior first) last) (store : context.store = storeOf world)
    (compiled : tape.instructions.map Instruction.source = FiringPremiseTape.compile trial)
    (machine : WordExecution.State) (symbols : UnifierHeaders.Symbols σ) (terms : PackedTerms.Arena)
    {interned : Array (Term σ)} (termRead : PackedTerms.decode symbols terms = some interned)
    (codes : context.codes = PackedTerms.codebook interned)
    (bank : Bank) (banks : Banks (bankCount trial) (storeOf world).occurrences.length)
    (stack : lookup state 4 = some bank.pointer)
    (snapshot : context.snapshot.Ready state) (tapeSpace : Tape.Geometry context image base tape)
    (separate : context.snapshot.Apart (premiseBytes tape))
    (oldRecords : NativeEquationAppend.Represents context.bank prior state)
    (openingSafe : ∀ i j, Disjoint (footprint (NativeEquationAppend.location context.bank i j)) (footprint first.cell.address))
    (openCode : CodeApart image base (footprint first.cell.address))
    (slotRead : lookup state 6 = some slot) (zero : lookup state 12 = some 0) (one : lookup state 13 = some 1)
    (baseRoot : Word) (sourceRoots : Array Word)
    (held : HeldData term map bank.scratch.rootDescriptor context.agenda trail roots terms prior oldTrail sourceRoots shared baseRoot state)
    (kept : Apart term bank.scratch.rootDescriptor context.agenda trail roots shared (premiseBytes tape))
    (solver : NativeBindingMemory.Geometry term map bank.scratch.rootDescriptor.solver context.agenda trail image base)
    (rootSpace : NativeBindingRootMemory.Geometry roots bank.scratch.rootDescriptor term map context.agenda trail image base)
    (baseWords : PackedWorklist.Words) (baseChain : PackedEquations.readWords prior baseRoot = some baseWords.reverse)
    (baseRead : PackedWorklist.readEquations symbols terms baseWords = some world.state.knowledge)
    (emptyTrail : PackedEquations.readWords oldTrail (NativeBindingTrail.root oldTrail) = some [])
    (readRoots : PackedRootedMeaning.roots symbols terms sourceRoots = some (operands trial))
    (fuel : ℕ) (wordBudget : PackedWorklist.Reserve fuel terms.nodes.size terms.children.size)
    (needed : Budget)
    (fitPlan : NativeSolverResources.planned fuel ((packed last).arena.size + ((packed last).newer.length + baseWords.length))
      oldTrail.size (.working ⟨terms, baseWords ++ (packed last).newer.reverse, []⟩) = some needed)
    (fits : needed.Within ⟨nc, ec, mc, ac, tc⟩)
    (bankSpace : External bank.region term map context.agenda trail) (bankRoots : Separated bank.region roots)
    (bankMasks : ∀ i ∈ banksUsed (native trial), Separated bank.region (banks i))
    (bankFrame : ∀ i, Separated (banks i) bank.scratch.region) (bankApart : ∀ i j, i ≠ j → Separated (banks i) (banks j))
    (observe :
      ∀ (answer : Subst σ) (graph : PackedTerms.Arena) (words : Array Word) (fit : words.size ≤ rc)
        (size : words.size = (compile trial).roots.length + (storeOf world).occurrences.length),
        PackedRootedMeaning.roots symbols graph words = some ((source trial machine answer).operands.map answer.applyTerm) →
        NativeObserverStep.Geometry (source trial machine answer) words size term map bank.scratch context.agenda trail roots fit banks image base ∧
        Fitted (NativeObserverStep.Plan (source trial machine answer) size graph nc ec mc ac tc)
          (source trial machine answer).report (native trial))
    (valueCodes equationCodes : PackedOccurrences.Codes (Term σ)) (classify : Term σ → Fin keys) (latest : Word)
    {before target : Snapshot} {plan : List PrivateArrayPlan.Write} {catalog nextCatalog : Catalog} {handle : Word}
    (prepared : NativeResolvedWorld.Prepared trial valueCodes equationCodes classify before target catalog nextCatalog handle latest plan)
    (old : AddressMap oldBase) (next : AddressMap newBase)
    (pointer : Word) (displacement : BitVec 32) (cell : Cell pointer displacement) (balance : Word)
    (resident : Resident bank ⟨oldBase, newBase, pointer, handle, balance⟩ old cell.address oldEq newEq catalog before target state)
    (oldWorld : Addresses old cell.address oldEq newEq (fun address => Disjoint (footprint address) (preparationBytes trial tape)))
    (publishInputs : ∀ i : Fin 24, 19 ≤ i.val → Disjoint (footprint (bank.cell i).address) (preparationBytes trial tape))
    (outside : Addresses old cell.address oldEq newEq (fun address =>
      Protected term map bank.scratch context.agenda trail banks (banksUsed (native trial)) (footprint address) ∧
        Outside (footprint address) roots))
    (geometry : Geometry wiring image base old next plan)
    (newKept : KeepsRecords newEq (NativeWords.written (skeleton old next plan) ∪ footprint cell.address))
    (rootApart : Disjoint (footprint cell.address) (NativeWords.written (skeleton old next plan)))
    (safe : CodeApart image base (footprint cell.address))
    (extent : start + ((program trial tape compiled shared term terms).emit banks old next
      (NativePublicationInputs.root pointer displacement cell) plan start refused exhausted malformed).length ≤ image.size)
    (denied : refused ≤ image.size) (noFuel : exhausted ≤ image.size) (bad : malformed ≤ image.size)
    (short : image.size < 2 ^ 31)
    (code : Code image start ((program trial tape compiled shared term terms).emit banks old next
      (NativePublicationInputs.root pointer displacement cell) plan start refused exhausted malformed))
    (point : At image state base start) (controls : Controls state) :
    let installed := program trial tape compiled shared term terms
    let root := NativePublicationInputs.root pointer displacement cell
    let decision := decideFiring (evaluateInferred trial.seed).isSome balance
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after steps solve rootWrites tests descriptor masks,
      (X86FuelPrefix.fetches steps).run state = .ok () after ∧
      X86StateFrame.Frame (argumentRegisters tape ∪ NativeResolvedWorld.clobbers) (preparationBytes trial tape ∪
        ((solve ∪ rootWrites) ∪ (((tests ∪ descriptor) ∪ masks) ∪ NativeFundedPublication.writes wiring old next root plan decision)))
        state after ∧
      Writes term map bank.scratch.rootDescriptor.solver context.agenda trail solve ∧ Covered roots rootWrites ∧
      Writes term map bank.scratch.guard.solver context.agenda trail tests ∧ Covered bank.scratch.region descriptor ∧
      MaskWrites banks (banksUsed (native trial)) masks ∧
      lookup after 14 = some (decision.allowance balance) ∧
      NativeFundedWorld.Result trial valueCodes equationCodes classify before target catalog nextCatalog old next oldEq newEq
        image base cell.address (start + (installed.emit banks old next root plan start refused exhausted malformed).length)
        refused exhausted after decision := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  let installed := program trial tape compiled shared term terms
  let root := NativePublicationInputs.root pointer displacement cell
  have placed := installed.placed_of_emitted banks old next root plan image start refused exhausted malformed extent noFuel bad short code
  have joined := installed.emit_end banks old next root plan start refused exhausted malformed
  have tailRoom := joined ▸ extent
  have preludeRoom : installed.premiseProgram.endAt start ≤ image.size := (Nat.le_add_right _ _).trans tailRoom
  obtain ⟨middle, prefixCost, entered, prefixFrame, ⟨encoded⟩, ⟨atResolver⟩⟩ :=
    NativePremiseScriptRun.fetched other extra vector (d := bank.scratch.rootDescriptor) trial tape store compiled
      machine symbols terms termRead codes point controls preludeRoom placed.premises tapeSpace snapshot separate
      oldRecords openingSafe openCode slotRead zero one baseRoot sourceRoots held kept solver rootSpace baseWords
      baseChain baseRead emptyTrail readRoots fuel wordBudget needed fitPlan fits
  have storage := resident.preserved prefixFrame oldWorld publishInputs
  obtain ⟨after, firingCost, solve, rootWrites, tests, descriptor, masks, ran, firingFrame, solved, rooted, tested, marked,
    collected, allowance, result⟩ :=
    NativeResolvedWorld.fetched other extra vector trial machine symbols bank banks
      ((prefixFrame.lookup 4 (preparation_stack tape)).trans stack) encoded solver rootSpace bankSpace bankRoots bankMasks
      bankFrame bankApart context.positive observe valueCodes equationCodes classify latest prepared old next pointer displacement
      cell balance storage outside geometry newKept rootApart safe tailRoom denied noFuel bad short placed.firing atResolver
      (controls.transport prefixFrame (preparation_data tape))
  refine ⟨after, prefixCost + firingCost, solve, rootWrites, tests, descriptor, masks,
    X86FuelPrefix.fetches_then prefixCost firingCost state middle after entered ran, prefixFrame.trans firingFrame,
    solved, rooted, tested, marked, collected, allowance, ?_⟩
  change NativeFundedWorld.Result trial valueCodes equationCodes classify before target catalog nextCatalog old next oldEq newEq
    image base cell.address (start + (installed.emit banks old next root plan start refused exhausted malformed).length)
    refused exhausted after _
  rw [joined]
  exact result

end Mettapedia.Machines.TIsa.StoreInstructions.NativeFiringRun

end
