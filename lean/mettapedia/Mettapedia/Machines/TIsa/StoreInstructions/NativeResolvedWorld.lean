module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeResolvedWorldCode

@[expose] public section

/-!
# Fetched resolution, observation and publication

A selected firing begins with its encoded premises and
tells, not an answer supplied by the caller. Successful
resolution hands its actual roots to observation. A solver
conflict skips both observation and publication, returning
with the original world and allowance.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeResolvedWorld

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Cell Controls CodeApart footprint)
open X86PlacedScalar (Code)
open NativeArenaGeometry (Region)
open NativeBindingRootMemory (Covered External)
open NativeBindingSelection (Separated)
open NativeObserverInstruction (Banks)
open NativeObserverTape (Fitted MaskWrites banksUsed)
open NativeSolverStep (Writes)
open NativeObservationFrame (Outside Protected)
open NativeObservationEntry (Encoded Routed observerAt)
open NativePublicationInputs (Bank wiring)
open NativePublicationState (Addresses Resident)
open NativeFiringObservation (source bankCount)
open FiringResolutionInput (pending operands)
open FiringObserverProgram (compile native)
open NativeResolvedWorldCode (emit conflictAt)
open NativeObservationHandoff (inputAt finishAt)
open NativePreparation (AddressMap Native Geometry skeleton)
open NativeWorldPublication (Snapshot Catalog KeepsRecords)
open NativeFiringGate (decideFiring)
open Derivation.SymbolicFiring (Attempt LiveWorld Rules problem evaluateInferred)
open SymbolicExecution (storeOf)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}} {rules : Rules σ} {world : LiveWorld σ}
variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
variable {keys oldCap newCap : ℕ} {oldBase newBase : Word}
variable {oldEq : NativeAgendaRecords.Layout oldCap} {newEq : NativeAgendaRecords.Layout newCap}
variable {nc ec mc ac tc rc : ℕ}
variable {term : NativeTermArena.Layout nc ec} {map : Region mc}
variable {agenda : NativeAgendaRecords.Layout ac} {trail : NativeAgendaRecords.Layout tc}
variable {roots : Region rc} {image : NativeImage.View} {base : BitVec 48}

/-- The representation of the prospective successor does not authorize
    publishing it. Only the checked run can take the publication edge. -/
structure Prepared (trial : Attempt rules world)
    (valueCodes equationCodes : PackedOccurrences.Codes (Term σ)) (classify : Term σ → Fin keys)
    (before target : Snapshot) (catalog nextCatalog : Catalog) (handle latest : Word)
    (plan : List PrivateArrayPlan.Write) : Prop where
  reserved : trial.seed.firing.selection.made = world.reserve 0 trial.seed.firing.selection.made.length
  packed : StorePublication.encode valueCodes classify (storeOf world) = some before.data
  assembled : PrivateArrayBatch.assemble valueCodes classify before.data trial.seed.firing.selection.taken
    (SymbolicPrepared.body trial).produce = some (target.data, plan)
  prior : before.equations.read equationCodes = some world.state.knowledge
  localEquations : PackedEquations.read equationCodes before.equations.storage latest =
    some (SymbolicFiringCode.beforeSolve trial).bindings.newer
  knowledge : target.equations = before.equations.extend latest
  staged : NativeWorldPublication.stage catalog target = some (nextCatalog, handle)

abbrev clobbers := NativeObservationEntry.clobbers ∪ NativeObservedWorld.clobbers
noncomputable abbrev handlers := X86IndexedAddress.handlers

theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {refused exhausted malformed start : ℕ} {state : Native}
    (trial : Attempt rules world) (machine : WordExecution.State) (symbols : UnifierHeaders.Symbols σ)
    (bank : Bank) (banks : Banks (bankCount trial) (storeOf world).occurrences.length)
    (stack : lookup state 4 = some bank.pointer)
    (encoded : Encoded term map bank.scratch.rootDescriptor agenda trail roots symbols world.state.knowledge
      (pending trial machine) (SymbolicPrepared.level trial) (operands trial) state)
    (solveSpace : NativeBindingMemory.Geometry term map bank.scratch.rootDescriptor.solver agenda trail image base)
    (rootSpace : NativeBindingRootMemory.Geometry roots bank.scratch.rootDescriptor term map agenda trail image base)
    (bankSpace : External bank.region term map agenda trail) (bankRoots : Separated bank.region roots)
    (bankMasks : ∀ i ∈ banksUsed (native trial), Separated bank.region (banks i))
    (bankFrame : ∀ i, Separated (banks i) bank.scratch.region) (bankApart : ∀ i j, i ≠ j → Separated (banks i) (banks j))
    (room : 0 < ac)
    (observe :
      ∀ (answer : Subst σ) (graph : PackedTerms.Arena) (words : Array Word) (fit : words.size ≤ rc)
        (size : words.size = (compile trial).roots.length + (storeOf world).occurrences.length),
        PackedRootedMeaning.roots symbols graph words = some ((source trial machine answer).operands.map answer.applyTerm) →
        NativeObserverStep.Geometry (source trial machine answer) words size term map bank.scratch agenda trail roots fit banks image base ∧
        Fitted (NativeObserverStep.Plan (source trial machine answer) size graph nc ec mc ac tc)
          (source trial machine answer).report (native trial))
    (valueCodes equationCodes : PackedOccurrences.Codes (Term σ)) (classify : Term σ → Fin keys) (latest : Word)
    {before target : Snapshot} {plan : List PrivateArrayPlan.Write} {catalog nextCatalog : Catalog} {handle : Word}
    (prepared : Prepared trial valueCodes equationCodes classify before target catalog nextCatalog handle latest plan)
    (old : AddressMap oldBase) (next : AddressMap newBase)
    (pointer : Word) (displacement : BitVec 32) (cell : Cell pointer displacement) (balance : Word)
    (resident : Resident bank ⟨oldBase, newBase, pointer, handle, balance⟩ old cell.address oldEq newEq catalog before target state)
    (outside : Addresses old cell.address oldEq newEq (fun address =>
      Protected term map bank.scratch agenda trail banks (banksUsed (native trial)) (footprint address) ∧ Outside (footprint address) roots))
    (geometry : Geometry wiring image base old next plan)
    (newKept : KeepsRecords newEq (NativeWords.written (skeleton old next plan) ∪ footprint cell.address))
    (rootApart : Disjoint (footprint cell.address) (NativeWords.written (skeleton old next plan)))
    (safe : CodeApart image base (footprint cell.address))
    (extent : start + (emit trial banks old next (NativePublicationInputs.root pointer displacement cell) plan
      start refused exhausted malformed).length ≤ image.size)
    (denied : refused ≤ image.size) (noFuel : exhausted ≤ image.size) (bad : malformed ≤ image.size)
    (short : image.size < 2 ^ 31)
    (code : Code image start (emit trial banks old next (NativePublicationInputs.root pointer displacement cell) plan
      start refused exhausted malformed))
    (point : At image state base start) (controls : Controls state) :
    let root := NativePublicationInputs.root pointer displacement cell
    let decision := decideFiring (evaluateInferred trial.seed).isSome balance
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after steps solve rootWrites tests descriptor masks, (X86FuelPrefix.fetches steps).run state = .ok () after ∧
      X86StateFrame.Frame clobbers ((solve ∪ rootWrites) ∪
        (((tests ∪ descriptor) ∪ masks) ∪ NativeFundedPublication.writes wiring old next root plan decision)) state after ∧
      Writes term map bank.scratch.rootDescriptor.solver agenda trail solve ∧ Covered roots rootWrites ∧
      Writes term map bank.scratch.guard.solver agenda trail tests ∧ Covered bank.scratch.region descriptor ∧
      MaskWrites banks (banksUsed (native trial)) masks ∧
      lookup after 14 = some (decision.allowance balance) ∧
      NativeFundedWorld.Result trial valueCodes equationCodes classify before target catalog nextCatalog old next oldEq newEq
        image base cell.address (start + (emit trial banks old next root plan start refused exhausted malformed).length)
        refused exhausted after decision := by
  let root := NativePublicationInputs.root pointer displacement cell
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  have placed := NativeResolvedWorldCode.placed_of_emitted trial banks old next root plan image start refused exhausted malformed
    extent noFuel bad short code
  have finish := NativeResolvedWorldCode.emit_end trial banks old next root plan start refused exhausted malformed
  rw [finish] at extent
  obtain ⟨middle, solving, changed, rewritten, started, solveFrame, writes, rooted, _, _, route⟩ :=
    NativeObservationEntry.fetched_encoded other extra vector placed.solve point controls solveSpace rootSpace symbols
      world.state.knowledge (pending trial machine) (SymbolicPrepared.level trial) SymbolicPortCode.passReg (operands trial) encoded
  rw [FiringResolutionInput.equation_problem trial machine] at route
  have fixed := resident.preserved solveFrame
    (outside.map (fun _ kept => kept.1.resolution kept.2 writes rooted))
    (fun i beyond => (NativePublicationState.input_protected bank bankSpace bankMasks i beyond).resolution
      (Outside.of_regions bankRoots (bank.slot_covered i)) writes rooted)
  have stackHere := (solveFrame.lookup 4 (by decide)).trans stack
  have controlsHere := controls.transport solveFrame NativeObservationEntry.clobbers_data
  by_cases failed : unifyTotal (problem trial.seed) = none
  · rw [failed] at route
    obtain ⟨_, ⟨atDecline⟩⟩ := route
    have declineFits : inputAt trial (observerAt start) ≤ image.size :=
      (Nat.le_add_right _ 38).trans ((Nat.le_add_right _ _).trans extent)
    obtain ⟨after, returned, returnFrame, funds, endpoint⟩ := NativePublicationInputs.fetched_decline other extra vector
      bank atDecline controlsHere stackHere balance fixed.inputs.unspent declineFits denied short placed.decline
    have result : evaluateInferred trial.seed = none := by rw [SymbolicFiringCode.source_decision, failed]
    have noPayment : decideFiring (evaluateInferred trial.seed).isSome balance = .refused := by rw [result]; rfl
    have final := fixed.preserved returnFrame (outside.map (fun _ _ => by simp)) (fun _ _ => by simp)
    have fits : NativePublicationInputs.clobbers ⊆ NativeObservedWorld.clobbers := by decide
    refine ⟨after, solving + 3, changed, rewritten, ∅, ∅, ∅,
      X86FuelPrefix.fetches_then solving 3 state middle after started returned, ?_, writes, rooted,
      .idle, Covered.empty _, MaskWrites.idle _ _, ?_, ?_⟩
    · rw [noPayment]
      simpa only [Finset.empty_union, Finset.union_empty, NativeFundedPublication.writes] using
        (solveFrame.trans returnFrame).mono (Finset.union_subset_union (Finset.Subset.refl _) fits) (Finset.Subset.refl _)
    · rw [noPayment]
      exact funds
    · rw [noPayment]
      exact ⟨final.visible, final.oldKnowledge, final.data, endpoint⟩
  · obtain ⟨answer, principal⟩ := Option.ne_none_iff_exists'.mp failed
    rw [principal] at route
    obtain ⟨graph, words, fit, size, decoded, input, ⟨atObserver⟩⟩ := FiringResolutionInput.ready trial machine symbols answer route
    obtain ⟨observerSpace, plans⟩ := observe answer graph words fit size decoded
    have length := NativeObservedWorld.emit_end trial banks old next root plan (observerAt start) refused exhausted malformed
    have bodyFits := length.symm ▸ extent
    obtain ⟨after, taking, tests, descriptor, masks, continued, observed, tested, touched, marked, funds, result⟩ :=
      NativeObservedWorld.fetched other extra vector trial machine answer principal symbols banks size decoded
        bank stackHere observerSpace bankSpace bankMasks bankFrame bankApart room plans prepared.reserved
        valueCodes equationCodes classify latest prepared.packed prepared.assembled prepared.prior prepared.localEquations
        prepared.knowledge prepared.staged old next pointer displacement cell balance fixed.inputs fixed.data fixed.visible
        fixed.oldKnowledge fixed.newKnowledge outside.root.1 (fun slot => (outside.original slot).1) outside.oldCount.1
        (fun i j => (outside.oldRecords i j).1) outside.newCount.1 (fun i j => (outside.newRecords i j).1)
        geometry newKept rootApart safe bodyFits denied noFuel bad short placed.observe atObserver controlsHere input
    refine ⟨after, solving + taking, changed, rewritten, tests, descriptor, masks,
      X86FuelPrefix.fetches_then solving taking state middle after started continued, solveFrame.trans observed,
      writes, rooted, tested, touched, marked, funds, ?_⟩
    change NativeFundedWorld.Result trial valueCodes equationCodes classify before target catalog nextCatalog old next oldEq newEq
      image base cell.address (start + (emit trial banks old next root plan start refused exhausted malformed).length)
      refused exhausted after _
    rw [finish, ← length]
    exact result

end Mettapedia.Machines.TIsa.StoreInstructions.NativeResolvedWorld

end
