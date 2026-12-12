module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeObservationHandoff
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeFundedWorld

@[expose] public section

/-!
# Observe and publish in one native image

Once a selected premise instance has been solved and its
operands rooted, one image performs its checks and
collections, then publishes the funded transition. A
declined instance never executes the publication block.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeObservedWorld

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Cell Controls CodeApart footprint)
open X86PlacedScalar (Code)
open NativeArenaGeometry (Region)
open NativeBindingSelection (Separated)
open NativeBindingRootMemory (Covered External)
open NativeObserverInstruction (Banks)
open NativeObserverTape (Entry Fitted banksUsed MaskWrites)
open NativeSolverStep (Writes)
open NativeObservationFrame (Protected)
open NativePublicationInputs (Bank)
open NativeFiringObservation (source bankCount)
open NativeObservationHandoff (finishAt)
open NativePreparation (Native AddressMap Represents Geometry skeleton)
open NativeWorldPublication (Snapshot Catalog ReadsWorld KeepsRecords)
open NativeFiringGate (decideFiring)
open Derivation.SymbolicFiring (Attempt LiveWorld Rules evaluateInferred problem)
open FiringObserverProgram (compile native)
open SymbolicExecution (storeOf)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}} {rules : Rules σ} {world : LiveWorld σ}
variable {keys oldCap newCap : ℕ} {oldBase newBase : Word}
variable {oldEq : NativeAgendaRecords.Layout oldCap} {newEq : NativeAgendaRecords.Layout newCap}

def emit (trial : Attempt rules world) (banks : Banks (bankCount trial) (storeOf world).occurrences.length)
    (old : AddressMap oldBase) (next : AddressMap newBase) (root : NativeArrayUpdate.Root NativePublicationInputs.wiring)
    (plan : List PrivateArrayPlan.Write) (start refused exhausted malformed : ℕ) : List ℕ :=
  NativeObservationHandoff.emit trial banks start refused exhausted malformed ++
    NativeFundedPublication.emit NativePublicationInputs.wiring old next root plan (finishAt trial start) refused exhausted

theorem emit_end (trial : Attempt rules world) (banks : Banks (bankCount trial) (storeOf world).occurrences.length)
    (old : AddressMap oldBase) (next : AddressMap newBase) (root : NativeArrayUpdate.Root NativePublicationInputs.wiring)
    (plan : List PrivateArrayPlan.Write) (start refused exhausted malformed : ℕ) :
    start + (emit trial banks old next root plan start refused exhausted malformed).length =
      finishAt trial start + (NativeFundedPublication.emit NativePublicationInputs.wiring old next root plan
        (finishAt trial start) refused exhausted).length := by
  simp only [emit, List.length_append, ← Nat.add_assoc, NativeObservationHandoff.emit_end]

abbrev clobbers := NativeObservationHandoff.clobbers ∪ NativeFundedPublication.clobbers NativePublicationInputs.wiring
noncomputable abbrev handlers := X86IndexedAddress.handlers

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
variable {nc ec mc ac tc rc : ℕ}
variable {term : NativeTermArena.Layout nc ec} {map : Region mc}
variable {agenda : NativeAgendaRecords.Layout ac} {trail : NativeAgendaRecords.Layout tc}
variable {roots : Region rc} {words : Array Word} {fit : words.size ≤ rc} {graph : PackedTerms.Arena}
variable {image : NativeImage.View} {base : BitVec 48}

private theorem keep_eqs {c : ℕ} {memory : NativeAgendaRecords.Layout c} {eqs : PackedEquations.Arena}
    {bank : Bank} {b n : ℕ} {banks : Banks b n} {used : List (Fin b)}
    {work header marks : Finset ℕ} {regs : Finset Register} {before after : Native}
    (frame : X86StateFrame.Frame regs ((work ∪ header) ∪ marks) before after)
    (writes : Writes term map bank.scratch.guard.solver agenda trail work)
    (localWrites : Covered bank.scratch.region header) (masks : MaskWrites banks used marks)
    (safeCount : Protected term map bank.scratch agenda trail banks used (footprint (memory.header.cell 0).address))
    (safeRecord : ∀ i j, Protected term map bank.scratch agenda trail banks used (footprint ((memory.record i).cell j).address))
    (ready : NativeAgendaRecords.Ready memory eqs before) : NativeAgendaRecords.Ready memory eqs after :=
  ⟨ready.fits, ready.count.preserved frame (safeCount.preserved writes localWrites masks),
    fun i j => (ready.node i j).preserved frame ((safeRecord _ j).preserved writes localWrites masks)⟩

/-- The opening solver is outside this segment. It supplies
    the principal answer and roots, not the firing verdict. -/
theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {refused exhausted malformed start : ℕ} {state : Native}
    (trial : Attempt rules world) (machine : WordExecution.State) (answer : Subst σ)
    (principal : unifyTotal (problem trial.seed) = some answer)
    (symbols : UnifierHeaders.Symbols σ) (banks : Banks (bankCount trial) (storeOf world).occurrences.length)
    (size : words.size = (compile trial).roots.length + (storeOf world).occurrences.length)
    (decoded : PackedRootedMeaning.roots symbols graph words = some ((source trial machine answer).operands.map answer.applyTerm))
    (bank : Bank) (stack : lookup state 4 = some bank.pointer)
    (space : NativeObserverStep.Geometry (source trial machine answer) words size term map bank.scratch agenda trail roots fit banks image base)
    (bankSpace : External bank.region term map agenda trail) (bankMasks : ∀ i ∈ banksUsed (native trial), Separated bank.region (banks i))
    (bankFrame : ∀ i, Separated (banks i) bank.scratch.region) (bankApart : ∀ i j, i ≠ j → Separated (banks i) (banks j))
    (room : 0 < ac)
    (plans : Fitted (NativeObserverStep.Plan (source trial machine answer) size graph nc ec mc ac tc)
      (source trial machine answer).report (native trial))
    (reserved : trial.seed.firing.selection.made = world.reserve 0 trial.seed.firing.selection.made.length)
    (valueCodes equationCodes : PackedOccurrences.Codes (Term σ)) (classify : Term σ → Fin keys) (latest : Word)
    {before target : Snapshot} {plan : List PrivateArrayPlan.Write}
    (packed : StorePublication.encode valueCodes classify (storeOf world) = some before.data)
    (assembled : PrivateArrayBatch.assemble valueCodes classify before.data trial.seed.firing.selection.taken
      (SymbolicPrepared.body trial).produce = some (target.data, plan))
    (prior : before.equations.read equationCodes = some world.state.knowledge)
    (localEquations : PackedEquations.read equationCodes before.equations.storage latest =
      some (SymbolicFiringCode.beforeSolve trial).bindings.newer)
    (knowledge : target.equations = before.equations.extend latest)
    {catalog nextCatalog : Catalog} {handle : Word} (staged : NativeWorldPublication.stage catalog target = some (nextCatalog, handle))
    (old : AddressMap oldBase) (next : AddressMap newBase)
    (pointer : Word) (displacement : BitVec 32) (cell : Cell pointer displacement)
    (balance : Word) (saved : NativePublicationInputs.Resident bank ⟨oldBase, newBase, pointer, handle, balance⟩ state)
    (view : Represents old state before.data) (visible : ReadsWorld catalog state cell.address before)
    (oldReady : NativeAgendaRecords.Ready oldEq before.equations.storage state)
    (newReady : NativeAgendaRecords.Ready newEq target.equations.storage state)
    (protectRoot : Protected term map bank.scratch agenda trail banks (banksUsed (native trial)) (footprint cell.address))
    (protectData : ∀ slot, Protected term map bank.scratch agenda trail banks (banksUsed (native trial)) (footprint (old.addr slot)))
    (protectOldCount : Protected term map bank.scratch agenda trail banks (banksUsed (native trial)) (footprint (oldEq.header.cell 0).address))
    (protectOldRecords : ∀ i j, Protected term map bank.scratch agenda trail banks (banksUsed (native trial))
      (footprint ((oldEq.record i).cell j).address))
    (protectNewCount : Protected term map bank.scratch agenda trail banks (banksUsed (native trial)) (footprint (newEq.header.cell 0).address))
    (protectNewRecords : ∀ i j, Protected term map bank.scratch agenda trail banks (banksUsed (native trial))
      (footprint ((newEq.record i).cell j).address))
    (geometry : Geometry NativePublicationInputs.wiring image base old next plan)
    (newKept : KeepsRecords newEq (NativeWords.written (skeleton old next plan) ∪ footprint cell.address))
    (rootApart : Disjoint (footprint cell.address) (NativeWords.written (skeleton old next plan)))
    (safe : CodeApart image base (footprint cell.address))
    (extent : start + (emit trial banks old next (NativePublicationInputs.root pointer displacement cell) plan
      start refused exhausted malformed).length ≤ image.size)
    (denied : refused ≤ image.size) (noFuel : exhausted ≤ image.size) (bad : malformed ≤ image.size)
    (short : image.size < 2 ^ 31)
    (code : Code image start (emit trial banks old next (NativePublicationInputs.root pointer displacement cell) plan
      start refused exhausted malformed))
    (point : At image state base start) (controls : Controls state)
    (input : Entry (source trial machine answer) size term map bank.scratch agenda trail roots fit graph state (native trial) .first) :
    let root := NativePublicationInputs.root pointer displacement cell
    let w := NativePublicationInputs.wiring
    let decision := decideFiring (evaluateInferred trial.seed).isSome balance
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after steps work header marks, (X86FuelPrefix.fetches steps).run state = .ok () after ∧
      X86StateFrame.Frame clobbers (((work ∪ header) ∪ marks) ∪ NativeFundedPublication.writes w old next root plan decision) state after ∧
      Writes term map bank.scratch.guard.solver agenda trail work ∧ Covered bank.scratch.region header ∧
      MaskWrites banks (banksUsed (native trial)) marks ∧
      lookup after 14 = some (decision.allowance balance) ∧
      NativeFundedWorld.Result trial valueCodes equationCodes classify before target catalog nextCatalog old next oldEq newEq
        image base cell.address (start + (emit trial banks old next root plan start refused exhausted malformed).length)
        refused exhausted after decision := by
  let root := NativePublicationInputs.root pointer displacement cell
  let w := NativePublicationInputs.wiring
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  have length := emit_end trial banks old next root plan start refused exhausted malformed
  rw [length] at extent
  obtain ⟨observations, publication⟩ := NativeWords.code_append (show Code image start
    (NativeObservationHandoff.emit trial banks start refused exhausted malformed ++
      NativeFundedPublication.emit w old next root plan (finishAt trial start) refused exhausted) from code)
  rw [NativeObservationHandoff.emit_end] at publication
  obtain ⟨middle, steps, work, header, marks, ran, framed, writes, localWrites, masks, zero, one, bit, fuel, route⟩ :=
    NativeObservationHandoff.fetched other extra vector trial machine answer principal symbols banks size decoded bank
      ⟨oldBase, newBase, pointer, handle, balance⟩ saved stack space bankSpace bankMasks bankFrame bankApart room plans
      ((Nat.le_add_right _ _).trans extent) denied noFuel bad short observations point controls input
  have oldView : Represents old middle before.data :=
    fun slot value found => (view slot value found).preserved framed ((protectData slot).preserved writes localWrites masks)
  have retained : ReadsWorld catalog middle cell.address before := by
    obtain ⟨oldHandle, read, present⟩ := visible
    exact ⟨oldHandle, read.preserved framed (protectRoot.preserved writes localWrites masks), present⟩
  have available := keep_eqs framed writes localWrites masks protectOldCount protectOldRecords oldReady
  by_cases yes : SymbolicFiringCode.accepts trial answer = true
  · rw [if_pos yes] at route
    obtain ⟨_, reload, ⟨atGate⟩⟩ := route
    have nextAvailable := keep_eqs framed writes localWrites masks protectNewCount protectNewRecords newReady
    obtain ⟨after, paidSteps, played, paidFrame, remaining, result⟩ :=
      NativeFundedWorld.fetched trial reserved valueCodes equationCodes classify latest packed assembled prior localEquations
        knowledge staged other extra vector w old next root (NativePublicationInputs.fitted pointer displacement cell)
        atGate (controls.transport framed NativeObservationHandoff.clobbers_data)
        reload.oldArray reload.newArray reload.rootBase reload.published oldView retained available nextAvailable geometry newKept
        rootApart safe extent denied noFuel short publication balance bit zero one reload.fuel
    refine ⟨after, steps + paidSteps, work, header, marks, X86FuelPrefix.fetches_then steps paidSteps state middle after ran played,
      framed.trans paidFrame, writes, localWrites, masks, remaining, ?_⟩
    change NativeFundedWorld.Result trial valueCodes equationCodes classify before target catalog nextCatalog old next oldEq newEq
      image base root.cell.address (start + (emit trial banks old next root plan start refused exhausted malformed).length)
      refused exhausted after _
    rw [length]
    exact result
  · rw [if_neg yes] at route
    have declined : evaluateInferred trial.seed = none := by
      rw [SymbolicFiringCode.source_decision, principal]
      change (if SymbolicFiringCode.accepts trial answer then some (answer, SymbolicFiringCode.chosen trial answer) else none) = none
      rw [if_neg yes]
    have noPayment : decideFiring (evaluateInferred trial.seed).isSome balance = .refused := by
      rw [declined]
      rfl
    refine ⟨middle, steps, work, header, marks, ran,
      framed.mono Finset.subset_union_left Finset.subset_union_left, writes, localWrites, masks, ?_, ?_⟩
    · rw [noPayment]
      exact fuel
    · rw [noPayment]
      exact ⟨retained, available, oldView, route⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeObservedWorld

end
