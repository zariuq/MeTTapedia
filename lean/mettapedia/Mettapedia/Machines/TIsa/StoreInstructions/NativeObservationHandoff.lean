module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeFiringObservation
public import Mettapedia.Machines.TIsa.StoreInstructions.NativePublicationState

@[expose] public section

/-!
# From the observation tape to the funding continuation

The successful edge reloads the publication inputs. The
refused edge only restores the allowance. Both preserve
the original root and the words outside scratch.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeObservationHandoff

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls footprint)
open X86PlacedScalar (Code)
open NativeArenaGeometry (Region)
open NativeBindingSelection (Separated)
open NativeBindingRootMemory (Covered External)
open NativeObserverInstruction (Banks)
open NativeObserverTape (Entry Fitted Claims banksUsed MaskWrites)
open NativeSolverStep (Writes)
open NativePublicationInputs (Bank Values Resident Loaded)
open NativeFiringObservation (source bankCount)
open Derivation.SymbolicFiring (Attempt LiveWorld Rules evaluateInferred problem)
open FiringObserverProgram (compile native)
open SymbolicExecution (storeOf)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}} {rules : Rules σ} {world : LiveWorld σ}

def refusalAt (trial : Attempt rules world) (start : ℕ) : ℕ :=
  NativeObserverCode.endAt (native trial) .first start

def inputAt (trial : Attempt rules world) (start : ℕ) : ℕ := refusalAt trial start + 15

def finishAt (trial : Attempt rules world) (start : ℕ) : ℕ := inputAt trial start + 38

def emit (trial : Attempt rules world) (banks : Banks (bankCount trial) (storeOf world).occurrences.length)
    (start refused exhausted malformed : ℕ) : List ℕ :=
  NativeFiringObservation.emit trial banks (inputAt trial start) (refusalAt trial start) exhausted malformed start ++
    (NativePublicationInputs.decline (refusalAt trial start) refused ++ NativePublicationInputs.emit)

theorem emit_end (trial : Attempt rules world) (banks : Banks (bankCount trial) (storeOf world).occurrences.length)
    (start refused exhausted malformed : ℕ) :
    start + (emit trial banks start refused exhausted malformed).length = finishAt trial start := by
  simp only [emit, finishAt, inputAt, List.length_append, ← Nat.add_assoc, NativePublicationInputs.emit_size,
    NativePublicationInputs.decline_size]
  have prefixLength : start + (NativeFiringObservation.emit trial banks (inputAt trial start) (refusalAt trial start)
      exhausted malformed start).length = refusalAt trial start := NativeObserverCode.emit_end _ _ _ _ _ _ _ _ _ _
  exact congrArg (fun pos => pos + 15 + 38) prefixLength

structure Placed (trial : Attempt rules world) (banks : Banks (bankCount trial) (storeOf world).occurrences.length)
    (image : NativeImage.View) (start refused exhausted malformed : ℕ) : Prop where
  tape : NativeObserverCode.Placed image banks (compile trial).roots.length (storeOf world).occurrences.length
    (inputAt trial start) (refusalAt trial start) exhausted malformed (native trial) .first start
  decline : Code image (refusalAt trial start) (NativePublicationInputs.decline (refusalAt trial start) refused)
  load : Code image (inputAt trial start) NativePublicationInputs.emit

theorem placed_of_emitted (trial : Attempt rules world) (banks : Banks (bankCount trial) (storeOf world).occurrences.length)
    (image : NativeImage.View) (start refused exhausted malformed : ℕ)
    (extent : finishAt trial start ≤ image.size) (noFuel : exhausted ≤ image.size) (bad : malformed ≤ image.size)
    (short : image.size < 2 ^ 31) (code : Code image start (emit trial banks start refused exhausted malformed)) :
    Placed trial banks image start refused exhausted malformed := by
  obtain ⟨observerBytes, exits⟩ := NativeWords.code_append (show Code image start
    (NativeFiringObservation.emit trial banks (inputAt trial start) (refusalAt trial start) exhausted malformed start ++
      (NativePublicationInputs.decline (refusalAt trial start) refused ++ NativePublicationInputs.emit)) from code)
  have offset : start + (NativeFiringObservation.emit trial banks (inputAt trial start) (refusalAt trial start) exhausted malformed start).length =
      refusalAt trial start := NativeObserverCode.emit_end _ _ _ _ _ _ _ _ _ _
  rw [offset] at exits
  obtain ⟨declineBytes, inputBytes⟩ := NativeWords.code_append exits
  rw [NativePublicationInputs.decline_size] at inputBytes
  have loadStart : inputAt trial start ≤ image.size := (Nat.le_add_right _ 38).trans extent
  have observerEnd : refusalAt trial start ≤ image.size := (Nat.le_add_right _ 15).trans loadStart
  exact ⟨NativeObserverCode.placed_of_emitted image banks _ _ _ _ _ _ (native trial) .first start
    observerEnd loadStart observerEnd noFuel bad short observerBytes, declineBytes, inputBytes⟩

abbrev clobbers := NativeFiringObservation.clobbers ∪ NativePublicationInputs.clobbers
theorem clobbers_data : clobbers ⊆ dataRegisters :=
  Finset.union_subset NativeObserverStep.clobbers_data NativePublicationInputs.clobbers_data
noncomputable abbrev handlers := X86IndexedAddress.handlers

private theorem claim_kept {b n : ℕ} {banks : Banks b n} {ids : List ℕ} {used : List (Fin b)} {claims : List ObserverTape.Claim}
    {before after : Native} {regs : Finset Register} (recorded : Claims banks ids before used claims)
    (unchanged : X86StateFrame.Frame regs ∅ before after) : Claims banks ids after used claims := by
  induction recorded with
  | nil => exact .nil
  | cons first _ rest => exact .cons (first.kept unchanged (by intro i; simp)) rest

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
variable {nc ec mc ac tc rc : ℕ}
variable {term : NativeTermArena.Layout nc ec} {map : Region mc}
variable {agenda : NativeAgendaRecords.Layout ac} {trail : NativeAgendaRecords.Layout tc}
variable {roots : Region rc} {words : Array Word} {fit : words.size ≤ rc} {graph : PackedTerms.Arena}
variable {image : NativeImage.View} {base : BitVec 48}

theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {refused exhausted malformed start : ℕ} {before : Native}
    (trial : Attempt rules world) (machine : WordExecution.State) (answer : Subst σ)
    (principal : unifyTotal (problem trial.seed) = some answer)
    (symbols : UnifierHeaders.Symbols σ) (banks : Banks (bankCount trial) (storeOf world).occurrences.length)
    (size : words.size = (compile trial).roots.length + (storeOf world).occurrences.length)
    (decoded : PackedRootedMeaning.roots symbols graph words = some ((source trial machine answer).operands.map answer.applyTerm))
    (bank : Bank) (values : Values) (saved : Resident bank values before) (stack : lookup before 4 = some bank.pointer)
    (space : NativeObserverStep.Geometry (source trial machine answer) words size term map bank.scratch agenda trail roots fit banks image base)
    (bankSpace : External bank.region term map agenda trail)
    (bankMasks : ∀ i ∈ banksUsed (native trial), Separated bank.region (banks i))
    (bankFrame : ∀ i, Separated (banks i) bank.scratch.region)
    (bankApart : ∀ i j, i ≠ j → Separated (banks i) (banks j))
    (room : 0 < ac)
    (plans : Fitted (NativeObserverStep.Plan (source trial machine answer) size graph nc ec mc ac tc)
      (source trial machine answer).report (native trial))
    (extent : finishAt trial start ≤ image.size) (denied : refused ≤ image.size) (noFuel : exhausted ≤ image.size)
    (bad : malformed ≤ image.size) (short : image.size < 2 ^ 31)
    (code : Code image start (emit trial banks start refused exhausted malformed))
    (point : At image before base start) (controls : Controls before)
    (input : Entry (source trial machine answer) size term map bank.scratch agenda trail roots fit graph before (native trial) .first) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after steps work header marks, (X86FuelPrefix.fetches steps).run before = .ok () after ∧
      X86StateFrame.Frame clobbers ((work ∪ header) ∪ marks) before after ∧
      Writes term map bank.scratch.guard.solver agenda trail work ∧ Covered bank.scratch.region header ∧
      MaskWrites banks (banksUsed (native trial)) marks ∧
      lookup after 12 = some 0 ∧ lookup after 13 = some 1 ∧
      lookup after 0 = some (booleanWord (evaluateInferred trial.seed).isSome) ∧
      lookup after 14 = some values.unspent ∧
      if SymbolicFiringCode.accepts trial answer then
        Claims banks (source trial machine answer).ids after (banksUsed (native trial)) (SymbolicFiringCode.seen trial answer) ∧
        Loaded values after ∧ Nonempty (At image after base (finishAt trial start))
      else Nonempty (At image after base refused) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  have loadStart : inputAt trial start ≤ image.size := (Nat.le_add_right _ 38).trans extent
  have codeHere := placed_of_emitted trial banks image start refused exhausted malformed extent noFuel bad short code
  obtain ⟨middle, steps, work, header, marks, observed, framed, changed, localWrites, masks, _, zero, one, bit, branch⟩ :=
    NativeFiringObservation.fetched other extra vector trial machine answer principal symbols banks size decoded space
      bankFrame bankApart room plans codeHere.tape point controls input
  have inputs := saved.kept framed (fun i outside =>
    (NativePublicationState.input_protected bank bankSpace bankMasks i outside).preserved changed localWrites masks)
  have stableStack := (framed.lookup 4 (by decide)).trans stack
  have localControls := controls.transport framed NativeObserverStep.clobbers_data
  by_cases yes : SymbolicFiringCode.accepts trial answer = true
  · rw [if_pos yes] at branch
    obtain ⟨retained, ⟨next⟩⟩ := branch
    obtain ⟨after, reloaded, loadFrame, valuesHere, endpoint⟩ := NativePublicationInputs.fetched other extra vector bank
      next localControls stableStack values inputs extent codeHere.load
    have whole : X86StateFrame.Frame clobbers ((work ∪ header) ∪ marks) before after := by
      simpa only [Finset.union_empty] using framed.trans loadFrame
    refine ⟨after, steps + 6, work, header, marks, X86FuelPrefix.fetches_then steps 6 before middle after observed reloaded,
      whole, changed, localWrites, masks, (loadFrame.lookup 12 (by decide)).trans zero,
      (loadFrame.lookup 13 (by decide)).trans one, (loadFrame.lookup 0 (by decide)).trans bit, valuesHere.fuel, ?_⟩
    rw [if_pos yes]
    exact ⟨claim_kept retained loadFrame, valuesHere, endpoint⟩
  · rw [if_neg yes] at branch
    obtain ⟨refusal⟩ := branch
    obtain ⟨after, restored, loadFrame, fuel, endpoint⟩ := NativePublicationInputs.fetched_decline other extra vector bank
      refusal localControls stableStack values.unspent inputs.unspent loadStart denied short codeHere.decline
    have whole : X86StateFrame.Frame clobbers ((work ∪ header) ∪ marks) before after := by
      simpa only [Finset.union_empty] using framed.trans loadFrame
    exact ⟨after, steps + 3, work, header, marks, X86FuelPrefix.fetches_then steps 3 before middle after observed restored,
      whole, changed, localWrites, masks, (loadFrame.lookup 12 (by decide)).trans zero,
      (loadFrame.lookup 13 (by decide)).trans one, (loadFrame.lookup 0 (by decide)).trans bit, fuel, by rwa [if_neg yes]⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeObservationHandoff

end
