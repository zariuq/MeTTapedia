module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeObservedWorld
public import Mettapedia.Machines.TIsa.StoreInstructions.FiringResolutionInput

@[expose] public section

/-!
# One layout for resolution, observation and publication

A solver conflict jumps to the same allowance-restoring
exit as a failed observation. Only a solved instance
enters the observation tape. The two branches use one
copy of the decline code in the assembled image.
-/

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeResolvedWorldCode

open Mettapedia.Logic.LP
open X86PlacedScalar (Code)
open NativeObserverInstruction (Banks)
open NativeObservationEntry (observerAt)
open NativePreparation (AddressMap)
open NativePublicationInputs (wiring)
open NativeArrayUpdate (Root)
open NativeFiringObservation (bankCount)
open NativeObservationHandoff (refusalAt finishAt)
open Derivation.SymbolicFiring (Attempt LiveWorld Rules)
open SymbolicExecution (storeOf)

universe u p
variable {σ : LPSignature.{u,u,p,u}} {rules : Rules σ} {world : LiveWorld σ} {oldBase newBase : Word}

def conflictAt (trial : Attempt rules world) (start : ℕ) : ℕ := refusalAt trial (observerAt start)

def emit (trial : Attempt rules world) (banks : Banks (bankCount trial) (storeOf world).occurrences.length)
    (old : AddressMap oldBase) (next : AddressMap newBase) (root : Root wiring)
    (plan : List PrivateArrayPlan.Write) (start refused exhausted malformed : ℕ) : List ℕ :=
  NativeObservationEntry.emit start (conflictAt trial start) exhausted malformed ++
    NativeObservedWorld.emit trial banks old next root plan (observerAt start) refused exhausted malformed

theorem emit_end (trial : Attempt rules world) (banks : Banks (bankCount trial) (storeOf world).occurrences.length)
    (old : AddressMap oldBase) (next : AddressMap newBase) (root : Root wiring) (plan : List PrivateArrayPlan.Write)
    (start refused exhausted malformed : ℕ) :
    start + (emit trial banks old next root plan start refused exhausted malformed).length =
      finishAt trial (observerAt start) + (NativeFundedPublication.emit wiring old next root plan
        (finishAt trial (observerAt start)) refused exhausted).length := by
  simp only [emit, List.length_append, ← Nat.add_assoc, NativeObservationEntry.emit_end, NativeObservedWorld.emit_end]

structure Placed (trial : Attempt rules world) (banks : Banks (bankCount trial) (storeOf world).occurrences.length)
    (old : AddressMap oldBase) (next : AddressMap newBase) (root : Root wiring) (plan : List PrivateArrayPlan.Write)
    (image : NativeImage.View) (start refused exhausted malformed : ℕ) : Prop where
  solve : NativeObservationEntry.Placed image start (conflictAt trial start) exhausted malformed
  observe : Code image (observerAt start)
    (NativeObservedWorld.emit trial banks old next root plan (observerAt start) refused exhausted malformed)
  decline : Code image (conflictAt trial start) (NativePublicationInputs.decline (conflictAt trial start) refused)

theorem placed_of_emitted (trial : Attempt rules world) (banks : Banks (bankCount trial) (storeOf world).occurrences.length)
    (old : AddressMap oldBase) (next : AddressMap newBase) (root : Root wiring) (plan : List PrivateArrayPlan.Write)
    (image : NativeImage.View) (start refused exhausted malformed : ℕ)
    (extent : start + (emit trial banks old next root plan start refused exhausted malformed).length ≤ image.size)
    (noFuel : exhausted ≤ image.size) (bad : malformed ≤ image.size) (short : image.size < 2 ^ 31)
    (code : Code image start (emit trial banks old next root plan start refused exhausted malformed)) :
    Placed trial banks old next root plan image start refused exhausted malformed := by
  rw [emit_end] at extent
  obtain ⟨solve, rest⟩ := NativeWords.code_append (show Code image start
    (NativeObservationEntry.emit start (conflictAt trial start) exhausted malformed ++
      NativeObservedWorld.emit trial banks old next root plan (observerAt start) refused exhausted malformed) from code)
  rw [NativeObservationEntry.emit_end] at rest
  obtain ⟨observe, _⟩ := NativeWords.code_append (show Code image (observerAt start)
    (NativeObservationHandoff.emit trial banks (observerAt start) refused exhausted malformed ++
      NativeFundedPublication.emit wiring old next root plan (finishAt trial (observerAt start)) refused exhausted) from rest)
  have observationFits : finishAt trial (observerAt start) ≤ image.size := (Nat.le_add_right _ _).trans extent
  have solveFits : observerAt start ≤ conflictAt trial start :=
    NativeObserverCode.start_le_end (FiringObserverProgram.native trial) .first (observerAt start)
  have declineFits : conflictAt trial start ≤ finishAt trial (observerAt start) := by
    exact (Nat.le_add_right _ 15).trans (Nat.le_add_right _ 38)
  have declineTarget := declineFits.trans observationFits
  refine ⟨NativeObservationEntry.placed_of_emitted image start (conflictAt trial start) exhausted malformed
    (solveFits.trans declineTarget) declineTarget noFuel bad short solve, rest, ?_⟩
  exact (NativeObservationHandoff.placed_of_emitted trial banks image (observerAt start) refused exhausted malformed
    observationFits noFuel bad short observe).decline

end Mettapedia.Machines.TIsa.StoreInstructions.NativeResolvedWorldCode

end
