module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePremiseProgram
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeResolvedWorld

@[expose] public section

/-!
# The selected firing's complete byte layout

The premise program ends at the resolver entry. A refused
use of an occurrence goes to the same allowance-restoring
continuation as inconsistent equations or a failed guard.
The publication block is reachable only from the solver
and observation success path.
-/

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeFiringImage

open Mettapedia.Logic.LP
open X86PlacedScalar (Code)
open NativePremiseProgram (Instruction Script)
open NativeResolvedWorldCode (conflictAt)
open NativeFiringObservation (bankCount)
open NativeObserverInstruction (Banks)
open NativePublicationInputs (wiring)
open NativePreparation (AddressMap)
open NativeArrayUpdate (Root)
open Derivation.SymbolicFiring (Attempt Rules LiveWorld)
open SymbolicExecution (storeOf)

universe u p
variable {σ : LPSignature.{u,u,p,u}} {rules : Rules σ} {world : LiveWorld σ}
variable {capacity : ℕ} {oldBase newBase : Word}

structure Program (trial : Attempt rules world) (capacity : ℕ) where
  premiseProgram : Script σ capacity
  operations : premiseProgram.instructions.map Instruction.source = FiringPremiseTape.compile trial

def Program.emit {trial : Attempt rules world} (program : Program trial capacity)
    (banks : Banks (bankCount trial) (storeOf world).occurrences.length)
    (old : AddressMap oldBase) (next : AddressMap newBase) (root : Root wiring)
    (plan : List PrivateArrayPlan.Write) (start refused exhausted malformed : ℕ) : List ℕ :=
  let body := program.premiseProgram.endAt start
  program.premiseProgram.emit start (conflictAt trial body) malformed ++
    NativeResolvedWorldCode.emit trial banks old next root plan body refused exhausted malformed

theorem Program.emit_end {trial : Attempt rules world} (program : Program trial capacity)
    (banks : Banks (bankCount trial) (storeOf world).occurrences.length)
    (old : AddressMap oldBase) (next : AddressMap newBase) (root : Root wiring)
    (plan : List PrivateArrayPlan.Write) (start refused exhausted malformed : ℕ) :
    start + (program.emit banks old next root plan start refused exhausted malformed).length =
      program.premiseProgram.endAt start +
        (NativeResolvedWorldCode.emit trial banks old next root plan (program.premiseProgram.endAt start) refused exhausted malformed).length := by
  simp only [Program.emit, List.length_append, ← Nat.add_assoc, Script.emit_end]

structure Program.Placed {trial : Attempt rules world} (program : Program trial capacity)
    (banks : Banks (bankCount trial) (storeOf world).occurrences.length)
    (old : AddressMap oldBase) (next : AddressMap newBase) (root : Root wiring) (plan : List PrivateArrayPlan.Write)
    (image : NativeImage.View) (start refused exhausted malformed : ℕ) : Prop where
  premises : program.premiseProgram.Placed image start (conflictAt trial (program.premiseProgram.endAt start)) malformed
  firing : Code image (program.premiseProgram.endAt start)
    (NativeResolvedWorldCode.emit trial banks old next root plan (program.premiseProgram.endAt start) refused exhausted malformed)
  sharedRefusal : Code image (conflictAt trial (program.premiseProgram.endAt start))
    (NativePublicationInputs.decline (conflictAt trial (program.premiseProgram.endAt start)) refused)

theorem Program.placed_of_emitted {trial : Attempt rules world} (program : Program trial capacity)
    (banks : Banks (bankCount trial) (storeOf world).occurrences.length)
    (old : AddressMap oldBase) (next : AddressMap newBase) (root : Root wiring) (plan : List PrivateArrayPlan.Write)
    (image : NativeImage.View) (start refused exhausted malformed : ℕ)
    (extent : start + (program.emit banks old next root plan start refused exhausted malformed).length ≤ image.size)
    (noFuel : exhausted ≤ image.size) (bad : malformed ≤ image.size) (short : image.size < 2 ^ 31)
    (code : Code image start (program.emit banks old next root plan start refused exhausted malformed)) :
    program.Placed banks old next root plan image start refused exhausted malformed := by
  let body := program.premiseProgram.endAt start
  rw [program.emit_end] at extent
  obtain ⟨prefixBytes, bodyBytes⟩ := NativeWords.code_append (show Code image start
    (program.premiseProgram.emit start (conflictAt trial body) malformed ++
      NativeResolvedWorldCode.emit trial banks old next root plan body refused exhausted malformed) from code)
  rw [Script.emit_end] at bodyBytes
  have solved := NativeResolvedWorldCode.placed_of_emitted trial banks old next root plan image body refused exhausted malformed
    extent noFuel bad short bodyBytes
  have bodyFits : body ≤ image.size := (Nat.le_add_right _ _).trans extent
  exact ⟨program.premiseProgram.placed_of_emitted image start _ malformed bodyFits solved.solve.branch.2.1 bad short prefixBytes,
    bodyBytes, solved.decline⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeFiringImage

end
