module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeScheduledFiring
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Knowledge

/-!
# The native write phase of the shared snapshot scheduler

The scheduler chooses a batch on its entry snapshot. Its
choice is not inferred by independently testing each
member: that would be unsound for joint knowledge. Once
the schedule chooses, the same emitted code implements
the funded transition for all disciplines.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeScheduledExecution

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Cell Controls)
open NativePreparation (AddressMap Represents)
open NativeWorldPublication (Snapshot Catalog ReadsWorld)
open NativeScheduledPublication (Prepared planNext planned_exact)
open NativeScheduledFiring (Memory Placed Result BeforeCommit emit writes clobbers)
open NativeAgendaRecords (Records)
open NativeAgendaRecords renaming Layout → EquationLayout
open NativeFiringGate (decideFiring)
open Derivation.SymbolicFiring (LiveWorld Rules)
open Derivation.SymbolicSchedules (Accepted Discipline Moves SourceEnabled)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}} {rules : Rules σ} {world : LiveWorld σ} {policy : Discipline rules}
variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
variable {keys cap : ℕ} {oldBase newBase pointer : Word} {displacement : BitVec 32}
variable {layout : EquationLayout cap} {image : NativeImage.View} {base : BitVec 48}

theorem fetched_planned (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {start refuse exhausted : ℕ} {state : Native}
    (slots : σ.vars ≃ ℕ) (width : ℕ)
    (valueCodes eqCodes : PackedOccurrences.Codes (Term σ)) (classify : Term σ → Fin keys)
    (short : 8 * (3 * (cap + 1)) ≤ 2 ^ 31) {before : Snapshot} {catalog : Catalog}
    (choice : Accepted policy world) (plan : Prepared)
    (planned : planNext slots policy width world valueCodes eqCodes classify before catalog = .ready choice plan)
    (packed : StorePublication.encode valueCodes classify (SymbolicExecution.storeOf world) = some before.data)
    (prior : before.equations.read eqCodes = some world.state.knowledge)
    (fits : plan.target.equations.storage.size ≤ cap)
    (old : AddressMap oldBase) (next : AddressMap newBase) (cell : Cell pointer displacement)
    (memory : Memory layout short before plan old next cell image base)
    (code : Placed layout short before plan old next cell image start refuse exhausted)
    (point : At image state base start) (controls : Controls state)
    (oldArray : lookup state 3 = some oldBase) (newArray : lookup state 2 = some newBase)
    (rootBase : lookup state 7 = some pointer) (token : lookup state 8 = some plan.handle)
    (view : Represents old state before.data) (visible : ReadsWorld catalog state cell.address before)
    (records : Records layout before.equations.storage state)
    (balance : Word) (bit : lookup state 0 = some 1) (zero : lookup state 12 = some 0) (one : lookup state 13 = some 1)
    (fund : lookup state 14 = some balance) :
    let decision := decideFiring true balance
    letI : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after steps,
      (X86FuelPrefix.fetches steps).run state = .ok () after ∧
      X86StateFrame.Frame clobbers (writes layout short before plan old next cell decision) state after ∧
      lookup after 14 = some (decision.allowance balance) ∧
      Result choice valueCodes eqCodes classify layout before plan catalog old next cell image base
        (start + (emit layout short before plan old next cell start refuse exhausted).length) refuse exhausted after decision ∧
      BeforeCommit layout before plan catalog cell state after steps decision ∧
      Moves slots policy width world choice.publish := by
  have exactPlan := planned_exact slots policy width world valueCodes eqCodes classify before catalog
  rw [planned] at exactPlan
  obtain ⟨after, steps, ran, frame, allowance, outcome, prefixWitness⟩ :=
    NativeScheduledFiring.fetched other extra vector choice valueCodes eqCodes classify short exactPlan.2 packed prior
      fits old next cell memory code point controls oldArray newArray rootBase token view visible records balance bit zero one fund
  exact ⟨after, steps, ran, frame, allowance, outcome, prefixWitness, exactPlan.1⟩

/-- Even in this case the native path really fetches its
    exit branch. It does not construct a target snapshot.
    Quiescence here is relative to the declared width. -/
theorem fetched_no_batch (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {start refuse exhausted : ℕ} {state : Native}
    (slots : σ.vars ≃ ℕ) (width : ℕ)
    (valueCodes eqCodes : PackedOccurrences.Codes (Term σ)) (classify : Term σ → Fin keys)
    (before : Snapshot) (catalog : Catalog)
    (chosen : planNext slots policy width world valueCodes eqCodes classify before catalog = .noBatch)
    (cell : Cell pointer displacement)
    (code : NativeFiringGate.Placed image start refuse exhausted) (point : At image state base start)
    (old : AddressMap oldBase) (view : Represents old state before.data) (visible : ReadsWorld catalog state cell.address before)
    (records : Records layout before.equations.storage state)
    (balance : Word) (bit : lookup state 0 = some 0) (zero : lookup state 12 = some 0) (one : lookup state 13 = some 1)
    (fund : lookup state 14 = some balance) :
    letI : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 2).run state = .ok () after ∧
      X86StateFrame.Frame NativeFiringGate.clobbers ∅ state after ∧ lookup after 14 = some balance ∧
      ReadsWorld catalog after cell.address before ∧ Represents old after before.data ∧
      Records layout before.equations.storage after ∧ Nonempty (At image after base refuse) ∧
      ¬ SourceEnabled policy width world := by
  have source := planned_exact slots policy width world valueCodes eqCodes classify before catalog
  rw [chosen] at source
  obtain ⟨after, ran, frame, allowance, endpoint⟩ :=
    NativeFiringGate.fetched other extra vector code point false balance bit zero one fund
  obtain ⟨handle, oldRoot, names⟩ := visible
  exact ⟨after, ran, frame, allowance, ⟨handle, oldRoot.preserved frame (by simp), names⟩,
    fun i v found => (view i v found).preserved frame (by simp),
    NativeAgendaFloor.saved records frame (NativeAgendaFloor.Keeps.empty _ _), endpoint, source⟩

/-- Failure to prepare a native layout cannot be reported
    as quiescence: the selected source step still exists. -/
theorem fetched_no_space (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {start exhausted : ℕ} {state : Native}
    (slots : σ.vars ≃ ℕ) (width : ℕ)
    (valueCodes eqCodes : PackedOccurrences.Codes (Term σ)) (classify : Term σ → Fin keys)
    (before : Snapshot) (catalog : Catalog) (choice : Accepted policy world)
    (chosen : planNext slots policy width world valueCodes eqCodes classify before catalog = .noSpace choice)
    (cell : Cell pointer displacement) (code : X86PlacedScalar.Jump image start exhausted)
    (point : At image state base start)
    (old : AddressMap oldBase) (view : Represents old state before.data) (visible : ReadsWorld catalog state cell.address before)
    (records : Records layout before.equations.storage state)
    (balance : Word) (fund : lookup state 14 = some balance) :
    letI : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 1).run state = .ok () after ∧
      X86StateFrame.Frame {.rip} ∅ state after ∧ lookup after 14 = some balance ∧
      ReadsWorld catalog after cell.address before ∧ Represents old after before.data ∧
      Records layout before.equations.storage after ∧ Nonempty (At image after base exhausted) ∧
      Moves slots policy width world choice.publish := by
  have source := planned_exact slots policy width world valueCodes eqCodes classify before catalog
  rw [chosen] at source
  obtain ⟨after, ran, changes, endpoint⟩ :=
    X86PlacedScalar.jump (X86PlacedFrameAddress.nativeBase other) extra vector point code
  have frame := X86StateFrame.registerOnly changes
  obtain ⟨handle, previous, names⟩ := visible
  exact ⟨after, ran, frame, (frame.lookup 14 (by decide)).trans fund, ⟨handle, previous.preserved frame (by simp), names⟩,
    fun i v found => (view i v found).preserved frame (by simp),
    NativeAgendaFloor.saved records frame (NativeAgendaFloor.Keeps.empty _ _), endpoint, source.1⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeScheduledExecution
