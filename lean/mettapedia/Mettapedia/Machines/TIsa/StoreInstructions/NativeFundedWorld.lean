module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeWorldPublication
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeFundedPublication

/-!
# Funded publication of a symbolic world

The emitted gate receives the observation bit. A refused
or unfunded execution retains both projections of the old
world. A funded execution installs the exact source firing,
with its original residual equations and occurrence index
selected by the same physical root.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeFundedWorld

open Mettapedia.Logic.LP
open _root_.X86Registers X86RegisterRefinement X86Execution
open X86PlacedInstruction (At)
open X86PlacedScalar (Code)
open X86PlacedMemory (Controls CodeApart footprint)
open NativeWords (Wiring written)
open NativePreparation (Native AddressMap Represents Geometry skeleton)
open NativeArrayUpdate (Root)
open NativeFiringGate (Decision decideFiring)
open NativeFundedPublication (WiringFits emit clobbers writes)
open NativeWorldPublication (Snapshot Catalog ReadsWorld KeepsRecords)
open Derivation.SymbolicFiring (Attempt LiveWorld Rules Selection act Admitted evaluateInferred evaluateInferred_exact)
open SymbolicExecution (storeOf)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}} {rules : Rules σ} {world : LiveWorld σ}
variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

/-- The collection changes the observed claims of a firing,
not its taken atoms, produced terms, or information. -/
private theorem selected_projections (trial : Attempt rules world) (answer : Subst σ)
    (reserved : trial.seed.firing.selection.made = world.reserve 0 trial.seed.firing.selection.made.length)
    (fresh : let selected := SymbolicFiringCode.chosen trial answer
      selected.firing.selection.made = world.reserve 0 selected.firing.selection.made.length) :
    let selected := SymbolicFiringCode.chosen trial answer
    storeOf (world.commit selected.firing fresh) = storeOf (world.commit trial.seed.firing reserved) ∧
      (world.commit selected.firing fresh).state.knowledge = (world.commit trial.seed.firing reserved).state.knowledge := by
  have selected := SymbolicPublication.storeOf_commit world (SymbolicFiringCode.chosen trial answer).firing
    (SymbolicFiringCode.chosen trial answer).shaped fresh
  have seed := SymbolicPublication.storeOf_commit world trial.seed.firing trial.seed.shaped reserved
  exact ⟨selected.trans seed.symm, rfl⟩

variable {keys oldCap newCap : ℕ} {oldBase newBase : Word}
variable {oldEq : NativeAgendaRecords.Layout oldCap} {newEq : NativeAgendaRecords.Layout newCap}

def Result (trial : Attempt rules world) (valueCodes equationCodes : PackedOccurrences.Codes (Term σ))
    (classify : Term σ → Fin keys) (before target : Snapshot) (catalog nextCatalog : Catalog)
    (old : AddressMap oldBase) (next : AddressMap newBase)
    (oldEq : NativeAgendaRecords.Layout oldCap) (newEq : NativeAgendaRecords.Layout newCap)
    (image : NativeImage.View) (base : BitVec 48) (root : BitVec 48)
    (finished refused exhausted : ℕ) (after : Native) : Decision → Prop
  | .refused => ReadsWorld catalog after root before ∧ NativeAgendaRecords.Ready oldEq before.equations.storage after ∧
      Represents old after before.data ∧ Nonempty (At image after base refused)
  | .exhausted => ReadsWorld catalog after root before ∧ NativeAgendaRecords.Ready oldEq before.equations.storage after ∧
      Represents old after before.data ∧ Nonempty (At image after base exhausted)
  | .paid _ => ReadsWorld nextCatalog after root target ∧ NativeAgendaRecords.Ready newEq target.equations.storage after ∧
      Represents next after target.data ∧ Nonempty (At image after base finished) ∧
      ∃ (answer : Subst σ) (selected : Selection (program := rules.program) world.state)
        (fresh : selected.firing.selection.made = world.reserve 0 selected.firing.selection.made.length),
        evaluateInferred trial.seed = some (answer, selected) ∧ Admitted selected ∧
        StorePublication.encode valueCodes classify (storeOf (world.commit selected.firing fresh)) = some target.data ∧
        target.equations.read equationCodes = some (world.commit selected.firing fresh).state.knowledge

/-- Provided the preceding observers returned the source
decision, actual execution of the gated block either
leaves the world untouched or selects an admitted successor. -/
theorem fetched (trial : Attempt rules world)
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
    (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (w : Wiring) (old : AddressMap oldBase) (next : AddressMap newBase) (root : Root w) (registers : WiringFits w root)
    {state : Native} {image : NativeImage.View} {base : BitVec 48} {start refused exhausted : ℕ}
    (point : At image state base start) (controls : Controls state)
    (readBase : lookup state w.readBase = some oldBase) (writeBase : lookup state w.writeBase.base = some newBase)
    (rootBase : lookup state root.encoding.base = some root.pointer) (rootValue : lookup state root.token = some handle)
    (view : Represents old state before.data) (visible : ReadsWorld catalog state root.cell.address before)
    (oldReady : NativeAgendaRecords.Ready oldEq before.equations.storage state)
    (newReady : NativeAgendaRecords.Ready newEq target.equations.storage state)
    (geometry : Geometry w image base old next plan)
    (newKept : KeepsRecords newEq (written (skeleton old next plan) ∪ footprint root.cell.address))
    (rootApart : Disjoint (footprint root.cell.address) (written (skeleton old next plan)))
    (safe : CodeApart image base (footprint root.cell.address))
    (extent : start + (emit w old next root plan start refused exhausted).length ≤ image.size)
    (denied : refused ≤ image.size) (noFuel : exhausted ≤ image.size) (short : image.size < 2 ^ 31)
    (code : Code image start (emit w old next root plan start refused exhausted))
    (balance : Word) (bit : lookup state 0 = some (booleanWord (evaluateInferred trial.seed).isSome))
    (zero : lookup state 12 = some 0) (one : lookup state 13 = some 1) (fuel : lookup state 14 = some balance) :
    let decision := decideFiring (evaluateInferred trial.seed).isSome balance
    letI : OtherOpcodeHandlers := NativeFiringGate.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after steps, (X86FuelPrefix.fetches steps).run state = .ok () after ∧
      X86StateFrame.Frame (clobbers w) (writes w old next root plan decision) state after ∧
      lookup after 14 = some (decision.allowance balance) ∧
      Result trial valueCodes equationCodes classify before target catalog nextCatalog old next oldEq newEq image base
        root.cell.address (start + (emit w old next root plan start refused exhausted).length) refused exhausted after decision := by
  obtain ⟨after, steps, ran, framed, remaining, result⟩ := NativeFundedPublication.fetched valueCodes classify
    packed trial.seed.firing.selection.taken (SymbolicPrepared.body trial).produce assembled
    (NativeWorldPublication.project_stage staged) other extra vector w old next root registers point controls
    readBase writeBase rootBase rootValue view visible.data geometry rootApart safe extent denied noFuel short code
    _ balance bit zero one fuel
  have preserved {regs : Finset Register} (unchanged : X86StateFrame.Frame regs ∅ state after) :
      ReadsWorld catalog after root.cell.address before ∧ NativeAgendaRecords.Ready oldEq before.equations.storage after := by
    obtain ⟨prior, read, name⟩ := visible
    exact ⟨⟨prior, read.preserved unchanged (by simp), name⟩, ⟨oldReady.fits, oldReady.count.preserved unchanged (by simp),
      fun i j => (oldReady.node i j).preserved unchanged (by simp)⟩⟩
  dsimp only
  generalize slot : decideFiring (evaluateInferred trial.seed).isSome balance = decision at framed remaining result ⊢
  cases decision with
  | refused =>
    obtain ⟨_, physical, endpoint⟩ := result
    exact ⟨after, steps, ran, framed, remaining, (preserved framed).1, (preserved framed).2, physical, endpoint⟩
  | exhausted =>
    obtain ⟨_, physical, endpoint⟩ := result
    exact ⟨after, steps, ran, framed, remaining, (preserved framed).1, (preserved framed).2, physical, endpoint⟩
  | paid allowance =>
    obtain ⟨_, installed, physical, _, endpoint⟩ := result
    have chosen : ∃ answer, evaluateInferred trial.seed = some (answer, SymbolicFiringCode.chosen trial answer) := by
      rw [SymbolicFiringCode.source_decision] at slot ⊢
      cases unified : unifyTotal (Derivation.SymbolicFiring.problem trial.seed) with
      | none => simp [decideFiring, unified] at slot
      | some answer =>
        by_cases accepts : SymbolicFiringCode.accepts trial answer = true
        · exact ⟨answer, by simp [accepts]⟩
        · simp [decideFiring, unified, accepts] at slot
    obtain ⟨answer, found⟩ := chosen
    let selected := SymbolicFiringCode.chosen trial answer
    have fresh : selected.firing.selection.made = world.reserve 0 selected.firing.selection.made.length := reserved
    have semantic := (evaluateInferred_exact trial.seed answer selected).mp found
    have data := (NativeBatchPublication.source_firing world trial.seed.firing trial.seed.shaped reserved
      valueCodes classify packed assembled).1
    have eqs := knowledge.symm ▸ PackedSymbolicKnowledge.selected_knowledge trial reserved equationCodes before.equations
      latest prior localEquations
    obtain ⟨sameStore, sameKnowledge⟩ := selected_projections trial answer reserved fresh
    exact ⟨after, steps, ran, framed, remaining, ⟨handle, installed, (NativeWorldPublication.staged staged).1⟩,
      newKept.preserved framed newReady, physical, endpoint, answer, selected, fresh, found, semantic.2,
      sameStore.symm ▸ data, sameKnowledge.symm ▸ eqs⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeFundedWorld
