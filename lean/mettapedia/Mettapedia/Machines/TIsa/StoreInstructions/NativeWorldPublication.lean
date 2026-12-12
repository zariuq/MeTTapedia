module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeBatchPublication
public import Mettapedia.Machines.TIsa.StoreInstructions.PackedSymbolicKnowledge
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeAgendaRecords

/-!
# Publish occurrences, index, and residual knowledge together

The root selects a complete world. Array preparation uses
the occurrence/index projection of its catalog. The selected
knowledge is a held equation tape, not the scratch agenda
where the solver tried instances of those equations.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeWorldPublication

open Mettapedia.Logic.LP
open _root_.X86Registers X86RegisterRefinement X86Execution
open X86PlacedInstruction (At)
open X86PlacedScalar (Code)
open X86PlacedMemory (Controls CodeApart Reads footprint)
open NativeWords (Wiring touched written)
open NativePreparation (Native AddressMap Represents Geometry skeleton)
open NativeArrayUpdate (Root)
open PackedSymbolicKnowledge (Tape)
open Derivation (Store)
local instance : MemoryPrimitives := X86Memory.ordinary

structure Snapshot where
  data : StorePublication.Snapshot
  equations : Tape

abbrev Catalog := Array Snapshot

def stage (catalog : Catalog) (world : Snapshot) : Option (Catalog × Word) :=
  if catalog.size < 2 ^ 64 then some (catalog.push world, BitVec.ofNat 64 catalog.size) else none

theorem project_stage {catalog next : Catalog} {world : Snapshot} {handle : Word}
    (added : stage catalog world = some (next, handle)) :
    StorePublication.stage (catalog.map Snapshot.data) world.data = some (next.map Snapshot.data, handle) := by
  unfold stage at added
  split at added
  next space =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj added)
    simp only [StorePublication.stage, Array.size_map, if_pos space, Array.map_push]
  next => cases added

theorem staged {catalog next : Catalog} {world : Snapshot} {handle : Word}
    (added : stage catalog world = some (next, handle)) :
    next[handle.toNat]? = some world ∧ ∀ older < catalog.size, next[older]? = catalog[older]? := by
  unfold stage at added
  split at added
  next space =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj added)
    refine ⟨by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt space, Array.getElem?_push_size], ?_⟩
    intro older inside
    rw [Array.getElem?_push, if_neg (Nat.ne_of_lt inside)]
  next => cases added

def ReadsWorld (catalog : Catalog) (state : Native) (root : BitVec 48) (world : Snapshot) : Prop :=
  ∃ handle, Reads state root handle ∧ catalog[handle.toNat]? = some world

theorem ReadsWorld.data {catalog : Catalog} {native : Native} {root : BitVec 48} {world : Snapshot}
    (held : ReadsWorld catalog native root world) :
    StorePublication.ReadsSnapshot (catalog.map Snapshot.data) native root world.data := by
  obtain ⟨handle, rootRead, selected⟩ := held
  exact ⟨handle, rootRead, by rw [Array.getElem?_map, selected, Option.map_some]⟩

variable {keys oldCap newCap : ℕ} {oldBase newBase : Word}
variable {oldEq : NativeAgendaRecords.Layout oldCap} {newEq : NativeAgendaRecords.Layout newCap}

def KeepsRecords {capacity : ℕ} (memory : NativeAgendaRecords.Layout capacity) (bytes : Finset ℕ) : Prop :=
  Disjoint (footprint (memory.header.cell 0).address) bytes ∧
    ∀ i : Fin capacity, ∀ j : Fin 3, Disjoint (footprint ((memory.record i).cell j).address) bytes

theorem KeepsRecords.preserved {capacity : ℕ} {memory : NativeAgendaRecords.Layout capacity} {bytes : Finset ℕ}
    {regs : Finset Register} {before after : Native} {eqs : PackedEquations.Arena}
    (kept : KeepsRecords memory bytes) (framed : X86StateFrame.Frame regs bytes before after)
    (available : NativeAgendaRecords.Ready memory eqs before) : NativeAgendaRecords.Ready memory eqs after :=
  ⟨available.fits, available.count.preserved framed kept.1, fun i j => (available.node i j).preserved framed (kept.2 _ j)⟩

/-- The physical publication applies a whole occurrence delta and
    selects the new equation tape by the very same root store. -/
theorem fetched_delta {V : Type*} (source : Store V) (taken : List ℕ) (made : List V)
    (valueCodes : PackedOccurrences.Codes V) (classify : V → Fin keys)
    {before target : Snapshot} {plan : List PrivateArrayPlan.Write}
    (packed : StorePublication.encode valueCodes classify source = some before.data)
    (assembled : PrivateArrayBatch.assemble valueCodes classify before.data taken made = some (target.data, plan))
    {catalog nextCatalog : Catalog} {handle : Word} (installed : stage catalog target = some (nextCatalog, handle))
    (other : OtherOpcodeHandlers) (vector : VectorOpcodeHandlers) (w : Wiring)
    (old : AddressMap oldBase) (next : AddressMap newBase) (root : Root w)
    {state : Native} {image : NativeImage.View} {base : BitVec 48} {start : ℕ}
    (point : At image state base start) (controls : Controls state)
    (readBase : lookup state w.readBase = some oldBase) (writeBase : lookup state w.writeBase.base = some newBase)
    (rootBase : lookup state root.encoding.base = some root.pointer) (rootValue : lookup state root.token = some handle)
    (view : Represents old state before.data) (visible : ReadsWorld catalog state root.cell.address before)
    (oldReady : NativeAgendaRecords.Ready oldEq before.equations.storage state)
    (newReady : NativeAgendaRecords.Ready newEq target.equations.storage state)
    (geometry : Geometry w image base old next plan)
    (oldKept : KeepsRecords oldEq (written (skeleton old next plan)))
    (newKept : KeepsRecords newEq (written (skeleton old next plan) ∪ footprint root.cell.address))
    (rootApart : Disjoint (footprint root.cell.address) (written (skeleton old next plan)))
    (safe : CodeApart image base (footprint root.cell.address))
    (extent : start + (NativeBatchPublication.emit w old next root plan).length ≤ image.size)
    (code : Code image start (NativeBatchPublication.emit w old next root plan)) :
    letI : OtherOpcodeHandlers := NativeWords.handlers other
    letI : VectorOpcodeHandlers := vector
    ∃ prepared after,
      (X86FuelPrefix.fetches (2 * plan.length)).run state = .ok () prepared ∧
      ReadsWorld nextCatalog prepared root.cell.address before ∧ NativeAgendaRecords.Ready oldEq before.equations.storage prepared ∧
      (X86FuelPrefix.fetches (2 * plan.length + 1)).run state = .ok () after ∧
      ReadsWorld nextCatalog after root.cell.address target ∧ Represents next after target.data ∧
      NativeAgendaRecords.Ready newEq target.equations.storage after ∧
      StorePublication.encode valueCodes classify ((source.takeAll taken).makeAll made) = some target.data ∧
      Nonempty (At image after base (start + (NativeBatchPublication.emit w old next root plan).length)) := by
  obtain ⟨prepared, after, privateRun, privateFrame, _, ran, encoded, _, rootPublished, physical, framed, endpoint⟩ :=
    NativeBatchPublication.fetched valueCodes classify packed taken made
      assembled (project_stage installed) other vector w old next root point controls readBase writeBase rootBase rootValue
      view visible.data geometry rootApart safe extent code
  obtain ⟨older, heldRoot, named⟩ := visible
  have priorWorld : ReadsWorld nextCatalog prepared root.cell.address before :=
    ⟨older, heldRoot.preserved privateFrame rootApart,
      ((staged installed).2 older.toNat (Array.getElem?_eq_some_iff.mp named).choose).trans named⟩
  exact ⟨prepared, after, privateRun, priorWorld, oldKept.preserved privateFrame oldReady, ran,
    ⟨handle, rootPublished, (staged installed).1⟩, physical, newKept.preserved framed newReady, encoded, endpoint⟩

universe u p
variable {σ : LPSignature.{u,u,p,u}} {rules : Derivation.SymbolicFiring.Rules σ} {world : Derivation.SymbolicFiring.LiveWorld σ}

/-- One native root store selects both the new occurrence
layout and the already retained original equations. No
binding trial is used as authority for the new world. -/
theorem fetched (trial : Derivation.SymbolicFiring.Attempt rules world)
    (reserved : trial.seed.firing.selection.made = world.reserve 0 trial.seed.firing.selection.made.length)
    (valueCodes equationCodes : PackedOccurrences.Codes (Term σ)) (classify : Term σ → Fin keys) (latest : Word)
    {before target : Snapshot} {plan : List PrivateArrayPlan.Write}
    (packed : StorePublication.encode valueCodes classify (SymbolicExecution.storeOf world) = some before.data)
    (assembled : PrivateArrayBatch.assemble valueCodes classify before.data trial.seed.firing.selection.taken
        (SymbolicPrepared.body trial).produce = some (target.data, plan))
    (prior : before.equations.read equationCodes = some world.state.knowledge)
    (localEquations : PackedEquations.read equationCodes before.equations.storage latest =
      some (SymbolicFiringCode.beforeSolve trial).bindings.newer)
    (knowledge : target.equations = before.equations.extend latest)
    {catalog nextCatalog : Catalog} {handle : Word} (installed : stage catalog target = some (nextCatalog, handle))
    (other : OtherOpcodeHandlers) (vector : VectorOpcodeHandlers) (w : Wiring)
    (old : AddressMap oldBase) (next : AddressMap newBase) (root : Root w)
    {state : Native} {image : NativeImage.View} {base : BitVec 48} {start : ℕ}
    (point : At image state base start) (controls : Controls state)
    (readBase : lookup state w.readBase = some oldBase) (writeBase : lookup state w.writeBase.base = some newBase)
    (rootBase : lookup state root.encoding.base = some root.pointer) (rootValue : lookup state root.token = some handle)
    (view : Represents old state before.data) (visible : ReadsWorld catalog state root.cell.address before)
    (oldReady : NativeAgendaRecords.Ready oldEq before.equations.storage state)
    (newReady : NativeAgendaRecords.Ready newEq target.equations.storage state)
    (geometry : Geometry w image base old next plan)
    (oldKept : KeepsRecords oldEq (written (skeleton old next plan)))
    (newKept : KeepsRecords newEq (written (skeleton old next plan) ∪ footprint root.cell.address))
    (rootApart : Disjoint (footprint root.cell.address) (written (skeleton old next plan)))
    (safe : CodeApart image base (footprint root.cell.address))
    (extent : start + (NativeBatchPublication.emit w old next root plan).length ≤ image.size)
    (code : Code image start (NativeBatchPublication.emit w old next root plan)) :
    let successor := world.commit trial.seed.firing reserved
    letI : OtherOpcodeHandlers := NativeWords.handlers other
    letI : VectorOpcodeHandlers := vector
    ∃ prepared after,
      (X86FuelPrefix.fetches (2 * plan.length)).run state = .ok () prepared ∧
      ReadsWorld nextCatalog prepared root.cell.address before ∧ NativeAgendaRecords.Ready oldEq before.equations.storage prepared ∧
      (X86FuelPrefix.fetches (2 * plan.length + 1)).run state = .ok () after ∧
      ReadsWorld nextCatalog after root.cell.address target ∧ Represents next after target.data ∧
      NativeAgendaRecords.Ready newEq target.equations.storage after ∧
      StorePublication.encode valueCodes classify (SymbolicExecution.storeOf successor) = some target.data ∧
      target.equations.read equationCodes = some successor.state.knowledge ∧
      Nonempty (At image after base (start + (NativeBatchPublication.emit w old next root plan).length)) := by
  obtain ⟨prepared, after, privateRun, oldWorld, readyOld, ran, published, physical, readyNew, encoded, endpoint⟩ :=
    fetched_delta (SymbolicExecution.storeOf world) trial.seed.firing.selection.taken (SymbolicPrepared.body trial).produce
      valueCodes classify packed assembled installed other vector w old next root point controls readBase writeBase rootBase rootValue
      view visible oldReady newReady geometry oldKept newKept rootApart safe extent code
  have exactStore := (SymbolicPublication.storeOf_commit world trial.seed.firing trial.seed.shaped reserved).symm ▸ encoded
  have exactKnowledge := knowledge.symm ▸ PackedSymbolicKnowledge.selected_knowledge trial reserved equationCodes before.equations
    latest prior localEquations
  exact ⟨prepared, after, privateRun, oldWorld, readyOld, ran, published, physical, readyNew, exactStore, exactKnowledge, endpoint⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeWorldPublication
