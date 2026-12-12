module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeWorldPublication
public import Mettapedia.Machines.TIsa.StoreInstructions.PackedSnapshotAppend
public import Mettapedia.Machines.TIsa.Derivation.SymbolicSchedules

/-!
# One native publication of a scheduled snapshot batch

The choice of discipline determines which batch is
eligible. The physical transition takes the chosen
identities and appends the opened outputs and the
original equations together. No intermediate member
is published as a separate snapshot.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeScheduledPublication

open Mettapedia.Logic.LP
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open _root_.X86Registers X86RegisterRefinement X86Execution
open X86PlacedInstruction (At)
open X86PlacedScalar (Code)
open X86PlacedMemory (Controls CodeApart footprint)
open NativeWords (Wiring written)
open NativePreparation (Native AddressMap Represents Geometry skeleton)
open NativeArrayUpdate (Root)
open NativeWorldPublication (Snapshot Catalog ReadsWorld KeepsRecords stage)
open Derivation.SymbolicFiring (Rules LiveWorld act)
open Derivation.SymbolicSchedules (Accepted Discipline)
open RuleSyntax.JointFirings (Bag)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}} {rules : Rules σ} {world : LiveWorld σ} {policy : Discipline rules}
variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
variable {keys oldCap newCap : ℕ} {oldBase newBase : Word}
variable {oldEq : NativeAgendaRecords.Layout oldCap} {newEq : NativeAgendaRecords.Layout newCap}

abbrev batch (choice : Accepted policy world) := choice.resolved.reservation.selection.batch
def takes (choice : Accepted policy world) : List ℕ := (batch choice).selection.taken
def makes (choice : Accepted policy world) : List (Term σ) := (batch choice).produce (act σ)
def localInformation (choice : Accepted policy world) : List (List (Term σ × Term σ)) :=
  (batch choice).members.map fun member => member.own (act σ) world.state

theorem store_exact (choice : Accepted policy world) :
    SymbolicExecution.storeOf choice.publish =
      ((SymbolicExecution.storeOf world).takeAll (takes choice)).makeAll (makes choice) := by
  let group := batch choice
  have admission := Derivation.SymbolicSchedules.Allows.reading policy choice.resolved.reservation.selection choice.allowed
  have valid : group.Fits (act σ) world.state := by
    cases kind : policy.reading <;> rw [kind] at admission <;> exact admission.1
  have counts : group.selection.made.length = (makes choice).length := by
    change (group.members.flatMap fun m => m.selection.made).length =
      (group.members.flatMap fun m => (m.firing.opened (act σ)).produce).length
    simp only [List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro member present
    change member.selection.made.length = (member.rule.body.produce.map _).length
    rw [List.length_map, (valid.2.2.2 member present).2.2.1]
  apply SymbolicPublication.storeOf_commitDelta world group.selection (group.result (act σ) world.state)
    (makes choice) rfl choice.resolved.reservation.allocation counts
  rw [Bag.result]
  have labels : (fun o => (act σ).act ((RuleSyntax.OneFrame.ext (FirstOrder.action σ)).weaken group.ext)
      (world.state.label o)) = world.state.label := by
    funext o
    exact Subst.applyTerm_id _
  rw [labels]
  rfl

theorem knowledge_exact (choice : Accepted policy world) :
    choice.publish.state.knowledge = world.state.knowledge ++ (localInformation choice).flatten := by
  change (act σ).applyStore (Subst.id σ) world.state.knowledge ++
    (batch choice).members.flatMap (fun member => member.own (act σ) world.state) = _
  rw [show Subst.id σ = (act σ).id PUnit.unit from rfl, Interface.Frames.applyStore_id]
  rfl

structure Prepared where
  target : Snapshot
  moves : List PrivateArrayPlan.Write
  catalog : Catalog
  handle : Word

def prepare (choice : Accepted policy world) (codes eqCodes : PackedOccurrences.Codes (Term σ))
    (classify : Term σ → Fin keys) (before : Snapshot) (catalog : Catalog) : Option Prepared := do
  let (data, moves) ← PrivateArrayBatch.assemble codes classify before.data (takes choice) (makes choice)
  let equations ← PackedSnapshotAppend.append eqCodes before.equations (localInformation choice).flatten
  let target := ⟨data, equations⟩
  let (next, handle) ← stage catalog target
  some ⟨target, moves, next, handle⟩

theorem prepared (choice : Accepted policy world) (codes eqCodes : PackedOccurrences.Codes (Term σ))
    (classify : Term σ → Fin keys) (before : Snapshot) (catalog : Catalog)
    {plan : Prepared} (compiled : prepare choice codes eqCodes classify before catalog = some plan) :
    PrivateArrayBatch.assemble codes classify before.data (takes choice) (makes choice) = some (plan.target.data, plan.moves) ∧
      PackedSnapshotAppend.append eqCodes before.equations (localInformation choice).flatten = some plan.target.equations ∧
      stage catalog plan.target = some (plan.catalog, plan.handle) := by
  obtain ⟨⟨data, moves⟩, assembled, following⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨eqs, appended, ready⟩ := Option.bind_eq_some_iff.mp following
  obtain ⟨⟨next, handle⟩, staged, output⟩ := Option.bind_eq_some_iff.mp ready
  obtain rfl := (Option.some.inj output).symm
  exact ⟨assembled, appended, staged⟩

inductive Planned (policy : Discipline rules) (world : LiveWorld σ)
  | noBatch
  | noSpace (choice : Accepted policy world)
  | ready (choice : Accepted policy world) (plan : Prepared)

/-- The chosen schedule remains the source of the decision.
A bounded search refusal and a capacity refusal are distinct. -/
def planNext (slots : σ.vars ≃ ℕ) (policy : Discipline rules) (width : ℕ) (world : LiveWorld σ)
    (codes eqCodes : PackedOccurrences.Codes (Term σ)) (classify : Term σ → Fin keys) (before : Snapshot) (catalog : Catalog) :
    Planned policy world :=
  match Derivation.SnapshotMachine.search (Derivation.SymbolicSchedules.schedule slots policy width) world with
  | none => .noBatch
  | some choice => match prepare choice codes eqCodes classify before catalog with
    | none => .noSpace choice
    | some packed => .ready choice packed

theorem planned_exact (slots : σ.vars ≃ ℕ) (policy : Discipline rules) (width : ℕ)
    (world : LiveWorld σ) (codes eqCodes : PackedOccurrences.Codes (Term σ)) (classify : Term σ → Fin keys)
    (before : Snapshot) (catalog : Catalog) :
    match planNext slots policy width world codes eqCodes classify before catalog with
    | .noBatch => ¬ Derivation.SymbolicSchedules.SourceEnabled policy width world
    | .noSpace choice => Derivation.SymbolicSchedules.Moves slots policy width world choice.publish ∧
        prepare choice codes eqCodes classify before catalog = none
    | .ready choice packed => Derivation.SymbolicSchedules.Moves slots policy width world choice.publish ∧
        prepare choice codes eqCodes classify before catalog = some packed := by
  unfold planNext
  cases found : Derivation.SnapshotMachine.search (Derivation.SymbolicSchedules.schedule slots policy width) world with
  | none =>
    intro enabled
    have someResult := (Derivation.SymbolicSchedules.search_found_iff slots policy width world).mpr enabled
    rw [found] at someResult
    cases someResult
  | some choice =>
    have move := (Derivation.SymbolicSchedules.search_sound slots policy width found).2
    cases preparedResult : prepare choice codes eqCodes classify before catalog <;>
      simpa only [preparedResult] using And.intro move preparedResult

theorem fetched (choice : Accepted policy world)
    (valueCodes equationCodes : PackedOccurrences.Codes (Term σ)) (classify : Term σ → Fin keys)
    {before target : Snapshot} {plan : List PrivateArrayPlan.Write}
    (packed : StorePublication.encode valueCodes classify (SymbolicExecution.storeOf world) = some before.data)
    (assembled : PrivateArrayBatch.assemble valueCodes classify before.data (takes choice) (makes choice) = some (target.data, plan))
    (prior : before.equations.read equationCodes = some world.state.knowledge)
    (knowledge : PackedSnapshotAppend.append equationCodes before.equations (localInformation choice).flatten = some target.equations)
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
      StorePublication.encode valueCodes classify (SymbolicExecution.storeOf choice.publish) = some target.data ∧
      target.equations.read equationCodes = some choice.publish.state.knowledge ∧
      Nonempty (At image after base (start + (NativeBatchPublication.emit w old next root plan).length)) := by
  obtain ⟨prepared, after, privateRun, oldWorld, readyOld, ran, published, physical, readyNew, encoded, endpoint⟩ :=
    NativeWorldPublication.fetched_delta (SymbolicExecution.storeOf world) (takes choice) (makes choice) valueCodes classify
      packed assembled installed other vector w old next root point controls readBase writeBase rootBase rootValue view visible
      oldReady newReady geometry oldKept newKept rootApart safe extent code
  have exactStore := (store_exact choice).symm ▸ encoded
  have exactKnowledge := (PackedSnapshotAppend.compiled equationCodes before.equations _ prior knowledge).2.2
  rw [← knowledge_exact choice] at exactKnowledge
  exact ⟨prepared, after, privateRun, oldWorld, readyOld, ran, published, physical, readyNew, exactStore, exactKnowledge, endpoint⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeScheduledPublication
