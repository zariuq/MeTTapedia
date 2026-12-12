module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeScheduledPublication
public import Mettapedia.Machines.TIsa.StoreInstructions.NativePreparedEquations
public import Mettapedia.Machines.TIsa.StoreInstructions.NativePublicationInputs

/-!
# Fund, prepare and publish the selected batch in one image

The allowance gate precedes both kinds of array writes.
The old and prospective equation tapes share their
unchanged prefix. The original world, including its
equation view, is still selected immediately before
the single publishing store.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeScheduledFiring

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedScalar (Code)
open X86PlacedMemory (Cell Controls CodeApart footprint)
open NativePreparation (AddressMap Represents Geometry skeleton)
open NativePublicationInputs (wiring root)
open NativeWorldPublication (Snapshot Catalog ReadsWorld)
open NativeScheduledPublication (Prepared)
open NativeAgendaRecords (Records)
open NativeAgendaRecords renaming Layout → EquationLayout
open NativeFiringGate (Decision decideFiring)
open Derivation.SymbolicFiring (LiveWorld Rules)
open Derivation.SymbolicSchedules (Accepted Discipline)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}} {rules : Rules σ} {world : LiveWorld σ} {policy : Discipline rules}
variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
variable {keys cap : ℕ} {oldBase newBase pointer : Word} {displacement : BitVec 32}

def prepareAt (start : ℕ) : ℕ := start + 21

def publishAt (layout : EquationLayout cap) (short : 8 * (3 * (cap + 1)) ≤ 2 ^ 31)
    (before target : Snapshot) (start : ℕ) : ℕ :=
  prepareAt start + (NativePreparedEquations.emit layout short before.equations.storage target.equations.storage).length

def emit (layout : EquationLayout cap) (short : 8 * (3 * (cap + 1)) ≤ 2 ^ 31)
    (before : Snapshot) (plan : Prepared) (old : AddressMap oldBase) (next : AddressMap newBase)
    (cell : Cell pointer displacement) (start refuse exhausted : ℕ) : List ℕ :=
  NativeFiringGate.emit start refuse exhausted ++
    (NativePreparedEquations.emit layout short before.equations.storage plan.target.equations.storage ++
      NativeBatchPublication.emit wiring old next (root pointer displacement cell) plan.moves)

structure Placed (layout : EquationLayout cap) (short : 8 * (3 * (cap + 1)) ≤ 2 ^ 31)
    (before : Snapshot) (plan : Prepared) (old : AddressMap oldBase) (next : AddressMap newBase)
    (cell : Cell pointer displacement) (image : NativeImage.View) (start refuse exhausted : ℕ) : Prop where
  gate : NativeFiringGate.Placed image start refuse exhausted
  equationFits : publishAt layout short before plan.target start ≤ image.size
  equations : Code image (prepareAt start) (NativePreparedEquations.emit layout short before.equations.storage plan.target.equations.storage)
  dataFits : publishAt layout short before plan.target start +
      (NativeBatchPublication.emit wiring old next (root pointer displacement cell) plan.moves).length ≤ image.size
  publish : Code image (publishAt layout short before plan.target start)
    (NativeBatchPublication.emit wiring old next (root pointer displacement cell) plan.moves)

theorem placed_of_emitted (layout : EquationLayout cap) (short : 8 * (3 * (cap + 1)) ≤ 2 ^ 31)
    (before : Snapshot) (plan : Prepared) (old : AddressMap oldBase) (next : AddressMap newBase)
    (cell : Cell pointer displacement) (image : NativeImage.View) (start refuse exhausted : ℕ)
    (extent : start + (emit layout short before plan old next cell start refuse exhausted).length ≤ image.size)
    (denied : refuse ≤ image.size) (lack : exhausted ≤ image.size) (near : image.size < 2 ^ 31)
    (code : Code image start (emit layout short before plan old next cell start refuse exhausted)) :
    Placed layout short before plan old next cell image start refuse exhausted := by
  obtain ⟨gate, payload⟩ := NativeWords.code_append (show Code image start (NativeFiringGate.emit start refuse exhausted ++ _) from code)
  rw [NativeFiringGate.emit_size] at payload
  obtain ⟨eqs, data⟩ := NativeWords.code_append payload
  simp only [emit, List.length_append, NativeFiringGate.emit_size, ← Nat.add_assoc] at extent
  have eqFits : publishAt layout short before plan.target start ≤ image.size := (Nat.le_add_right _ _).trans extent
  have gateFits : start + 21 ≤ image.size := (Nat.le_add_right _ _).trans eqFits
  exact ⟨NativeFiringGate.placed_of_emitted image start refuse exhausted gateFits denied lack near gate, eqFits, eqs, extent, data⟩

abbrev clobbers := (NativeFiringGate.clobbers ∪ NativeLiteralBlock.clobbers) ∪ NativeWords.touched wiring
theorem clobbers_data : clobbers ⊆ dataRegisters := by decide +kernel

def equationBytes (layout : EquationLayout cap) (short : 8 * (3 * (cap + 1)) ≤ 2 ^ 31)
    (before target : Snapshot) : Finset ℕ :=
  NativePreparedEquations.bytes layout short before.equations.storage target.equations.storage

def arrayBytes (old : AddressMap oldBase) (next : AddressMap newBase) (plan : Prepared) : Finset ℕ :=
  NativeWords.written (skeleton old next plan.moves)

def writes (layout : EquationLayout cap) (short : 8 * (3 * (cap + 1)) ≤ 2 ^ 31) (before : Snapshot)
    (plan : Prepared) (old : AddressMap oldBase) (next : AddressMap newBase) (cell : Cell pointer displacement) : Decision → Finset ℕ
  | .paid _ => equationBytes layout short before plan.target ∪ (arrayBytes old next plan ∪ footprint cell.address)
  | _ => ∅

structure Memory (layout : EquationLayout cap) (short : 8 * (3 * (cap + 1)) ≤ 2 ^ 31)
    (before : Snapshot) (plan : Prepared) (old : AddressMap oldBase) (next : AddressMap newBase)
    (cell : Cell pointer displacement) (image : NativeImage.View) (base : BitVec 48) : Prop where
  eqCode : CodeApart image base (equationBytes layout short before plan.target)
  oldData : ∀ field, Disjoint (footprint (old.addr field)) (equationBytes layout short before plan.target)
  rootEq : Disjoint (footprint cell.address) (equationBytes layout short before plan.target)
  data : Geometry wiring image base old next plan.moves
  rootData : Disjoint (footprint cell.address) (arrayBytes old next plan)
  rootCode : CodeApart image base (footprint cell.address)
  eqData : ∀ i j, Disjoint (footprint ((layout.record i).cell j).address) (arrayBytes old next plan ∪ footprint cell.address)

variable {layout : EquationLayout cap} {image : NativeImage.View} {base : BitVec 48}

def Result (choice : Accepted policy world) (valueCodes eqCodes : PackedOccurrences.Codes (Term σ))
    (classify : Term σ → Fin keys) (layout : EquationLayout cap) (before : Snapshot) (plan : Prepared) (catalog : Catalog)
    (old : AddressMap oldBase) (next : AddressMap newBase) (cell : Cell pointer displacement)
    (image : NativeImage.View) (base : BitVec 48) (finished refuse exhausted : ℕ) (state : Native) : Decision → Prop
  | .refused => ReadsWorld catalog state cell.address before ∧ Represents old state before.data ∧
    Records layout before.equations.storage state ∧ Nonempty (At image state base refuse)
  | .exhausted => ReadsWorld catalog state cell.address before ∧ Represents old state before.data ∧
    Records layout before.equations.storage state ∧ Nonempty (At image state base exhausted)
  | .paid _ => ReadsWorld plan.catalog state cell.address plan.target ∧ Represents next state plan.target.data ∧
    Records layout before.equations.storage state ∧ Records layout plan.target.equations.storage state ∧
    StorePublication.encode valueCodes classify (SymbolicExecution.storeOf choice.publish) = some plan.target.data ∧
    plan.target.equations.read eqCodes = some choice.publish.state.knowledge ∧ Nonempty (At image state base finished)

/-- Immediately before the only publishing store, both tapes
    are resident and the selected world is still the old one. -/
def BeforeCommit [OtherOpcodeHandlers] [VectorOpcodeHandlers] (layout : EquationLayout cap)
    (before : Snapshot) (plan : Prepared) (catalog : Catalog) (cell : Cell pointer displacement)
    (state after : Native) (steps : ℕ) : Decision → Prop
  | .paid _ => ∃ waiting prefixSteps,
    steps = prefixSteps + 1 ∧
    (X86FuelPrefix.fetches prefixSteps).run state = .ok () waiting ∧
    ReadsWorld plan.catalog waiting cell.address before ∧
    Records layout before.equations.storage waiting ∧ Records layout plan.target.equations.storage waiting ∧
    (X86FuelPrefix.fetches 1).run waiting = .ok () after
  | _ => ReadsWorld catalog after cell.address before

theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {start refuse exhausted : ℕ} {state : Native}
    (choice : Accepted policy world) (valueCodes eqCodes : PackedOccurrences.Codes (Term σ)) (classify : Term σ → Fin keys)
    (short : 8 * (3 * (cap + 1)) ≤ 2 ^ 31) {before : Snapshot} {plan : Prepared} {catalog : Catalog}
    (compiled : NativeScheduledPublication.prepare choice valueCodes eqCodes classify before catalog = some plan)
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
      BeforeCommit layout before plan catalog cell state after steps decision := by
  let : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨assembled, equations, staged⟩ := NativeScheduledPublication.prepared choice valueCodes eqCodes classify before catalog compiled
  obtain ⟨extendsBank, _, retained⟩ := PackedSnapshotAppend.compiled eqCodes before.equations _ prior equations
  obtain ⟨middle, paid, gateFrame, cash, ⟨branch⟩⟩ :=
    NativeFiringGate.fetched other extra vector code.gate point true balance bit zero one fund
  have oldRecords : Records layout before.equations.storage middle :=
    NativeAgendaFloor.saved records gateFrame (NativeAgendaFloor.Keeps.empty _ _)
  have oldView : Represents old middle before.data := fun i v read => (view i v read).preserved gateFrame (by simp)
  obtain ⟨previous, rootRead, named⟩ := visible
  have beforeRoot := rootRead.preserved gateFrame (by simp)
  by_cases unfunded : balance < (1 : Word)
  · simp only [decideFiring, if_true, if_pos unfunded, Decision.target, Decision.steps, Decision.allowance] at branch paid cash
    simp only [decideFiring, if_true, if_pos unfunded, writes, Decision.allowance, Result, BeforeCommit]
    exact ⟨middle, 4, paid, gateFrame.mono (Finset.subset_union_left.trans Finset.subset_union_left)
      (Finset.Subset.refl _), cash, ⟨⟨previous, beforeRoot, named⟩, oldView, oldRecords, ⟨branch⟩⟩,
      ⟨previous, beforeRoot, named⟩⟩
  · simp only [decideFiring, if_true, if_neg unfunded, Decision.target, Decision.steps, Decision.allowance] at branch paid cash
    obtain ⟨prepared, inserted, insertion, oldAgain, newReady, ⟨atPublish⟩⟩ :=
      NativePreparedEquations.fetched other extra vector layout short before.equations.storage plan.target.equations.storage
        extendsBank fits oldRecords branch (controls.transport gateFrame NativeFiringGate.clobbers_data) code.equationFits
        code.equations memory.eqCode
    have opening := gateFrame.trans insertion
    have read : ReadsWorld catalog prepared cell.address before :=
      ⟨previous, beforeRoot.preserved insertion memory.rootEq, named⟩
    have oldLive : Represents old prepared before.data := fun s v held => (oldView s v held).preserved insertion (memory.oldData s)
    obtain ⟨waiting, after, assembledData, privateData, _, installed, exactArray, _, selected, dataReady, published, endpoint⟩ :=
      NativeBatchPublication.fetched valueCodes classify packed (NativeScheduledPublication.takes choice) (NativeScheduledPublication.makes choice)
        assembled (NativeWorldPublication.project_stage staged) (X86IndexedAddress.handlers other extra) vector wiring old next
        (root pointer displacement cell) atPublish (controls.transport opening (by decide))
        ((opening.lookup 3 (by decide)).trans oldArray) ((opening.lookup 2 (by decide)).trans newArray)
        ((opening.lookup 7 (by decide)).trans rootBase) ((opening.lookup 8 (by decide)).trans token)
        oldLive read.data memory.data memory.rootData memory.rootCode code.dataFits code.publish
    have linked : NativeWords.handlers (X86IndexedAddress.handlers other extra) = X86IndexedAddress.handlers other extra := rfl
    rw [linked] at installed assembledData
    let cost := (NativePreparedEquations.block layout short before.equations.storage plan.target.equations.storage).instructions
    have throughEquations := X86FuelPrefix.fetches_then 5 cost state middle prepared paid inserted
    have ran := X86FuelPrefix.fetches_then (5 + cost) (2 * plan.moves.length + 1) state prepared after
      throughEquations installed
    have beforePublish := X86FuelPrefix.fetches_then (5 + cost) (2 * plan.moves.length) state prepared waiting
      throughEquations assembledData
    have single : (X86FuelPrefix.fetches 1).run waiting = .ok () after := by
      rw [X86FuelPrefix.fetches_add, X86RegisterRefinement.run_bind, assembledData] at installed
      exact installed
    have oldSelected : ReadsWorld plan.catalog waiting cell.address before :=
      ⟨previous, (beforeRoot.preserved insertion memory.rootEq).preserved privateData memory.rootData,
        ((NativeWorldPublication.staged staged).2 previous.toNat (Array.getElem?_eq_some_iff.mp named).choose).trans named⟩
    have all : X86StateFrame.Frame clobbers (equationBytes layout short before plan.target ∪ (arrayBytes old next plan ∪ footprint cell.address))
        state after := by
      have visible := opening.trans published
      rw [Finset.empty_union] at visible
      exact visible
    have recordsKept (size : ℕ) : NativeAgendaFloor.Keeps layout size (arrayBytes old next plan ∪ footprint cell.address) :=
      fun i _ j => memory.eqData i j
    have atEnd : Nonempty (At image after base (start + (emit layout short before plan old next cell start refuse exhausted).length)) := by
      simpa only [emit, List.length_append, NativeFiringGate.emit_size, ← Nat.add_assoc, publishAt, prepareAt] using endpoint
    rw [← NativeScheduledPublication.knowledge_exact choice] at retained
    simp only [decideFiring, if_true, if_neg unfunded, writes, Decision.allowance, Result, BeforeCommit]
    exact ⟨after, 5 + cost + (2 * plan.moves.length + 1), ran, all,
      (published.lookup 14 (by decide)).trans ((insertion.lookup 14 (by decide)).trans cash),
      ⟨⟨plan.handle, selected, (NativeWorldPublication.staged staged).1⟩, dataReady,
        NativeAgendaFloor.saved oldAgain published (recordsKept _), NativeAgendaFloor.saved newReady published (recordsKept _),
        (NativeScheduledPublication.store_exact choice).symm ▸ exactArray, retained, atEnd⟩,
      ⟨waiting, 5 + cost + 2 * plan.moves.length, (Nat.add_assoc _ _ _).symm, beforePublish, oldSelected,
        NativeAgendaFloor.saved oldAgain privateData (fun i h j => (recordsKept _ i h j).mono_right Finset.subset_union_left),
        NativeAgendaFloor.saved newReady privateData (fun i h j => (recordsKept _ i h j).mono_right Finset.subset_union_left), single⟩⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeScheduledFiring
