module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeNestedMemory

/-!
# Native enumeration through an arbitrary chain of premises

One machine-code image enumerates the selected indexed
postings depth first. At each witnessed leaf the native
state holds that branch's own use cells and equation
prefix. Failed branches return without emitting a leaf.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeNestedPlan

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls)
open NativeRoleGate (Ports WordAt)
open PackedEquations (Arena)
open FiringPremiseTape (Entry)
open NativeChoiceTrace (Witnesses)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}} {slot : Word} {cap postCap dirCap : ℕ}
variable {shared : Shared σ cap postCap dirCap} {size : ℕ} {root : WordAt slot} {uses : Ports slot}
variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

/- The continuation is entered at the linked target with
the full match and the original arena prefix. Its return
address is the statically placed retry at that depth. -/
def Closing {A : Type*} (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (shared : Shared σ cap postCap dirCap) (image : NativeImage.View) (base : BitVec 48)
    (link : ℕ → ℕ) (done : ℕ) (finishRegs : Finset Register) (finishBytes : Finset ℕ)
    (origin : Arena) (firstTip : Word) (size : ℕ) (root : WordAt slot) (uses : Ports slot)
    (finish : Entry σ → List A) (observe : A → Native → Prop) (ambient : Native → Prop) : Prop :=
  ∀ (arena : Arena) (tip : Word) (entry : Entry σ) (native : Native),
    arena.size = size → NativeBacktrackArena.Branch origin firstTip arena tip →
    shared.Resident native → ambient native → Local shared root uses arena tip entry native →
    At image native base (link done) → Controls native →
    letI : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after cost trace, (X86FuelPrefix.fetches cost).run native = .ok () after ∧
      X86StateFrame.Frame finishRegs finishBytes native after ∧
      Witnesses observe native cost trace (finish entry) ∧ ambient after ∧ Nonempty (At image after base done)

theorem fetchedTo {A : Type*} (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start done invalid : ℕ}
    (knowledge : SymbolicExecution.Equations σ) (machine : WordExecution.State)
    (plan : Plan shared size root uses) {link : ℕ → ℕ} (installed : PlacedTo link image invalid plan start done)
    {finishRegs : Finset Register} {finishBytes : Finset ℕ} (finishData : finishRegs ⊆ dataRegisters)
    (space : SpaceWith finishBytes image base plan) (untouched : shared.Apart (plan.writesWith finishBytes))
    (finish : Entry σ → List A) (observe : A → Native → Prop)
    (ambient : Native → Prop)
    (preserve : ∀ {bef aft : Native},
      X86StateFrame.Frame plan.clobbers plan.writes bef aft →
      ambient bef → ambient aft)
    {origin : Arena} {firstTip : Word}
    (complete : Closing other extra vector shared image base link (plan.leafReturn start done) finishRegs finishBytes
      origin firstTip plan.finalSize plan.lastRoot plan.lastUses finish observe ambient)
    {arena : Arena} {parent : Word} {entry : Entry σ} {before : Native}
    (same : arena.size = size) (history : NativeBacktrackArena.Branch origin firstTip arena parent)
    (snapshot : shared.Resident before) (localMatch : Local shared root uses arena parent entry before)
    (writer : ambient before)
    (point : At image before base start) (controls : Controls before) :
    letI : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after cost trace, (X86FuelPrefix.fetches cost).run before = .ok () after ∧
      X86StateFrame.Frame (plan.clobbersWith finishRegs) (plan.writesWith finishBytes) before after ∧
      Witnesses observe before cost trace ((plan.answers entry).flatMap finish) ∧
      ambient after ∧ Nonempty (At image after base done) := by
  let : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
  let : VectorOpcodeHandlers := vector
  induction plan generalizing start done arena parent entry before with
  | leaf size root uses =>
    cases installed with | leaf jump =>
    obtain ⟨middle, ran, registers, ⟨landed⟩⟩ :=
      X86PlacedScalar.jump (X86PlacedFrameAddress.nativeBase other) extra vector point jump
    have framed := X86StateFrame.registerOnly registers
    have keptMatch : Local shared root uses arena parent entry middle :=
      ⟨localMatch.head.preserved framed (by simp), NativeRoleGate.Ports.preserved localMatch.uses framed (by simp),
        ⟨localMatch.records.1, fun i node atIndex field => (localMatch.records.2 i node atIndex field).preserved framed (by simp)⟩,
        localMatch.binding⟩
    obtain ⟨after, cost, trace, ranTail, tailFrame, seen, readyAgain, returned⟩ :=
      complete arena parent entry middle same history
        (snapshot.kept framed (untouched.mono (Finset.empty_subset _)))
        (preserve (framed.mono (by simp [Plan.clobbersWith]) (Finset.Subset.refl _)) writer)
        keptMatch landed (controls.transport framed (by decide))
    rw [Plan.answers, List.flatMap_singleton]
    have all : X86StateFrame.Frame ((Plan.leaf (shared := shared) size root uses).clobbersWith finishRegs)
        finishBytes before after := by
      have joined := framed.trans tailFrame
      rw [Finset.empty_union] at joined
      exact joined
    exact ⟨after, 1 + cost, NativeChoiceTrace.shift 1 trace,
      X86FuelPrefix.fetches_then 1 cost before middle after ran ranTail, all,
      NativeChoiceTrace.shift_known ran seen, readyAgain, returned⟩
  | @next size root uses depth child ih =>
    cases installed with | next openFits opening circuit inner =>
    cases space with | next openApart openCode geometry kept childSpace =>
    let port := depth.port arena same
    let source : SymbolicExecution.Frame σ := ⟨machine, shared.store, fun _ => entry⟩
    have earlier : NativePortEnter.Earlier port entry parent before :=
      ⟨localMatch.head, localMatch.uses, localMatch.records, snapshot.occurrences, snapshot.postings⟩
    let deeper := fun work => (child.answers work).flatMap finish
    let innerBytes := child.writesWith finishBytes
    let innerRegs := child.clobbersWith finishRegs
    have localWritable : (Plan.next depth child).writesWith finishBytes =
        NativePortEnter.bytes port ∪ NativePortLoop.bytes port parent innerBytes := by
      change NativePortEnter.bytes port ∪ (depth.referencePort.trialBytes 0 ∪ innerBytes) =
        NativePortEnter.bytes port ∪ (_ ∪ innerBytes)
      rw [depth.rebase_writes arena same parent]
    rw [localWritable] at untouched
    have outerFrame : shared.Apart (NativePortLoop.bytes port parent innerBytes) :=
      untouched.mono Finset.subset_union_right
    have nestedFrame : shared.Apart innerBytes := outerFrame.mono Finset.subset_union_right
    have searchWritable : (Plan.next depth child).writes =
        NativePortEnter.bytes port ∪ NativePortLoop.bytes port parent child.writes := by
      change NativePortEnter.bytes port ∪ (depth.referencePort.trialBytes 0 ∪ child.writes) =
        NativePortEnter.bytes port ∪ (_ ∪ child.writes)
      rw [depth.rebase_writes arena same parent]
    have includeBytes : child.writes ⊆ (Plan.next depth child).writes := by
      rw [searchWritable]
      exact Finset.subset_union_right.trans Finset.subset_union_right
    have includeRegs : child.clobbers ⊆ (Plan.next depth child).clobbers :=
      (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_right
    have trialRegisters : NativePortLoop.clobbers ∅ ⊆ NativePortLoop.clobbers child.clobbers := by
      change (NativeCursorMatch.clobbers ∪ ∅) ∪ NativePostingResume.clobbers ⊆
        (NativeCursorMatch.clobbers ∪ child.clobbers) ∪ NativePostingResume.clobbers
      rw [Finset.union_empty]
      exact Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right
    have iterationRegs : NativePortLoop.clobbers ∅ ⊆ (Plan.next depth child).clobbers := by
      change _ ⊆ NativePortEnter.clobbers ∪ NativePortLoop.clobbers child.clobbers
      exact trialRegisters.trans Finset.subset_union_right
    have capFits := shared.bank.shortOffset
    have room := depth.room
    have fits : PackedEquations.CanAppend arena parent :=
      ⟨PackedEquations.read_bound shared.codes arena parent localMatch.binding.1, by omega⟩
    obtain ⟨active, started, changed, ready, cursor, one, ⟨atLoop⟩⟩ :=
      NativePortEnter.fetched other extra vector port shared.directory snapshot.directory entry parent earlier
        (openApart arena same) point controls openFits opening openCode
    have activeSnapshot := snapshot.kept changed (untouched.mono Finset.subset_union_left)
    have activeWriter := preserve (changed.mono Finset.subset_union_left
      (searchWritable ▸ Finset.subset_union_left)) writer
    have reinstalled := depth.rebase_circuit arena same circuit
    have acceptedAt :
        (start + 89) + (port.body.emit (start + 89) done invalid
          (start + 89 + depth.width + child.width)).length = start + 89 + depth.width := by
      rw [← depth.rebase_image arena same, depth.step_size]
    have executeChild (position : Fin shared.packed.occurrences.size) (argument : Entry σ) (native : Native)
        (atChild : At image native base ((start + 89) + (port.body.emit (start + 89) done invalid
          (start + 89 + depth.width + child.width)).length))
        (controlled : Controls native) (visible : shared.Resident native ∧ ambient native)
        (selected : NativePortLoop.ChildEntry port shared.codes parent position argument native) :
        ∃ after cost trace, (X86FuelPrefix.fetches cost).run native = .ok () after ∧
          X86StateFrame.Frame innerRegs innerBytes native after ∧
          Witnesses observe native cost trace (deeper argument) ∧
          (shared.Resident after ∧ ambient after) ∧
          Nonempty (At image after base (start + 89 + depth.width + child.width + 6)) := by
      obtain ⟨records, head, equations, choice⟩ := selected
      rw [acceptedAt] at atChild
      obtain ⟨after, cost, trace, ran, frame, seen, readyAgain, endpoint⟩ :=
        ih inner childSpace nestedFrame (fun frame => preserve (frame.mono includeRegs includeBytes))
          complete (by simp only [Array.size_push, same]) (history.push _)
        visible.1 ⟨head, choice, records, equations⟩ visible.2 atChild controlled
      exact ⟨after, cost, trace, ran, frame, seen, ⟨visible.1.kept frame nestedFrame, readyAgain⟩, endpoint⟩
    have decoded : NativePostingEnumeration.decode shared.codes shared.packed (port.window.entries.toList.drop 0) =
        some depth.candidates := by
      rw [List.drop_zero]
      change NativePostingEnumeration.decode shared.codes shared.packed depth.window.entries.toList = _
      exact depth.decoded
    obtain ⟨after, cost, trace, ran, frame, _, witnessed, readyAgain, endpoint⟩ :=
      NativePortLoop.fetched other extra vector port knowledge shared.codes source shared.formed depth.pattern 0 parent
        localMatch.binding.1 fits depth.denotes (geometry arena same parent) reinstalled deeper observe
        innerRegs innerBytes (child.clobbersWith_data finishData) (kept arena same) (fun native => shared.Resident native ∧ ambient native)
        (fun saved old => ⟨old.1.kept saved (outerFrame.mono Finset.subset_union_left),
          preserve (saved.mono iterationRegs (searchWritable ▸ Finset.subset_union_left.trans Finset.subset_union_right)) old.2⟩)
        executeChild 0 atLoop (controls.transport changed NativePortEnter.clobbers_data) cursor one ready
        ⟨activeSnapshot, activeWriter⟩ decoded
    have whole : X86StateFrame.Frame ((Plan.next depth child).clobbersWith finishRegs)
        ((Plan.next depth child).writesWith finishBytes) before after := by
      rw [localWritable]
      exact changed.trans frame
    have observationOrder :
        NativePortLoop.explore port depth.pattern entry depth.candidates deeper =
          ((Plan.next depth child).answers entry).flatMap finish := by
      simp only [NativePortLoop.explore, Plan.answers, List.flatMap_assoc]
      apply List.flatMap_congr
      intro candidate _
      change ((SymbolicExecution.propose depth.role depth.pattern entry candidate).map deeper).getD [] = _
      cases SymbolicExecution.propose depth.role depth.pattern entry candidate <;> rfl
    change Witnesses observe active cost trace (NativePortLoop.explore port depth.pattern entry depth.candidates deeper) at witnessed
    rw [observationOrder] at witnessed
    exact ⟨after, 11 + cost, NativeChoiceTrace.shift 11 trace,
      X86FuelPrefix.fetches_then 11 cost before active after started ran, whole,
      NativeChoiceTrace.shift_known started witnessed, readyAgain.2, endpoint⟩

/-- Enumerate matches without consuming them. This is the
    direct-return use of the same linked machine. -/
theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start done invalid : ℕ}
    (knowledge : SymbolicExecution.Equations σ) (machine : WordExecution.State)
    (plan : Plan shared size root uses) (installed : Placed image invalid plan start done)
    (space : Space image base plan) (untouched : shared.Apart plan.writes)
    {arena : Arena} {parent : Word} {entry : Entry σ} {before : Native}
    (same : arena.size = size)
    (snapshot : shared.Resident before) (localMatch : Local shared root uses arena parent entry before)
    (point : At image before base start) (controls : Controls before) :
    letI : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after cost trace, (X86FuelPrefix.fetches cost).run before = .ok () after ∧
      X86StateFrame.Frame plan.clobbers plan.writes before after ∧
      Witnesses (plan.observes arena parent) before cost trace (plan.answers entry) ∧
      Nonempty (At image after base done) := by
  have returnDirect : Closing other extra vector shared image base id (plan.leafReturn start done) ∅ ∅ arena parent
      plan.finalSize plan.lastRoot plan.lastUses (fun choice => [choice]) (plan.observes arena parent) shared.Resident := by
    intro actual tip choice native extent history _ resident ready here _
    exact ⟨native, 0, [(0, native)], rfl, X86StateFrame.Frame.refl _ _ _,
      .cons ⟨Nat.le_refl _, rfl, ⟨actual, tip, extent, history, ready⟩⟩ .nil, resident, ⟨here⟩⟩
  obtain ⟨after, cost, trace, ran, frame, seen, _, endpoint⟩ :=
    fetchedTo other extra vector knowledge machine plan installed (Finset.empty_subset _) space untouched
      (fun choice => [choice]) (plan.observes arena parent) shared.Resident
      (fun frame read => read.kept frame untouched) returnDirect same (NativeBacktrackArena.Branch.same _ _)
      snapshot localMatch snapshot point controls
  rw [List.flatMap_singleton'] at seen
  exact ⟨after, cost, trace, ran, frame, seen, endpoint⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeNestedPlan
