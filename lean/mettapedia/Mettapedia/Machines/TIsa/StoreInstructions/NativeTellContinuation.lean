module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeTellSuffix
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeNestedSearch

/-!
# Tells between indexed search and its chosen continuation

The compiled tell suffix is shared by the siblings.
The next continuation receives the enlarged branch,
not a reconstructed firing from the entry point.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeTellContinuation

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedScalar (Code)
open NativeRoleGate (WordAt Ports)
open NativePremisePlan (Context Cursor Tape)
open NativePremiseRun (Resident)
open NativeNestedPlan (Shared Local Closing)
open NativeTellSuffix (Encoded lower)
open PackedEquations (Arena)
open FiringPremiseTape (Entry)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}} {slot : Word} {cap postCap dirCap : ℕ}
variable {shared : Shared σ cap postCap dirCap} {root : WordAt slot} {uses : Ports slot} {size : ℕ}
variable {image : NativeImage.View} {base : BitVec 48} {original : Arena} {firstTip : Word}

def context (shared : Shared σ cap postCap dirCap) (agenda : NativeAgendaRecords.Layout cap)
    (positive : 0 < cap) (short : 24 * cap ≤ 2 ^ 31) : Context σ cap :=
  ⟨shared.codes, shared.store, shared.packed, shared.formed, shared.placement, agenda, positive, short⟩

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

/-- For any fitted native continuation, execute the original tell
    instructions before it, preserving the same meaning of the
    earlier search and returning to the same retry address. -/
theorem prepend {A : Type*} (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (agenda : NativeAgendaRecords.Layout cap) (positive : 0 < cap) (short : 24 * cap ≤ 2 ^ 31)
    (bank : shared.bank = (context shared agenda positive short).bank)
    (facts : SymbolicExecution.Equations σ) (machine : WordExecution.State)
    (prototype : Cursor σ slot) (same : prototype.arena.size = size) (cell : prototype.rootCell = root)
    (tells : List (Encoded (context shared agenda positive short)))
    (fit : size + tells.length ≤ cap) (probe : prototype.arena.size + tells.length ≤ cap)
    {leaf returnAt : ℕ} (extent : leaf + (NativeTellSuffix.emit _ prototype tells probe).length ≤ image.size)
    (code : Code image leaf (NativeTellSuffix.emit _ prototype tells probe))
    (apart : shared.Apart (lower _ prototype tells probe).2.writes)
    (geometry : ∀ (branch : Cursor σ slot) (atSize : branch.arena.size = size),
      branch.rootCell = root → branch.uses = uses →
      Tape.Geometry (context shared agenda positive short) image base
        (lower _ branch tells (by rw [atSize]; exact fit)).2)
    {afterRegs : Finset Register} {afterBytes : Finset ℕ}
    (finish : Entry σ → List A) (observe : A → Native → Prop) (ambient : Native → Prop)
    (keeps : ∀ {before after : Native},
      X86StateFrame.Frame (lower _ prototype tells probe).2.clobbers
        (lower _ prototype tells probe).2.writes before after → ambient before → ambient after)
    (thenRun : Closing other extra vector shared image base (fun _ => leaf + (NativeTellSuffix.emit _ prototype tells probe).length)
      returnAt afterRegs afterBytes original firstTip (size + tells.length) root uses finish observe ambient) :
    Closing other extra vector shared image base (fun _ => leaf) returnAt
      ((lower _ prototype tells probe).2.clobbers ∪ afterRegs) ((lower _ prototype tells probe).2.writes ∪ afterBytes)
      original firstTip size root uses (fun entry => finish (SymbolicTestCode.afterTells entry (tells.map Encoded.equation))) observe ambient := by
  let : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
  let : VectorOpcodeHandlers := vector
  intro arena tip entry native sizeAt history snapshot ambientHere localMatch point controls
  let ctx := context shared agenda positive short
  let first : Cursor σ slot := ⟨arena, tip, root, uses, 0, entry⟩
  have room : first.arena.size + tells.length ≤ cap := by change arena.size + _ ≤ _; rwa [sizeAt]
  have layouts : prototype.arena.size = first.arena.size := same.trans sizeAt.symm
  have resultWrites := NativeTellSuffix.memory ctx prototype first tells probe room layouts cell
  have resultRegs := NativeTellSuffix.registers ctx prototype first tells probe room
  have ready : Resident ctx first native :=
    ⟨snapshot.occurrences, bank ▸ localMatch.records, localMatch.head, localMatch.binding, localMatch.uses⟩
  obtain ⟨middle, appended, ran, frame, recorded, ⟨next⟩⟩ :=
    NativeTellSuffix.fetched other extra vector ctx prototype first tells probe room layouts cell facts machine point controls
      extent code (geometry first sizeAt rfl rfl) (resultWrites ▸ apart.occurrences) ready
  let result := lower ctx first tells room
  have shape := NativeTellSuffix.scope ctx first tells room
  have rootShape : result.1.rootCell = root := shape.1
  have usesShape : result.1.uses = uses := shape.2.1
  have head : X86PlacedMemory.Reads middle root.cell.address result.1.head := by
    rw [← rootShape]
    exact recorded.head
  have marks : uses.Represents middle result.1.entry := by
    rw [← usesShape]
    exact recorded.uses
  have selected : Local shared root uses result.1.arena result.1.head result.1.entry middle :=
    ⟨head, marks, bank.symm ▸ recorded.records, recorded.history⟩
  have finalSize : result.1.arena.size = size + tells.length :=
    (NativeTellSuffix.length_arena ctx first tells room).trans (congrArg (· + tells.length) sizeAt)
  have extended := NativeTellSuffix.branch ctx first tells room history
  have source := NativeTellSuffix.entry_exact ctx first tells room
  have nextControl := controls.transport frame result.2.clobbers_data
  have fixedFrame : X86StateFrame.Frame (lower ctx prototype tells probe).2.clobbers
      (lower ctx prototype tells probe).2.writes native middle := resultWrites.symm ▸ resultRegs.symm ▸ frame
  obtain ⟨after, steps, trace, follows, tailFrame, witnesses, rebuilt, endpoint⟩ :=
    thenRun result.1.arena result.1.head result.1.entry middle finalSize extended
      (snapshot.kept fixedFrame apart) (keeps fixedFrame ambientHere) selected next nextControl
  have seen := NativeChoiceTrace.shift_known ran witnesses
  change result.1.entry = _ at source
  rw [source] at seen
  exact ⟨after, appended + steps, NativeChoiceTrace.shift appended trace,
    X86FuelPrefix.fetches_then appended steps native middle after ran follows, fixedFrame.trans tailFrame, seen, rebuilt, endpoint⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeTellContinuation
