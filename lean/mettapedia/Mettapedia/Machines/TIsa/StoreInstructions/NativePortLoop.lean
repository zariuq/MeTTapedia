module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePortScope
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeChoiceTrace
public import Mettapedia.Machines.TIsa.StoreInstructions.NativePostingEnumeration

/-!
# A native depth of the indexed premise search

The native loop tries each remaining posting. A valid use
enters its child, whose return is the same point as a
role refusal. That point restores the cursor registers
and retries; the retained parent data is not rebuilt.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePortLoop

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls Reads CodeApart footprint)
open X86PlacedScalar (Code)
open NativeOccurrenceFrame (Placement)
open NativePortScope (Port Ready Apart Geometry)
open NativeChoiceTrace (Trace Witnesses)
open PackedEquations (Arena)
open PackedOccurrences (Codes)
open NativeEquationAppend (Represents)
open FiringPremiseTape (Entry)
open SymbolicExecution (propose)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}} {packed : PackedOccurrences.Layout} {index : PackedIndex.Layout}
variable {queryKey postsCap capacity : ℕ} {arena : Arena} {slot : Word}
variable {port : Port packed index queryKey postsCap slot capacity arena}

def explore {A : Type*} (port : Port packed index queryKey postsCap slot capacity arena)
    (pattern : Term σ) (entry : Entry σ) (candidates : List (ℕ × Term σ)) (deeper : Entry σ → List A) : List A :=
  candidates.flatMap (fun value => (propose port.body.role pattern entry value).map deeper |>.getD [])

structure Circuit (port : Port packed index queryKey postsCap slot capacity arena) (image : NativeImage.View)
    (start done invalid refused : ℕ) : Prop where
  extent : start + (port.body.emit start done invalid refused).length ≤ image.size
  doneFits : done ≤ image.size
  invalidFits : invalid ≤ image.size
  refusalFits : refused + 6 ≤ image.size
  short : image.size < 2 ^ 31
  loop : Code image start (port.body.emit start done invalid refused)
  refuse : Code image refused (NativeSymbolicEmission.refuse NativePremiseProgram.flag)
  resume : NativePostingResume.Placed port.header image (refused + 6) start

theorem Circuit.check {image : NativeImage.View} {start done invalid refused : ℕ}
    (code : Circuit port image start done invalid refused) : NativePostingCursor.Placed image start done := by
  obtain ⟨offer, _⟩ := NativeWords.code_append (show Code image start
    (NativePostingVisit.emitOffer port.body.placement start done invalid ++ _) from code.loop)
  have room := code.extent
  rw [port.body.endAt] at room
  exact (NativePostingVisit.offered_of_emitted port.body.placement image start done invalid (by omega)
    code.doneFits code.invalidFits code.short offer).cursor

noncomputable abbrev handlers := X86IndexedAddress.handlers
abbrev clobbers (childRegs : Finset Register) := (NativeCursorMatch.clobbers ∪ childRegs) ∪ NativePostingResume.clobbers
def bytes (port : Port packed index queryKey postsCap slot capacity arena) (parent : Word) (childBytes : Finset ℕ) :=
  port.trialBytes parent ∪ childBytes

theorem clobbers_data {childRegs : Finset Register} (childData : childRegs ⊆ dataRegisters) :
    clobbers childRegs ⊆ dataRegisters :=
  Finset.union_subset (Finset.union_subset NativeCursorMatch.clobbers_data childData) NativePostingResume.clobbers_data

def ChildEntry (port : Port packed index queryKey postsCap slot capacity arena)
    (codes : Codes (Term σ)) (parent : Word) (position : Fin packed.occurrences.size)
    (entry : Entry σ) (state : Native) : Prop :=
  Represents port.body.bank (arena.push (port.body.node parent position)) state ∧
    Reads state port.body.target.cell.address (PackedEquations.next arena) ∧
    PackedEquations.Symbolic.Represents codes (arena.push (port.body.node parent position))
      (PackedEquations.next arena) entry.bindings ∧
    (port.body.uses.add port.body.mark port.body.role).Represents state entry

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

/-- The parametric child is a native subroutine that starts
    on the accepted edge and returns on the retry edge.
    The native port loop constructs every entry to it. -/
theorem fetched {A : Type*} (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start done invalid refused : ℕ}
    (port : Port packed index queryKey postsCap slot capacity arena)
    (knowledge : SymbolicExecution.Equations σ) (codes : Codes (Term σ)) (state : SymbolicExecution.Frame σ)
    (forms : PackedOccurrences.pack codes state.store = some packed)
    (pattern : Term σ) (level : ℕ) (parent : Word)
    (older : PackedEquations.read codes arena parent = some (state.levels level).bindings.newer)
    (fit : PackedEquations.CanAppend arena parent) (lhs : codes.decode port.body.pattern = some pattern)
    (geometry : Geometry port parent image base) (code : Circuit port image start done invalid refused)
    (deeper : Entry σ → List A) (observe : A → Native → Prop)
    (childRegs : Finset Register) (childBytes : Finset ℕ) (childData : childRegs ⊆ dataRegisters)
    (held : Apart port childBytes)
    (keep : Native → Prop)
    (preserve : ∀ {bef aft : Native},
      X86StateFrame.Frame (clobbers ∅) (port.trialBytes parent) bef aft → keep bef → keep aft)
    (child :
      ∀ (position : Fin packed.occurrences.size) (entry : Entry σ) (native : Native),
        At image native base (start + (port.body.emit start done invalid refused).length) → Controls native →
        keep native → ChildEntry port codes parent position entry native →
        letI : OtherOpcodeHandlers := handlers other extra
        letI : VectorOpcodeHandlers := vector
        ∃ after cost trace, (X86FuelPrefix.fetches cost).run native = .ok () after ∧
          X86StateFrame.Frame childRegs childBytes native after ∧
          Witnesses observe native cost trace (deeper entry) ∧ keep after ∧ Nonempty (At image after base (refused + 6)))
    (pos : ℕ) {before : Native} (point : At image before base start) (controls : Controls before)
    (cursor : lookup before 6 = some port.header.pointer) (one : lookup before 13 = some 1)
    (ready : Ready port (state.levels level) parent pos before)
    (keptHere : keep before)
    {available : List (ℕ × Term σ)}
    (meaning : NativePostingEnumeration.decode codes packed (port.window.entries.toList.drop pos) = some available) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after cost trace, (X86FuelPrefix.fetches cost).run before = .ok () after ∧
      X86StateFrame.Frame (clobbers childRegs) (bytes port parent childBytes) before after ∧
      Ready port (state.levels level) parent port.window.count after ∧
      Witnesses observe before cost trace (explore port pattern (state.levels level) available deeper) ∧
      keep after ∧ Nonempty (At image after base done) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  by_cases inside : pos < port.window.count
  · let ordinal := port.window.entries[pos]'(port.window.length.symm ▸ inside)
    rw [NativePostingEnumeration.drop_next port.window inside, NativePostingEnumeration.decode, List.mapM_cons] at meaning
    obtain ⟨⟨identity, atom⟩, offered, remaining⟩ := Option.bind_eq_some_iff.mp meaning
    obtain ⟨later, decoded, exactList⟩ := Option.bind_eq_some_iff.mp remaining
    obtain rfl := (Option.some.inj exactList).symm
    obtain ⟨tried, triedCost, logicalAfter, triedRun, triedFrame, retained, semantic, caseResult⟩ :=
      NativePortScope.attempt other extra vector port knowledge codes state forms pattern atom level identity parent inside
        offered point controls cursor one ready older fit lhs geometry code.extent code.doneFits code.invalidFits code.refusalFits
        code.short code.loop code.refuse
    have keptTrial : keep tried :=
      preserve (triedFrame.mono (Finset.subset_union_left.trans Finset.subset_union_left) (Finset.Subset.refl _)) keptHere
    have outcome : ∃ middle total trace,
        (X86FuelPrefix.fetches total).run before = .ok () middle ∧
        X86StateFrame.Frame (clobbers childRegs) (bytes port parent childBytes) before middle ∧
        Ready port (state.levels level) parent (pos + 1) middle ∧
        Witnesses observe before total trace ((propose port.body.role pattern (state.levels level) (identity, atom)).map deeper |>.getD []) ∧
        keep middle ∧ Nonempty (At image middle base (refused + 6)) := by
      by_cases accepted : port.body.role.allows (state.levels level) identity
      · rw [if_pos accepted] at caseResult
        obtain ⟨position, _, records, root, binding, uses, ⟨atChild⟩⟩ := caseResult
        let source := state.write SymbolicPortCode.indexReg ordinal
        have atOrdinal : (source.machine.registers SymbolicPortCode.indexReg).toNat = ordinal.toNat := by
          simp [source, StoreInstructions.State.write, WordExecution.State.write]
        have stepExact := NativeSymbolicPremise.source knowledge codes source forms port.body.role pattern level
          SymbolicPortCode.indexReg SymbolicPortCode.passReg identity atom (by rw [atOrdinal]; exact offered)
        have sourceLevel : source.levels level = state.levels level := rfl
        rw [sourceLevel, if_pos accepted] at stepExact
        have next := Except.ok.inj (semantic.symm.trans stepExact)
        have nextEntry : propose port.body.role pattern (state.levels level) (identity, atom) =
            some (logicalAfter.levels (level + 1)) := by
          rw [next]
          simp [propose, accepted, NativeSymbolicPremise.extended, source, StoreInstructions.State.write, StoreInstructions.State.setLevel]
        obtain ⟨middle, childCost, trace, ran, frame, seen, keptChild, endpoint⟩ :=
          child position (logicalAfter.levels (level + 1)) tried atChild
            (controls.transport triedFrame NativeCursorMatch.clobbers_data) keptTrial ⟨records, root, binding, uses⟩
        have joined : X86StateFrame.Frame (clobbers childRegs) (bytes port parent childBytes) before middle :=
          (triedFrame.trans frame).mono Finset.subset_union_left (Finset.Subset.refl _)
        rw [nextEntry, Option.map_some, Option.getD_some]
        exact ⟨middle, triedCost + childCost, NativeChoiceTrace.shift triedCost trace,
          X86FuelPrefix.fetches_then triedCost childCost before tried middle triedRun ran,
          joined, retained.kept frame held, NativeChoiceTrace.shift_known triedRun seen, keptChild, endpoint⟩
      · rw [if_neg accepted] at caseResult
        have whole : X86StateFrame.Frame (clobbers childRegs) (bytes port parent childBytes) before tried :=
          triedFrame.mono (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_left
        simp only [propose, if_neg accepted, Option.map_none, Option.getD_none]
        exact ⟨tried, triedCost, [], triedRun, whole, retained, .nil, keptTrial, caseResult⟩
    obtain ⟨middle, stage, visited, prepared, frame, atRetry, marks, keptMiddle, ⟨retry⟩⟩ := outcome
    obtain ⟨restarted, jumped, jumpFrame, headerRead, nextOne, ⟨nextTrial⟩⟩ :=
      NativePostingResume.fetched other extra vector port.header retry code.resume
    have run := X86FuelPrefix.fetches_then stage 3 before middle restarted prepared jumped
    have noExtra : clobbers childRegs ∪ NativePostingResume.clobbers ⊆ clobbers childRegs :=
      Finset.union_subset (Finset.Subset.refl _) Finset.subset_union_right
    have resumed : X86StateFrame.Frame (clobbers childRegs) (bytes port parent childBytes) before restarted := by
      simpa only [Finset.union_empty] using (frame.trans jumpFrame).mono noExtra (Finset.Subset.refl _)
    obtain ⟨after, cost, trace, finished, tailFrame, endCursor, witnesses, keptAfter, endpoint⟩ :=
      fetched other extra vector port knowledge codes state forms pattern level parent older fit lhs geometry code deeper observe childRegs
        childBytes childData held keep preserve child (pos + 1) nextTrial (controls.transport resumed (clobbers_data childData))
        headerRead nextOne (atRetry.kept jumpFrame (NativePortScope.empty_apart port))
        (preserve (jumpFrame.mono Finset.subset_union_right (Finset.empty_subset _)) keptMiddle) decoded
    have frameAll : X86StateFrame.Frame (clobbers childRegs) (bytes port parent childBytes) before after := by
      simpa only [Finset.union_self] using resumed.trans tailFrame
    refine ⟨after, (stage + 3) + cost, visited ++ NativeChoiceTrace.shift (stage + 3) trace,
      X86FuelPrefix.fetches_then (stage + 3) cost before restarted after run finished, frameAll, endCursor, ?_, keptAfter, endpoint⟩
    change Witnesses observe before ((stage + 3) + cost) _ (_ ++ explore port pattern (state.levels level) later deeper)
    exact NativeChoiceTrace.append (NativeChoiceTrace.extend marks (by omega)) (NativeChoiceTrace.shift_known run witnesses)
  · have last : pos = port.window.count := Nat.le_antisymm ready.cursor.bounded (Nat.le_of_not_gt inside)
    have absent : port.window.entries.toList.drop pos = [] := last.symm ▸ NativePostingEnumeration.drop_done port.window
    rw [absent] at meaning
    obtain rfl : [] = available := Option.some.inj meaning
    obtain ⟨after, ran, frame, stop⟩ :=
      NativePostingCursor.fetched other extra vector port.header port.postings port.window point controls code.check cursor one
        ready.cursor geometry.cursorCode geometry.cursorPostings
    rw [NativePostingCursor.writes, if_neg inside] at frame
    rw [NativePostingCursor.cost, if_neg inside] at ran
    unfold NativePostingCursor.Reached at stop
    rw [dif_neg inside] at stop
    have all : X86StateFrame.Frame (clobbers childRegs) (bytes port parent childBytes) before after :=
      frame.mono ((by decide : NativePostingCursor.clobbers ⊆ NativeCursorMatch.clobbers).trans
        (Finset.subset_union_left.trans Finset.subset_union_left)) (Finset.empty_subset _)
    have keptEnd : keep after :=
      preserve (frame.mono ((by decide : NativePostingCursor.clobbers ⊆ NativeCursorMatch.clobbers).trans
        (Finset.subset_union_left.trans Finset.subset_union_left)) (Finset.empty_subset _)) keptHere
    exact ⟨after, 5, [], ran, all, last ▸ ready.kept frame (NativePortScope.empty_apart port), .nil, keptEnd, stop.2.2⟩
termination_by port.window.count - pos
decreasing_by omega

end Mettapedia.Machines.TIsa.StoreInstructions.NativePortLoop
