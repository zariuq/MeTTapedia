module

public import Mettapedia.Machines.TIsa.StoreInstructions.ConditionFrameTIsa
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeConditionCandidate

/-! Installing or restoring a condition frame by fetched x86 instructions. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.ConditionFrame.X86

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedMemory (Reads footprint Controls CodeApart)
open X86PlacedInstruction (At)
open X86PlacedScalar (Code)
open NativePostingCursor (Header Ready)
open NativePostingWindow (Resident)
open MemoryBinding (Native)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition RuleWithCondition)
open Derivation (Matcher Store)
open Derivation.Conditions
open PackedOccurrences (Codes)

def header (bank : WordRegion.Region 4) : Header :=
  ⟨bank.pointer, bank.aligned,
    ⟨by have bound := bank.area.1; omega, fun i inside => bank.area.2 i (by omega)⟩, by decide⟩

def inHeader (slot : Fin 3) : Fin 4 := slot.castLE (by decide)

theorem header_cell (bank : WordRegion.Region 4) (slot : Fin 3) :
    ((header bank).cell slot).address = (bank.cell (inHeader slot)).address := rfl

structure FrameLayout (capacity : Nat) where
  transfer : WordFrameTransfer.Layout 4
  tape : NativeArenaGeometry.Region capacity
  separated : ∀ (i : Fin 4) (j : Fin capacity),
    Disjoint (footprint (transfer.target.cell i).address) (footprint ((tape.wordCell j).cell 0).address)

def FrameLayout.cursor {capacity : Nat} (layout : FrameLayout capacity) : NativeConditionCandidate.Layout capacity where
  header := header layout.transfer.target
  entries := layout.tape
  separate := fun i j => (header_cell layout.transfer.target i).symm ▸ layout.separated (inHeader i) j

variable {F T V B : Type} {capacity : Nat}
  {replies : Codes (B × V)} {closures : Codes (Closure F T V B)}
  {M : Matcher T V B} {A : Answers F T V B} {closure : Closure F T V B} {points : List V}

def ReadsAs (closures : Codes (Closure F T V B)) (layout : FrameLayout capacity)
    (a : Nat) (s : Store V) (points : List V) (state : Native) (config : Config F T V B) : Prop :=
  ∃ cursorWord handle seen,
    Reads state (layout.transfer.target.cell 0).address cursorWord ∧
    Reads state (layout.transfer.target.cell 3).address handle ∧
    closures.decode handle = some seen ∧ config = seen.ask a s (points.drop cursorWord.toNat)

theorem ReadsAs.unique {layout : FrameLayout capacity} {a : Nat} {s : Store V}
    {state : Native} {first second : Config F T V B}
    (one : ReadsAs closures layout a s points state first)
    (two : ReadsAs closures layout a s points state second) : first = second := by
  obtain ⟨position, key, frame, pos, handle, decode, rfl⟩ := one
  obtain ⟨otherPosition, otherKey, otherFrame, otherPos, otherHandle, otherDecode, rfl⟩ := two
  have samePosition := WordFrameTransfer.X86.determined pos otherPos
  have sameHandle := WordFrameTransfer.X86.determined handle otherHandle
  rw [← sameHandle] at otherDecode
  rw [samePosition, Option.some.inj (decode.symm.trans otherDecode)]

abbrev frameWords (layout : FrameLayout capacity) (saved : Captured replies closures M A closure points) (pos : Nat) :=
  words saved pos layout.tape.pointer

structure Inputs (layout : FrameLayout capacity) (saved : Captured replies closures M A closure points)
    (pos : Nat) (image : NativeImage.View) (base : BitVec 48) (start : Nat) (before : Native) where
  point : Nonempty (At image before base start)
  controls : Controls before
  room : start + (WordFrameTransfer.X86.emit layout.transfer (frameWords layout saved pos)).length ≤ image.size
  installed : Code image start (WordFrameTransfer.X86.emit layout.transfer (frameWords layout saved pos))
  source : lookup before 2 = some layout.transfer.source.pointer
  target : lookup before 6 = some layout.transfer.target.pointer
  wordsReady : WordFrameTransfer.X86.Ready layout.transfer.source (frameWords layout saved pos) before
  tapeReady : Resident layout.tape (ConditionAnswerTape.index saved.tape) before
  apart : CodeApart image base (NativeWords.written (WordFrameTransfer.X86.moves layout.transfer (frameWords layout saved pos)))

local instance : MemoryPrimitives := X86Memory.ordinary

def Installed (other : OtherOpcodeHandlers) (vector : VectorOpcodeHandlers)
    (layout : FrameLayout capacity) (saved : Captured replies closures M A closure points) (pos : Nat)
    (image : NativeImage.View) (base : BitVec 48) (start : Nat) (before after : Native) : Prop :=
  letI : OtherOpcodeHandlers := NativeWords.handlers other
  letI : VectorOpcodeHandlers := vector
  let data := frameWords layout saved pos
  (X86FuelPrefix.fetches 8).run before = .ok () after ∧
    X86StateFrame.Frame (NativeWords.touched WordFrameTransfer.X86.wiring)
      (NativeWords.written (WordFrameTransfer.X86.moves layout.transfer data)) before after ∧
    WordFrameTransfer.X86.Ready layout.transfer.source data after ∧
    Ready layout.cursor.header layout.tape (ConditionAnswerTape.window saved.tape saved.fits) pos after ∧
    Nonempty (At image after base (start + (WordFrameTransfer.X86.emit layout.transfer data).length))

theorem install (other : OtherOpcodeHandlers) (vector : VectorOpcodeHandlers)
    (layout : FrameLayout capacity) (saved : Captured replies closures M A closure points)
    {image : NativeImage.View} {base : BitVec 48} {start pos : Nat} {before : Native}
    (input : Inputs layout saved pos image base start before) (bounded : pos ≤ saved.tape.words.length)
    (a : Nat) (s : Store V) :
    ∃ after, Installed other vector layout saved pos image base start before after ∧
      ReadsAs closures layout a s points after (closure.ask a s (points.drop pos)) := by
  obtain ⟨startAt⟩ := input.point
  obtain ⟨after, ran, frame, sourceStillReady, copied, next⟩ := WordFrameTransfer.X86.fetched layout.transfer
    (frameWords layout saved pos) other vector startAt input.controls input.room input.installed
    input.source input.target input.wordsReady input.apart
  let view := ConditionAnswerTape.window saved.tape saved.fits
  have viewCount : pos ≤ view.count := by
    change pos ≤ (ConditionAnswerTape.window saved.tape saved.fits).count
    rw [ConditionAnswerTape.window_count, ← saved.tape.length]
    exact bounded
  have resident : Resident layout.tape (ConditionAnswerTape.index saved.tape) after := by
    apply input.tapeReady.kept frame
    intro j
    apply NativeWords.apart_written
    intro write member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    exact (layout.separated i j).symm
  have first : Reads after (layout.cursor.header.cell 0).address (BitVec.ofNat 64 pos) := by
    rw [show layout.cursor.header = header layout.transfer.target from rfl, header_cell]
    exact copied 0
  have second : Reads after (layout.cursor.header.cell 1).address view.countWord := by
    rw [show layout.cursor.header = header layout.transfer.target from rfl, header_cell]
    exact copied 1
  have third : Reads after (layout.cursor.header.cell 2).address (layout.tape.atWord view.offset) := by
    rw [show layout.cursor.header = header layout.transfer.target from rfl, header_cell]
    have base : layout.tape.atWord view.offset = layout.tape.pointer := by
      change layout.tape.pointer + (0 : Word) = _
      simp
    rw [base]
    exact copied 2
  refine ⟨after, ⟨ran, frame, sourceStillReady, ⟨viewCount, first, second, third, resident⟩, next⟩,
    BitVec.ofNat 64 pos, saved.handle, closure, copied 0, copied 3, saved.decode_handle, ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bounded.trans_lt saved.fits)]

/-- The actual candidate block advances the cursor word without
overwriting the saved match or its continuations. -/
theorem candidate_keeps_frame [DecidableEq V]
    (layout : FrameLayout capacity) (saved : Captured replies closures M A closure points)
    {pos : Nat} {before after : Native}
    (fields : WordFrameTransfer.X86.Ready layout.transfer.target (frameWords layout saved pos) before)
    (frame : X86StateFrame.Frame NativePostingCursor.clobbers
      (NativePostingCursor.writes layout.cursor.header (ConditionAnswerTape.window saved.tape saved.fits) pos)
      before after)
    (P : List (RuleWithCondition F T)) (a : Nat) (s : Store V)
    (image : NativeImage.View) (base : BitVec 48) (start exhausted rejected : Nat)
    (ran : NativeConditionCandidate.Reached layout.cursor saved.tape saved.fits P a s closure.success closure.older
      image base start exhausted rejected pos after) :
    WordFrameTransfer.X86.Ready layout.transfer.target
      (frameWords layout saved (advancePosition saved.tape.words.length pos)) after := by
  let view := ConditionAnswerTape.window saved.tape saved.fits
  let headerAt := layout.cursor.header
  have length : view.count = saved.tape.words.length :=
    (ConditionAnswerTape.window_count _ _).trans saved.tape.length.symm
  have cellEq (i : Fin 3) : (headerAt.cell i).address = (layout.transfer.target.cell (inHeader i)).address :=
    header_cell layout.transfer.target i
  by_cases inside : pos < view.count
  · have insideTape : pos < saved.tape.words.length := length ▸ inside
    have reached : Ready headerAt layout.tape view (pos+1) after := by
      have selected := ran
      unfold NativeConditionCandidate.Reached at selected
      rw [dif_pos inside] at selected
      exact selected.2.1
    have kept : Reads after (layout.transfer.target.cell 3).address saved.handle := by
      apply (fields 3).preserved frame
      have written : NativePostingCursor.writes headerAt view pos = NativePostingCursor.positionBytes headerAt := by
        rw [NativePostingCursor.writes, if_pos inside]
      rw [written, NativePostingCursor.positionBytes, cellEq 0]
      exact (distinct_position_and_closure layout.transfer.target).symm
    have pointer : layout.tape.atWord view.offset = layout.tape.pointer := by
      change layout.tape.pointer + (0 : Word) = _
      simp
    rw [advancePosition, if_pos insideTape]
    intro i
    fin_cases i
    · exact (cellEq 0) ▸ reached.position
    · exact (cellEq 1) ▸ reached.count
    · change Reads after (layout.transfer.target.cell (inHeader (2 : Fin 3))).address layout.tape.pointer
      rw [← cellEq 2, ← pointer]
      exact reached.address
    · exact kept
  · have outside : ¬ pos < saved.tape.words.length := by rwa [length] at inside
    rw [advancePosition, if_neg outside]
    intro i
    apply (fields i).preserved frame
    rw [NativePostingCursor.writes, if_neg inside]
    simp

variable [DecidableEq V] (P : List (RuleWithCondition F T))

theorem restores (other : OtherOpcodeHandlers) (vector : VectorOpcodeHandlers)
    (layout : FrameLayout capacity) (saved : Captured replies closures M A closure points)
    {image : NativeImage.View} {base : BitVec 48} {start pos : Nat} {before : Native}
    (input : Inputs layout saved pos image base start before) (bounded : pos ≤ saved.tape.words.length)
    (a : Nat) (s : Store V) :
    ∃ after, Installed other vector layout saved pos image base start before after ∧
      ∃ config, Derivation.Conditions.execute M A P .retry (closure.retry a s (points.drop pos)) = some config ∧
        ReadsAs closures layout a s points after config := by
  obtain ⟨after, ran, read⟩ := install other vector layout saved input bounded a s
  exact ⟨after, ran, _, rfl, read⟩

theorem opens (other : OtherOpcodeHandlers) (vector : VectorOpcodeHandlers)
    (layout : FrameLayout capacity) (c : Condition F T) (rest : List (Goal F T)) (sk : Success F T)
    (m : PointedMatch V B) (fk : Failure F T V B)
    (saved : Captured replies closures M A (⟨c, .goals rest sk, m, fk⟩ : Closure F T V B) (A.list c m.base.bindings))
    {image : NativeImage.View} {base : BitVec 48} {start : Nat} {before : Native}
    (input : Inputs layout saved 0 image base start before) (a : Nat) (s : Store V) :
    ∃ after, Installed other vector layout saved 0 image base start before after ∧
      ∃ config, Derivation.Conditions.execute M A P .askCondition (.solve a s (.condition c :: rest) m sk fk) = some config ∧
        ReadsAs closures layout a s (A.list c m.base.bindings) after config := by
  obtain ⟨after, ran, read⟩ := install other vector layout saved input (Nat.zero_le _) a s
  exact ⟨after, ran, _, rfl, read⟩

end Mettapedia.Machines.TIsa.StoreInstructions.ConditionFrame.X86
