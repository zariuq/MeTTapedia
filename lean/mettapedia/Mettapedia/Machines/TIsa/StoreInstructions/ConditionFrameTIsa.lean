module

public import Mettapedia.Machines.TIsa.StoreInstructions.ConditionFrame
public import Mettapedia.Machines.TIsa.StoreInstructions.ConditionCursorProgram

/-! Installing or restoring a condition frame in SourceSyntax. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.ConditionFrame.TIsa

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition RuleWithCondition)
open Derivation (Matcher Store)
open Derivation.Conditions
open PackedOccurrences (Codes)
open WordFrameTransfer (address)
open WordFrameTransfer.TIsa (WordState)
open ConditionCursorProgram (atPosition atReply tapeRegion)

variable {F T V B : Type}
  {replies : Codes (B × V)} {closures : Codes (Closure F T V B)}
  {M : Matcher T V B} {A : Answers F T V B} {closure : Closure F T V B} {points : List V}

abbrev FrameLayout := WordFrameTransfer.Layout 4

def tapeBase (state : WordState) : Word :=
  (state.regions tapeRegion).base

structure TapeReady (layout : FrameLayout) (tape : List Word) (state : WordState) : Prop where
  usable : WordExecution.Usable (state.regions tapeRegion) (8 * tape.length)
  cells : ∀ i, ∀ bounded : i < tape.length, state.word (atReply state i) = some tape[i]
  apart : layout.target.pointer.toNat + 32 ≤ (tapeBase state).toNat ∨
    (tapeBase state).toNat + 8 * tape.length ≤ layout.target.pointer.toNat
  descriptor : state.frame (FrameWords.pointerSlot tapeRegion) = tapeBase state

def readFrame (closures : Codes (Closure F T V B)) (layout : FrameLayout) (state : WordState) :
    Option (Nat × Closure F T V B) := do
  let cursor ← state.word (address layout.target 0)
  let handle ← state.word (address layout.target 3)
  let frame ← closures.decode handle
  pure (cursor.toNat, frame)

theorem install (saved : Captured replies closures M A closure points) (layout : FrameLayout)
    {before : WordState} (pos : Nat) (bounded : pos ≤ saved.tape.words.length)
    (ready : WordFrameTransfer.TIsa.Ready layout (words saved pos (tapeBase before)) before)
    (held : TapeReady layout saved.tape.words before) :
    ∃ after, WordExecution.execute before (WordFrameTransfer.TIsa.program 4) = .continuing after ∧
      WordFrameTransfer.TIsa.Reached layout (words saved pos (tapeBase before)) (List.finRange 4) before after ∧
      ConditionCursorProgram.Ready saved.tape.words pos after ∧ readFrame closures layout after = some (pos, closure) := by
  obtain ⟨after, ran, _, reached⟩ := WordFrameTransfer.TIsa.executes ready
  have fields (i : Fin 4) :
      after.word (address layout.target i) = some (words saved pos (tapeBase before) i) :=
    reached.outputs i (List.mem_finRange i)
  have sameTarget : atPosition after = layout.target.pointer.toNat := by
    rw [atPosition, reached.regions]
    exact congrArg BitVec.toNat ready.targetBase
  have sameBase : tapeBase after = tapeBase before := by rw [tapeBase, tapeBase, reached.regions]
  have control : after.registers ConditionCursorProgram.headerReg =
      (after.regions ConditionCursorProgram.headerRegion).base := by
    change after.registers WordFrameTransfer.TIsa.targetReg = (after.regions WordFrameTransfer.TIsa.targetRegion).base
    rw [reached.registers WordFrameTransfer.TIsa.targetReg (by decide), reached.regions]
    exact ready.target.trans ready.targetBase.symm
  refine ⟨after, ran, reached, ⟨?_, ?_, control, ?_, ?_, ?_, ?_, bounded, ?_⟩, ?_⟩
  · rw [reached.regions]
    exact ⟨ready.targetRoom.writable, ready.targetRoom.aligned,
      Nat.le_trans (by decide : 24 ≤ 8 * 4) ready.targetRoom.enough, ready.targetRoom.fits⟩
  · rw [reached.regions]
    exact held.usable
  · rw [sameTarget]
    exact fields 0
  · rw [sameTarget]
    exact fields 1
  · rw [reached.frame, show (after.regions tapeRegion).base = tapeBase before from sameBase]
    exact held.descriptor
  · intro i inside
    rw [show atReply after i = atReply before i from congrArg (fun (r : SourceSyntax.Region → WordExecution.Capability) =>
      (r tapeRegion).base.toNat + 8 * i) reached.regions]
    rw [reached.outside _ ?_]
    · exact held.cells i inside
    · intro j _
      have field := j.isLt
      change (tapeBase before).toNat + 8 * i + 8 ≤ layout.target.pointer.toNat + 8 * j.val ∨
        layout.target.pointer.toNat + 8 * j.val + 8 ≤ (tapeBase before).toNat + 8 * i
      rcases held.apart with left | right
      · omega
      · omega
  · rw [sameTarget, show (after.regions tapeRegion).base = tapeBase before from sameBase]
    exact held.apart.imp (fun left => by omega) id
  · have first : after.word (address layout.target 0) = some (BitVec.ofNat 64 pos) := fields 0
    have last : after.word (address layout.target 3) = some saved.handle := fields 3
    change (after.word (address layout.target 0)).bind (fun cursor =>
      (after.word (address layout.target 3)).bind (fun handle =>
        (closures.decode handle).bind (fun frame => some (cursor.toNat, frame)))) = some (pos, closure)
    rw [first, Option.bind_some, last, Option.bind_some, saved.decode_handle, Option.bind_some]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bounded.trans_lt saved.fits)]

def installed (closures : Codes (Closure F T V B)) (layout : FrameLayout) (state : WordState)
    (a : Nat) (s : Store V) (points : List V) : Option (Config F T V B) :=
  (readFrame closures layout state).map fun (pos, frame) => frame.ask a s (points.drop pos)

/-- Taking a candidate rewrites only the saved position, leaving a fully
formed frame for the failure path. No later computation of the query is
needed to recover the old match. -/
theorem cursor_keeps_frame (saved : Captured replies closures M A closure points) (layout : FrameLayout)
    {pos : Nat} {before after : WordState}
    (atRoot : atPosition before = address layout.target 0)
    (fields : ∀ i, before.word (address layout.target i) = some (words saved pos (tapeBase before) i))
    (step : ConditionCursorProgram.Reached saved.tape.words pos before after) :
    ∀ i, after.word (address layout.target i) =
      some (words saved (advancePosition saved.tape.words.length pos) (tapeBase after) i) := by
  obtain ⟨_, _, regions, _, _, result⟩ := step
  have tapeEq : tapeBase after = tapeBase before := by simp only [tapeBase, regions]
  by_cases inside : pos < saved.tape.words.length
  · rw [dite_eq_left inside] at result
    obtain ⟨_, _, changed⟩ := result
    intro i
    rw [tapeEq, advancePosition, ite_eq_left inside, WordExecution.State.word_of_memory changed, atRoot]
    have others (j : Fin 4) (diff : j ≠ 0) :
        address layout.target j + 8 ≤ address layout.target 0 ∨
          address layout.target 0 + 8 ≤ address layout.target j := by
      have different : j.val ≠ 0 := fun equal => diff (Fin.ext equal)
      change layout.target.pointer.toNat + 8 * j.val + 8 ≤ layout.target.pointer.toNat + 8 * 0 ∨
        layout.target.pointer.toNat + 8 * 0 + 8 ≤ layout.target.pointer.toNat + 8 * j.val
      omega
    have unchanged (j : Fin 4) (diff : j ≠ 0) :
        (before.store (address layout.target 0) (BitVec.ofNat 64 (pos + 1))).word (address layout.target j) =
          some (words saved pos (tapeBase before) j) := by
      rw [WordExecution.State.word_store_apart _ _ _ _ (others j diff)]
      exact fields j
    fin_cases i
    · exact WordExecution.State.word_store_same _ _ _
    · exact unchanged 1 (by decide)
    · exact unchanged 2 (by decide)
    · exact unchanged 3 (by decide)
  · rw [dite_eq_right inside] at result
    intro i
    rw [WordExecution.State.word_of_memory result.2, tapeEq, advancePosition, ite_eq_right inside]
    exact fields i

variable [DecidableEq V] (P : List (RuleWithCondition F T))

theorem restores (saved : Captured replies closures M A closure points) (layout : FrameLayout)
    {before : WordState} (pos : Nat) (bounded : pos ≤ saved.tape.words.length)
    (ready : WordFrameTransfer.TIsa.Ready layout (words saved pos (tapeBase before)) before)
    (held : TapeReady layout saved.tape.words before) (a : Nat) (s : Store V) :
    ∃ after, WordExecution.execute before (WordFrameTransfer.TIsa.program 4) = .continuing after ∧
      ConditionCursorProgram.Ready saved.tape.words pos after ∧
      installed closures layout after a s points =
        Derivation.Conditions.execute M A P .retry (closure.retry a s (points.drop pos)) := by
  obtain ⟨after, ran, _, cursor, read⟩ := install saved layout pos bounded ready held
  refine ⟨after, ran, cursor, ?_⟩
  rw [installed, read]
  rfl

theorem opens (c : Condition F T) (rest : List (Goal F T)) (sk : Success F T)
    (m : PointedMatch V B) (fk : Failure F T V B)
    (saved : Captured replies closures M A (⟨c, .goals rest sk, m, fk⟩ : Closure F T V B)
      (A.list c m.base.bindings))
    (layout : FrameLayout) {before : WordState}
    (ready : WordFrameTransfer.TIsa.Ready layout (words saved 0 (tapeBase before)) before)
    (held : TapeReady layout saved.tape.words before) (a : Nat) (s : Store V) :
    ∃ after, WordExecution.execute before (WordFrameTransfer.TIsa.program 4) = .continuing after ∧
      ConditionCursorProgram.Ready saved.tape.words 0 after ∧
      installed closures layout after a s (A.list c m.base.bindings) =
        Derivation.Conditions.execute M A P .askCondition (.solve a s (.condition c :: rest) m sk fk) := by
  obtain ⟨after, ran, _, cursor, read⟩ := install saved layout 0 (Nat.zero_le _) ready held
  refine ⟨after, ran, cursor, ?_⟩
  rw [installed, read]
  rfl

end Mettapedia.Machines.TIsa.StoreInstructions.ConditionFrame.TIsa
