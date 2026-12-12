module

public import Mettapedia.Machines.TIsa.StoreInstructions.ConditionAnswerTape
public import Mettapedia.Machines.TIsa.StoreInstructions.NativePostingCursor

/-!
# Native next-candidate instruction for a condition

The shared posting cursor reads the next reply word and advances its
position. A branch on the actual word distinguishes a rejected
candidate from a successful binding extension. Exhaustion takes the
cursor's separate exit and does not write the position.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeConditionCandidate

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedScalar (Code CompareBranch)
open X86PlacedMemory (Controls CodeApart footprint)
open NativeWords (code_append)
open NativePostingCursor (Header Ready handlers clobbers positionBytes)
open NativeArenaGeometry (Region)
open MemoryBinding (Native)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition RuleWithCondition)
open Derivation (Matcher Store)
open Derivation.Conditions
open ConditionAnswerTape (Tape window)
open PackedOccurrences (Codes)

local instance : MemoryPrimitives := X86Memory.ordinary

/-- The mutable frame cannot alias any part of the immutable tape. -/
structure Layout (capacity : Nat) where
  header : Header
  entries : Region capacity
  separate : ∀ (field : Fin 3) (i : Fin capacity),
    Disjoint (footprint (header.cell field).address) (footprint ((entries.wordCell i).cell 0).address)

def emit (start exhausted rejected : Nat) : List Nat :=
  NativePostingCursor.emit start exhausted ++ NativeDecisions.compareBytes .notEqual 10 12 (start + 54) rejected

theorem size (start exhausted rejected : Nat) : (emit start exhausted rejected).length = 63 := rfl

structure Placed (image : NativeImage.View) (start exhausted rejected : Nat) : Prop where
  cursor : NativePostingCursor.Placed image start exhausted
  decideReply : CompareBranch image (start + 54) rejected .notEqual 10 12

theorem placed_of_emitted (image : NativeImage.View) (start exhausted rejected : Nat)
    (room : start + 63 ≤ image.size) (short : image.size < 2 ^ 31)
    (exhaust : exhausted ≤ image.size) (decline : rejected ≤ image.size)
    (installed : Code image start (emit start exhausted rejected)) : Placed image start exhausted rejected := by
  obtain ⟨cursor, decision⟩ := code_append (show Code image start
    (NativePostingCursor.emit start exhausted ++ NativeDecisions.compareBytes .notEqual 10 12 (start+54) rejected) from installed)
  rw [NativePostingCursor.emit_size] at decision
  exact ⟨NativePostingCursor.placed_of_emitted image start exhausted (by omega) exhaust short cursor,
    NativeDecisions.compare_placed image .notEqual 10 12 (start + 54) rejected (by omega) decline short decision⟩

variable {F T V B : Type} [DecidableEq V]
  {codes : Codes (B × V)} {M : Matcher T V B} {A : Answers F T V B}
  {c : Condition F T} {m : PointedMatch V B} {points : List V}
  {capacity : Nat}

def cost (tape : Tape codes M A c m points) (fits : tape.words.length < 2^64) (pos : Nat) : Nat :=
  if pos < (window tape fits).count then 12 else 5

def Reached (layout : Layout capacity) (tape : Tape codes M A c m points)
    (fits : tape.words.length < 2^64) (P : List (RuleWithCondition F T))
    (a : Nat) (s : Store V) (sk : Success F T) (fk : Failure F T V B)
    (image : NativeImage.View) (base : BitVec 48) (start exhausted rejected pos : Nat) (after : Native) : Prop :=
  let view := window tape fits
  if inside : pos < view.count then
    let word := view.entries[pos]'(view.length.symm ▸ inside)
    (lookup after 10).bind (fun raw => ConditionAnswerTape.readStep codes a s c sk m fk points pos (some raw)) =
      Derivation.Conditions.execute M A P .answerCandidate (.ask a s c sk (points.drop pos) m fk) ∧
    Ready layout.header layout.entries view (pos + 1) after ∧
    Nonempty (At image after base (if word ≠ 0 then start + 63 else rejected))
  else
    ConditionAnswerTape.readStep codes a s c sk m fk points pos none =
      Derivation.Conditions.execute M A P .fail (.ask a s c sk (points.drop pos) m fk) ∧
    Ready layout.header layout.entries view pos after ∧ Nonempty (At image after base exhausted)

/-- The x86 program reads and branches on the published descriptor, not
an immediate chosen from its expected outcome. Its only possible byte
write is the cursor position. -/
theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start exhausted rejected pos : Nat} {before : Native}
    (layout : Layout capacity) (tape : Tape codes M A c m points) (fits : tape.words.length < 2^64)
    (P : List (RuleWithCondition F T)) (a : Nat) (s : Store V) (sk : Success F T) (fk : Failure F T V B)
    (point : At image before base start) (controls : Controls before) (code : Placed image start exhausted rejected)
    (framePointer : lookup before 6 = some layout.header.pointer)
    (one : lookup before 13 = some 1) (zero : lookup before 12 = some 0)
    (ready : Ready layout.header layout.entries (window tape fits) pos before)
    (safe : CodeApart image base (positionBytes layout.header)) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches (cost tape fits pos)).run before = .ok () after ∧
      X86StateFrame.Frame clobbers (NativePostingCursor.writes layout.header (window tape fits) pos) before after ∧
      Reached layout tape fits P a s sk fk image base start exhausted rejected pos after := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨middle, lead, cursorFrame, reached⟩ := NativePostingCursor.fetched other extra vector layout.header
    layout.entries (window tape fits) point controls code.cursor framePointer one ready safe
    (fun i => (layout.separate 0 i).symm)
  by_cases inside : pos < (window tape fits).count
  · obtain ⟨loaded, advanced, ⟨branchPoint⟩⟩ := by
      simpa only [NativePostingCursor.Reached, inside, dite_true] using reached
    let word := (window tape fits).entries[pos]'((window tape fits).length.symm ▸ inside)
    have loadWord : lookup middle 10 = some word := loaded
    have loadZero : lookup middle 12 = some (0 : Word) := (cursorFrame.lookup 12 (by decide)).trans zero
    obtain ⟨after, rest, decision, atExit⟩ :=
      X86PlacedScalar.compare_branch (X86PlacedFrameAddress.nativeBase other) extra vector branchPoint
        .notEqual 10 12 code.decideReply word 0 loadWord loadZero
    have stable := X86StateFrame.registerOnly decision
    have keepsWord : lookup after 10 = some word := (decision.lookup 10 (by decide)).trans loadWord
    have comparison : Comparison.evaluate .notEqual word 0 = decide (word ≠ 0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Comparison.evaluate, bne_iff_ne, decide_eq_true_eq]
    refine ⟨after, ?_, (cursorFrame.trans stable).mono (by decide) (by simp), ?_⟩
    · rw [cost, if_pos inside]
      rw [NativePostingCursor.cost, if_pos inside] at lead
      exact X86FuelPrefix.fetches_then 10 2 before middle after lead rest
    · simp only [Reached, inside, dite_true, keepsWord, Option.bind_some]
      exact ⟨ConditionAnswerTape.candidate_exact P tape fits a s sk fk pos inside,
        advanced.kept stable (fun _ => by simp) (fun _ => by simp),
        by simpa only [comparison, decide_eq_true_eq, Nat.add_assoc] using atExit⟩
  · obtain ⟨atEnd, kept, endPoint⟩ := by
      simpa only [NativePostingCursor.Reached, inside, dite_false] using reached
    refine ⟨middle, ?_, cursorFrame, ?_⟩
    · rw [cost, if_neg inside]
      rw [NativePostingCursor.cost, if_neg inside] at lead
      exact lead
    · simp only [Reached, inside, dite_false]
      exact ⟨ConditionAnswerTape.exhausted_exact P tape fits a s sk fk pos atEnd, kept, endPoint⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeConditionCandidate
