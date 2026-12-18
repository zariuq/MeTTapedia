module

public import Mettapedia.Machines.TIsa.StoreInstructions.ConditionFrameX86
public import Mettapedia.Machines.TIsa.Derivation.Conditions.GroundAtomFiring

/-! Opening and resuming a nonempty condition, without restarting it. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.ConditionFrame.Examples

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Derivation.Conditions (Answers)
open Derivation.Conditions.GroundAtomFiring (matcher)
open PackedOccurrences (Codes)

abbrev SavedClosure := Closure Unit Word Word Unit

def context : SavedClosure :=
  ⟨⟨7, (), []⟩, .goals [] .fire, ⟨⟨(), [], [], [], []⟩, [42]⟩, .quiescent⟩

def encodeClosure : SavedClosure → Option Word
  | ⟨⟨point, (), []⟩, .goals [] .fire, ⟨⟨(), [], [], [], []⟩, seed⟩, .quiescent⟩ =>
    if point = 7 ∧ seed = [42] then some 99 else none
  | _ => none

def closureCodec : Codes SavedClosure where
  encode := encodeClosure
  decode := fun word => if word = 99 then some context else none
  reads := by
    intro frame word encoded
    unfold encodeClosure at encoded
    split at encoded
    · split at encoded
      · rename_i valid
        obtain ⟨rfl, rfl⟩ := valid
        cases encoded
        rfl
      · cases encoded
    · cases encoded

def replyCodec : Codes (Unit × Word) where
  encode := fun pair => some pair.2
  decode := fun word => some ((), word)
  reads := by rintro ⟨⟨⟩, point⟩ word encoded; cases encoded; rfl

def answers : Answers Unit Word Word Unit :=
  ⟨⟨fun _ _ value => value⟩, fun _ _ => [3, 7, 7]⟩

def saved : Captured replyCodec closureCodec (matcher Word) answers context (entry answers context) :=
  ⟨⟨[0, 7, 7], .cons rfl (.cons rfl (.cons rfl .nil))⟩, by decide, 99, rfl⟩

theorem capture_constructs_saved_frame :
    capture replyCodec closureCodec (matcher Word) answers context = some saved := rfl

def sourceBank : WordRegion.Region 4 :=
  ⟨12288, by decide, X86CanonicalSpan.area_low _ _ (by decide), by decide⟩

def targetBank : WordRegion.Region 4 :=
  ⟨4096, by decide, X86CanonicalSpan.area_low _ _ (by decide), by decide⟩

def frameLayout : WordFrameTransfer.Layout 4 :=
  ⟨sourceBank, targetBank, Or.inr (by decide)⟩

/-- The saved frame's words at `12288` and the reply words at `8192`. -/
def cells (pos : Nat) : Nat → Option Word := fun address =>
  if address = 12288 then some (BitVec.ofNat 64 pos)
  else if address = 12296 then some 3
  else if address = 12304 then some 8192
  else if address = 12312 then some 99
  else if address = 8192 then some 0
  else if address = 8200 || address = 8208 then some 7
  else none

/-- The saved frame at `12288`, the reply tape at `8192` and the active frame at `4096`. -/
def regions : SourceSyntax.Region → WordExecution.Capability := fun region =>
  if region = WordFrameTransfer.TIsa.sourceRegion then ⟨12288, 32, .readWrite⟩
  else if region = ConditionCursorProgram.tapeRegion then ⟨8192, 24, .readWrite⟩ else ⟨4096, 32, .readWrite⟩

def state (pos : Nat) : WordExecution.State :=
  ⟨fun index => if index = WordFrameTransfer.TIsa.sourceReg then 12288
      else if index = WordFrameTransfer.TIsa.targetReg then 4096 else 0,
    regions, FrameWords.record regions (fun _ => 0), WordExecution.alignedWords (cells pos), 100, 4⟩

theorem state_word (pos address : Nat) (word : Word) (aligned : address % 8 = 0)
    (placed : cells pos address = some word) : (state pos).word address = some word :=
  WordExecution.readNumber_alignedWords _ address word aligned placed

theorem copy_ready (pos : Nat) :
    WordFrameTransfer.TIsa.Ready frameLayout (words saved pos (TIsa.tapeBase (state pos))) (state pos) := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · change WordExecution.Usable ⟨12288, 32, .readWrite⟩ 32
    exact ⟨rfl, by decide, by decide, by decide⟩
  · change WordExecution.Usable ⟨4096, 32, .readWrite⟩ 32
    exact ⟨rfl, by decide, by decide, by decide⟩
  · intro i
    fin_cases i
    · exact state_word pos 12288 _ (by decide) rfl
    · exact state_word pos 12296 _ (by decide) rfl
    · exact state_word pos 12304 _ (by decide) rfl
    · exact state_word pos 12312 _ (by decide) rfl

theorem tape_ready (pos : Nat) : TIsa.TapeReady frameLayout saved.tape.words (state pos) := by
  refine ⟨?_, ?_, Or.inl (by change 4096 + 32 ≤ 8192; decide), rfl⟩
  · change WordExecution.Usable ⟨8192, 24, .readWrite⟩ 24
    exact ⟨rfl, by decide, by decide, by decide⟩
  · intro i bounded
    change i < 3 at bounded
    have slots : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases slots with rfl | rfl | rfl
    · exact state_word pos 8192 _ (by decide) rfl
    · exact state_word pos 8200 _ (by decide) rfl
    · exact state_word pos 8208 _ (by decide) rfl

def observe (flow : WordExecution.Flow) : Option (Nat × Word × Word) := do
  match flow with
  | .returned .. => none
  | .continuing after =>
    let frame ← TIsa.readFrame closureCodec frameLayout after
    pure (frame.1, frame.2.seed.points.headD 0, after.registers 8)

def run : Nat → Nat → Option (Nat × Word × Word)
  | pos, count =>
    let installed := WordExecution.execute (state pos) (WordFrameTransfer.TIsa.program 4)
    observe ((List.replicate count ()).foldl (fun current _ =>
      current.thenContinue fun next => WordExecution.execute next ConditionCursorProgram.program) installed)

theorem open_tries_the_first_candidate : run 0 1 = some (1, 42, 1) := by
  decide +kernel

theorem retry_keeps_its_suffix_and_original_match : run 2 1 = some (3, 42, 2) := by
  decide +kernel

theorem retry_does_not_reopen_the_ask :
    run 2 2 = some (3, 42, 0) ∧ run 2 2 ≠ run 0 2 := by
  decide +kernel

def image : NativeImage.View :=
  NativeImage.View.ofArray
    ((WordFrameTransfer.X86.emit frameLayout (words saved 2 8192)).map (BitVec.ofNat 8)).toArray

theorem same_native_bytes_open_or_restore :
    X86PlacedScalar.Code image 0 (WordFrameTransfer.X86.emit frameLayout (words saved 0 8192)) ∧
    X86PlacedScalar.Code image 0 (WordFrameTransfer.X86.emit frameLayout (words saved 2 8192)) := by
  decide +kernel

theorem a_live_frame_cannot_be_its_own_restore_target :
    ¬ ∃ copying : WordFrameTransfer.Layout 4, copying.source.pointer = copying.target.pointer := by
  rintro ⟨copying, overlap⟩
  exact copying.pointer_ne (by decide) overlap

end Mettapedia.Machines.TIsa.StoreInstructions.ConditionFrame.Examples
