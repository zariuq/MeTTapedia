module

public import Mettapedia.Machines.TIsa.StoreInstructions.RegisterChoiceTIsa

/-! The actual x86 choice exit installs the condition frame. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.RegisterChoiceFrame.X86

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedScalar (Code CompareBranch)
open X86PlacedMemory (Controls CodeApart)
open MemoryBinding (Native)
open Derivation (Store Matcher)
open Derivation.Conditions (RegisterCode Answers PointedMatch Success Failure)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions (Condition)
open RegisterPlan (Plan)
open ConditionFrame (Closure Captured)
open ConditionFrame.X86 (FrameLayout)
open PackedOccurrences (Codes)

local instance : MemoryPrimitives := X86Memory.ordinary
noncomputable abbrev handlers := NativePostingCursor.handlers

variable {F T V B : Type} {capacity : Nat}
  {M : Matcher T V B} {A : Answers F T V B} {s : Store V}
  {codec : Codes (PointedMatch V B)} {replies : Codes (B × V)} {closures : Codes (Closure F T V B)}
  {closure : Closure F T V B} {points : List V}

def bindSource (layout : FrameLayout capacity) := X86PlacedWideImmediate.bytes 2 layout.transfer.source.pointer
def bindTarget (layout : FrameLayout capacity) := X86PlacedWideImmediate.bytes 6 layout.transfer.target.pointer
def copy (layout : FrameLayout capacity) (saved : Captured replies closures M A closure points) : List Nat :=
  WordFrameTransfer.X86.emit layout.transfer (ConditionFrame.X86.frameWords layout saved 0)

def emit (layout : FrameLayout capacity) (saved : Captured replies closures M A closure points)
    (start exit : Nat) : List Nat :=
  NativeDecisions.compareBytes .equal 11 15 start exit ++ (bindSource layout ++ (bindTarget layout ++ copy layout saved))

structure Placed (image : NativeImage.View) (layout : FrameLayout capacity)
    (saved : Captured replies closures M A closure points) (start exit : Nat) : Prop where
  check : CompareBranch image start exit .equal 11 15
  source : Code image (start + 9) (bindSource layout)
  target : Code image (start + 19) (bindTarget layout)
  body : Code image (start + 29) (copy layout saved)
  extent : start + 29 + (copy layout saved).length ≤ image.size

theorem placed_of_emitted (image : NativeImage.View) (layout : FrameLayout capacity)
    (saved : Captured replies closures M A closure points) (start exit : Nat)
    (room : start + (emit layout saved start exit).length ≤ image.size)
    (target : exit ≤ image.size) (short : image.size < 2^31)
    (installed : Code image start (emit layout saved start exit)) : Placed image layout saved start exit := by
  obtain ⟨test, rest⟩ := NativeWords.code_append
    (show Code image start (NativeDecisions.compareBytes .equal 11 15 start exit ++ _) from installed)
  rw [NativeDecisions.compare_size] at rest
  obtain ⟨source, rest⟩ := NativeWords.code_append rest
  rw [show (bindSource layout).length = 10 from rfl] at rest
  obtain ⟨targetCode, body⟩ := NativeWords.code_append rest
  rw [show (bindTarget layout).length = 10 from rfl] at body
  simp only [emit, List.length_append, NativeDecisions.compare_size,
    show (bindSource layout).length = 10 from rfl, show (bindTarget layout).length = 10 from rfl] at room
  exact ⟨NativeDecisions.compare_placed image .equal 11 15 start exit (by omega) target short test,
    source, targetCode, body, by omega⟩

theorem non_choice_preserves_memory (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) {image : NativeImage.View} {base : BitVec 48} {start exit : Nat} {before : Native}
    (point : At image before base start) (code : CompareBranch image start exit .equal 11 15)
    (word : Word) (kind : lookup before 11 = some word) (two : lookup before 15 = some 2) (different : word ≠ 2) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 2).run before = .ok () after ∧
      X86StateFrame.Frame {.rflags, .rip} ∅ before after ∧ Nonempty (At image after base exit) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨after, ran, keep, point⟩ := X86PlacedScalar.compare_branch
    (X86PlacedFrameAddress.nativeBase other) extra vector point .equal 11 15 code word 2 kind two
  have declined : ¬ Comparison.evaluate .equal word 2 = true := fun equal => different (beq_iff_eq.mp equal)
  exact ⟨after, ran, X86StateFrame.registerOnly keep, by simpa only [if_neg declined] using point⟩

abbrev clobbers : Finset Register := {.rflags, .rip, .rdx, .rsi, .rax}
theorem clobbers_data : clobbers ⊆ dataRegisters := by decide

variable [DecidableEq V]
  {code rest : RegisterCode F T} {seed original : PointedMatch V B} {query : Condition F T} {values : List V}

theorem installs (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (plan : Plan M A s codec code seed (.choice query rest values original))
    {image : NativeImage.View} {base : BitVec 48} {start exit : Nat} {before : Native}
    (report : RegisterPlan.X86.Reports plan before)
    (sk : Success F T) (fk : Failure F T V B)
    (saved : Captured replies closures M A (choiceClosure query rest original sk fk) values)
    (layout : FrameLayout capacity) (point : At image before base start) (controls : Controls before)
    (placed : Placed image layout saved start exit) (two : lookup before 15 = some 2)
    (frame : WordFrameTransfer.X86.Ready layout.transfer.source (ConditionFrame.X86.frameWords layout saved 0) before)
    (tape : NativePostingWindow.Resident layout.tape (ConditionAnswerTape.index saved.tape) before)
    (apart : CodeApart image base (NativeWords.written
      (WordFrameTransfer.X86.moves layout.transfer (ConditionFrame.X86.frameWords layout saved 0))))
    (allowance : Nat) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 12).run before = .ok () after ∧
      X86StateFrame.Frame clobbers (NativeWords.written
        (WordFrameTransfer.X86.moves layout.transfer (ConditionFrame.X86.frameWords layout saved 0))) before after ∧
      ConditionFrame.X86.ReadsAs closures layout allowance s values after
        ((RegisterCode.Exit.choice query rest values original).enter allowance s sk fk) ∧
      NativePostingCursor.Ready layout.cursor.header layout.tape
        (ConditionAnswerTape.window saved.tape saved.fits) 0 after ∧
      Nonempty (At image after base (start + 29 + (copy layout saved).length)) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  have room := placed.extent
  obtain ⟨checked, first, checkRegs, atBinding⟩ := X86PlacedScalar.compare_branch
    (X86PlacedFrameAddress.nativeBase other) extra vector point .equal 11 15 placed.check 2 2
    (x86_choice_word plan report) two
  have firstEntry : Nonempty (At image checked base (start + 9)) := atBinding
  obtain ⟨firstEntry⟩ := firstEntry
  obtain ⟨source, second, sourceRegs, src, ⟨secondEntry⟩⟩ :=
    X86PlacedWideImmediate.materializes (handlers other extra) vector firstEntry (by omega)
      2 layout.transfer.source.pointer placed.source
  obtain ⟨target, third, targetRegs, dst, ⟨bodyEntry⟩⟩ :=
    X86PlacedWideImmediate.materializes (handlers other extra) vector secondEntry (by omega)
      6 layout.transfer.target.pointer placed.target
  have setup : X86StateFrame.Frame clobbers ∅ before target :=
    (((X86StateFrame.registerOnly checkRegs).trans (X86StateFrame.registerOnly sourceRegs)).trans
      (X86StateFrame.registerOnly targetRegs)).mono (by decide) (by simp)
  have input : ConditionFrame.X86.Inputs layout saved 0 image base (start+29) target :=
    ⟨⟨bodyEntry⟩, controls.transport setup clobbers_data, room, placed.body,
      (targetRegs.lookup 2 (by decide)).trans src, dst, fun i => (frame i).preserved setup (by simp),
      tape.kept setup (fun _ => by simp), apart⟩
  obtain ⟨after, installed, readout⟩ := ConditionFrame.X86.install (handlers other extra) vector layout saved input
    (Nat.zero_le _) allowance s
  obtain ⟨body, wrote, _, cursor, endpoint⟩ := installed
  have memoryHandlers : NativeWords.handlers (handlers other extra) = handlers other extra := rfl
  have storeHandlers : X86FrameStore.linkedHandlers (handlers other extra) = handlers other extra := rfl
  rw [memoryHandlers] at body
  rw [storeHandlers] at second third
  have twoBindings := X86FuelPrefix.fetches_then 2 1 before checked source first second
  have ranSetup := X86FuelPrefix.fetches_then 3 1 before source target twoBindings third
  refine ⟨after, X86FuelPrefix.fetches_then 4 8 before target after ranSetup body,
    (setup.trans wrote).mono (by decide) (by simp), ?_, cursor, endpoint⟩
  exact readout

end Mettapedia.Machines.TIsa.StoreInstructions.RegisterChoiceFrame.X86
