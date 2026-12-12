module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeObserverInstruction

@[expose] public section

/-!
# Layout and branches of the emitted observer tape

Only the first observation may install the checkpoint.
Each later block borrows it. A zero result jumps to the
single refusal continuation; no later observer fetches.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeObserverCode

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedScalar (Code CompareBranch)
open NativeObserverInstruction (Banks Instruction)
open NativeObserverSelect (Mode)
open NativeResolveTest (ReturnPlaced returnCode return_size)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

variable {n b oc : ℕ}

abbrev branchAt (mode : Mode) (start : ℕ) (instruction : Instruction n b) :=
  NativeObserverInstruction.finish mode start instruction

def following (mode : Mode) (start : ℕ) (instruction : Instruction n b) : ℕ := branchAt mode start instruction + 9

def endAt : List (Instruction n b) → Mode → ℕ → ℕ
  | [], _, start => start + 11
  | first :: rest, mode, start => endAt rest .reuse (following mode start first)

def emit (banks : Banks b oc) (offset count next refused exhausted malformed : ℕ) :
    List (Instruction n b) → Mode → ℕ → List ℕ
  | [], _, start => returnCode 0 1 start next
  | first :: rest, mode, start =>
    let endpoint := branchAt mode start first
    NativeObserverInstruction.emit banks mode offset count first start endpoint exhausted malformed ++
      (NativeDecisions.compareBytes .notEqual 0 12 endpoint refused ++
        emit banks offset count next refused exhausted malformed rest .reuse (following mode start first))

theorem emit_end (banks : Banks b oc) (offset count next refused exhausted malformed : ℕ)
    (ops : List (Instruction n b)) (mode : Mode) (start : ℕ) :
    start + (emit banks offset count next refused exhausted malformed ops mode start).length = endAt ops mode start := by
  induction ops generalizing mode start with
  | nil => exact congrArg (start + ·) (return_size 0 1 start next)
  | cons first rest ih =>
    simp only [emit, List.length_append, ← Nat.add_assoc, NativeObserverInstruction.emit_end, NativeDecisions.compare_size, endAt]
    exact ih .reuse (following mode start first)

theorem start_le_end (ops : List (Instruction n b)) (mode : Mode) (start : ℕ) : start ≤ endAt ops mode start := by
  induction ops generalizing mode start with
  | nil => exact Nat.le_add_right _ _
  | cons first rest ih =>
    exact (NativeObserverInstruction.start_le_finish mode start first).trans
      ((Nat.le_add_right _ 9).trans (ih .reuse (following mode start first)))

def Placed (image : NativeImage.View) (banks : Banks b oc) (offset count next refused exhausted malformed : ℕ) :
    List (Instruction n b) → Mode → ℕ → Prop
  | [], _, start => ReturnPlaced image 0 1 start next
  | first :: rest, mode, start =>
    NativeObserverInstruction.Placed image banks mode offset count start (branchAt mode start first) exhausted malformed first ∧
      CompareBranch image (branchAt mode start first) refused .notEqual 0 12 ∧
      Placed image banks offset count next refused exhausted malformed rest .reuse (following mode start first)

theorem placed_of_emitted (image : NativeImage.View) (banks : Banks b oc) (offset count next refused exhausted malformed : ℕ)
    (ops : List (Instruction n b)) (mode : Mode) (start : ℕ)
    (extent : endAt ops mode start ≤ image.size) (target : next ≤ image.size) (deny : refused ≤ image.size)
    (lack : exhausted ≤ image.size) (bad : malformed ≤ image.size) (short : image.size < 2 ^ 31)
    (code : Code image start (emit banks offset count next refused exhausted malformed ops mode start)) :
    Placed image banks offset count next refused exhausted malformed ops mode start := by
  induction ops generalizing mode start with
  | nil => exact NativeResolveTest.return_placed image _ _ _ _ extent target short code
  | cons first rest ih =>
    obtain ⟨body, later⟩ := NativeWords.code_append (show Code image start
      (NativeObserverInstruction.emit banks mode offset count first start (branchAt mode start first) exhausted malformed ++ _) from code)
    rw [NativeObserverInstruction.emit_end] at later
    obtain ⟨test, more⟩ := NativeWords.code_append later
    rw [NativeDecisions.compare_size] at more
    have upcoming := (start_le_end rest .reuse (following mode start first)).trans extent
    have blockFits := (Nat.le_add_right (branchAt mode start first) 9).trans upcoming
    exact ⟨NativeObserverInstruction.placed_of_emitted image _ _ _ _ _ _ _ _ _ blockFits blockFits lack bad short body,
      NativeDecisions.compare_placed image _ _ _ _ _ upcoming deny short test,
      ih .reuse _ extent more⟩

noncomputable abbrev handlers := X86IndexedAddress.handlers
abbrev branchClobbers : Finset Register := {.rflags, .rip}

theorem fetched_branch (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start refused : ℕ} {before : Native}
    (code : CompareBranch image start refused .notEqual 0 12) (point : At image before base start)
    (passed : Bool) (bit : lookup before 0 = some (booleanWord passed)) (zero : lookup before 12 = some 0) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 2).run before = .ok () after ∧ X86StateFrame.Frame branchClobbers ∅ before after ∧
      lookup after 0 = some (booleanWord passed) ∧
      Nonempty (At image after base (if passed then start + 9 else refused)) := by
  obtain ⟨after, ran, compared, ⟨endpoint⟩⟩ := X86PlacedScalar.compare_branch (X86PlacedFrameAddress.nativeBase other)
    extra vector point .notEqual 0 12 code _ _ bit zero
  refine ⟨after, ran, X86StateFrame.registerOnly compared, (compared.lookup 0 (by decide)).trans bit, ⟨?_⟩⟩
  cases passed <;> exact endpoint

end Mettapedia.Machines.TIsa.StoreInstructions.NativeObserverCode

end
