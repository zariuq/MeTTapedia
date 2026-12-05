import Mettapedia.Machines.TIsa.StoreInstructions.RegisterChoiceX86
import Mettapedia.Machines.TIsa.Derivation.Conditions.GroundAtomFiring

/-! A test, a singleton ask, and a non-collapsible choice. -/

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.RegisterPlan.Examples

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition)
open Derivation.Conditions (PointedMatch Answers RegisterCode)
open Derivation.Conditions.GroundAtomFiring (matcher)
open PackedOccurrences (Codes)
open RegisterInstruction (Fields)
open RegisterDispatch (Bank)

private def matched (made points : List Word) : PointedMatch Word Unit :=
  ⟨⟨(), [], [], [], made⟩, points⟩

private def encode : PointedMatch Word Unit → Option Word
  | ⟨⟨(), [], [], [], made⟩, points⟩ =>
    if made = [] ∧ points = [] then some 20
    else if made = [11] ∧ points = [] then some 21
    else if made = [11] ∧ points = [7] then some 22
    else none
  | _ => none

private def codec : Codes (PointedMatch Word Unit) where
  encode := encode
  decode := fun word =>
    if word = 20 then some (matched [] [])
    else if word = 21 then some (matched [11] [])
    else if word = 22 then some (matched [11] [7])
    else none
  reads := by
    intro value word encoded
    unfold encode at encoded
    split at encoded
    · split_ifs at encoded with empty appended singleton
      · obtain ⟨rfl, rfl⟩ := empty
        cases encoded
        rfl
      · obtain ⟨rfl, rfl⟩ := appended
        cases encoded
        rfl
      · obtain ⟨rfl, rfl⟩ := singleton
        cases encoded
        rfl
    · cases encoded

private def single : Condition Nat Word := ⟨7, 1, []⟩
private def double : Condition Nat Word := ⟨9, 2, []⟩
private def service : Answers Nat Word Word Unit :=
  ⟨⟨fun _ _ value => value⟩, fun request _ => if request.name = 1 then [7] else [9, 9]⟩

private def seed := matched [] []
private def store : Derivation.Store Word := ⟨[], 0⟩
private def code : RegisterCode Nat Word :=
  [.test (.produce 11), .ask single, .ask double, .test (.produce 99)]

theorem exact_choice :
    RegisterCode.execute (matcher Word) service store code seed =
      .choice double [.test (.produce 99)] [9, 9] (matched [11] [7]) := rfl

private def fields : List Fields :=
  [⟨0, 1, 21, 20⟩, ⟨0, 1, 22, 21⟩, ⟨0, 2, 0, 22⟩]

theorem compiler_keeps_all_three_operations :
    (compile (matcher Word) service store codec code seed).map (fun pack => pack.2.records) =
      some fields := by decide +kernel

private def bank₀ : Bank := ⟨4096, by decide, X86CanonicalSpan.area_low _ _ (by decide), by decide⟩
private def bank₁ : Bank := ⟨4128, by decide, X86CanonicalSpan.area_low _ _ (by decide), by decide⟩
private def bank₂ : Bank := ⟨4160, by decide, X86CanonicalSpan.area_low _ _ (by decide), by decide⟩

private def banks := [bank₀, bank₁, bank₂]
private def parts := banks.zip fields

private def memory (location : Nat) : Option Word :=
  parts.findSome? fun (bank, row) =>
    (List.finRange 4).findSome? fun slot =>
      if location = WordFrameTransfer.address bank slot then some (RegisterDispatch.words row slot) else none

private def machine (seedCode : Word) : WordExecution.State :=
  ⟨fun r => if r = 9 then seedCode else if r = 1 then 1 else 0,
    fun r => if r = RegisterDispatch.TIsa.operandRegion then ⟨4096, 96, .readOnly⟩ else ⟨0,0,.absent⟩,
    fun _ => 0, memory, 100, 0⟩

theorem resident_example : TIsa.Resident (machine 20) banks fields := by
  refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
  all_goals
    refine ⟨by decide, rfl, ?_, ?_⟩
    · intro slot
      fin_cases slot <;> exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · intro slot
      fin_cases slot <;> rfl

private def ran (seedCode : Word) : Option (Word × Word × Word) :=
  match WordExecution.execute (machine seedCode) (TIsa.emit banks) with
  | .continuing after => some (after.registers 11, after.registers 9, after.registers 10)
  | .returned .. => none

theorem executable_regional_choice : ran 20 = some (2, 22, 0) := by decide +kernel

theorem equal_answers_cannot_count_as_a_singleton : ran 20 ≠ some (1, 22, 0) := by decide +kernel

theorem refuses_a_stale_match_before_advancing : ran 19 = some (4, 19, 21) := by decide +kernel

private def frameTransfer : WordFrameTransfer.Layout 4 :=
  ⟨bank₁, bank₂, Or.inl (by decide)⟩

theorem a_non_choice_does_not_install_a_frame :
    WordExecution.execute (machine 20) (RegisterChoiceFrame.TIsa.program frameTransfer) =
      .continuing ((machine 20).write 5 0) :=
  RegisterChoiceFrame.TIsa.non_choice_preserves_memory frameTransfer (machine 20) (by decide)

private def exit : Nat := parts.length * X86.stageWidth

private def image : NativeImage.View :=
  NativeImage.View.ofArray (((X86.emit exit 0 parts) ++ [0x90]).map (BitVec.ofNat 8)).toArray

theorem native_three_stage_image : X86.Placed image exit 0 parts :=
  X86.placed_of_emitted image exit parts 0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end Mettapedia.Machines.TIsa.StoreInstructions.RegisterPlan.Examples
