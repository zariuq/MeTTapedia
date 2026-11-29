import Mettapedia.Machines.TIsa.StoreInstructions.ConditionCursorProgram
import Mettapedia.Machines.TIsa.StoreInstructions.NativeConditionCandidate
import Mettapedia.Machines.TIsa.Derivation.Conditions.GroundAtomFiring

/-! The mixed tape rejects once, succeeds twice, then exhausts. -/

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.ConditionCursorExamples

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition)
open Derivation.Conditions (PointedMatch Answers)
open Derivation.Conditions.GroundAtomFiring (matcher)
open ConditionCursorProgram (WordState headerRegion tapeRegion Ready offered)

private def codec : PackedOccurrences.Codes (Unit × Word) where
  encode := fun result => some result.2
  decode := fun word => some ((), word)
  reads := by
    rintro ⟨⟨⟩, word⟩ pointer equal
    cases equal
    rfl

private def service : Answers Unit Word Word Unit :=
  ⟨⟨fun _ _ point => point⟩, fun _ _ => [3, 7, 7]⟩

private def condition : Condition Unit Word := ⟨7, (), []⟩

theorem compiled_reject_and_duplicate :
    (ConditionAnswerTape.enter codec (matcher Word) service condition (PointedMatch.start (matcher Word))).map
      (·.words) = some [0, 7, 7] := by
  decide +kernel

private def exampleState (pos : Nat) : WordState :=
  ⟨fun reg => if reg = 0 then 4096 else 0,
    fun reg => if reg = headerRegion then ⟨4096, 24, .readWrite⟩ else ⟨8192, 24, .readWrite⟩,
    fun _ => 0,
    fun address =>
      if address = 4096 then some (BitVec.ofNat 64 pos)
      else if address = 4104 then some 3
      else if address = 4112 then some 8192
      else if address = 8192 then some 0
      else if address = 8200 || address = 8208 then some 7
      else none,
    100, 4⟩

theorem example_ready (pos : Nat) (bound : pos ≤ 3) :
    Ready [0, 7, 7] pos (exampleState pos) := by
  have header : P1WordExecution.Usable ((exampleState pos).regions headerRegion) 24 :=
    show P1WordExecution.Usable ⟨4096, 24, .readWrite⟩ 24 from ⟨rfl, by decide, by decide, by decide⟩
  have tape : P1WordExecution.Usable ((exampleState pos).regions tapeRegion) 24 :=
    show P1WordExecution.Usable ⟨8192, 24, .readWrite⟩ 24 from ⟨rfl, by decide, by decide, by decide⟩
  refine ⟨header, tape, rfl, rfl, rfl, rfl, ?_, bound, Or.inl (by change 4096 + 24 ≤ 8192; decide)⟩
  intro i inside
  have slots : i = 0 ∨ i = 1 ∨ i = 2 := by
    change i < 3 at inside
    omega
  rcases slots with rfl | rfl | rfl <;> rfl

private def run : Nat → WordState → Option (List (Word × Option Word))
  | 0, _ => some []
  | n + 1, state =>
    match P1WordExecution.execute state ConditionCursorProgram.program with
    | .returned .. => none
    | .continuing after =>
      (run n after).map fun rest => (after.registers 8, offered after) :: rest

theorem p1_executes_all_candidates :
    run 4 (exampleState 0) = some [(1, some 0), (2, some 7), (2, some 7), (0, none)] := by
  decide +kernel

theorem p1_does_not_deduplicate :
    run 3 (exampleState 0) ≠ some [(1, some 0), (2, some 7), (0, none)] := by
  decide +kernel

private def overlap : WordState :=
  { exampleState 0 with regions := fun _ => ⟨4096, 24, .readWrite⟩ }

theorem overlapping_tape_and_header_refused : ¬ Ready [0, 7, 7] 0 overlap := by
  intro ready
  have impossible := ready.apart
  change 4096 + 24 ≤ 4096 ∨ 4096 + 8 * 3 ≤ 4096 at impossible
  omega

private def image : NativeImage.View :=
  NativeImage.View.ofArray
    (((NativeConditionCandidate.emit 0 65 64) ++ [0x90, 0x90, 0x90]).map (BitVec.ofNat 8)).toArray

theorem x86_places_both_failure_exits : NativeConditionCandidate.Placed image 0 65 64 :=
  NativeConditionCandidate.placed_of_emitted image _ _ _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem x86_cannot_swap_exhaustion_and_rejection :
    ¬ X86PlacedScalar.Code image 0 (NativeConditionCandidate.emit 0 64 65) := by
  decide +kernel

end Mettapedia.Machines.TIsa.StoreInstructions.ConditionCursorExamples
