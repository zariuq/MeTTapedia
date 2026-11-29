import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringCursorExamples
import Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterCode

/-!
# A singleton return does not discharge a later publication

The one-answer register is in the first rule. The publication of that
answer enables a second rule: it reads the answer, takes an independent
occurrence and produces an effect. Both runs complete and report the
same answer occurrence. Passing over the second rule loses its effect.
-/

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (RuleWithCondition)
open Rows (Bindings matcher)
open FiringCursorExamples (ask rule)
open FiringSchedule (follow Select Publication)

local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm

private def singleton : Answers Nat RTm Expr Bindings :=
  ⟨⟨fun _ _ value => value⟩, fun _ _ => [.sym 4]⟩

private def atom (name : Nat) : RTm := (Rows.toGround (.sym name)).toTerm

private def tailRule : RuleWithCondition Nat RTm :=
  ⟨⟨PUnit.unit, ⟨[atom 12], [atom 4], [], [], [atom 9]⟩, []⟩, []⟩

private def initial : Store Expr := ⟨[(0, .sym 11), (1, .sym 12)], 2⟩

private def entered : PointedMatch Expr Bindings :=
  ⟨{ Match.start matcher with taken := [0] }, []⟩

theorem one_answer_in_the_register :
    (RegisterCode.execute matcher singleton initial [.ask ask] entered).grade = .one := by
  decide +kernel

private def poll : FiringCursor.Poll Nat RTm Expr Bindings :=
  FiringCursor.ordinary matcher singleton [rule, tailRule]

private def run (command : Select) :=
  follow poll 64 (fun _ => true) [.publish, command, .pass] (.run 2 initial)

private def answers (publication : Publication Expr) : List Expr :=
  publication.made.filter (· == .sym 4)

theorem one_answer_does_not_justify_passing_the_tail :
    (run .publish).report? answers .ordered = some [.sym 4] ∧
    (run .pass).report? answers .ordered = some [.sym 4] ∧
    (run .publish).effects.map Publication.made = [[.sym 4], [.sym 9]] ∧
    (run .pass).effects.map Publication.made = [[.sym 4]] := by
  have checked : (run .publish).rest.outcome? = some (.quiescent ⟨[(2, .sym 4), (3, .sym 9)], 4⟩) ∧
      (run .pass).rest.outcome? = some (.quiescent ⟨[(1, .sym 12), (2, .sym 4)], 3⟩) ∧
      (run .publish).effects.map answers = [[.sym 4], []] ∧
      (run .pass).effects.map answers = [[.sym 4]] ∧
      (run .publish).effects.map Publication.made = [[.sym 4], [.sym 9]] ∧
      (run .pass).effects.map Publication.made = [[.sym 4]] := by decide +kernel
  obtain ⟨full, short, fullAnswers, shortAnswers, fullEffects, shortEffects⟩ := checked
  refine ⟨?_, ?_, fullEffects, shortEffects⟩
  · simp only [FiringSchedule.Packet.report?, full, fullAnswers]
    rfl
  · simp only [FiringSchedule.Packet.report?, short, shortAnswers]
    rfl

end Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples
