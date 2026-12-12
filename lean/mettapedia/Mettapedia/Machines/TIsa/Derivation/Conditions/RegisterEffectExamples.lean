module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringCursorExamples
public import Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterCode

/-!
# A singleton return does not discharge a later publication

The one-answer register is in the first rule. The publication of that
answer enables a second rule: it reads the answer, takes an independent
occurrence and produces an effect. Both runs complete and report the
same answer occurrence. Passing over the second rule loses its effect.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (RuleWithCondition)
open Rows (Bindings matcher)
open FiringCursorExamples (ask rule)
open FiringSchedule (follow Select Publication)

local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm

protected def singleton : Answers Nat RTm Expr Bindings :=
  ⟨⟨fun _ _ value => value⟩, fun _ _ => [.sym 4]⟩
open Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples (singleton)

protected def atom (name : Nat) : RTm := (Rows.toGround (.sym name)).toTerm
open Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples (atom)

protected def tailRule : RuleWithCondition Nat RTm :=
  ⟨⟨PUnit.unit, ⟨[atom 12], [atom 4], [], [], [atom 9]⟩, []⟩, []⟩
open Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples (tailRule)

protected def initial : Store Expr := ⟨[(0, .sym 11), (1, .sym 12)], 2⟩

protected def entered : PointedMatch Expr Bindings :=
  ⟨{ Match.start matcher with taken := [0] }, []⟩
open Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples (entered)

theorem one_answer_in_the_register :
    (RegisterCode.execute matcher singleton Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples.initial [.ask ask] entered).grade = .one := by
  decide +kernel

protected def poll : FiringCursor.Poll Nat RTm Expr Bindings :=
  FiringCursor.ordinary matcher singleton [rule, tailRule]

protected def run (command : Select) :=
  follow RegisterEffectExamples.poll 64 (fun _ => true) [.publish, command, .pass] (.run 2 Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples.initial)

protected def answers (publication : Publication Expr) : List Expr :=
  publication.made.filter (· == .sym 4)

theorem one_answer_does_not_justify_passing_the_tail :
    (Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples.run .publish).report? Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples.answers .ordered = some [.sym 4] ∧
    (Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples.run .pass).report? Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples.answers .ordered = some [.sym 4] ∧
    (Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples.run .publish).effects.map Publication.made = [[.sym 4], [.sym 9]] ∧
    (Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples.run .pass).effects.map Publication.made = [[.sym 4]] := by
  have checked : (Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples.run .publish).rest.outcome? = some (.quiescent ⟨[(2, .sym 4), (3, .sym 9)], 4⟩) ∧
      (Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples.run .pass).rest.outcome? = some (.quiescent ⟨[(1, .sym 12), (2, .sym 4)], 3⟩) ∧
      (Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples.run .publish).effects.map Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples.answers = [[.sym 4], []] ∧
      (Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples.run .pass).effects.map Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples.answers = [[.sym 4]] ∧
      (Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples.run .publish).effects.map Publication.made = [[.sym 4], [.sym 9]] ∧
      (Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples.run .pass).effects.map Publication.made = [[.sym 4]] := by decide +kernel
  obtain ⟨full, short, fullAnswers, shortAnswers, fullEffects, shortEffects⟩ := checked
  refine ⟨?_, ?_, fullEffects, shortEffects⟩
  · simp only [FiringSchedule.Packet.report?, full, fullAnswers]
    rfl
  · simp only [FiringSchedule.Packet.report?, short, shortAnswers]
    rfl

end Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterEffectExamples
