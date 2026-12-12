module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule
public import Mettapedia.Machines.TIsa.Derivation.Conditions.Rows

/-!
# One retained cursor, three occurrences, one publication

The candidates are `4, 4, 9`. Read one and resume to read the remaining two, or pass twice and
publish `9`. Even a valid compiled lookup cannot publish without the separate permission.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.FiringCursorExamples

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (Condition RuleWithCondition)
open Rows (Bindings matcher)
open FiringSchedule (follow Select Publication)

local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm

def ask : Condition Nat RTm := ⟨.var 0, 0, []⟩

def service : Answers Nat RTm Expr Bindings :=
  ⟨⟨fun _ _ v => v⟩, fun _ _ => [.sym 4, .sym 4, .sym 9]⟩

def rule : RuleWithCondition Nat RTm :=
  ⟨⟨PUnit.unit, ⟨[(Rows.toGround (.sym 11)).toTerm], [], [], [], [.var 0]⟩, []⟩, [ask]⟩

def plan : SpecializedAsks matcher service := SpecializedAsks.compile matcher service (fun _ => true) [(rule, [])]

def poll : FiringCursor.Poll Nat RTm Expr Bindings := FiringCursor.compiled matcher service [rule] plan

def initial : Store Expr := ⟨[(0, .sym 11)], 1⟩

def start : Config Nat RTm Expr Bindings := .run 1 initial

def first := FiringCursor.collect poll 32 1 start

def remaining := FiringCursor.collect poll 32 4 first.rest

theorem resumed_keeps_equal_occurrences :
    first.stop = .quota ∧ remaining.stop = .drained ∧
    first.found.map (fun m => m.base.made) = [[.sym 4]] ∧
    remaining.found.map (fun m => m.base.made) = [[.sym 4], [.sym 9]] := by
  decide +kernel

def chosen := follow poll 32 (fun _ => true) [.pass, .pass, .publish, .pass] start

theorem pass_does_not_publish :
    chosen.report? Publication.made .timed = some [[.sym 9]] ∧
    chosen.effects.map Publication.taken = [[0]] ∧
    chosen.effects.map Publication.after = [⟨[(1, .sym 9)], 2⟩] := by
  have checked : chosen.rest.outcome? = some (.quiescent ⟨[(1, .sym 9)], 2⟩) ∧
      chosen.effects.map Publication.made = [[.sym 9]] ∧
      chosen.effects.map Publication.taken = [[0]] ∧
      chosen.effects.map Publication.after = [⟨[(1, .sym 9)], 2⟩] := by decide +kernel
  obtain ⟨complete, reports, took, made⟩ := checked
  exact ⟨by simp only [FiringSchedule.Packet.report?, complete, reports,
      Mettapedia.GSLT.Contracts.OccurrenceObservers.observe]; rfl, took, made⟩

def unauthorized := follow poll 32 (fun _ => false) [.publish, .pass] start

def authorizedLater := follow poll 32 (fun _ => true) unauthorized.todo unauthorized.rest

theorem read_validation_does_not_authorize_publication :
    unauthorized.effects = [] ∧ unauthorized.todo = [.publish, .pass] ∧
    unauthorized.report? Publication.made .absence = none ∧
    authorizedLater.report? Publication.made .timed = some [[.sym 4]] := by
  have checked : unauthorized.effects = [] ∧ unauthorized.todo = [.publish, .pass] ∧
      unauthorized.report? Publication.made .absence = none ∧
      authorizedLater.rest.outcome? = some (.quiescent ⟨[(1, .sym 4)], 2⟩) ∧
      authorizedLater.effects.map Publication.made = [[.sym 4]] := by decide +kernel
  obtain ⟨noEffects, pending, declined, complete, reports⟩ := checked
  exact ⟨noEffects, pending, declined, by simp only [FiringSchedule.Packet.report?, complete, reports,
    Mettapedia.GSLT.Contracts.OccurrenceObservers.observe]; rfl⟩

theorem short_poll_is_not_absence :
    (follow poll 1 (fun _ => true) [.publish] start).report? Publication.made .absence = none := by
  decide +kernel

theorem unfunded_publication_does_not_report_absence :
    (follow poll 32 (fun _ => true) [.publish] (.run 0 initial)).report? Publication.made .absence = none := by
  decide +kernel

end Mettapedia.Machines.TIsa.Derivation.Conditions.FiringCursorExamples
