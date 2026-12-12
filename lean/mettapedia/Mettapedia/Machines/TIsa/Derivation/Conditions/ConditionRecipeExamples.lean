module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.RegisterRecipe
public import Mettapedia.Machines.TIsa.Derivation.Conditions.SpecializationRecipe
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringCursorExamples

/-!
A known condition of an authored take/make rule can use either a
singleton register or a specialized ask. Repeating the same reply
keeps the specialized ask exact but makes the register decline.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.ConditionRecipeExamples

open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand)
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.GSLT.Dynamics.ObservationQualified (Candidate)
open Mettapedia.GSLT.Dynamics.ObservationQualified.RegionRecipes (Recipe boundary prepare catalogue)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Presentation.Schematic (rowSig)
open NamesOnTheStep (Expr)
open ConditionRegion (Search Site Method ordinary)
open Rows (Bindings matcher)
open FiringCursorExamples (rule initial)
open VersionedValidation (History)

local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm

def search (replies : List Expr) : Search rowSig Nat Expr Nat :=
  ⟨matcher, ⟨⟨fun _ _ value => value⟩, fun _ _ => replies⟩, [rule], fun _ => 0, .run 1 initial⟩

def entered (replies : List Expr) : Option (Site (search replies)) :=
  let x := search replies
  Site.ofCursor x ((Mettapedia.Machines.MachineCore.ObservedPrefix.initial
    (machine := core x.matcher x.answers x.rules) (observe := TableRecipeGuard.asked x.scope)
    (entry := x.entry)).run 5)

def registry (replies : List Expr) (static : Bool) :
    List (Recipe (ordinary (search := search replies) (search replies).answers) Method) :=
  let x := search replies
  let plan := SpecializedAsks.compile x.matcher x.answers (fun _ => static) [(rule, [])]
  [RegisterRecipe.recipe x.answers, SpecializationRecipe.recipe (search := x) plan]

def history : History 0 Bool Nat := fun _ _ => 0
def version : Cut 0 → Bool → Nat := fun _ _ => 0

def counts (replies : List Expr) (static : Bool) : List (Method × Option Nat) :=
  match entered replies with
  | none => []
  | some site =>
    let ready := prepare (fun entered : Site (search replies) => .pure entered) history id version site 0
    (catalogue (registry replies static) ready 0 .count).map fun worker =>
      (worker.region.regime, match worker.region.attempt ready.input with
        | .declined _ => none
        | .committed artifact => some (worker.region.decode artifact).1)

theorem one_occurrence_admits_both_register_and_specialization :
    counts [.sym 4] true = [(.register, some 1), (.specialize, some 1)] := by
  decide +kernel

theorem equal_occurrences_decline_register_but_survive_specialization :
    counts [.sym 4, .sym 4, .sym 9] true = [(.register, none), (.specialize, some 3)] := by
  decide +kernel

theorem dynamic_question_has_no_specialized_offer :
    counts [.sym 4] false = [(.register, some 1)] := by
  decide +kernel

end Mettapedia.Machines.TIsa.Derivation.Conditions.ConditionRecipeExamples
