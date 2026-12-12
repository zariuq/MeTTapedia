module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipe
public import Mettapedia.Machines.TIsa.Derivation.Conditions.ScopedTableExamples

/-!
The first ask executes normally. The second ask is a renamed variant
and uses the table through the recipe catalogue. The table uses the
captured facts, but the suffix is evaluated at the selected view.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipe.Examples

open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand Result)
open Mettapedia.GSLT.Dynamics.ObservationQualified.RegionRecipes (Prepared prepare)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Presentation.Schematic (rowSig)
open NamesOnTheStep (Expr)
open Mettapedia.Machines.MachineCore.ObservedPrefix (initial)
open Rows (Bindings matcher)
open ScopedTableExamples
open ConditionRegion (Search Site)
open VersionedValidation AnswerTable
open TableRecipeGuard (Budget asked)

local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm

protected abbrev Key := Fin 3
open Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipe.Examples (Key)
protected def opening : Cut 1 := 0
open Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipe.Examples (opening)
protected def later : Cut 1 := 1
open Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipe.Examples (later)

protected def history (changed : Key) : History 1 Key Bool := fun now key =>
  now.val != 0 && key == changed
open Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipe.Examples (history)

protected def readQuestion : Query Nat RTm Bindings Expr Key Bool := fun key =>
  let request := ScopedCallTable.Request.ofCondition 5 key.condition key.2
  .read (if request.function = 17 then 0 else 1) fun removed =>
    .pure (if removed then [] else sourceRows request)
open Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipe.Examples (readQuestion)

protected theorem opening_view (changed : Key) :
    snapshotAnswers source.table readQuestion (history changed opening) = source := rfl
open Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipe.Examples (opening_view)

protected def continuation : List (Goal Nat RTm) :=
  [.condition ⟨.var 10, 18, [.var 9]⟩, .determinate (.produce (.var 10))]
open Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipe.Examples (continuation)

protected def search : Search rowSig Nat Expr Nat :=
  ⟨matcher, source, [], fun _ => 5, .solve 1 store
    (.condition entered :: .condition (query 6 9) :: continuation) started .fire .quiescent⟩
open Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipe.Examples (search)

protected def reached (fuel : Nat) : Option (Site search) :=
  Site.ofCursor search ((initial (machine := core search.matcher search.answers search.rules)
    (observe := asked search.scope) (entry := search.entry)).run fuel)
open Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipe.Examples (reached)

protected def saved (changed : Key) (site : Site search) :
    Counted readQuestion (history changed) id (countingVersion (history changed) id)
      source.table opening (payload (n := 2)) (5 : Nat) where
  capture := ScopedTableRetention.capture readQuestion (history changed) id
    (countingVersion (history changed) id) opening (.ofCondition site.condition site.matchState.base.bindings)
  entries := finiteEntries
  program := finite
  height := 2
  outcome := countMachine finite 2
  built := rfl
  covered := by simpa only [opening_view] using covers_finite
open Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipe.Examples (saved)

protected def input (changed : Key) (site : Site search) :=
  prepare (fun entered : Site search => .pure entered) (history changed) id
    (countingVersion (history changed) id) site opening
open Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipe.Examples (input)

protected def prices : Budget := ⟨⟨12, 3, 1, 1, 1, 32, 12, 4⟩, 2, 2⟩
open Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipe.Examples (prices)

protected def offered (changed : Key) (fuel : Nat) (demand : Demand) :
    Option (Result (PointedMatch Expr Bindings) demand) :=
  match reached fuel with
  | none => none
  | some site =>
    let prepared := input changed site
    match (recipe (saved changed site) countingVersion_isVersioning prices later).offer prepared later demand with
    | none => none
    | some route =>
      match route.region.attempt prepared.input with
      | .committed artifact => some (route.region.decode artifact).1
      | .declined _ => none
open Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipe.Examples (offered)

protected def counted (changed : Key) (fuel : Nat) : Option Nat := offered changed fuel .count
open Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipe.Examples (counted)
protected def presence (changed : Key) (fuel : Nat) : Option Bool := offered changed fuel .presence

protected def withFallback (changed : Key) (fuel : Nat) : Option Nat := do
  let site ← reached fuel
  let prepared := input changed site
  let routes := [recipe (saved changed site) countingVersion_isVersioning prices later]
  let report := Mettapedia.GSLT.Dynamics.ObservationQualified.RegionRecipes.execute routes prepared later .count
  pure report.1
open Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipe.Examples (withFallback)

theorem repeat_reaches_the_counted_recipe :
    counted 2 3 = some 8 ∧ Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipe.Examples.presence 2 3 = some true := by decide +kernel

theorem same_table_reads_the_new_continuation :
    counted 1 3 = some 0 ∧ Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipe.Examples.presence 1 3 = some false := by decide +kernel

theorem first_call_and_changed_capture_do_not_commit :
    counted 2 0 = none ∧ counted 0 3 = none := by decide +kernel

theorem rejected_table_uses_the_current_source :
    counted 0 3 = none ∧ withFallback 0 3 = some 0 := by decide +kernel

theorem actual_table_refuses_order_observers :
    (offered 2 3 .first).isNone = true ∧ (offered 2 3 .ordered).isNone = true ∧
      (offered 2 3 .timed).isNone = true := by decide +kernel

end Mettapedia.Machines.TIsa.Derivation.Conditions.TableRecipe.Examples
