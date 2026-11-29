import Mettapedia.Machines.TIsa.Derivation.Conditions.ScopedTableRetention
import Mettapedia.Machines.TIsa.Derivation.Conditions.ScopedTableExamples

/-!
The table's four derivations of the entered call are kept across an
unrelated change. Editing the continuation reduces eight outcomes to four
without invalidating the table. Editing the entered call invalidates it.
-/

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.ScopedTableRetention.Examples

open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Presentation.Schematic (rowSig)
open RuleSyntax.ComputedConditions (Condition)
open NamesOnTheStep (Expr)
open Rows (Bindings matcher)
open ScopedCallTable (Request)
open ScopedTableExamples
open VersionedValidation AnswerTable

local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm
private abbrev Cell := List Expr
private abbrev Key := Fin 3

private def first : Cut 1 := 0
private def later : Cut 1 := 1

private def base : Key → Cell
  | 0 => [.sym 7, .sym 7, .sym 7, .sym 7]
  | 1 => [.sym 2, .sym 3]
  | _ => []

private def history (changed : Key) (replacement : Cell) : History 1 Key Cell :=
  fun now => if now.val = 0 then base else Function.update base changed replacement

private def lookup (request : Request rowSig Nat Nat) : ReadOnlyQuery.Program Key Cell (List Expr) :=
  match request.function, request.batch with
  | 17, [.const (.sym 11), .var _] => .read 0 .pure
  | 18, [.const (.sym 7), .var _] => .read 1 .pure
  | _, _ => .pure []

private def readQuestion : Query Nat RTm Bindings Expr Key Cell :=
  fun key => lookup (Request.ofCondition 5 key.condition key.2)

private theorem read_base (request : Request rowSig Nat Nat) :
    (ReadOnlyQuery.run base (lookup request)).answer = sourceRows request := by
  unfold lookup sourceRows
  split <;> split <;> simp_all [ReadOnlyQuery.run, base]

private theorem answers_at_first (changed : Key) (replacement : Cell) :
    snapshotAnswers source.table readQuestion (history changed replacement first) = source := by
  change (⟨source.table, fun c θ =>
    (ReadOnlyQuery.run base (lookup (Request.ofCondition 5 c θ))).answer⟩ : Answers Nat RTm Expr Bindings) =
    ⟨source.table, fun c θ => sourceRows (Request.ofCondition 5 c θ)⟩
  congr 1
  funext c θ
  exact read_base _

private def saved (changed : Key) (replacement : Cell) :=
  let facts := history changed replacement
  capture readQuestion facts id (countingVersion facts id) first (.ofCondition entered started.base.bindings)

private def answer (changed : Key) (replacement : Cell) : Option Nat :=
  offer (saved changed replacement) later finiteEntries 5 payload source.table matcher store entered started suffix
    (countMachine finite 2) (presenceMachine finite 2) .count

private def actual (changed : Key) (replacement : Cell) : Nat :=
  (solve matcher (snapshotAnswers source.table readQuestion (history changed replacement later))
    store (.condition entered :: suffix) started).length

theorem reuse_is_exact (changed : Key) (replacement : Cell)
    (accepted : (saved changed replacement).accepts later (.ofCondition entered started.base.bindings) = true) :
    answer changed replacement = some (actual changed replacement) := by
  unfold answer actual
  apply offered_count (saved changed replacement) later finiteEntries 5 payload source.table matcher store entered started suffix
    finite countingVersion_isVersioning
    ScheduleExamples.four_answers_reach_quiescence (presenceMachine finite 2) accepted (keys := [1])
      (by decide +kernel)
  rw [answers_at_first]
  exact covers_finite

theorem unrelated_edit_keeps_the_table :
    (saved 2 [.sym 99]).stamp = [(0, 0)] ∧ answer 2 [.sym 99] = some 8 := by
  decide +kernel

theorem table_survives_but_continuation_sees_the_edit :
    (saved 1 [.sym 2]).accepts later (.ofCondition entered started.base.bindings) = true ∧
    answer 1 [.sym 2] = some 4 ∧ actual 1 [.sym 2] = 4 := by
  decide +kernel

theorem relevant_edit_declines_without_guessing_an_answer :
    answer 0 [] = none ∧ actual 0 [] = 0 := by
  decide +kernel

theorem same_variant_does_not_establish_the_same_read_stamp :
    ScopedTableService.selector finiteEntries 5 (query 0 1) [(0, Rows.toGround (.sym 11))] = some [1] ∧
    (saved 2 [.sym 99]).accepts later (.ofCondition (query 0 1) [(0, Rows.toGround (.sym 11))]) = false := by
  decide +kernel

theorem retaining_the_table_does_not_supply_first :
    offer (saved 2 [.sym 99]) later finiteEntries 5 payload source.table matcher store entered started suffix
      (countMachine finite 2) (presenceMachine finite 2) .first = none := by
  decide +kernel

private def supported (changed : Key) (replacement : Cell) : Option Bool :=
  offer (saved changed replacement) later cyclicEntries 5 payload source.table matcher store entered started suffix
    (countMachine cyclic 4) (presenceMachine cyclic 1) .presence

theorem productive_support_uses_the_current_continuation :
    supported 2 [.sym 99] = some true ∧ supported 1 [] = some false := by
  decide +kernel

theorem retaining_a_productive_cycle_does_not_complete_its_count (fuel : Nat) :
    offer (saved 2 [.sym 99]) later cyclicEntries 5 payload source.table matcher store entered started suffix
      (countMachine cyclic fuel) (presenceMachine cyclic 1) .count = none := by
  rw [infinite_counts_exhaust cyclic 0 productive_cycle_has_infinite_derivations fuel]
  exact exhausted_counts_none (saved 2 [.sym 99]) later cyclicEntries 5 payload source.table matcher
    store entered started suffix _ _

end Mettapedia.Machines.TIsa.Derivation.Conditions.ScopedTableRetention.Examples
