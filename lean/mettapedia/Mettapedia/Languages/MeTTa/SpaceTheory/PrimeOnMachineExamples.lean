module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PrimeOnMachine
public import Mettapedia.Languages.MeTTa.SpaceTheory.PrimeOnTransformExamples

/-! Tests at the shared machine boundary, including actual cursor execution. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PrimeOnMachine.Examples

open Mettapedia.GSLT
open Contracts.OccurrenceExecution
open Contracts.OccurrenceObservers (Demand Result)
open Mettapedia.Machines.BranchLocalNeed
open CallTimeChoice (Outcome Store Comp Program)
open CallTimeChoiceInstructions.Controls (effectful twice pair)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NeedMachine (Row metadataAt)

def inspect (r : CallTimeChoice.Result) : Outcome × List Nat :=
  (r.1, r.2.trace)

def reportsWithTrace (p : Program) (code : Comp) (demand : Demand)
    (answer : Result (Outcome × List Nat) demand) : Prop :=
  reports (readCompleted (sys := theory p) (ofTerm (Shows (p := p)) (PrimeOnTransform.view inspect))
    (fun out => out.isSome) settlingBatch (initial Store.empty [] code)) demand answer

private theorem transform_iff (p : Program) (code : Comp) (demand : Demand)
    (answer : Result (Outcome × List Nat) demand) :
    reportsWithTrace p code demand answer ↔ PrimeOnTransform.Examples.reportsWithTrace p code demand answer :=
  (prime_machine_reports_iff p Store.empty [] code inspect demand answer).symm.trans
    (PrimeOnTransform.prime_reports_iff p Store.empty [] code inspect demand answer)

theorem duplicate_answers :
    reportsWithTrace [] (.choose (.ret (.sym 1)) (.ret (.sym 1))) .ordered
      [(.ok (.sym 1), []), (.ok (.sym 1), [])] :=
  (transform_iff _ _ _ _).mpr PrimeOnTransform.Examples.duplicate_answers

theorem no_deduplicating_answers :
    ¬ reportsWithTrace [] (.choose (.ret (.sym 1)) (.ret (.sym 1))) .ordered [(.ok (.sym 1), [])] :=
  fun fired => PrimeOnTransform.Examples.no_deduplicating_answers ((transform_iff _ _ _ _).mp fired)

theorem reused_need_emits_once :
    reportsWithTrace [] (.need effectful twice) .ordered [(.ok (pair (.sym 1) (.sym 1)), [9])] :=
  (transform_iff _ _ _ _).mpr PrimeOnTransform.Examples.reused_need_emits_once

theorem need_cannot_replay_the_effect :
    ¬ reportsWithTrace [] (.need effectful twice) .ordered [(.ok (pair (.sym 1) (.sym 1)), [9, 9])] :=
  fun fired => PrimeOnTransform.Examples.need_cannot_replay_the_effect ((transform_iff _ _ _ _).mp fired)

def emitAndReturn : Comp := .emit 7 (.ret (.sym 8))

theorem emit_reports_at_two_ticks :
    reportsWithTrace [] emitAndReturn .timed [[], [(.ok (.sym 8), [7])]] :=
  (transform_iff _ _ _ _).mpr PrimeOnTransform.Examples.emit_and_return_timed

theorem emit_cannot_report_at_one_tick :
    ¬ reportsWithTrace [] emitAndReturn .timed [[(.ok (.sym 8), [7])]] :=
  fun fired => PrimeOnTransform.Examples.emit_and_return_cannot_complete_one_tick_early
    ((transform_iff _ _ _ _).mp fired)

abbrev Raw := Mettapedia.Machines.TIsa.Derivation.Store Row

def run (n : Nat) : Option Raw :=
  (List.replicate n ()).foldlM (fun before _ => runFiring? [] 1000 0 before)
    (initial Store.empty [] emitAndReturn).val

def complete? (store : Raw) : Bool :=
  let wanted : Row := .control 2 (.returned [(.ok (.sym 8), 1)] [])
  store.occurrences.any (fun o => decide (o.2 = wanted)) &&
    decide (metadataAt (store.occurrences.map Prod.snd) 1 = some (0,[7]))

/-- The executable cursor runs the edit request, begin, finish, commit and
return. The physical execution takes five firings, not two. -/
theorem executes_all_five_firings : (run 5).map complete? = some true := by
  decide +kernel

theorem first_four_firings_do_not_return : (run 4).map complete? = some false := by
  decide +kernel

end Mettapedia.Languages.MeTTa.SpaceTheory.PrimeOnMachine.Examples
