module

public import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports
public import Mettapedia.Machines.TIsa.Derivation.Conditions.Unmatched

/-!
# PeTTa on the machine: a finishing batch

PeTTa returns its answers as one batch when the outer continuation finishes
(`EvaluationObservations.petta_finishing_batch`). This module runs that evaluation on the machine with
PeTTa's 41 rules, from the store holding the configuration that finishes a sequence with the answer
`done`.

* `finishing_checked`: the machine computes, by its own evaluator, that from the start store its one
  firing publishes the store holding the returned configuration (`start_fires`), that nothing fires
  there (`finish_stuck`), and that every rule with conditions has a first premise clashing with both
  rows. The check is decided by evaluation, on the rule list PeTTa's authored presentation lowers
  to.
* So **the empty answers are sound and complete** at every store the machine reaches
  (`complete_reached`), and `petta_finishing_on_machine`: **the machine reports the batch**: at the
  timed demand, `[[done]]`, the trace PeTTa's evaluation reports.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports.PeTTaExample

open Mettapedia.GSLT.Contracts.OccurrenceExecution (completed readCompleted reports ofTerm)
open Mettapedia.Machines.TIsa.Derivation (Store publish)
open Mettapedia.Machines.TIsa.Derivation.Conditions (Fires fires_iff CompleteAt firings)
open Mettapedia.Machines.TIsa.Derivation.Conditions.Rows (Bindings matcher semantics answers machineSystem
  clash extend_none_of_clash completeAt_of_unmatched noAnswers noAnswers_sound)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.Compilation.Uniform
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (RuleWithCondition relationGraph)
open EvaluationObservations (pettaView pettaEmit)

/-- Rows with unknowns. -/
local notation "RTm" => RuleSyntax.Presentation.Schematic.Tm

/-- The answer. -/
def done : Atom := .symbol "done"

/-- The configuration that finishes a sequence with the answer `done`. -/
def start : Eval.Configuration := ⟨Effects.empty, .sequence [] [done], [], [], []⟩

/-- The configuration that has returned the answer `done`. -/
def finish : Eval.Configuration := ⟨Effects.empty, .returned [done], [], [], []⟩

/-- The store holding the start configuration. -/
def startStore : Store Expr := single (PeTTaLiveOnTheStep.configurationCode start [])

/-- The store holding the returned configuration, as the machine publishes it. -/
def finishStore : Store Expr := ⟨[(1, PeTTaLiveOnTheStep.configurationCode finish [])], 2⟩

/-- The stores the machine's firings publish from a store. -/
def successors (rules : List (RuleWithCondition ℕ RTm)) (s : Store Expr) : List (Store Expr) :=
  (firings matcher (answers noAnswers) rules s).map fun f => publish s f.2.base

/-- The run and the clashes, as one computation over a rule list. -/
def finishingCheck (rules : List (RuleWithCondition ℕ RTm)) : Bool :=
  successors rules startStore == [finishStore] && (successors rules finishStore).isEmpty &&
    rules.all fun ρ => ρ.conditions.isEmpty ||
      match ρ.rule.body.take with
      | p :: _ => clash p (PeTTaLiveOnTheStep.configurationCode start []) &&
          clash p (PeTTaLiveOnTheStep.configurationCode finish [])
      | [] => false

/-- **The machine's run on the rules PeTTa's presentation lowers to**, decided by evaluation. -/
theorem finishing_checked_compiled :
    (match QueryRulesOnTheStep.compile EvalOnTheStep.inputs ConfigurationLanguageDef.language with
      | .ok rules => finishingCheck (rules.map PeTTaLiveOnTheStep.scopeRule)
      | .error _ => false) = true := by
  decide +kernel

theorem finishing_checked : finishingCheck PeTTaLiveOnTheStep.rules = true := by
  have checked := finishing_checked_compiled
  rw [EvalOnTheStep.compiledRules_compiled] at checked
  exact checked

theorem fires_iff_successor (s s' : Store Expr) :
    Fires matcher (answers noAnswers) PeTTaLiveOnTheStep.rules s s' ↔
      s' ∈ successors PeTTaLiveOnTheStep.rules s := by
  rw [fires_iff]
  simp only [successors, List.mem_map]
  constructor
  · rintro ⟨f, inside, rfl⟩
    exact ⟨f, inside, rfl⟩
  · rintro ⟨f, inside, rfl⟩
    exact ⟨f, inside, rfl⟩

theorem successors_start : successors PeTTaLiveOnTheStep.rules startStore = [finishStore] := by
  have checked := finishing_checked
  simp only [finishingCheck, Bool.and_eq_true, beq_iff_eq] at checked
  exact checked.1.1

theorem successors_finish : successors PeTTaLiveOnTheStep.rules finishStore = [] := by
  have checked := finishing_checked
  simp only [finishingCheck, Bool.and_eq_true, List.isEmpty_iff] at checked
  exact checked.1.2

/-- **The machine's run**: one firing from the start store publishes the returned configuration. -/
theorem start_fires : Fires matcher (answers noAnswers) PeTTaLiveOnTheStep.rules startStore finishStore :=
  (fires_iff_successor _ _).mpr (by rw [successors_start]; exact List.mem_singleton_self _)

/-- **Nothing fires at the returned configuration.** -/
theorem finish_stuck (s' : Store Expr) :
    ¬ Fires matcher (answers noAnswers) PeTTaLiveOnTheStep.rules finishStore s' := by
  rw [fires_iff_successor, successors_finish]
  simp

theorem reached_cases {s : Store Expr}
    (reached : Relation.ReflTransGen (Fires matcher (answers noAnswers) PeTTaLiveOnTheStep.rules) startStore s) :
    s = startStore ∨ s = finishStore := by
  induction reached with
  | refl => exact Or.inl rfl
  | tail _ fired ih =>
      rcases ih with rfl | rfl
      · rw [fires_iff_successor, successors_start, List.mem_singleton] at fired
        exact Or.inr fired
      · exact absurd fired (finish_stuck _)

/-- **No rule with conditions reaches its conditions at the stores the machine reaches**, so the empty
answers are complete there. -/
theorem complete_reached (s : Store Expr)
    (reached : Relation.ReflTransGen (Fires matcher (answers noAnswers) PeTTaLiveOnTheStep.rules) startStore s) :
    CompleteAt semantics (answers noAnswers) (relationGraph PeTTaLiveOnTheStep.operations)
      PeTTaLiveOnTheStep.rules s := by
  have checked := finishing_checked
  simp only [finishingCheck, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.isEmpty_iff] at checked
  apply completeAt_of_unmatched
  intro ρ listed conditioned
  rcases checked.2 ρ listed with none | clashing
  · exact absurd none conditioned
  · split at clashing
    · rename_i p rest takeEq
      simp only [Bool.and_eq_true] at clashing
      refine ⟨p, rest, takeEq, fun x inside => ?_⟩
      rcases reached_cases reached with rfl | rfl
      · simp only [startStore, single, List.mem_singleton] at inside
        subst inside
        exact extend_none_of_clash [] clashing.1
      · simp only [finishStore, List.mem_singleton] at inside
        subst inside
        exact extend_none_of_clash [] clashing.2
    · cases clashing

/-- **The machine, running PeTTa's rules, reports the finishing batch**: from the store holding the
configuration that finishes a sequence with `done`, at the timed demand it reports `[[done]]`. -/
theorem petta_finishing_on_machine :
    reports (readCompleted (sys := machineSystem noAnswers PeTTaLiveOnTheStep.rules)
      (ofTerm pettaStoreShows pettaView) (·.isSome = true) pettaEmit startStore) .timed [[done]] :=
  (petta_machine_reports_iff noAnswers (noAnswers_sound _) start []
    (NamedSpaces.Store.new_emptyTail [] []) (fun _ _ => rfl) complete_reached .timed [[done]]).mp
    (EvaluationObservations.petta_finishing_batch Effects.empty [done])

end Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports.PeTTaExample
