module

import Mettapedia.OSLF.MeTTaIL.StructuralDescentScheduledExecution
import Mettapedia.OSLF.MeTTaIL.GeneralRuleBindingInference

/-! # Column sorts in scheduled relation premises -/

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.GeneralPremise.ColumnScopeControls

open Syntax RuleBinding ScopedRuleMatching
open Mettapedia.GSLT.LanguageDef.WellSorted

private def term : TypeExpr := .base "Term"
private def name : TypeExpr := .base "Name"

private def expected : MatchingScope := ⟨[term, name], [], term⟩

private def accepted : Option MatchingScope → Bool
  | none => true
  | some scope => decide (scope = expected)

/-- An ordinary match is allowed at a declared scope when it has the selected
binder context and column sort. The raw interpretation accepts any scope. -/
private abbrev meaning : MatchingInterpretation GeneralScopedMatchMachine.BagChoice :=
  { ordinaryInterpretation with
    InputAt := fun request scope => accepted scope = true ∧ ordinaryInterpretation.Input request
    MatchesAt := fun request trace final scope =>
      accepted scope = true ∧ ordinaryInterpretation.Matches request trace final
    extensionAt := fun matched => ordinaryInterpretation.extension matched.2 }

private def service : MatchingExecution where
  Choice := GeneralScopedMatchMachine.BagChoice
  meaning := meaning
  State := Option GeneralScopedMatchMachine.State
  Answer := GeneralScopedMatchMachine.Answer
  assignment := GeneralScopedMatchMachine.Answer.assignment
  trace := GeneralScopedMatchMachine.Answer.trace
  start := fun request scope => if accepted scope then some (GeneralScopedMatchMachine.start request) else none
  tick := fun request state _ => state.map (GeneralScopedMatchMachine.tick request)
  answers := fun state => (state.map GeneralScopedMatchMachine.State.answers).getD []
  complete := fun state => (state.map GeneralScopedMatchMachine.complete).getD true
  Reachable := fun request state scope =>
    match state with
    | none => accepted scope = false
    | some state => accepted scope = true ∧ GeneralScopedMatchMachine.Reachable request state
  start_reachable := by
    intro request scope
    by_cases allowed : accepted scope = true
    · simp [allowed, GeneralScopedMatchMachine.Reachable.start]
    · simp [allowed]
  tick_reachable := by
    intro request state scope reached
    cases state with
    | none => exact reached
    | some state => exact ⟨reached.1, GeneralScopedMatchMachine.reachable_tick reached.2⟩
  answers_sound := by
    intro request state scope reached answer member
    cases state with
    | none => cases member
    | some state => exact ⟨reached.1, GeneralScopedMatchMachine.answers_sound reached.2 member⟩
  acceptsInput := fun request actual scope => accepted scope && (actual == request.target)
  input_sound := by
    intro request actual scope read same
    obtain ⟨scopeOK, exactInput⟩ := (Bool.and_eq_true _ _).mp same
    refine ⟨scopeOK, ?_⟩
    simpa only [beq_iff_eq.mp exactInput] using read
  input_complete := by
    rintro request scope ⟨scopeOK, read⟩
    exact ⟨request.target, read, by simp [scopeOK]⟩

private def unit : Pattern := .apply "Unit" []

private def rule : RewriteRule where
  name := "ask"
  typeContext := [("X", term)]
  left := .apply "Unit" []
  right := .fvar "X"
  premises := [.relationQuery "value" [.fvar "X"]]

private def language : LanguageDef.Source :=
  { LanguageDef.Source.empty "column-scope" with
    types := ["Term", "Name"]
    terms := [
      { label := "Unit", category := "Term", params := [], syntaxPattern := [] },
      { label := "Unit", category := "Name", params := [], syntaxPattern := [] }]
    rewrites := [rule] }

private def dynamicTable : DynamicProvider where
  Source := fun relation _ rows => relation = "value" ∧ rows = [[unit]]
  rows? := fun relation _ => if relation = "value" then some [[unit]] else none
  rows_exact := by intro relation arguments rows; by_cases h : relation = "value" <;> simp [h, eq_comm]

private def environment (type : TypeExpr) (dynamic : Bool) : Environment where
  language := language
  free := FreeTypeContext.empty
  provider := {
    signatures := [⟨"value", [type], [.output]⟩]
    rows := if dynamic then [] else [⟨"value", [unit]⟩]
    dynamicRelations := if dynamic then ["value"] else []
  }
  specifications := [(0, GeneralRuleBindingInference.inferredSpec rule)]
  dynamic := if dynamic then dynamicTable else DynamicProvider.empty

private def observations (matcher : MatchingExecution) (type : TypeExpr)
    (bound : List TypeExpr) (dynamic : Bool) : Nat × Bool :=
  let env := environment type dynamic
  let goal : StructuralDescent.Scheduled.Goal := .root 2 bound term unit 0
  let result := StructuralDescent.Scheduled.run env goal 64
    (StructuralDescent.Scheduled.start env goal matcher)
  (result.answers.length, Scheduler.complete result)

theorem provider_columns_control_matchers :
    observations service term [term, name] false = (1, true) ∧
    observations service term [term, name] true = (1, true) ∧
    observations service name [term, name] false = (0, true) ∧
    observations service name [term, name] true = (0, true) ∧
    observations service term [name, term] false = (0, true) ∧
    observations MatchingExecution.ordinary name [term, name] false = (1, true) ∧
    observations MatchingExecution.ordinary term [name, term] false = (1, true) := by
  decide +kernel

#print axioms provider_columns_control_matchers

end Mettapedia.OSLF.MeTTaIL.GeneralPremise.ColumnScopeControls
