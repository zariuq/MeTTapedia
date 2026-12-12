module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineReachedSearch
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineDeclarationRead
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineBoundMetatype
-- Kernel cbv reduction needs List.mergeSort body from Init.Data.List.Sort.Basic.
import all Init.Data.List.Sort.Basic

/-! Separating cases for prepared and reached calls through one search. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineReachedSearchControls

open Mettapedia.Logic.LP (Subst)
open Mettapedia.Logic.ConstraintTypes (Trace)
open Mettapedia.Machines.OrderedProtocol.Offers
open IntrinsicTypeFacts (TypeTerm signature named)
open IndependentTypeOutput (elements row)
open MainlineCaptureEvidence (Carrier)
open MainlineLiveApplication (Ordinary Reached)
open MainlineOpenApplication (Answer Exit Plan)
open MainlineReachedDispatch (Registry)
open MainlineReachedSearch (Runtime Operands)
open MainlineTypedSearch (Evaluate Services Flow run)

abbrev World := Bool

inductive Fault where
  | query (issue : MainlineRecursiveTypeQuery.Issue)
  | raised

abbrev Result := Trace (Answer World) (Exit World Fault) String

inductive Goal where
  | marked | unmarked | registerAndRaise | exhausted | nestedExcess | commit

def pack (carrier : Carrier) : TypeTerm := row [named "partial", carrier.base, row carrier.bound]
def number (digits : String) : TypeTerm := .const (.number digits)
def returnedError : TypeTerm := row [named "Error", named "data"]
def cutOffSentinel : TypeTerm := named "impossible-later-answer"

def engine {R : Type} (emit : String → R → R) :
    MainlineClauseExecution.ProtocolServices Goal Goal World Fault R where
  packPartial := pack
  goal := fun _ goal state success pending saved fault _ session =>
    match goal with
    | .marked => if session.world then success state pending session else pending session
    | .unmarked => if session.world then pending session else success state pending session
    | .registerAndRaise => emit "register-new" (fault (.source .raised) {session with world := true})
    | .exhausted => fault (.unfoldingLimit session.world (row [named "exhausted"])) session
    | .nestedExcess => fault (.overapplication (named "inner") [1] 2) session
    | .commit => emit "cut" (success state saved session)
  eta := fun _ _ => Mettapedia.Machines.OrderedProtocol.done

def clause (name : String) (formals : List TypeTerm) (goals : List Goal) (result : TypeTerm) :
    MainlineBodyPlanning.Clause Goal Goal :=
  ⟨⟨name, formals, [], []⟩, .evaluated, [], ⟨goals, .value result, [result]⟩, .keep (.value result)⟩

def program : List (MainlineBodyPlanning.Clause Goal Goal) :=
  [clause "which-head" [] [] (named "old"),
   clause "which-head" [] [.marked] (named "new"),
   clause "which-head" [] [.unmarked] (named "missing"),
   clause "old" [] [] returnedError,
   clause "old" [] [.registerAndRaise] cutOffSentinel,
   clause "old" [] [] cutOffSentinel,
   clause "new" [] [] (number "42"),
   clause "typed" [.var 0] [] (number "42"),
   clause "exhausted" [] [.exhausted] cutOffSentinel,
   clause "nested-excess" [] [.nestedExcess] cutOffSentinel,
   clause "commits" [] [.commit] (number "1"),
   clause "commits" [] [] cutOffSentinel]

def registry (world : World) : Registry := fun name =>
  let arities := MainlineClauseExecution.equationArities (named name) program
  ⟨!arities.isEmpty && (name != "new" || world), arities, false, fun _ => false, fun _ => false, false⟩

def runtime : Runtime World Fault Result where
  registry := registry
  predicate := MainlineReachedSearch.clausePredicate 128 (engine Trace.effect) (fun _ => program)
  languageRaise := fun failed => match failed with | .raised => true | .query _ => false

inductive Code where
  | chooseHead
  | supplied (head : TypeTerm) (actuals : List TypeTerm)

def retryCall : TypeTerm := row [named "let", .var 0, row [named "which-head"], row [.var 0]]

def bad : TypeTerm := named "bad"
def typedCall (operand : TypeTerm) : TypeTerm := row [named "typed", operand]
def reduceCall (head : String) (actuals : List TypeTerm) : TypeTerm :=
  row [named "reduce", row (named head :: actuals)]

def declarations : List MainlineOpenTypeGuard.Annotation :=
  [⟨0, named "typed", row [named "->", named "Number", named "Number"]⟩]

/-- A finite source fragment for the controls. In the `let` the head of
the inner call is still a variable when that call is prepared. Its head
comes from a predicate goal, not a second translation of the application. -/
def compile (world : World) (live : List TypeTerm) (expression : TypeTerm) :
    Trace (Plan (Ordinary Code)) (Exit World Fault) Empty :=
  if expression = retryCall then .answer (.ordinary (.late .chooseHead)) .done
  else match elements expression with
    | some [head, operand] =>
      if head = named "reduce" then
        match elements operand with
        | some (target :: actuals) => .answer (.ordinary (.late (.supplied target actuals))) .done
        | _ => .answer (.ordinary (.other expression)) .done
      else if head = named "typed" then
        MainlineDeclarationRead.compile 128 (.source ∘ .query) (.openDeclaration world) 5
          ⟨.written head, [operand], (registry world "typed").inputArities⟩ live declarations none (.other expression)
      else .answer (.ordinary (.other expression)) .done
    | some [head] =>
      if decide (head = named "new") && !world then .answer (.ordinary (.fixedData (.supplied head []))) .done
      else .answer (.ordinary (.other expression)) .done
    | _ => .answer (.ordinary (.other expression)) .done

def operandGoals : Operands Code World Fault Result := fun _ live code =>
  match code with
  | .chooseHead =>
    bind (runtime.predicate live "which-head" []) fun head =>
      yieldOne ⟨.term head.value, [], head.world, live, head.bindings⟩
  | .supplied head actuals =>
    readWorld fun session => yieldOne ⟨.term head, actuals, session.world, live, Subst.id signature⟩

def sourceServices : Services (Ordinary Code) World Fault Result where
  translate := compile
  type := MainlineRecursiveTypeQuery.guard 128 7 (fun _ => []) (.source ∘ .query)
  metatype := MainlineBoundMetatype.query (fun _ _ => false)
  ordinary := fun _ live plan =>
    match plan with
    | .other expression =>
      match elements expression with
      | some [head] =>
        if head = named "new" then
          bind (runtime.predicate live "new" []) fun value =>
            yieldOne ⟨value.value, value.world, value.bindings, none⟩
        else readWorld fun session => yieldOne ⟨expression, session.world, Subst.id signature, none⟩
      | _ => readWorld fun session => yieldOne ⟨expression, session.world, Subst.id signature, none⟩
    | _ => refuse
  body := MainlineTypedSearch.clauseBody 128 (engine Trace.effect) (fun _ => program)
  packPartial := pack

def services : Services (Ordinary Code) World Fault Result :=
  MainlineReachedSearch.install sourceServices runtime operandGoals

def values (trace : Result) : List TypeTerm := trace.answers.map Answer.value
def eval (world : World) (term : TypeTerm) : Result := run services 8 world [] term

theorem reached_retry_keeps_earned_answers_and_sees_registration :
    let trace := eval false retryCall
    values trace = [returnedError, number "42"] ∧ trace.effects = ["register-new"] ∧
      trace.answers.map Answer.world = [false, true] ∧ trace.terminalFault.isNone = true := by
  decide +kernel

def frozenRegistry : Services (Ordinary Code) World Fault Result :=
  MainlineReachedSearch.install sourceServices {runtime with registry := fun _ => registry false} operandGoals

theorem reading_a_frozen_registry_publishes_data_instead :
    let trace := run frozenRegistry 8 false [] retryCall
    values trace = [returnedError, row [named "new"]] ∧ trace.effects = ["register-new"] ∧
      trace.terminalFault.isNone = true := by
  decide +kernel

def frozenOperands : Operands Code World Fault Result := fun reenter live code => match code with
  | .chooseHead => readWorld fun session =>
    let observed : MainlineClauseExecution.Values World Fault String :=
      MainlineClauseExecution.run 128 (engine Trace.effect) program session.world live (named "which-head") [] none
    pureTrace (Trace.ofAnswers (observed.answers.map fun offered =>
      ⟨.term offered.value, [], offered.world, live, offered.bindings⟩))
  | .supplied .. => operandGoals reenter live code

theorem buffering_operand_answers_before_the_call_loses_the_reached_answer :
    let trace := run (MainlineReachedSearch.install sourceServices runtime frozenOperands) 8 false [] retryCall
    values trace = [returnedError, row [named "missing"]] ∧ trace.effects = ["register-new"] := by
  decide +kernel

theorem written_and_reached_calls_use_their_own_guards :
    values (eval true (typedCall bad)) = [] ∧
      values (eval true (typedCall (number "5"))) = [number "42"] ∧
      values (eval true (reduceCall "typed" [bad])) = [number "42"] ∧
      (eval true (typedCall bad)).terminalFault.isNone = true := by
  decide +kernel

def observeHere (producer : Flow (Answer World) World Fault Result) (world : World) : Result :=
  observe (fun answer session => {answer with world := session.world})
    (fun delay session => .constraintDelay session.world delay) producer ⟨world, 0⟩

def executeHere (operands : Flow (Reached World) World Fault Result) (world : World) : Result :=
  observeHere (MainlineReachedSearch.execute runtime pack operands) world

def reached (name : String) (actuals : List TypeTerm := []) : Reached World :=
  ⟨.term (named name), actuals, false, [], Subst.id signature⟩

theorem prepared_data_keeps_its_plan_after_registration :
    let expression := row [named "new"]
    let translated := compile false [] expression
    let entered := MainlineTypedSearch.evaluate services 7
    let trace := observeHere (bind (pureTrace translated) (MainlineTypedSearch.runPlan services entered [])) true
    values trace = [expression] ∧ values (eval true expression) = [number "42"] := by
  decide +kernel

theorem an_invocation_reads_the_world_not_the_saved_operand_stamp :
    values (executeHere (yieldOne (reached "new")) true) = [number "42"] := by
  decide +kernel

theorem only_predicate_raises_are_handled :
    let second := yieldOne (reached "new")
    executeHere (raise (.source .raised)) true = .fault (.source .raised) ∧
    executeHere (alternative (yieldOne (reached "typed" [bad, bad])) second) true =
      .fault (.overapplication (named "typed") [1] 2) ∧
    values (executeHere (alternative (yieldOne (reached "nested-excess")) second) true) = [number "42"] ∧
    executeHere (alternative (yieldOne (reached "exhausted")) second) true =
      .fault (.unfoldingLimit true (row [named "exhausted"])) := by
  exact ⟨rfl, by cbv, by decide +kernel, by cbv⟩

theorem reached_predicate_cut_prunes_only_its_own_alternatives :
    let operands := alternative (yieldOne (reached "commits")) (yieldOne (reached "new"))
    let trace := executeHere operands true
    values trace = [number "1", number "42"] ∧ trace.effects = ["cut"] ∧
      trace.terminalFault.isNone = true := by
  decide +kernel

end Mettapedia.Languages.MeTTa.PeTTa.MainlineReachedSearchControls
