module

public import Mettapedia.OSLF.MeTTaIL.GeneralPremiseExecutionFrames
public import Mettapedia.OSLF.MeTTaIL.GeneralPremiseQuery
public import Mettapedia.OSLF.MeTTaIL.GeneralScopedMatchMachineCorrectness

/-!
# Small-step execution of typed authored premises

Root matching, provider queries, quantified bodies and child firing searches
are retained as actual continuations. A machine tick advances one explicit
frame or one embedded matcher/query transition. Child declarations are
visited below the actual caller's declaration position. The result carries
its independently constructed semantic certificate.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.GeneralPremise.Execution

open Syntax RuleBinding ScopedRuleMatching
open Mettapedia.GSLT.LanguageDef.WellSorted

def delivered (environment : Environment) (outer : Goal) {goal : Goal}
    (result : Result environment goal) (continuation : Continuation environment goal outer) :
    Scheduler.Expansion (Task environment outer) (Result environment outer) Obligation :=
  match continuation with
  | .done _ => { answers := [result] }
  | .nextPremise context premise premises initial tail =>
      match result with
      | .premise assignment event valid =>
          { tasks := [.evaluate (.premises context.next premises assignment)
              (.prepend context premise premises initial assignment event valid tail)] }
  | .prepend _ _ _ _ _ event head tail =>
      match result with
      | .premises assignment events valid =>
          { tasks := [.deliver (.premises assignment (event :: events) (.cons head valid)) tail] }
  | .quantifier context _ _ _ _ kind _ read tail =>
      match result with
      | .quantified assignment events valid =>
          { tasks := [.deliver (.premise assignment
              (.quantified context.premiseIndex context.quantifierDepth kind events)
              (.quantified read valid)) tail] }
  | .element context parameter body index element elements initial localTyped tail =>
      match result with
      | .premise assignment event valid =>
          { tasks := [.evaluate
              (.quantified context parameter body (index + 1) elements
                initial)
              (.prependElement context parameter body index element elements initial assignment
                event localTyped valid tail)] }
  | .prependElement _ _ _ index element _ _ _ event localTyped head tail =>
      match result with
      | .quantified assignment events valid =>
          { tasks := [.deliver
              (.quantified assignment ((index, element, [event]) :: events) (.cons localTyped head valid)) tail] }
  | .rootBody bound type _ index rule spec declared specified admitted sorted trace captured
      matched capturedTyped tail =>
      match result with
      | .premises completed events valid =>
          match converted : reductWith? (ScopedReflectiveExecution.binderOperation
              environment.reflection rule) rule spec bound.length completed with
          | none => { unresolved := [.targetProjection index] }
          | some target =>
              if checked : checkOpenPatternWellSorted environment.language environment.free
                  bound type target then
                { tasks := [.deliver (.root trace captured completed events target
                    (.fire declared specified admitted sorted matched capturedTyped valid
                      converted (checkOpenPatternWellSorted_sound checked))) tail] }
              else {}
  | .searchedRoot _ _ _ index _ earlier tail =>
      match result with
      | .root trace captured completed events target valid =>
          { tasks := [.deliver (.steps index trace captured completed events target earlier valid) tail] }
  | .stepped call tail =>
      match result with
      | .steps index trace captured completed events target _ valid =>
          let request : GeneralScopedMatchMachine.Request :=
            ⟨call.context.rule, call.context.spec, call.context.bound.length, call.context.site 1,
              [], call.binders.length, call.initial, call.targetSchema, target⟩
          { tasks := [.targetMatch {
              call := call
              index := index
              trace := trace
              captured := captured
              completed := completed
              history := events
              target := target
              valid := valid
              state := GeneralScopedMatchMachine.start request
              reachable := .start
              cursor := 0
              tail := tail }] }

/-- A scoped table request may return new assignments. An input
test can only succeed with the incoming assignment, fail, or leave
an obligation if its subject cannot yet be read. -/
def evaluateCall (environment : Environment) (outer : Goal) (context : Context)
    (call : OrderedQueries.Call) (initial : Assignment)
    (tail : Continuation environment (.premise context call.source initial) outer) :
    Scheduler.Expansion (Task environment outer) (Result environment outer) Obligation :=
  match call with
  | .table relation arguments =>
      let request : Query.Request := ⟨context, relation, arguments, initial⟩
      { tasks := [.query request (Query.start environment request) 0 tail] }
  | .input name term =>
      match read : freshnessSubject? context.rule context.spec context.bound context.premiseIndex
          context.quantifierDepth initial ⟨name,term⟩ with
      | none => { unresolved := [.freshnessProjection context.premiseIndex context.quantifierDepth] }
      | some (atom, subject) =>
          if checked : Substitution.isFresh atom subject then
            { tasks := [.deliver (.premise initial
                (.freshness context.premiseIndex context.quantifierDepth atom subject)
                (.freshness read ((syntactic_freshness_iff atom subject).mp checked))) tail] }
          else {}

def evaluatePremise (environment : Environment) (outer : Goal) (context : Context)
    (premise : Premise) (initial : Assignment)
    (tail : Continuation environment (.premise context premise initial) outer) :
    Scheduler.Expansion (Task environment outer) (Result environment outer) Obligation :=
  match premise with
  | OrderedQueries.Call.source (.table name args) =>
      evaluateCall environment outer context (.table name args) initial tail
  | OrderedQueries.Call.source (.input name term) =>
      evaluateCall environment outer context (.input name term) initial tail
  | .forAll collection parameter body =>
      match read : finiteCollection? context.bound.length initial collection with
      | none => { unresolved := [.collectionProjection context.premiseIndex context.quantifierDepth collection] }
      | some (kind, elements) =>
          { tasks := [.evaluate (.quantified context parameter body 0 elements initial)
              (.quantifier context collection parameter body initial kind elements read tail)] }
  | .congruence source target =>
      match typed : sourceType? environment.language context.rule source with
      | none => { unresolved := [.stepSort context.premiseIndex context.quantifierDepth] }
      | some type =>
          match interpreted : instantiateAt? context.rule context.spec context.bound.length
              (context.site 0) [] 0 initial source with
          | none => { unresolved := [.stepProjection context.premiseIndex context.quantifierDepth] }
          | some actualSource =>
              let call : StepCall environment := {
                context := context
                premise := .congruence source target
                initial := initial
                binders := []
                type := type
                source := actualSource
                targetSchema := target
                conclude := fun _ _ _ _ _ _ _ _ child matching finalTyped =>
                  .step typed interpreted child matching finalTyped }
              { tasks := [.evaluate (.steps context.bound type actualSource context.ruleIndex)
                  (.stepped call tail)] }
  | .scopedStep step =>
      match interpreted : instantiateAt? context.rule context.spec context.bound.length
          (context.site 0) [] step.binders.length initial step.source with
      | none => { unresolved := [.stepProjection context.premiseIndex context.quantifierDepth] }
      | some actualSource =>
          let call : StepCall environment := {
            context := context
            premise := .scopedStep step
            initial := initial
            binders := step.binders
            type := step.resultType
            source := actualSource
            targetSchema := step.target
            conclude := fun _ _ _ _ _ _ _ _ child matching finalTyped =>
              .scopedStep interpreted child matching finalTyped }
          { tasks := [.evaluate
              (.steps (step.binders ++ context.bound) step.resultType actualSource context.ruleIndex)
              (.stepped call tail)] }

/-- A queried leaf of an issued clause preserves the entire scheduler
expansion, including suspended requests and the typed continuation. -/
theorem evaluate_issued (environment : Environment) (outer : Goal) (context : Context)
    {k : Nat} {p : Premise} (safe : OrderedQueries.avoids k p)
    {call : OrderedQueries.Call}
    (issued : (OrderedQueries.Condition.issue k p).query? k = some call)
    (initial : Assignment) (tail : Continuation environment (.premise context p initial) outer) :
    ∃ h : p = call.source, evaluatePremise environment outer context p initial tail =
      evaluateCall environment outer context call initial (h ▸ tail) := by
  rw [OrderedQueries.Condition.query_issue safe] at issued
  have eq : p = call.source := by cases p <;> cases issued <;> rfl
  subst p
  exact ⟨rfl, by cases call <;> rfl⟩

def evaluateRoot (environment : Environment) (outer : Goal) (bound : List TypeExpr)
    (type : TypeExpr) (source : Pattern) (index : Nat)
    (tail : Continuation environment (.root bound type source index) outer) :
    Scheduler.Expansion (Task environment outer) (Result environment outer) Obligation :=
  match declared : environment.language.rewrites[index]? with
  | none => { unresolved := [.ruleUnavailable index] }
  | some rule =>
      match specified : specification? environment index with
      | none => { unresolved := [.bindingUnavailable index] }
      | some spec =>
          if admitted : admittedFor rule spec then
            if checked : checkOpenPatternWellSorted environment.language environment.free bound type source then
              let request : GeneralScopedMatchMachine.Request :=
                ⟨rule, spec, bound.length, .left, [], 0, [], rule.left, source⟩
              { tasks := [.rootMatch {
                  bound := bound
                  type := type
                  source := source
                  index := index
                  rule := rule
                  spec := spec
                  declared := declared
                  specified := specified
                  admitted := admitted
                  sorted := checkOpenPatternWellSorted_sound checked
                  state := GeneralScopedMatchMachine.start request
                  reachable := .start
                  cursor := 0
                  tail := tail }] }
            else { unresolved := [.sourceRejected index] }
          else { unresolved := [.bindingRejected index] }

def evaluate (environment : Environment) (outer : Goal) (goal : Goal)
    (tail : Continuation environment goal outer) :
    Scheduler.Expansion (Task environment outer) (Result environment outer) Obligation :=
  match goal with
  | .premise context premise initial => evaluatePremise environment outer context premise initial tail
  | .premises context premises initial =>
      match premises with
      | [] => { tasks := [.deliver (.premises initial [] .nil) tail] }
      | premise :: premises =>
          { tasks := [.evaluate (.premise context premise initial)
              (.nextPremise context premise premises initial tail)] }
  | .quantified context parameter body index elements initial =>
      match elements with
      | [] => { tasks := [.deliver (.quantified initial [] .nil) tail] }
      | element :: elements =>
          let assignment := bindParameter parameter (localValue context.bound element) initial
          if checked : checkTypedAssignment environment context.quantified assignment then
            { tasks := [.evaluate (.premise context.quantified body assignment)
                (.element context parameter body index element elements initial
                  (checkTypedAssignment_sound checked) tail)] }
          else { unresolved := [.quantifiedAssignment context.premiseIndex context.quantifierDepth index] }
  | .root bound type source index => evaluateRoot environment outer bound type source index tail
  | .steps bound type source limit => { tasks := [.scanChildren bound type source limit 0 tail] }

def expandQuery (environment : Environment) (outer : Goal) (request : Query.Request)
    (state : Query.State environment request) (cursor : Nat)
    (tail : Continuation environment
      (.premise request.context (.relationQuery request.relation request.arguments) request.initial) outer) :
    Scheduler.Expansion (Task environment outer) (Result environment outer) Obligation :=
  match _found : state.answers[cursor]? with
  | some answer =>
      { tasks := [
          .deliver (.premise answer.assignment
            (.query request.context.premiseIndex request.context.quantifierDepth
              answer.rowIndex answer.origins) (.query answer.valid)) tail,
          .query request state (cursor + 1) tail] }
  | none =>
      if state.agenda.isEmpty then { unresolved := state.unresolved.map Obligation.query }
      else { tasks := [.query request (Query.tick environment request state) cursor tail] }

def expandRootMatch (environment : Environment) (outer : Goal)
    (frame : RootMatchFrame environment outer) :
    Scheduler.Expansion (Task environment outer) (Result environment outer) Obligation :=
  match found : frame.state.answers[frame.cursor]? with
  | some answer =>
      let context : Context := ⟨frame.index, frame.rule, frame.spec, frame.bound, 0, 0⟩
      let tail := Task.rootMatch { frame with cursor := frame.cursor + 1 }
      if checked : checkTypedAssignment environment context answer.assignment then
        have valid := GeneralScopedMatchMachine.answers_sound frame.reachable
          (List.mem_of_getElem? found)
        { tasks := [
            .evaluate (.premises context frame.rule.premises answer.assignment)
              (.rootBody frame.bound frame.type frame.source frame.index frame.rule frame.spec
                frame.declared frame.specified frame.admitted frame.sorted answer.trace answer.assignment
                valid (checkTypedAssignment_sound checked) frame.tail), tail] }
      else { tasks := [tail] }
  | none =>
      if GeneralScopedMatchMachine.complete frame.state then {}
      else
        let request : GeneralScopedMatchMachine.Request :=
          ⟨frame.rule, frame.spec, frame.bound.length, .left, [], 0, [], frame.rule.left, frame.source⟩
        { tasks := [.rootMatch { frame with
            state := GeneralScopedMatchMachine.tick request frame.state
            reachable := GeneralScopedMatchMachine.reachable_tick frame.reachable }] }

def expandTargetMatch (environment : Environment) (outer : Goal)
    (frame : TargetMatchFrame environment outer) :
    Scheduler.Expansion (Task environment outer) (Result environment outer) Obligation :=
  match found : frame.state.answers[frame.cursor]? with
  | some answer =>
      let tail := Task.targetMatch { frame with cursor := frame.cursor + 1 }
      if checked : checkTypedAssignment environment frame.call.context answer.assignment then
        have valid := GeneralScopedMatchMachine.answers_sound frame.reachable
          (List.mem_of_getElem? found)
        { tasks := [
            .deliver (.premise answer.assignment
              (.child frame.call.context.premiseIndex frame.call.context.quantifierDepth frame.index
                (frame.call.binders ++ frame.call.context.bound) frame.call.source frame.target
                frame.trace answer.trace frame.captured frame.completed frame.history)
              (frame.call.conclude _ _ _ _ _ _ _ _ frame.valid valid
                (checkTypedAssignment_sound checked))) frame.tail, tail] }
      else { tasks := [tail] }
  | none =>
      if GeneralScopedMatchMachine.complete frame.state then {}
      else
        let request : GeneralScopedMatchMachine.Request :=
          ⟨frame.call.context.rule, frame.call.context.spec, frame.call.context.bound.length,
            frame.call.context.site 1, [], frame.call.binders.length, frame.call.initial,
            frame.call.targetSchema, frame.target⟩
        { tasks := [.targetMatch { frame with
            state := GeneralScopedMatchMachine.tick request frame.state
            reachable := GeneralScopedMatchMachine.reachable_tick frame.reachable }] }

def expand (environment : Environment) (outer : Goal) : Task environment outer →
    Scheduler.Expansion (Task environment outer) (Result environment outer) Obligation
  | .evaluate goal tail => evaluate environment outer goal tail
  | .deliver result tail => delivered environment outer result tail
  | .query request state cursor tail => expandQuery environment outer request state cursor tail
  | .rootMatch frame => expandRootMatch environment outer frame
  | .targetMatch frame => expandTargetMatch environment outer frame
  | .scanChildren bound type source limit cursor tail =>
      if earlier : cursor < limit then
        { tasks := [
            .evaluate (.root bound type source cursor)
              (.searchedRoot bound type source cursor limit earlier tail),
            .scanChildren bound type source limit (cursor + 1) tail] }
      else {}

def start (environment : Environment) (goal : Goal) : State environment goal :=
  { agenda := [.evaluate goal (.done goal)] }

def tick (environment : Environment) (goal : Goal) (state : State environment goal) :
    State environment goal := Scheduler.tick (expand environment goal) state

def run (environment : Environment) (goal : Goal) (fuel : Nat) (state : State environment goal) :
    State environment goal := Scheduler.run (expand environment goal) fuel state

def complete (environment : Environment) (goal : Goal) (state : State environment goal) : Bool :=
  Scheduler.complete state

theorem run_add (environment : Environment) (goal : Goal) (first second : Nat)
    (state : State environment goal) :
    run environment goal (first + second) state =
      run environment goal second (run environment goal first state) :=
  Scheduler.run_add _ _ _ _

theorem receipts_prefix (environment : Environment) (goal : Goal) (fuel : Nat)
    (state : State environment goal) :
    Scheduler.Prefix state.answers (run environment goal fuel state).answers :=
  Scheduler.run_answers_prefix _ _ _

theorem work_add (environment : Environment) (goal : Goal) (first second : Nat)
    (state : State environment goal) :
    Scheduler.spent (expand environment goal) (first + second) state =
      Scheduler.spent (expand environment goal) first state +
      Scheduler.spent (expand environment goal) second (run environment goal first state) :=
  Scheduler.spent_add _ _ _ _

end Mettapedia.OSLF.MeTTaIL.GeneralPremise.Execution
