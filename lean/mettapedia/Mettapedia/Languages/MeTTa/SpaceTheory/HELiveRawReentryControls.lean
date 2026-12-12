module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEquationFixtures
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls

/-!
# Raw function-to-range execution

A reached equation result installs a function with a chain. Its local
binder feeds a return, which is checked against the actual imported type
declaration. The original binding participates throughout. Re-entry at
an evaluated expression and at a retained literal type variable are
distinct from interpreting them at their erased or substituted syntax.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1600
set_option maxHeartbeats 1500000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Machines.ReadOnlyQuery (run)
open Mettapedia.Machines.ProgressObservation (observePath)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval (SelectedTypePolicy IsEmptyOrErrorRel IsErrorRel)
open Spec.Eval.Entry (Value Rel)
open Spec.Eval.Completed (Policy WorldEnvironment scopedLookup)
open Spec.Type.Presentation (TypeSubst)
open RecursiveTasks.Contextual (Continuation)
open HERawTypedPreparation (ReturnTo Presents CastReads)
open HELiveRawReturns (Session Site)
open HELiveRawBodies
open HERawFunctionFrames (Cursor Chain)
open HEImportedPullControls (a f x signature snapshot source thread)
open ScheduledAlternatives (Offer SourceStep Source)

protected def typestate := snapshot a 1 []
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (typestate)
protected def context := typestate.visible.node.toSpace typestate.visible.source
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (context)
protected def env : Environment Space Unit where
  toWorldEnvironment := .readOnly ⟨fun _ => .int 0,fun _ => .int 0,fun _ _ _ _ _ => False⟩
    {executable := fun _ => False,outcome := fun _ _ _ => False} scopedLookup
  equations := fun _ _ => HELiveRawEquationFixtures.authored []
  classes := fun _ _ => RawBindingReconciliation.structural
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (env)
protected def limits : HEPullRawCast.Limits := ⟨12,16⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (limits)
protected def casts : CastReads Unit := ⟨TypeSubst,source,limits,fun _ => typestate.read,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (casts)
protected def result : Value := .symbol "x"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (result)
protected def head : Value := .symbol "f"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (head)
protected def reach : HERawTypedPreparation.Site := ⟨[],["saved"],.active,head,[result],Atom.undefinedType⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (reach)
protected def target : ReturnTo := .operand ⟨reach,signature a⟩ head [] ⟨result,.ofAtom a⟩ []
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (target)
protected def site : Site Space Nat := ⟨0,target,context,[],[],none,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (site)
protected def scope : List String := ["saved"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (scope)
protected def start : Session Unit Nat := { ambient := (), names := thread, parentScope := fun _ => some scope }
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (start)
protected def original : Value := .expression .active [.symbol "f",.var "saved"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (original)
def demand : ReturnDemand := ⟨.expression [f,.symbol "written"],original,a,[],none⟩

protected def carried : Value := .symbol "kept"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (carried)
protected def group : RawBindingScopeExit.Class := ⟨["saved"],"saved",some carried⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (group)
protected def retained : RawBindingScopeExit.Frame := [group]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (retained)
protected def record := Bindings.empty.assign "saved" carried.erase
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (record)
protected def template : Value := .expression .active [.symbol "return",.var "binder"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (template)
protected def programArgs : List Atom := [.symbol "chain",x,.var "binder",template.erase]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (programArgs)
protected def program : Atom := .expression programArgs
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (program)
protected def function : Atom := .expression [.symbol "function",program]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (function)
protected def queryKey := "query-result#0"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (queryKey)
protected def mergedFrame : RawBindingScopeExit.Frame := [⟨[queryKey],queryKey,some (.ofAtom function)⟩,group]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (mergedFrame)
protected def hit : HERawSpaceQuery.Hit := ⟨0,.ofAtom function,mergedFrame⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (hit)
protected def chain : Chain := ⟨"binder",template,scope,.active⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (chain)
protected def first : Cursor := ⟨result,scope,[chain],.functionResult⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (first)
protected def terminal : Value := .expression .active [.symbol "return",result]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (terminal)
protected def last : Cursor := ⟨terminal,scope ++ scope,[],.functionResult⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (last)

private theorem presents : Presents record retained := by
  have same : RawBindingReadout.ofRecord record = RawBindingScopeExit.graph retained := by cbv
  refine ⟨by decide +kernel, ?_, fun name => congrArg (List.lookup name) same⟩
  intro found foundIn
  rcases List.mem_singleton.mp foundIn with rfl
  exact ⟨by decide +kernel,by decide +kernel⟩

protected def request := ReturnDemand.request demand scope result record
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (request)
protected def reached := (run typestate.read (HEPullRawCast.plan source limits request 24 thread)).answer.2
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (reached)
protected def finish : Session Unit Nat := {start with names := reached}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (finish)
private theorem typed_result : HEPullRawCast.Read typestate.read source limits request thread reached [(result,record)] := by
  apply (HEPullRawCast.read_exact _ _ _ _ _ _ _).mpr
  refine ⟨24,.selected (.matched a record []),?_,?_⟩ <;> cbv

private theorem cast_kind : Rel Policy.ready.reentry result.status result.erase demand.expected .cast := by
  simp only [result, demand, Value.status, Value.erase, Policy.ready]
  refine .cast (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty]) (.symbol "x") (by decide)
    (.inl ⟨"x",rfl⟩) ?_
  intro impossible
  cases impossible

protected abbrev Task := Work Space Nat
protected abbrev State := Session Unit Nat
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (State)
protected abbrev Conf := Source State HELiveRawReentryControls.Task Answer
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (Conf)
protected def instruction : ScheduledAlternatives.Instruction State HELiveRawReentryControls.Task Answer := Instruction env .ready (fun _ => casts) 16
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (instruction)
protected abbrev Path := Relation.ReflTransGen (SourceStep instruction)

private theorem pop {before after : State} {work : HELiveRawReentryControls.Task} {word : List (Offer HELiveRawReentryControls.Task Answer)}
    (ran : instruction work before word after) (older : List HELiveRawReentryControls.Task) :
    SourceStep instruction ⟨before,older ++ [work],[]⟩
      ⟨after,older ++ word.filterMap Offer.work?, word.filterMap Offer.answer?⟩ := by
  simpa only [ScheduledAlternatives.pushes_exact,List.nil_append] using
    (SourceStep.pop (waiting := older) (past := []) ran)

private theorem reads_body : instruction (.equationResult site demand hit) start
    [.pending (.produced site .typed demand .emitted (.ofAtom function) mergedFrame)] start :=
  Instruction.equationResult (work := hit) (receiver := .typed)

private theorem enters_function : instruction (.produced site .typed demand .emitted (.ofAtom function) mergedFrame) start
    [.pending (.functionBody site demand first retained)] start := by
  refine Instruction.emittedFunction (visible := scope) (activation := ⟨.pending first.atom,demand,first,[]⟩)
    (status := .active) (bodyStatus := .active)
    (children := programArgs.map Value.ofAtom) (schedule := ⟨[queryKey,"saved"],[⟨queryKey,["saved"]⟩]⟩) ?_ rfl ?_ ?_
  · cbv
  · cbv
  · exact (RawBindingScopeExit.exit_exact ..).mpr (by cbv)

private theorem finishes_child : instruction (.functionBody site demand first retained) start
    [.pending (.functionChild site demand first result retained)] start := by
  refine Instruction.bodyTerminal (schedule := ⟨scope,[]⟩) (body_depth_unbounded ..) ?_ ((RawBindingScopeExit.exit_exact ..).mpr ?_)
  · cbv
  · cbv

private theorem inherits_chain : instruction (.functionChild site demand first result retained) start
    [.pending (.functionBody site demand last retained)] start := by
  refine Instruction.chainNext (chain := chain) (remaining := [])
    (activation := ⟨.pending last.atom,demand,last,[]⟩) rfl ?_
  cbv

private theorem finishes_template : instruction (.functionBody site demand last retained) start
    [.pending (.functionChild site demand last terminal retained)] start := by
  refine Instruction.bodyTerminal (schedule := ⟨scope,[]⟩) (body_depth_unbounded ..) ?_ ((RawBindingScopeExit.exit_exact ..).mpr ?_)
  · cbv
  · cbv

private theorem exits_function : instruction (.functionChild site demand last terminal retained) start
    [.pending (.returned site demand result retained)] start := by
  exact Instruction.frameDone rfl rfl (ReturnDemand.complete_returns_without_reading_again _ _ _)

private theorem sees_parent : instruction (.returned site demand result retained) start
    [.pending (.entry site demand result retained)] start := by
  have step := Instruction.projectReturn (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := 16)
    (site := site) (demand := demand) (value := result) (frame := retained) (before := start)
    (visible := scope) (schedule := ⟨scope,[]⟩) (projected := result) (kept := retained) rfl
    ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have queued : afterReturn site demand result retained = [.pending (.entry site demand result retained)] := by cbv
  rw [queued] at step
  exact step

private theorem reads_range : instruction (.entry site demand result retained) start
    [.pending (.castReturn site (result,record))] finish := by
  exact Instruction.cast (visible := scope) (record := record) (word := [(result,record)]) cast_kind rfl presents typed_result

private theorem delivers : instruction (.castReturn site (result,record)) finish [.finished (.raw (result,retained))] finish := by
  refine Instruction.finishCast (visible := scope) (frame := retained) (schedule := ⟨scope,[]⟩) rfl presents
    ((RawBindingScopeExit.exit_exact ..).mpr ?_)
  cbv

protected def begins : Conf := ⟨start,[.equationResult site demand hit],[]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (begins)
protected def ends : Conf := ⟨finish,[],[.raw (result,retained)]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (ends)

theorem function_then_cast_retains_the_caller : HELiveRawReentryControls.Path begins ends := by
  have matched := pop reads_body []
  have body := pop enters_function []
  have child := pop finishes_child []
  have bind := pop inherits_chain []
  have template := pop finishes_template []
  have returned := pop exits_function []
  have parent := pop sees_parent []
  have checked := pop reads_range []
  have emitted := pop delivers []
  simp only [Offer.work?,Offer.answer?,List.filterMap_cons,List.filterMap_nil,List.nil_append] at matched body child bind template returned parent checked emitted
  exact ((((((((Relation.ReflTransGen.single matched).tail body).tail child).tail bind).tail template).tail returned).tail parent).tail checked).tail emitted

theorem function_and_range_run_as_transform_firings :
    ∃ (first last : Fired (ScheduledAlternatives.machine Continuation instruction)) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Continuation begins) ∧
      Represents last (ScheduledAlternatives.quiescent Continuation ends) ∧
      observePath (publication (ScheduledAlternatives.machine Continuation instruction)) path = [.raw (result,retained)] :=
  ScheduledAlternatives.source_run_fires Continuation function_then_cast_retains_the_caller

theorem a_plain_terminal_without_return_names_the_invocation :
    HERawFunctionFrames.complete demand.caller (.symbol "Empty") =
      .returned (.ofAtom (Atom.error demand.caller (.symbol "NoReturn"))) := by
  apply HERawFunctionFrames.complete_noninstruction _ (value := .symbol "Empty") (by cbv)
  intro _ impossible
  simp [Value.erase] at impossible

theorem a_chain_opens_only_the_rebuilt_ancestor :
    let held : Value := .expression .held [.symbol "Payload",.expression .held [.symbol "child"]]
    HERawFunctionFrames.fill "binder" held (.expression .held [.symbol "outer",.var "binder"]) =
      .expression .active [.symbol "outer",held] := by cbv

protected def frozen : Value := .expression .held [.symbol "unreduced", .var "saved"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (frozen)

theorem the_reached_held_value_does_not_enter_a_cast {after : State} {word : List (Offer HELiveRawReentryControls.Task Answer)}
    (ran : instruction (.entry site demand frozen retained) start word after) :
    after = start ∧ word = [.finished (.raw (frozen,retained))] := by
  apply deliver_does_not_reopen ?_ ran
  simp only [frozen,Policy.ready,demand,Value.status,Value.erase,List.map_cons,List.map_nil]
  exact .held (by simp [IsEmptyOrErrorRel, IsErrorRel,Atom.empty]) (by decide) rfl rfl

protected def variableDemand : ReturnDemand := {demand with expected := .var "wanted"}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (variableDemand)
protected def fixedRecord : Bindings := record.assign "wanted" Atom.atomType
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (fixedRecord)
protected def rawRequest := ReturnDemand.request variableDemand (scope ++ ["wanted"]) result fixedRecord
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (rawRequest)
protected def diagnostic : Value := .ofAtom (mkError x (.badType (.var "wanted") a))
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (diagnostic)
protected def checkedRaw := (run typestate.read (HEPullRawCast.plan source limits rawRequest 24 thread)).answer.2
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (checkedRaw)

theorem an_unmaterialized_range_variable_still_casts :
    HEPullRawCast.Read typestate.read source limits rawRequest thread checkedRaw [(diagnostic,fixedRecord)] ∧
      Rel Policy.ready.reentry result.status result.erase Atom.atomType .deliver := by
  refine ⟨(HEPullRawCast.read_exact _ _ _ _ _ _ _).mpr ⟨24,.exhausted [a],?_,?_⟩,
    Spec.Eval.Entry.atom_demand _ _ _⟩ <;> cbv

protected def unknown : Value := .symbol "unmatched"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (unknown)
private def sentinel : Value := .ofAtom Atom.notReducible
protected def evalCursor : Cursor := ⟨.expression .active [.symbol "eval",unknown],scope,[chain],.functionResult⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (evalCursor)
protected def lookupCall := HELiveRawBodies.evalCall demand evalCursor unknown retained
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (lookupCall)
protected def evalTarget := HERawSpaceQuery.queryTarget lookupCall thread
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (evalTarget)
protected def evalReached := (IndexedSpaceQuery.beginQuery evalTarget.supply evalTarget.term).supply
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (evalReached)
protected def afterEval : State := {start with names := evalReached}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls (afterEval)
private def sentinelReturn : Value := .expression .active [.symbol "return",sentinel]
private def returnCursor : Cursor := ⟨sentinelReturn,scope ++ scope,[],.functionResult⟩

private def evaluator : HELiveRawReentryControls.Task := .invoke site lookupCall (.minimal demand evalCursor [])

private theorem eval_goes_to_invocation : instruction (.functionBody site demand evalCursor retained) start
    [.pending evaluator] start :=
  Instruction.functionInvoke .eval

private theorem eval_offers_its_sentinel : instruction evaluator start
    [.pending (.functionValue site demand evalCursor sentinel retained)] afterEval := by
  refine Instruction.queryPlain (site := site) (call := lookupCall) (receiver := .minimal demand evalCursor [])
    (targetSpace := .current) (before := start) (decision := .unchanged (unknown,retained)) True.intro ?_ ?_ rfl ?_ rfl
  · have input : lookupCall.input.erase = .symbol "unmatched" := by cbv
    change Spec.Eval.NonGroundedCallRel env.dispatch lookupCall.input.erase
    rw [input]
    simp [Spec.Eval.NonGroundedCallRel, Spec.Eval.Minimal.HostCall, Spec.Eval.Minimal.embeddedInstruction]
  · cbv
  · cbv

theorem eval_sentinel_is_consumed_by_chain_then_restores_the_call :
    HELiveRawReentryControls.Path ⟨start,[.functionBody site demand evalCursor retained],[]⟩
      ⟨afterEval,[],[.raw (original,retained)]⟩ := by
  have requested := pop eval_goes_to_invocation []
  have offered := pop eval_offers_its_sentinel []
  have returned : instruction (.functionValue site demand evalCursor sentinel retained) afterEval
      [.pending (.functionChild site demand evalCursor sentinel retained)] afterEval :=
    Instruction.functionValue (schedule := ⟨scope,[]⟩) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have assigned : instruction (.functionChild site demand evalCursor sentinel retained) afterEval
      [.pending (.functionBody site demand returnCursor retained)] afterEval :=
    Instruction.chainNext (chain := chain) (remaining := [])
      (activation := ⟨.pending returnCursor.atom,demand,returnCursor,[]⟩) rfl (by cbv)
  have stopped : instruction (.functionBody site demand returnCursor retained) afterEval
      [.pending (.functionChild site demand returnCursor sentinelReturn retained)] afterEval :=
    Instruction.bodyTerminal (schedule := ⟨scope,[]⟩) (body_depth_unbounded ..) (by cbv) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have closed : instruction (.functionChild site demand returnCursor sentinelReturn retained) afterEval
      [.pending (.returned site demand sentinel retained)] afterEval :=
    Instruction.frameDone rfl rfl (ReturnDemand.complete_returns_without_reading_again _ _ _)
  have originalAgain : instruction (.returned site demand sentinel retained) afterEval [.finished (.raw (original,retained))] afterEval := by
    have projected := Instruction.projectReturn (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := 16)
      (site := site) (demand := demand) (value := sentinel) (frame := retained) (before := afterEval)
      (visible := scope) (schedule := ⟨scope,[]⟩) (projected := sentinel) (kept := retained) rfl
      ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
    rw [sentinel_does_not_reenter site demand sentinel retained (Value.erase_ofAtom _)] at projected
    exact projected
  have steps := ((((((Relation.ReflTransGen.single requested).tail offered).tail (pop returned [])).tail (pop assigned [])).tail
    (pop stopped [])).tail (pop closed [])).tail (pop originalAgain [])
  exact steps

#print axioms function_then_cast_retains_the_caller
#print axioms function_and_range_run_as_transform_firings
#print axioms a_plain_terminal_without_return_names_the_invocation
#print axioms a_chain_opens_only_the_rebuilt_ancestor
#print axioms the_reached_held_value_does_not_enter_a_cast
#print axioms an_unmaterialized_range_variable_still_casts
#print axioms eval_sentinel_is_consumed_by_chain_then_restores_the_call

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReentryControls
