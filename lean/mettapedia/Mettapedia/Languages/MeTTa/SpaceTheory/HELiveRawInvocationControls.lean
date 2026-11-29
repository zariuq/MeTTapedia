import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls

/-!
# A named HE query, its nested function, and the current context

The named query uses a non-symbolic operator reached by reading bindings.
Its returned function does an ordinary eval. The source spaces disagree
on that eval's subject, separating the lookup context from the receiver.
-/

set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.ProgressObservation (observePath)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval (SelectedTypePolicy NonGroundedCallRel IsEmptyOrErrorRel IsErrorRel)
open Spec.Eval.Completed (Policy WorldEnvironment scopedLookup)
open Spec.Eval.Entry (Value)
open Spec.Type.Presentation (TypeSubst)
open HERawTypedPreparation (Presents CastReads)
open HELiveRawReturns (Session Site)
open HERawInvocationSyntax (Identifies MinimalEval refusesQuery)
open HELiveRawBodies
open HERawEquationEntry (Call)
open HERawFunctionFrames (Chain Cursor)
open ScheduledAlternatives (Offer Source SourceStep)

private def address (label : Bool) : GroundedValue := .custom "Space" (if label then "named" else "current")
private def route := "route"
private def scope := [route]
private def target : Atom := .grounded (.int 7)
private def routeValue : Value := .ofAtom target
private def argument : Value := .expression .active [.expression .active [.var route,.symbol "k"],.symbol "v"]
private def resolved : Atom := .expression [.expression [target,.symbol "k"],.symbol "v"]
private def probe : Value := .symbol "probe"
private def fromHere : Value := .symbol "from-current"
private def fromThere : Value := .symbol "from-named"
private def code (binder : String) : Atom :=
  .expression [.symbol "function",.expression [.symbol "chain",.expression [.symbol "eval",probe.erase],
    .var binder,.expression [.symbol "return",.var binder]]]
private def equation (input result : Atom) : Atom := .expression [.symbol "=",input,result]
private def homeEquation := equation probe.erase fromHere.erase
private def foreignProbe := equation probe.erase fromThere.erase
private def nativeBinder := "inner"
private def instantiatedBinder := "inner#1"
private def foreignEquation := equation resolved (code nativeBinder)
private def home : Space := .ofList [homeEquation]
private def foreignSpace : Space := .ofList [foreignEquation,foreignProbe]

private def env : WorldEnvironment Bool Unit where
  view _ label := if label then foreignSpace else home
  services := {contextPayload := address, nativeCall := fun _ _ _ _ _ _ _ _ => False}
  dispatch := {executable := fun _ => False, outcome := fun _ _ _ => False}
  lookup := scopedLookup

private def snapshot : HEImportedSymbolTypes.Snapshot := ⟨⟨⟨home,[]⟩,fun _ => .ofList []⟩,1⟩
private def casts : CastReads Unit := ⟨TypeSubst,HEImportedPullControls.source,⟨8,10⟩,fun _ => snapshot.read⟩
private def bounds := 9
private def incoming := Bindings.empty.assign route target
private def routeClass : RawBindingScopeExit.Class := ⟨[route],route,some routeValue⟩
private def frame : RawBindingScopeExit.Frame := [routeClass]
private def start : Session Unit Nat := ⟨(),⟨[],0⟩,fun _ => some scope,[]⟩
private def root : Value := .expression .active [.symbol "caller"]
private def outerDemand : ReturnDemand := ⟨root.erase,root,Atom.atomType,[]⟩
private def signature : SelectedTypePolicy := ⟨.expression [.symbol "->",Atom.atomType],[],Atom.atomType,rfl⟩
private def site : Site Bool Nat :=
  ⟨0,.head ⟨⟨[],scope,.active,.symbol "caller",[],Atom.undefinedType⟩,signature⟩,false,[],[],none⟩
private def template (binder : String) : Value := .expression .active [.symbol "return",.var binder]
private def outerChain : Chain := ⟨"outer",template "outer",scope⟩
private def outer : Cursor := ⟨.expression .active [.symbol "evalc",argument,.grounded (address true)],
  scope,[outerChain],.functionResult⟩
private def outerReceiver : Receiver := .minimal outerDemand outer []
private def foreignCall := evalCall outerDemand outer argument frame
private def foreignNames := (HERawEquationEntry.prepare foreignCall incoming foreignSpace start.names).2
private def afterNamed : Session Unit Nat := {start with names := foreignNames}
private def codeKey := "query-result#0"
private def codeRecord := Bindings.empty.assign codeKey (code instantiatedBinder)
private def codeMerged := codeRecord.assign route target
private def codeFrame : RawBindingScopeExit.Frame := ⟨[codeKey],codeKey,some (.ofAtom (code instantiatedBinder))⟩ :: frame
private def foreignHit : HERawEquationEntry.Match := ⟨0,code instantiatedBinder,codeMerged⟩
private def innerDemand := ReturnDemand.ofCall foreignCall foreignCall.range
private def innerScope := scope ++ scope ++ atomVariables innerDemand.caller
private def innerChain : Chain := ⟨instantiatedBinder,template instantiatedBinder,innerScope⟩
private def inner : Cursor := ⟨.expression .active [.symbol "eval",probe],innerScope,[innerChain],.functionResult⟩
private def parents : FunctionParents := [(outerDemand,outer)]
private def homeReceiver : Receiver := .minimal innerDemand inner parents
private def homeCall := evalCall innerDemand inner probe frame
private def homeNames := (HERawEquationEntry.prepare homeCall incoming home afterNamed.names).2
private def afterCurrent : Session Unit Nat := {afterNamed with names := homeNames}
private def valueKey := "query-result#3"
private def homeMerged := (Bindings.empty.assign valueKey fromHere.erase).assign route target
private def homeFrame : RawBindingScopeExit.Frame := ⟨[valueKey],valueKey,some fromHere⟩ :: frame
private def homeHit : HERawEquationEntry.Match := ⟨0,fromHere.erase,homeMerged⟩
private def homeDemand := ReturnDemand.ofCall homeCall homeCall.range
private def completed : Value := .expression .active [.symbol "return",fromHere]
private def innerDone : Cursor := ⟨completed,innerScope ++ innerScope,[],.functionResult⟩
private def outerDone : Cursor := ⟨completed,scope ++ scope,[],.functionResult⟩

private theorem identifies_foreign : Identifies address (address true) true := by
  refine ⟨rfl,?_⟩
  intro other matchesToken
  cases other with
  | false => exact ((by decide : address false ≠ address true) matchesToken).elim
  | true => rfl

private theorem input_classes : Presents incoming frame := by
  have graph : RawBindingReadout.ofRecord incoming = RawBindingScopeExit.graph frame := by cbv
  refine ⟨by decide +kernel,?_,fun name => congrArg (List.lookup name) graph⟩
  intro group found
  rcases List.mem_singleton.mp found with rfl
  exact ⟨by decide +kernel,by decide +kernel⟩

private theorem code_classes : Presents codeMerged codeFrame := by
  have graph : RawBindingReadout.ofRecord codeMerged = RawBindingScopeExit.graph codeFrame := by cbv
  refine ⟨by decide +kernel,?_,fun name => congrArg (List.lookup name) graph⟩
  intro group found
  simp only [codeFrame,frame,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl <;> exact ⟨by decide +kernel,by decide +kernel⟩

private theorem home_classes : Presents homeMerged homeFrame := by
  have graph : RawBindingReadout.ofRecord homeMerged = RawBindingScopeExit.graph homeFrame := by cbv
  refine ⟨by decide +kernel,?_,fun name => congrArg (List.lookup name) graph⟩
  intro group found
  simp only [homeFrame,frame,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl <;> exact ⟨by decide +kernel,by decide +kernel⟩

theorem binding_read_can_enable_lookup :
    refusesQuery argument.erase = true ∧ foreignCall.input.erase = resolved ∧
      refusesQuery foreignCall.input.erase = false := by cbv

private def namedInput :=
  HERawEquationEntry.inputData foreignCall resolved incoming foreignSpace start.names
private def namedPattern := equation resolved (.var codeKey)
private def namedRow := equation resolved (code instantiatedBinder)
private def namedPlan := HERawEquationEntry.queryRows namedPattern codeKey incoming [(namedRow,0),(foreignProbe,1)]

private theorem named_plan :
    (HERawEquationEntry.prepare foreignCall incoming foreignSpace start.names).1 = namedPlan := by
  rw [HERawEquationEntry.prepare,binding_read_can_enable_lookup.2.1]
  change HERawEquationEntry.queryRows namedInput.query namedInput.output incoming namedInput.rows = _
  rw [show namedInput.query = namedPattern from by cbv, show namedInput.output = codeKey from by cbv,
    show namedInput.rows = [(namedRow,0),(foreignProbe,1)] from by cbv]
  rfl

private theorem named_match : evalMatch bounds (.atoms namedPattern namedRow) = [codeRecord] := by cbv
private theorem named_match_covered : matchCovered bounds (.atoms namedPattern namedRow) = true := by cbv
private theorem named_miss : evalMatch bounds (.atoms namedPattern foreignProbe) = [] := by cbv
private theorem named_miss_covered : matchCovered bounds (.atoms namedPattern foreignProbe) = true := by cbv
private theorem code_merge : evalMatch bounds (.merge codeRecord incoming) = [codeMerged] := by cbv
private theorem code_merge_covered : matchCovered bounds (.merge codeRecord incoming) = true := by cbv
private theorem code_finished : HERawEquationEntry.finish codeKey 0 codeMerged = some foreignHit := by
  have value : HERawEquationEntry.resolveOutput codeMerged codeKey = some (code instantiatedBinder) := by
    unfold HERawEquationEntry.resolveOutput
    rw [RawBindingReadout.resolve_unfold]
    cbv
  have noLoop : codeMerged.hasLoop = false := by cbv
  simp [HERawEquationEntry.finish,value,noLoop,foreignHit]

private theorem named_query :
    HERawEquationEntry.Enter foreignCall foreignSpace start.names bounds
      (.bodies Atom.undefinedType [foreignHit]) foreignNames := by
  change HERawEquationEntry.Enter foreignCall foreignSpace start.names bounds
    (HERawEquationEntry.afterQuery foreignCall [foreignHit]) foreignNames
  apply HERawEquationEntry.Enter.opened (incoming := incoming) input_classes
  have covered : MatchDepth.queryCovered bounds namedPlan = true := by
    simp [namedPlan,HERawEquationEntry.queryRows,flatTraverse,MatchDepth.queryCovered,run_bind,run_map,run,
      named_match,named_miss,named_match_covered,named_miss_covered,code_merge,code_merge_covered]
  have ran : (run (evalMatch bounds) namedPlan).answer = [foreignHit] := by
    simp [namedPlan,HERawEquationEntry.queryRows,flatTraverse,run_bind,run_map,run,
      named_match,named_miss,code_merge,code_finished]
  exact HERawEquationEntry.preparedCapture named_plan covered ran

private def currentInput :=
  HERawEquationEntry.inputData homeCall probe.erase incoming home afterNamed.names
private def homePattern := equation probe.erase (.var valueKey)
private def homePlan := HERawEquationEntry.queryRows homePattern valueKey incoming [(homeEquation,0)]
private def homeRecord := Bindings.empty.assign valueKey fromHere.erase

private theorem current_plan :
    (HERawEquationEntry.prepare homeCall incoming home afterNamed.names).1 = homePlan := by
  rw [HERawEquationEntry.prepare, show homeCall.input.erase = probe.erase from by cbv]
  change HERawEquationEntry.queryRows currentInput.query currentInput.output incoming currentInput.rows = _
  rw [show currentInput.query = homePattern from by cbv, show currentInput.output = valueKey from by cbv,
    show currentInput.rows = [(homeEquation,0)] from by cbv]
  rfl

private theorem current_match : evalMatch bounds (.atoms homePattern homeEquation) = [homeRecord] := by cbv
private theorem current_match_covered : matchCovered bounds (.atoms homePattern homeEquation) = true := by cbv
private theorem current_merge : evalMatch bounds (.merge homeRecord incoming) = [homeMerged] := by cbv
private theorem current_merge_covered : matchCovered bounds (.merge homeRecord incoming) = true := by cbv
private theorem current_finished : HERawEquationEntry.finish valueKey 0 homeMerged = some homeHit := by
  have value : HERawEquationEntry.resolveOutput homeMerged valueKey = some fromHere.erase := by
    unfold HERawEquationEntry.resolveOutput
    rw [RawBindingReadout.resolve_unfold]
    cbv
  have noLoop : homeMerged.hasLoop = false := by cbv
  simp [HERawEquationEntry.finish,value,noLoop,homeHit]

private theorem current_query :
    HERawEquationEntry.Enter homeCall home afterNamed.names bounds
      (.bodies Atom.undefinedType [homeHit]) homeNames := by
  change HERawEquationEntry.Enter homeCall home afterNamed.names bounds
    (HERawEquationEntry.afterQuery homeCall [homeHit]) homeNames
  apply HERawEquationEntry.Enter.opened (incoming := incoming) input_classes
  have covered : MatchDepth.queryCovered bounds homePlan = true := by
    simp [homePlan,HERawEquationEntry.queryRows,flatTraverse,MatchDepth.queryCovered,run_bind,run_map,run,
      current_match,current_match_covered,current_merge,current_merge_covered]
  have ran : (run (evalMatch bounds) homePlan).answer = [homeHit] := by
    simp [homePlan,HERawEquationEntry.queryRows,flatTraverse,run_bind,run_map,run,
      current_match,current_merge,current_finished]
  exact HERawEquationEntry.preparedCapture current_plan covered ran

private abbrev State := Session Unit Nat
private abbrev Task := Work Bool Nat
private abbrev Configuration := Source State Task Answer
private abbrev instruction : ScheduledAlternatives.Instruction State Task Answer := Instruction env .ready (fun _ => casts) bounds
private abbrev Step := SourceStep instruction
private abbrev Path := Relation.ReflTransGen Step

private def pending (state : State) (work : Task) : Configuration := ⟨state,[work],[]⟩
private def finished (state : State) (result : Answer) : Configuration := ⟨state,[],[result]⟩

private theorem move {before after : State} {work job : Task}
    (action : instruction work before [.pending job] after) : Step (pending before work) (pending after job) :=
  SourceStep.pop (waiting := []) (past := []) action

private theorem emit {before after : State} {work : Task} {answer : Answer}
    (action : instruction work before [.finished answer] after) : Step (pending before work) (finished after answer) :=
  SourceStep.pop (waiting := []) (past := []) action

private def namedRequest : Task := .invoke site foreignCall outerReceiver (.named true)
private def currentRequest : Task := .invoke site homeCall homeReceiver
private def starts : Configuration := pending start (.functionBody site outerDemand outer frame)
private def ends : Configuration := finished afterCurrent (.raw (fromHere,frame))

theorem named_query_does_not_change_a_functions_current_context : Path starts ends := by
  have requestForeign : Step starts (pending start namedRequest) :=
    move (Instruction.functionInvoke (.evalc identifies_foreign))
  have forForeign : Step (pending start namedRequest)
      (pending afterNamed (.equationResult site innerDemand foreignHit outerReceiver)) := by
    apply move
    refine Instruction.query (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := bounds)
      (site := site) (call := foreignCall) (receiver := outerReceiver) (targetSpace := .named true)
      (before := start) (decision := .bodies Atom.undefinedType [foreignHit])
      True.intro ?_ binding_read_can_enable_lookup.2.2 named_query
    rw [binding_read_can_enable_lookup.2.1]
    simp [NonGroundedCallRel,Spec.Eval.Minimal.HostCall,Spec.Eval.Minimal.embeddedInstruction,resolved,env]
  have seeCode : Step (pending afterNamed (.equationResult site innerDemand foreignHit outerReceiver))
      (pending afterNamed (.produced site outerReceiver innerDemand .emitted (.ofAtom (code instantiatedBinder)) codeFrame)) :=
    move (Instruction.equationResult code_classes)
  have enterBody : Step (pending afterNamed (.produced site outerReceiver innerDemand .emitted
      (.ofAtom (code instantiatedBinder)) codeFrame))
      (pending afterNamed (.functionBody site innerDemand inner frame parents)) := by
    apply move
    refine Instruction.emittedFunction (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := bounds)
      (site := site) (receiver := outerReceiver) (demand := innerDemand) (before := afterNamed)
      (frame := codeFrame) (status := .active) (bodyStatus := .active)
      (children := [.symbol "chain",inner.atom,.var instantiatedBinder,template instantiatedBinder])
      (visible := scope) (cursor := inner) (leaf := inner.atom) (kept := frame)
      (schedule := ⟨[codeKey,route],[⟨codeKey,[]⟩]⟩) (by cbv) rfl (by cbv)
      ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have requestHome : Step (pending afterNamed (.functionBody site innerDemand inner frame parents))
      (pending afterNamed currentRequest) := move (Instruction.functionInvoke .eval)
  have forHome : Step (pending afterNamed currentRequest)
      (pending afterCurrent (.equationResult site homeDemand homeHit homeReceiver)) := by
    apply move
    refine Instruction.query (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := bounds)
      (site := site) (call := homeCall) (receiver := homeReceiver) (targetSpace := .current)
      (before := afterNamed) (decision := .bodies Atom.undefinedType [homeHit]) True.intro ?_ (by cbv) current_query
    rw [show homeCall.input.erase = .symbol "probe" from by cbv]
    simp [NonGroundedCallRel,Spec.Eval.Minimal.HostCall,Spec.Eval.Minimal.embeddedInstruction]
  have seeValue : Step (pending afterCurrent (.equationResult site homeDemand homeHit homeReceiver))
      (pending afterCurrent (.produced site homeReceiver homeDemand .emitted fromHere homeFrame)) := by
    have raw := Instruction.equationResult (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := bounds)
      (site := site) (demand := homeDemand) (work := homeHit) (receiver := homeReceiver) (before := afterCurrent) home_classes
    rw [show Value.ofAtom homeHit.result = fromHere from by cbv] at raw
    exact move raw
  have receiveValue : Step (pending afterCurrent (.produced site homeReceiver homeDemand .emitted fromHere homeFrame))
      (pending afterCurrent (.functionValue site innerDemand inner fromHere homeFrame parents)) :=
    move (Instruction.emittedValue (by simp [functionHead,fromHere,Value.erase]))
  have projectValue : Step (pending afterCurrent (.functionValue site innerDemand inner fromHere homeFrame parents))
      (pending afterCurrent (.functionChild site innerDemand inner fromHere frame parents)) :=
    move (Instruction.functionValue (schedule := ⟨[valueKey,route],[⟨valueKey,[]⟩]⟩)
      ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)))
  have beforeChaining := (((((((((Relation.ReflTransGen.single requestForeign).tail forForeign).tail seeCode).tail enterBody).tail requestHome).tail forHome).tail seeValue).tail receiveValue).tail projectValue)
  have innerInstalls : Step (pending afterCurrent (.functionChild site innerDemand inner fromHere frame parents))
      (pending afterCurrent (.functionBody site innerDemand innerDone frame parents)) :=
    move (Instruction.chainNext (chain := innerChain) (remaining := []) rfl (by cbv))
  have innerEnds : Step (pending afterCurrent (.functionBody site innerDemand innerDone frame parents))
      (pending afterCurrent (.functionChild site innerDemand innerDone completed frame parents)) :=
    move (Instruction.bodyTerminal (schedule := ⟨scope,[]⟩) (by cbv) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)))
  have resumesOuter : Step (pending afterCurrent (.functionChild site innerDemand innerDone completed frame parents))
      (pending afterCurrent (.functionValue site outerDemand outer fromHere frame)) :=
    move (Instruction.functionDoneInside rfl rfl (HERawFunctionFrames.complete_returns_without_reading_again _ _ _))
  have outerSeesValue : Step (pending afterCurrent (.functionValue site outerDemand outer fromHere frame))
      (pending afterCurrent (.functionChild site outerDemand outer fromHere frame)) :=
    move (Instruction.functionValue (schedule := ⟨scope,[]⟩) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)))
  have outerInstalls : Step (pending afterCurrent (.functionChild site outerDemand outer fromHere frame))
      (pending afterCurrent (.functionBody site outerDemand outerDone frame)) :=
    move (Instruction.chainNext (chain := outerChain) (remaining := []) rfl (by cbv))
  have outerReturns : Step (pending afterCurrent (.functionBody site outerDemand outerDone frame))
      (pending afterCurrent (.functionChild site outerDemand outerDone completed frame)) :=
    move (Instruction.bodyTerminal (schedule := ⟨scope,[]⟩) (by cbv) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)))
  have reachesType : Step (pending afterCurrent (.functionChild site outerDemand outerDone completed frame))
      (pending afterCurrent (.returned site outerDemand fromHere frame)) :=
    move (Instruction.functionDone rfl rfl (HERawFunctionFrames.complete_returns_without_reading_again _ _ _))
  have acceptsType : Step (pending afterCurrent (.returned site outerDemand fromHere frame))
      (pending afterCurrent (.entry site outerDemand fromHere frame)) := by
    have raw := Instruction.projectReturn (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := bounds)
      (site := site) (demand := outerDemand) (value := fromHere) (frame := frame) (before := afterCurrent)
      (visible := scope) (schedule := ⟨scope,[]⟩) (projected := fromHere) (kept := frame)
      rfl ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
    rw [show afterReturn site outerDemand fromHere frame = [.pending (.entry site outerDemand fromHere frame)] by cbv] at raw
    exact move raw
  have published : Step (pending afterCurrent (.entry site outerDemand fromHere frame)) ends :=
    emit (Instruction.deliver (Spec.Eval.Entry.atom_demand _ _ _))
  exact (((((((((beforeChaining.tail innerInstalls).tail innerEnds).tail resumesOuter).tail outerSeesValue).tail outerInstalls).tail outerReturns).tail reachesType).tail acceptsType).tail published)

theorem the_named_query_fires_but_the_current_answer_publishes :
    ∃ (first last : Fired (ScheduledAlternatives.machine Unit instruction)) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit starts) ∧
      Represents last (ScheduledAlternatives.quiescent Unit ends) ∧
      observePath (publication (ScheduledAlternatives.machine Unit instruction)) path = [.raw (fromHere,frame)] :=
  ScheduledAlternatives.source_run_fires Unit named_query_does_not_change_a_functions_current_context

private def unresolved : Call := {foreignCall with frame := []}
private def unresolvedInput :=
  HERawEquationEntry.inputData unresolved argument.erase Bindings.empty foreignSpace start.names
private def variablePattern := equation argument.erase (.var codeKey)
private def variablePlan :=
  HERawEquationEntry.queryRows variablePattern codeKey Bindings.empty [(namedRow,0),(foreignProbe,1)]
private def variableRecord := incoming.assign codeKey (code instantiatedBinder)
private def variableHit : HERawEquationEntry.Match := ⟨0,code instantiatedBinder,variableRecord⟩

private theorem variable_plan :
    (HERawEquationEntry.prepare unresolved Bindings.empty foreignSpace start.names).1 = variablePlan := by
  rw [HERawEquationEntry.prepare, show unresolved.input.erase = argument.erase from by cbv]
  change HERawEquationEntry.queryRows unresolvedInput.query unresolvedInput.output Bindings.empty unresolvedInput.rows = _
  rw [show unresolvedInput.query = variablePattern from by cbv, show unresolvedInput.output = codeKey from by cbv,
    show unresolvedInput.rows = [(namedRow,0),(foreignProbe,1)] from by cbv]
  rfl

private theorem variable_match : evalMatch bounds (.atoms variablePattern namedRow) = [variableRecord] := by cbv
private theorem variable_match_covered : matchCovered bounds (.atoms variablePattern namedRow) = true := by cbv
private theorem variable_miss : evalMatch bounds (.atoms variablePattern foreignProbe) = [] := by cbv
private theorem variable_miss_covered : matchCovered bounds (.atoms variablePattern foreignProbe) = true := by cbv
private theorem variable_merge : evalMatch bounds (.merge variableRecord Bindings.empty) = [variableRecord] := by cbv
private theorem variable_merge_covered : matchCovered bounds (.merge variableRecord Bindings.empty) = true := by cbv
private theorem variable_finished : HERawEquationEntry.finish codeKey 0 variableRecord = some variableHit := by
  have value : HERawEquationEntry.resolveOutput variableRecord codeKey = some (code instantiatedBinder) := by
    unfold HERawEquationEntry.resolveOutput
    rw [RawBindingReadout.resolve_unfold]
    cbv
  have noLoop : variableRecord.hasLoop = false := by cbv
  simp [HERawEquationEntry.finish,value,noLoop,variableHit]

private theorem variable_capture :
    HERawEquationEntry.capture unresolved Bindings.empty foreignSpace start.names bounds =
      some ([variableHit], (HERawEquationEntry.prepare unresolved Bindings.empty foreignSpace start.names).2) := by
  apply HERawEquationEntry.preparedCapture variable_plan
  · simp [variablePlan,HERawEquationEntry.queryRows,flatTraverse,MatchDepth.queryCovered,run_bind,run_map,run,
      variable_match,variable_miss,variable_match_covered,variable_miss_covered,variable_merge,variable_merge_covered]
  · simp [variablePlan,HERawEquationEntry.queryRows,flatTraverse,run_bind,run_map,run,
      variable_match,variable_miss,variable_merge,variable_finished]

/-- The absent binding is not evidence that the space has no matching
definition. A raw unification query could match, but the default
interpreter refuses to issue it on an unresolved variable operator. -/
theorem unresolved_operator_refuses_even_if_a_definition_could_match :
    (HERawEquationEntry.capture unresolved Bindings.empty foreignSpace start.names bounds).map
      (fun answer => answer.1.length) = some 1 ∧
    instruction (.invoke site unresolved .typed (.named true)) start
      [.pending (.returnValue site argument [])] start := by
  refine ⟨by rw [variable_capture]; rfl,?_⟩
  have eligible : NonGroundedCallRel env.dispatch unresolved.input.erase := by
    rw [show unresolved.input.erase = argument.erase from by cbv]
    simp [NonGroundedCallRel,Spec.Eval.Minimal.HostCall,Spec.Eval.Minimal.embeddedInstruction,argument,Value.erase,env]
  have safe : Receiver.mayInvoke unresolved.reduced .typed := by
    change ¬IsErrorRel argument.erase
    simp [argument,Value.erase,IsErrorRel]
  have step := Instruction.variableRefusal (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := bounds)
    (site := site) (call := unresolved) (receiver := .typed) (targetSpace := .named true) (before := start)
    safe eligible (by cbv)
  change instruction (.invoke site unresolved .typed (.named true)) start
    [.pending (.returnValue site unresolved.reduced unresolved.frame)] start
  simpa only [terminalResult,Value.erase_ofAtom,if_true] using step

theorem a_variable_atom_or_argument_is_not_a_variable_operation (name : String) :
    refusesQuery (.var name) = false ∧ refusesQuery (.expression [.symbol "f",.var name]) = false :=
  ⟨rfl,by simp [refusesQuery, HERawInvocationSyntax.variableAtHead]⟩

theorem an_ambiguous_payload_cannot_select_either_context (label : Bool) :
    ¬Identifies (fun _ : Bool => address true) (address true) label := by
  intro chosen
  cases label with
  | false => cases chosen.unique true rfl
  | true => cases chosen.unique false rfl

private def getContext : Value := .expression .active [.symbol "context-space"]
private def contextCursor : Cursor :=
  {outer with atom := .expression .active [.symbol "evalc",getContext,.grounded (address true)]}
private def contextCall := evalCall outerDemand contextCursor getContext frame
private def contextReceiver : Receiver := .minimal outerDemand contextCursor []

theorem context_space_under_evalc_still_returns_the_current_context :
    Path (pending start (.functionBody site outerDemand contextCursor frame))
      (pending start (.functionValue site outerDemand contextCursor (.grounded (address false)) frame)) := by
  have opens : Step (pending start (.functionBody site outerDemand contextCursor frame))
      (pending start (.invoke site contextCall contextReceiver (.named true))) :=
    move (Instruction.functionInvoke (.evalc identifies_foreign))
  have reads : Step (pending start (.invoke site contextCall contextReceiver (.named true)))
      (pending start (.functionValue site outerDemand contextCursor (.grounded (address false)) frame)) := by
    have input : contextCall.input = getContext := by cbv
    apply move
    refine Instruction.embeddedLocal (receiver := contextReceiver) (targetSpace := .named true)
      (call := contextCall) (site := site) (before := start) True.intro ?_ ?_
    · simp [Spec.Eval.Minimal.HostCall,env]
    · rw [input]
      exact HERawInvocationSyntax.LocalMinimal.contextSpace
  exact (Relation.ReflTransGen.single opens).tail reads

private def held : Value := .expression .held [.symbol "template"]
private def tail : List Value := [.symbol "more"]
private def consCursor : Cursor :=
  {outer with atom := .expression .active [.symbol "cons-atom",held,.expression .held tail]}
private def deconsCursor : Cursor :=
  {outer with atom := .expression .active [.symbol "decons-atom",.expression .active (held :: tail)]}

theorem local_cons_and_decons_keep_the_held_child :
    instruction (.functionBody site outerDemand consCursor frame) start
      [.pending (.functionValue site outerDemand consCursor (.expression .active (held :: tail)) frame)] start ∧
    instruction (.functionBody site outerDemand deconsCursor frame) start
      [.pending (.functionValue site outerDemand deconsCursor (.expression .active [held,.expression .active tail])
        frame)] start :=
  ⟨Instruction.functionLocal .cons, Instruction.functionLocal .decons⟩

private def printedError : Value := .ofAtom (Atom.error (.symbol "source") (.symbol "failure"))
private def errorCall : Call := {foreignCall with reduced := printedError}

theorem a_typed_error_bypasses_lookup :
    instruction (.invoke site errorCall) start [.pending (.returnValue site printedError frame)] start := by
  exact Instruction.typedError (by simp [errorCall,printedError,Value.erase_ofAtom,IsErrorRel,Atom.error])

#print axioms binding_read_can_enable_lookup
#print axioms named_query_does_not_change_a_functions_current_context
#print axioms the_named_query_fires_but_the_current_answer_publishes
#print axioms unresolved_operator_refuses_even_if_a_definition_could_match
#print axioms a_variable_atom_or_argument_is_not_a_variable_operation
#print axioms an_ambiguous_payload_cannot_select_either_context
#print axioms context_space_under_evalc_still_returns_the_current_context
#print axioms local_cons_and_decons_keep_the_held_child
#print axioms a_typed_error_bypasses_lookup

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls
