module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSharedEvalFrames
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEquationFixtures
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls
-- Kernel cbv reduction needs Nat.repr body from Init.Data.Repr.
import all Init.Data.Repr

/-!
# A named HE query, its nested function, and the current context

The named query uses a non-symbolic operator reached by reading bindings.
Its returned function does an ordinary eval. The source spaces disagree
on that eval's subject, separating the lookup context from the receiver.
-/

@[expose] public section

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

protected def address (label : Bool) : GroundedValue := .custom "Space" (if label then "named" else "current")
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (address)
protected def route := "route"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (route)
protected def scope := [route]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (scope)
protected def target : Atom := .grounded (.int 7)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (target)
protected def routeValue : Value := .ofAtom target
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (routeValue)
protected def argument : Value := .expression .active [.expression .active [.var route,.symbol "k"],.symbol "v"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (argument)
protected def resolved : Atom := .expression [.expression [target,.symbol "k"],.symbol "v"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (resolved)
protected def probe : Value := .symbol "probe"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (probe)
protected def fromHere : Value := .symbol "from-current"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (fromHere)
protected def fromThere : Value := .symbol "from-named"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (fromThere)
protected def code (binder : String) : Atom :=
  .expression [.symbol "function",.expression [.symbol "chain",.expression [.symbol "eval",probe.erase],
    .var binder,.expression [.symbol "return",.var binder]]]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (code)
protected def equation (input result : Atom) : Atom := .expression [.symbol "=",input,result]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (equation)
protected def homeEquation := equation probe.erase fromHere.erase
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (homeEquation)
protected def foreignProbe := equation probe.erase fromThere.erase
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (foreignProbe)
protected def nativeBinder := "inner"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (nativeBinder)
protected def instantiatedBinder := "inner#1"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (instantiatedBinder)
protected def foreignEquation := equation resolved (code nativeBinder)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (foreignEquation)
protected def home : Space := .ofList [homeEquation]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (home)
protected def foreignSpace : Space := .ofList [foreignEquation,foreignProbe]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (foreignSpace)

protected def env : Environment Bool Unit where
  view _ label := if label then foreignSpace else home
  services := {contextPayload := address, nativeCall := fun _ _ _ _ _ _ _ _ => False}
  dispatch := {executable := fun _ => False, outcome := fun _ _ _ => False}
  lookup := scopedLookup
  equations _ label := HELiveRawEquationFixtures.authored
    (if label then [foreignEquation,foreignProbe] else [homeEquation])
  classes := fun _ _ => RawBindingReconciliation.structural
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (env)

protected def snapshot : HEImportedSymbolTypes.Snapshot := ⟨⟨⟨home,[]⟩,fun _ => .ofList []⟩,1⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (snapshot)
protected def casts : CastReads Unit := ⟨TypeSubst,HEImportedPullControls.source,⟨8,10⟩,fun _ => snapshot.read,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (casts)
protected def bounds := 9
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (bounds)
protected def routeClass : RawBindingScopeExit.Class := ⟨[route],route,some routeValue⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (routeClass)
protected def frame : RawBindingScopeExit.Frame := [routeClass]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (frame)
protected def start : Session Unit Nat := { ambient := (), names := ⟨[],0⟩, parentScope := fun _ => some scope }
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (start)
protected def root : Value := .expression .active [.symbol "caller"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (root)
protected def outerDemand : ReturnDemand := ⟨root.erase,root,Atom.atomType,[],none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (outerDemand)
protected def signature : SelectedTypePolicy := ⟨.expression [.symbol "->",Atom.atomType],[],Atom.atomType,rfl⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (signature)
protected def site : Site Bool Nat :=
  ⟨0,.head ⟨⟨[],scope,.active,.symbol "caller",[],Atom.undefinedType⟩,signature⟩,false,[],[],none,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (site)
protected def template (binder : String) : Value := .expression .active [.symbol "return",.var binder]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (template)
protected def outerChain : Chain := ⟨"outer",template "outer",scope,.active⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (outerChain)
protected def outer : Cursor := ⟨.expression .active [.symbol "evalc",argument,.grounded (address true)],
  scope,[outerChain],.functionResult⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (outer)
protected def outerReceiver : Receiver := .minimal outerDemand outer []
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (outerReceiver)
protected def foreignCall := evalCall outerDemand outer argument frame
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (foreignCall)
protected def foreignTarget := HERawSpaceQuery.queryTarget foreignCall start.names
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (foreignTarget)
protected def foreignNames := (IndexedSpaceQuery.allocate
  (IndexedSpaceQuery.beginQuery foreignTarget.supply foreignTarget.term) nativeBinder).supply
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (foreignNames)
protected def innerScope := evalInvocationScope foreignCall outerReceiver
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (innerScope)
protected def codeKey := "query-result#0"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (codeKey)
protected def codeFrame : RawBindingScopeExit.Frame := ⟨[codeKey],codeKey,some (.ofAtom (code instantiatedBinder))⟩ :: frame
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (codeFrame)
protected def foreignHit : HERawSpaceQuery.Hit := ⟨0,.ofAtom (code instantiatedBinder),codeFrame⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (foreignHit)
protected def afterNamed : Session Unit Nat :=
  installEvalScopes {start with names := foreignNames} foreignCall outerReceiver
    (opened site foreignCall outerReceiver (.bodies Atom.undefinedType foreignHit []))
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (afterNamed)
protected def innerDemand := ReturnDemand.ofCall foreignCall foreignCall.range
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (innerDemand)
protected def innerChain : Chain := ⟨instantiatedBinder,template instantiatedBinder,innerScope,.active⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (innerChain)
protected def inner : Cursor := ⟨.expression .active [.symbol "eval",probe],innerScope,[innerChain],.functionResult⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (inner)
private def invocationFrame : Cursor :=
  ⟨(HERawFunctionFrames.WrapperFrame.function .active innerScope).savedAtom,innerScope,[],
    .callResult foreignCall.input start.sharedScopes.length⟩
private def parents : LocalParents := [(innerDemand,invocationFrame),(outerDemand,outer)]
private def homeReceiver : Receiver := .minimal innerDemand inner parents
protected def homeCall := evalCall innerDemand inner probe frame
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (homeCall)
protected def homeTarget := HERawSpaceQuery.queryTarget homeCall afterNamed.names
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (homeTarget)
protected def homeNames := (IndexedSpaceQuery.beginQuery homeTarget.supply homeTarget.term).supply
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (homeNames)
protected def afterCurrent : Session Unit Nat := {afterNamed with names := homeNames}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (afterCurrent)
private def valueKey := "query-result#2"
private def homeFrame : RawBindingScopeExit.Frame := ⟨[valueKey],valueKey,some fromHere⟩ :: frame
private def homeHit : HERawSpaceQuery.Hit := ⟨0,fromHere,homeFrame⟩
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

theorem binding_read_can_enable_lookup :
    refusesQuery argument.erase = true ∧ foreignCall.input.erase = resolved ∧
      refusesQuery foreignCall.input.erase = false := by cbv

private def foreignOffer : OrderedSpaceReads.Offer :=
  ⟨0,[RawBindingReconciliation.newlyAssigned codeKey (.ofAtom (code instantiatedBinder))]⟩

set_option maxHeartbeats 5000000 in
private theorem named_space_reply :
    env.equations () true RawBindingReconciliation.structural bounds foreignTarget = some ([foreignOffer],foreignNames) := by cbv

private theorem one_body_after_merge {called : Call} {query : OrderedSpaceReads.QueryTarget}
    {offer : OrderedSpaceReads.Offer} {merged : RawBindingScopeExit.Frame} {hit : HERawSpaceQuery.Hit}
    (joined : RawBindingReconciliation.evaluate RawBindingReconciliation.structural bounds (.merge offer.frame called.frame) =
      some [merged])
    (finished : HERawSpaceQuery.finish query.output offer.position merged = some hit) :
    HERawSpaceQuery.receive RawBindingReconciliation.structural bounds called query (some [offer]) =
      some (.bodies called.range hit []) := by
  have captured : HERawSpaceQuery.capture RawBindingReconciliation.structural bounds called.frame query.output (some [offer]) =
      some [hit] := by
    refine (HERawSpaceQuery.capture_exact _ _ _ _ _ _).mpr ⟨[offer],rfl,?_⟩
    simp [RawBindingReconciliation.collectWords,joined,finished]
  simp [HERawSpaceQuery.receive,HERawSpaceQuery.afterQuery,captured]

private theorem one_body_with_supply {called : Call} {query : OrderedSpaceReads.QueryTarget}
    {offer : OrderedSpaceReads.Offer} {merged : RawBindingScopeExit.Frame} {hit : HERawSpaceQuery.Hit}
    {supply : TypeReadSupply.Supply}
    (joined : RawBindingReconciliation.evaluate RawBindingReconciliation.structural bounds (.merge offer.frame called.frame) =
      some [merged])
    (finished : HERawSpaceQuery.finish query.output offer.position merged = some hit)
    (kept : (IndexedSpaceQuery.reserveRead ⟨[],supply⟩ (.merge offer.frame called.frame) (some [merged])).supply = supply) :
    HERawSpaceQuery.receiveAfter RawBindingReconciliation.structural bounds called query [offer] supply =
      some (.bodies called.range hit [],supply) := by
  apply (HERawSpaceQuery.receiveAfter_exact _ _ _ _ _ _ _ _).mpr
  refine ⟨one_body_after_merge joined finished,?_⟩
  have trace : (run (RawBindingReconciliation.evaluate RawBindingReconciliation.structural bounds)
      (HERawSpaceQuery.prepare called.frame query.output [offer])).reads = [(.merge offer.frame called.frame,some [merged])] := by
    simp [HERawSpaceQuery.prepare, RawBindingReconciliation.traverseWord, RawBindingReconciliation.continueWith,
      RawBindingReconciliation.ask, run_bind, run_map, run, joined]
  rw [trace]
  exact kept.symm

private theorem code_finishes : HERawSpaceQuery.finish codeKey 0 codeFrame = some foreignHit := by
  apply (HERawSpaceQuery.finish_exact _ _ _ _).mpr
  refine ⟨.ofAtom (code instantiatedBinder),?_,?_,rfl⟩
  · apply (RawBindingReadout.resolves_iff ..).mpr
    rw [RawBindingReadout.resolve_unfold]
    cbv
  · cbv

private theorem named_query :
    env.readEquation start true bounds foreignCall = some (.bodies Atom.undefinedType foreignHit [],foreignNames) := by
  apply (HERawSpaceQuery.dispatchFrom_exact _ _ _ _ _ _ _).mpr
  refine ⟨[foreignOffer],foreignNames,named_space_reply,?_⟩
  apply one_body_with_supply (merged := codeFrame)
  · cbv
  · change HERawSpaceQuery.finish foreignTarget.output 0 codeFrame = some foreignHit
    rw [show foreignTarget.output = codeKey from by cbv]
    exact code_finishes
  · cbv

private theorem current_query :
    env.readEquation afterNamed false bounds homeCall = some (.bodies Atom.undefinedType homeHit [],homeNames) := by cbv

protected abbrev State := Session Unit Nat
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (State)
protected abbrev Task := Work Bool Nat
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (Task)
protected abbrev Configuration := Source State Task Answer
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (Configuration)
protected abbrev instruction : ScheduledAlternatives.Instruction State Task Answer := Instruction env .ready (fun _ => casts) bounds
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (instruction)
protected abbrev Step := SourceStep instruction
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (Step)
protected abbrev Path := Relation.ReflTransGen Step

protected def pending (state : State) (work : Task) : Configuration := ⟨state,[work],[]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (pending)
protected def finished (state : State) (result : Answer) : Configuration := ⟨state,[],[result]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (finished)

private theorem move {before after : State} {work job : Task}
    (action : instruction work before [.pending job] after) : Step (pending before work) (pending after job) :=
  SourceStep.pop (waiting := []) (past := []) action

private theorem emit {before after : State} {work : Task} {answer : Answer}
    (action : instruction work before [.finished answer] after) : Step (pending before work) (finished after answer) :=
  SourceStep.pop (waiting := []) (past := []) action

private def namedRequest : Task := .invoke site foreignCall outerReceiver (.named true)
private def currentRequest : Task := .invoke site homeCall homeReceiver
protected def starts : Configuration := pending start (.functionBody site outerDemand outer frame)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (starts)
protected def ends : Configuration := finished afterCurrent (.raw (fromHere,frame))
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (ends)

theorem named_query_does_not_change_a_functions_current_context : HELiveRawInvocationControls.Path starts ends := by
  have requestForeign : Step starts (pending start namedRequest) :=
    move (Instruction.functionInvoke (.evalc identifies_foreign))
  have forForeign : Step (pending start namedRequest)
      (pending afterNamed (.functionBody site innerDemand inner frame parents)) := by
    apply move
    refine Instruction.query (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := bounds)
      (site := site) (call := foreignCall) (receiver := outerReceiver) (targetSpace := .named true)
      (before := start) (entered := ⟨site,outerReceiver,start,true⟩) (decision := .bodies Atom.undefinedType foreignHit [])
      True.intro ?_ binding_read_can_enable_lookup.2.2 rfl named_query ?_
    · rw [binding_read_can_enable_lookup.2.1]
      simp [NonGroundedCallRel,Spec.Eval.Minimal.HostCall,Spec.Eval.Minimal.embeddedInstruction,resolved,env]
    · exact .cons (PreparesEvalOffer.function (activation := ⟨.pending inner.atom,innerDemand,inner,parents⟩)
        (schedule := ⟨[codeKey,route],[⟨codeKey,[]⟩]⟩) (by cbv) (by cbv)
        ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))) .nil
  have requestHome : Step (pending afterNamed (.functionBody site innerDemand inner frame parents))
      (pending afterNamed currentRequest) := move (Instruction.functionInvoke .eval)
  have forHome : Step (pending afterNamed currentRequest)
      (pending afterCurrent (.equationResult site homeDemand homeHit homeReceiver)) := by
    apply move
    refine Instruction.queryPlain (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := bounds)
      (site := site) (call := homeCall) (receiver := homeReceiver) (targetSpace := .current)
      (before := afterNamed) (decision := .bodies Atom.undefinedType homeHit []) True.intro ?_ (by cbv) rfl current_query (by cbv)
    rw [show homeCall.input.erase = .symbol "probe" from by cbv]
    simp [NonGroundedCallRel,Spec.Eval.Minimal.HostCall,Spec.Eval.Minimal.embeddedInstruction]
  have seeValue : Step (pending afterCurrent (.equationResult site homeDemand homeHit homeReceiver))
      (pending afterCurrent (.produced site homeReceiver homeDemand .emitted fromHere homeFrame)) :=
    move Instruction.equationResult
  have receiveValue : Step (pending afterCurrent (.produced site homeReceiver homeDemand .emitted fromHere homeFrame))
      (pending afterCurrent (.functionValue site innerDemand inner fromHere homeFrame parents)) :=
    move (Instruction.emittedValue (by simp [functionHead,fromHere,Value.erase]))
  have projectValue : Step (pending afterCurrent (.functionValue site innerDemand inner fromHere homeFrame parents))
      (pending afterCurrent (.functionChild site innerDemand inner fromHere frame parents)) :=
    move (Instruction.functionValue (schedule := ⟨[valueKey,route],[⟨valueKey,[]⟩]⟩)
      ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)))
  have beforeChaining := ((((((Relation.ReflTransGen.single requestForeign).tail forForeign).tail requestHome).tail
    forHome).tail seeValue).tail receiveValue).tail projectValue
  have innerInstalls : Step (pending afterCurrent (.functionChild site innerDemand inner fromHere frame parents))
      (pending afterCurrent (.functionBody site innerDemand innerDone frame parents)) :=
    move (Instruction.chainNext (chain := innerChain) (remaining := [])
      (activation := ⟨.pending innerDone.atom,innerDemand,innerDone,parents⟩) rfl (by cbv))
  have innerEnds : Step (pending afterCurrent (.functionBody site innerDemand innerDone frame parents))
      (pending afterCurrent (.functionChild site innerDemand innerDone completed frame parents)) :=
    move (Instruction.bodyTerminal (schedule := ⟨scope,[]⟩) (body_depth_unbounded ..) (by cbv) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)))
  have leavesFunction : Step (pending afterCurrent (.functionChild site innerDemand innerDone completed frame parents))
      (pending afterCurrent (.functionValue site innerDemand invocationFrame fromHere frame [(outerDemand,outer)])) :=
    move (Instruction.frameDoneInside rfl rfl (ReturnDemand.complete_returns_without_reading_again _ _ _))
  have readsInvocation : Step (pending afterCurrent (.functionValue site innerDemand invocationFrame fromHere frame [(outerDemand,outer)]))
      (pending afterCurrent (.functionChild site innerDemand invocationFrame fromHere frame [(outerDemand,outer)])) :=
    move (Instruction.functionValue (schedule := ⟨scope,[]⟩)
      (exit_through_reached_eval_scope (scope := innerScope) rfl (by cbv)
        ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))))
  have resumesOuter : Step (pending afterCurrent (.functionChild site innerDemand invocationFrame fromHere frame [(outerDemand,outer)]))
      (pending afterCurrent (.functionValue site outerDemand outer fromHere frame)) :=
    move (Instruction.frameDoneInside rfl rfl rfl)
  have outerSeesValue : Step (pending afterCurrent (.functionValue site outerDemand outer fromHere frame))
      (pending afterCurrent (.functionChild site outerDemand outer fromHere frame)) :=
    move (Instruction.functionValue (schedule := ⟨scope,[]⟩) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)))
  have outerInstalls : Step (pending afterCurrent (.functionChild site outerDemand outer fromHere frame))
      (pending afterCurrent (.functionBody site outerDemand outerDone frame)) :=
    move (Instruction.chainNext (chain := outerChain) (remaining := [])
      (activation := ⟨.pending outerDone.atom,outerDemand,outerDone,[]⟩) rfl (by cbv))
  have outerReturns : Step (pending afterCurrent (.functionBody site outerDemand outerDone frame))
      (pending afterCurrent (.functionChild site outerDemand outerDone completed frame)) :=
    move (Instruction.bodyTerminal (schedule := ⟨scope,[]⟩) (body_depth_unbounded ..) (by cbv) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)))
  have reachesType : Step (pending afterCurrent (.functionChild site outerDemand outerDone completed frame))
      (pending afterCurrent (.returned site outerDemand fromHere frame)) :=
    move (Instruction.frameDone rfl rfl (ReturnDemand.complete_returns_without_reading_again _ _ _))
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
  have returned := (((beforeChaining.tail innerInstalls).tail innerEnds).tail leavesFunction).tail readsInvocation
  exact (((((((returned.tail resumesOuter).tail outerSeesValue).tail outerInstalls).tail outerReturns).tail
    reachesType).tail acceptsType).tail published)

theorem the_named_query_fires_but_the_current_answer_publishes :
    ∃ (first last : Fired (ScheduledAlternatives.machine Unit instruction)) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit starts) ∧
      Represents last (ScheduledAlternatives.quiescent Unit ends) ∧
      observePath (publication (ScheduledAlternatives.machine Unit instruction)) path = [.raw (fromHere,frame)] :=
  ScheduledAlternatives.source_run_fires Unit named_query_does_not_change_a_functions_current_context

protected def unresolved : Call := {foreignCall with frame := []}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (unresolved)

private def unresolvedTarget := HERawSpaceQuery.queryTarget unresolved start.names
private def unresolvedNames := (IndexedSpaceQuery.allocate
  (IndexedSpaceQuery.beginQuery unresolvedTarget.supply unresolvedTarget.term) nativeBinder).supply
private def unresolvedOffer : OrderedSpaceReads.Offer :=
  ⟨0,routeClass :: foreignOffer.frame⟩
private def unresolvedHit : HERawSpaceQuery.Hit := ⟨0,foreignHit.result,unresolvedOffer.frame⟩
protected def refused := enterTypedEvalc env site true start scope unresolved
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (refused)

set_option maxHeartbeats 5000000 in
private theorem unrestricted_space_reply :
    env.equations () true RawBindingReconciliation.structural bounds unresolvedTarget = some ([unresolvedOffer],unresolvedNames) := by cbv

private theorem unrestricted_query : env.readEquation start true bounds unresolved =
    some (.bodies Atom.undefinedType unresolvedHit [],unresolvedNames) := by
  apply (HERawSpaceQuery.dispatchFrom_exact _ _ _ _ _ _ _).mpr
  refine ⟨[unresolvedOffer],unresolvedNames,unrestricted_space_reply,?_⟩
  apply one_body_with_supply (merged := unresolvedOffer.frame)
  · cbv
  · change HERawSpaceQuery.finish unresolvedTarget.output 0 unresolvedOffer.frame = some unresolvedHit
    rw [show unresolvedTarget.output = codeKey from by cbv]
    apply (HERawSpaceQuery.finish_exact _ _ _ _).mpr
    refine ⟨foreignHit.result,?_,?_,rfl⟩
    · apply (RawBindingReadout.resolves_iff ..).mpr
      rw [RawBindingReadout.resolve_unfold]
      cbv
    · cbv
  · cbv

/-- The absent binding is not evidence that the space has no matching
definition. A raw unification query could match, but the default
interpreter refuses to issue it on an unresolved variable operator. -/
theorem unresolved_operator_refuses_even_if_a_definition_could_match :
    (env.readEquation start true bounds unresolved).map (fun (decision,_) => match decision with
      | .unchanged _ => 0
      | .bodies _ _ rest => 1 + rest.length) = some 1 ∧
    instruction (.invoke site unresolved .typed (.named true)) start
      [.pending (terminalResult refused.site unresolved (.ofAtom Atom.notReducible) refused.receiver)] refused.state := by
  refine ⟨by rw [unrestricted_query]; rfl,?_⟩
  have eligible : NonGroundedCallRel env.dispatch unresolved.input.erase := by
    rw [show unresolved.input.erase = argument.erase from by cbv]
    simp [NonGroundedCallRel,Spec.Eval.Minimal.HostCall,Spec.Eval.Minimal.embeddedInstruction,argument,Value.erase,env]
  have safe : Receiver.mayInvoke unresolved.reduced .typed := by
    change ¬IsErrorRel argument.erase
    simp [argument,Value.erase,IsErrorRel]
  exact Instruction.variableRefusal
    (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := bounds)
    (site := site) (call := unresolved) (receiver := .typed) (targetSpace := .named true) (before := start)
    (entered := refused) safe eligible (by cbv) rfl

theorem a_variable_atom_or_argument_is_not_a_variable_operation (name : String) :
    refusesQuery (.var name) = false ∧ refusesQuery (.expression [.symbol "f",.var name]) = false :=
  ⟨rfl,by simp [refusesQuery, HERawInvocationSyntax.variableAtHead]⟩

theorem an_ambiguous_payload_cannot_select_either_context (label : Bool) :
    ¬Identifies (fun _ : Bool => address true) (address true) label := by
  intro chosen
  cases label with
  | false => cases chosen.unique true rfl
  | true => cases chosen.unique false rfl

protected def getContext : Value := .expression .active [.symbol "context-space"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (getContext)
protected def contextCursor : Cursor :=
  {outer with atom := .expression .active [.symbol "evalc",getContext,.grounded (address true)]}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (contextCursor)
private def contextCall := evalCall outerDemand contextCursor getContext frame
private def contextReceiver : Receiver := .minimal outerDemand contextCursor []

theorem context_space_under_evalc_still_returns_the_current_context :
    HELiveRawInvocationControls.Path (pending start (.functionBody site outerDemand contextCursor frame))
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

protected def held : Value := .expression .held [.symbol "template"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (held)
protected def tail : List Value := [.symbol "more"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (tail)
protected def consCursor : Cursor :=
  {outer with atom := .expression .active [.symbol "cons-atom",held,.expression .held tail]}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (consCursor)
protected def deconsCursor : Cursor :=
  {outer with atom := .expression .active [.symbol "decons-atom",.expression .active (held :: tail)]}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (deconsCursor)

theorem local_cons_and_decons_keep_the_held_child :
    instruction (.functionBody site outerDemand consCursor frame) start
      [.pending (.functionValue site outerDemand consCursor (.expression .active (held :: tail)) frame)] start ∧
    instruction (.functionBody site outerDemand deconsCursor frame) start
      [.pending (.functionValue site outerDemand deconsCursor (.expression .active [held,.expression .active tail])
        frame)] start :=
  ⟨Instruction.functionLocal .cons, Instruction.functionLocal .decons⟩

protected def printedError : Value := .ofAtom (Atom.error (.symbol "source") (.symbol "failure"))
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (printedError)
protected def errorCall : Call := {foreignCall with reduced := printedError}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInvocationControls (errorCall)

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
