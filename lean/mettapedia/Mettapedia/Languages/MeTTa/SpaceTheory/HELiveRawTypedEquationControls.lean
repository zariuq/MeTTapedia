module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEquationFixtures
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls

/-!
# A local range variable is still bound when a typed equation returns

The equation produces a Blue value, but applicability has bound the
declared range variable to Red. The generator keeps that variable in
scope until the range check. Discarding it first would accept the value
by binding a now-free variable to Blue.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 3000000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Machines.ReadOnlyQuery (run)
open Mettapedia.Machines.ProgressObservation (observePath)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval (IsErrorRel NonGroundedCallRel SelectedTypePolicy)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (scopedLookup)
open Spec.Type.Presentation (TypeSubst)
open HELiveRawReturns (Session Site)
open HERawEquationEntry (Call)
open HERawTypedPreparation (CastReads Presents)
open HELiveRawBodies
open ScheduledAlternatives (Source SourceStep)

protected def key := "result-type"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (key)
protected def red : Atom := .symbol "Red"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (red)
protected def blue : Atom := .symbol "Blue"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (blue)
protected def subject : Value := .symbol "item"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (subject)
protected def callee := "read-item"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (callee)
protected def invocation : Value := .expression .active [.symbol callee]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (invocation)
protected def payload : Bool → GroundedValue
  | false => .custom "Space" "current"
  | true => .custom "Space" "selected"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (payload)
protected def frame : RawBindingScopeExit.Frame := [⟨[key],key,some (.ofAtom red)⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (frame)
protected def record := Bindings.empty.assign key red
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (record)
protected def call : Call := ⟨invocation,.var key,[],[],frame⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (call)
protected def equation : Atom := .expression [.symbol "=",invocation.erase,subject.erase]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (equation)
protected def types (context : Bool) : Space :=
  .ofList [.expression [.symbol ":",subject.erase,if context then blue else red]]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (types)
protected def env : Environment Bool Unit where
  view _ := types
  services := {contextPayload := payload, nativeCall := fun _ _ _ _ _ _ _ _ => False}
  dispatch := {executable := fun _ => False, outcome := fun _ _ _ => False}
  lookup := scopedLookup
  equations _ context := HELiveRawEquationFixtures.authored (if context then [equation] else [])
  classes := fun _ _ => RawBindingReconciliation.structural
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (env)
protected def signature : SelectedTypePolicy :=
  ⟨.expression [.symbol "->",.var key],[],.var key,rfl⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (signature)
protected def site : Site Bool Nat :=
  ⟨0,.head ⟨⟨[],[],.active,.symbol callee,[],.var key⟩,signature⟩,false,[],[],none,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (site)
protected def snapshot (context : Bool) : HEImportedSymbolTypes.Snapshot :=
  ⟨⟨⟨types context,[]⟩,fun _ => Space.empty⟩,1⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (snapshot)
protected def source := HEImportedPullControls.source
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (source)
protected def limits : HEPullRawCast.Limits := ⟨10,10⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (limits)
protected def casts (context : Bool) : CastReads Unit := ⟨TypeSubst,source,limits,fun _ => (snapshot context).read,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (casts)
protected def depth := 10
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (depth)

protected abbrev State := Session Unit Nat
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (State)
protected abbrev Task := Work Bool Nat
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (Task)
protected abbrev Job := ExpressionCollection.Job Task Atom Answer
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (Job)
protected abbrev Conf := Source State Job Answer
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (Conf)
private abbrev core := Instruction (Parent := Nat) env .ready casts depth
protected abbrev machine := machineInstruction (Parent := Nat) env .ready casts depth
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (machine)
private abbrev Step := SourceStep machine
private abbrev Path := Relation.ReflTransGen Step

protected def start : State := {ambient := (), names := ⟨[],0⟩, parentScope := fun _ => some []}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (start)
protected def entered := enterTypedEvalc env site true start [] call
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (entered)
protected def rangeFrame := prepareTypedRange (payload true) env.rangeReturnToken start.names [] call
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (rangeFrame)
private def cursor := rangeFrame.cursor call (payload true) start.sharedScopes.length
protected def query := HERawSpaceQuery.queryTarget call entered.state.names
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (query)
private def offered : RawBindingScopeExit.Frame := ⟨[query.output],query.output,some subject⟩ :: frame
private def hit : HERawSpaceQuery.Hit := ⟨0,subject,offered⟩
protected def reached : State := {entered.state with names := (IndexedSpaceQuery.beginQuery query.supply query.term).supply}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (reached)
protected def producer := ReturnDemand.ofCall call call.range
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (producer)
protected def args : HERawRangeContinuation.Args := ⟨invocation,subject,.var key,payload true⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (args)
protected def resumption : HERawRangeContinuation.Resumption :=
  ⟨args,rangeFrame.allocation.names.returned,env.rangeReturnToken⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (resumption)
protected def layout := resumption.layout rangeFrame.saved.scope rangeFrame.saved.scope
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (layout)
protected def armed := prepareRangeCheck entered.site resumption layout frame reached
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (armed)
protected def rangeState := armed.2
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (rangeState)
private def inRange := entered.site.withSavedScope armed.1.scope
private def destination : Destination Bool Nat := .range entered.site armed.1.readback
def demand : ReturnDemand := {producer with caller := invocation.erase, reduced := invocation, expected := .var key}
protected def request := demand.request armed.1.scope subject record
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (request)
protected def without := producer.request [] subject Bindings.empty
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (without)
protected def readWith (request : HEPullRawCast.Request) :=
  (run (snapshot true).read (HEPullRawCast.plan source limits request 30 rangeState.names)).answer
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (readWith)
protected def checked := {rangeState with names := (readWith request).2}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (checked)
protected def rawError := Value.ofAtom (mkError subject.erase (.badType (.var key) blue))
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (rawError)
protected def finalError := Value.ofAtom (mkError subject.erase (.badType red blue))
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (finalError)

protected def pending (state : State) (task : Task) : Conf := ⟨state,[.ordinary task],[]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (pending)
protected def published : Conf := ⟨checked,[],[.raw (finalError,[])]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (published)

private theorem ordinary {before after : State} {task next : Task}
    (step : core task before [.pending next] after) : Step (pending before task) (pending after next) :=
  SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary step)

protected theorem presents : Presents record frame := by
  have graph : RawBindingReadout.ofRecord record = RawBindingScopeExit.graph frame := by cbv
  refine ⟨by decide +kernel,?_,fun name => congrArg (List.lookup name) graph⟩
  intro group member
  rcases List.mem_singleton.mp member with rfl
  exact ⟨by decide +kernel,by decide +kernel⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (presents)

private theorem range_scope (state : State) : inRange.visible state = some armed.1.scope := rfl

private theorem reached_query :
    env.readEquation entered.state true depth call = some (.bodies call.range hit [],reached.names) := by cbv

private theorem to_range :
    Path (pending start (.invoke site call .typed (.named true)))
      (pending rangeState (.entry inRange demand subject frame destination .primitiveMetta)) := by
  have launched : Step (pending start (.invoke site call .typed (.named true)))
      (pending reached (.equationResult entered.site producer hit entered.receiver)) := by
    apply ordinary
    refine Instruction.queryPlain (entered := entered) (decision := .bodies call.range hit []) ?_ ?_ ?_ rfl reached_query (by cbv)
    · simp [Receiver.mayInvoke, call, invocation, callee, Value.erase, IsErrorRel]
    · have input : call.input = invocation := by cbv
      rw [input]
      simp [invocation,callee,Value.erase,NonGroundedCallRel,env,Spec.Eval.Minimal.HostCall,Spec.Eval.Minimal.embeddedInstruction]
    · cbv
  have emitted : Step (pending reached (.equationResult entered.site producer hit entered.receiver))
      (pending reached (.produced entered.site entered.receiver producer .emitted subject offered)) :=
    ordinary Instruction.equationResult
  have sees : Step (pending reached (.produced entered.site entered.receiver producer .emitted subject offered))
      (pending reached (.functionValue entered.site producer cursor subject offered)) :=
    ordinary (Instruction.emittedValue (by simp [functionHead,subject,Value.erase]))
  have forwarded : Path (pending reached (.functionValue entered.site producer cursor subject offered))
      (pending rangeState (.rangeCheck entered.site producer armed.1 frame)) := by
    have finished := range_receives_at_suffix (env := env) (policy := .ready) (casts := casts)
      (bounds := depth) (site := entered.site) (demand := producer) (cursor := cursor)
      (saved := rangeFrame.saved) (address := start.sharedScopes.length) (before := reached)
      (schedule := ⟨[query.output,key],[⟨query.output,[]⟩]⟩) (value := subject) (frame := offered)
      (projected := subject) (kept := frame)
      [] [] rfl rfl ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
      (resume_range_exact.mpr ⟨resumption,layout,by cbv,rfl,prepare_checked_range (by cbv)⟩)
    exact finished
  have guard : Step (pending rangeState (.rangeCheck entered.site producer armed.1 frame))
      (pending rangeState (.entry inRange demand subject frame destination .primitiveMetta)) :=
    ordinary (Instruction.rangeGuard (by
      change armed.1.afterGuard 0 entered.site producer frame = _
      rw [pending_range_unbounded]
      change some (Work.entry inRange
        { producer with
          caller := invocation.erase
          reduced := invocation
          expected := (Value.var key).erase } subject frame destination .primitiveMetta) = _
      simp only [Value.erase,demand]))
  exact ((((Relation.ReflTransGen.single launched).tail emitted).tail sees).trans forwarded).tail guard

protected theorem failed_read :
    HEPullRawCast.Read (snapshot true).read source limits request rangeState.names checked.names [(rawError,record)] := by
  apply (HEPullRawCast.read_exact ..).mpr
  exact ⟨30,.exhausted [blue],by cbv,rfl⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (failed_read)

theorem early_projection_changes_the_range_word :
    RawBindingScopeExit.Exits frame ([] : List String).contains ⟨[key],[⟨key,[]⟩]⟩ subject subject [] ∧
    HEPullRawCast.Read (snapshot true).read source limits request rangeState.names checked.names [(rawError,record)] ∧
    HEPullRawCast.Read (snapshot true).read source limits without rangeState.names (readWith without).2
      [(subject,Bindings.empty.assign key blue)] := by
  refine ⟨(RawBindingScopeExit.exit_exact ..).mpr (by cbv),failed_read,(HEPullRawCast.read_exact ..).mpr ?_⟩
  exact ⟨30,.selected (.matched blue (Bindings.empty.assign key blue) []),by cbv,rfl⟩

private theorem checks_then_projects :
    Path (pending rangeState (.entry inRange demand subject frame destination .primitiveMetta)) published := by
  have cast : Step (pending rangeState (.entry inRange demand subject frame destination .primitiveMetta))
      (pending checked (.castReturn inRange (rawError,record) destination)) := by
    apply ordinary
    refine Instruction.cast (visible := armed.1.scope) (word := [(rawError,record)]) (reached := checked.names) (by cbv)
      (range_scope rangeState) presents failed_read
  have transfer : Step (pending checked (.castReturn inRange (rawError,record) destination))
      (pending checked (.rangeReadback entered.site armed.1.readback rawError frame)) :=
    ordinary (Instruction.finishCast (visible := armed.1.scope) (schedule := ⟨[key],[]⟩) (range_scope checked) presents
      ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)))
  have readback : Path (pending checked (.rangeReadback entered.site armed.1.readback rawError frame))
      (pending checked (.returnValue entered.site rawError frame)) := fixed_range_readback_at_suffix [] [] (by cbv)
  have leave : Step (pending checked (.returnValue entered.site rawError frame)) published :=
    SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary
      (Instruction.returnValue (visible := []) (schedule := ⟨[key],[⟨key,[]⟩]⟩) rfl
        ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))))
  exact (((Relation.ReflTransGen.single cast).tail transfer).trans readback).tail leave

theorem the_typed_equation_reports_the_reached_type_mismatch :
    ∃ (first last : Fired (ScheduledAlternatives.machine Unit machine)) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit (pending start (.invoke site call .typed (.named true)))) ∧
      Represents last (ScheduledAlternatives.quiescent Unit published) ∧
      observePath (publication (ScheduledAlternatives.machine Unit machine)) path = [.raw (finalError,[])] :=
  ScheduledAlternatives.source_run_fires Unit (to_range.trans checks_then_projects)

#print axioms early_projection_changes_the_range_word
#print axioms the_typed_equation_reports_the_reached_type_mismatch

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls
