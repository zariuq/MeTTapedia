import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquation
import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEquationFixtures
import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls

/-!
# A local range variable is still bound when a typed equation returns

The equation produces a Blue value, but applicability has bound the
declared range variable to Red. The generator keeps that variable in
scope until the range check. Discarding it first would accept the value
by binding a now-free variable to Blue.
-/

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

private def key := "result-type"
private def red : Atom := .symbol "Red"
private def blue : Atom := .symbol "Blue"
private def subject : Value := .symbol "item"
private def callee := "read-item"
private def invocation : Value := .expression .active [.symbol callee]
private def payload : Bool → GroundedValue
  | false => .custom "Space" "current"
  | true => .custom "Space" "selected"
private def frame : RawBindingScopeExit.Frame := [⟨[key],key,some (.ofAtom red)⟩]
private def record := Bindings.empty.assign key red
private def call : Call := ⟨invocation,.var key,[],[],frame⟩
private def equation : Atom := .expression [.symbol "=",invocation.erase,subject.erase]
private def types (context : Bool) : Space :=
  .ofList [.expression [.symbol ":",subject.erase,if context then blue else red]]
private def env : Environment Bool Unit where
  view _ := types
  services := {contextPayload := payload, nativeCall := fun _ _ _ _ _ _ _ _ => False}
  dispatch := {executable := fun _ => False, outcome := fun _ _ _ => False}
  lookup := scopedLookup
  equations _ context := HELiveRawEquationFixtures.authored (if context then [equation] else [])
  classes := fun _ _ => RawBindingReconciliation.structural
private def signature : SelectedTypePolicy :=
  ⟨.expression [.symbol "->",.var key],[],.var key,rfl⟩
private def site : Site Bool Nat :=
  ⟨0,.head ⟨⟨[],[],.active,.symbol callee,[],.var key⟩,signature⟩,false,[],[],none,none⟩
private def snapshot (context : Bool) : HEImportedSymbolTypes.Snapshot :=
  ⟨⟨⟨types context,[]⟩,fun _ => Space.empty⟩,1⟩
private def source := HEImportedPullControls.source
private def limits : HEPullRawCast.Limits := ⟨10,10⟩
private def casts (context : Bool) : CastReads Unit := ⟨TypeSubst,source,limits,fun _ => (snapshot context).read,none⟩
private def depth := 10

private abbrev State := Session Unit Nat
private abbrev Task := Work Bool Nat
private abbrev Job := ExpressionCollection.Job Task Atom Answer
private abbrev Conf := Source State Job Answer
private abbrev core := Instruction (Parent := Nat) env .ready casts depth
private abbrev machine := machineInstruction (Parent := Nat) env .ready casts depth
private abbrev Step := SourceStep machine
private abbrev Path := Relation.ReflTransGen Step

private def start : State := {ambient := (), names := ⟨[],0⟩, parentScope := fun _ => some []}
private def entered := enterTypedEvalc env site true start [] call
private def rangeFrame := prepareTypedRange (payload true) env.rangeReturnToken start.names [] call
private def cursor := rangeFrame.cursor call (payload true) start.sharedScopes.length
private def query := HERawSpaceQuery.queryTarget call entered.state.names
private def offered : RawBindingScopeExit.Frame := ⟨[query.output],query.output,some subject⟩ :: frame
private def hit : HERawSpaceQuery.Hit := ⟨0,subject,offered⟩
private def reached : State := {entered.state with names := (IndexedSpaceQuery.beginQuery query.supply query.term).supply}
private def producer := ReturnDemand.ofCall call call.range
private def args : HERawRangeContinuation.Args := ⟨invocation,subject,.var key,payload true⟩
private def resumption : HERawRangeContinuation.Resumption :=
  ⟨args,rangeFrame.allocation.names.returned,env.rangeReturnToken⟩
private def layout := resumption.layout rangeFrame.saved.scope rangeFrame.saved.scope
private def armed := prepareRangeCheck entered.site resumption layout frame reached
private def rangeState := armed.2
private def inRange := entered.site.withSavedScope armed.1.scope
private def destination : Destination Bool Nat := .range entered.site armed.1.readback
private def demand : ReturnDemand := {producer with caller := invocation.erase, reduced := invocation, expected := .var key}
private def request := demand.request armed.1.scope subject record
private def without := producer.request [] subject Bindings.empty
private def readWith (request : HEPullRawCast.Request) :=
  (run (snapshot true).read (HEPullRawCast.plan source limits request 30 rangeState.names)).answer
private def checked := {rangeState with names := (readWith request).2}
private def rawError := Value.ofAtom (mkError subject.erase (.badType (.var key) blue))
private def finalError := Value.ofAtom (mkError subject.erase (.badType red blue))

private def pending (state : State) (task : Task) : Conf := ⟨state,[.ordinary task],[]⟩
private def published : Conf := ⟨checked,[],[.raw (finalError,[])]⟩

private theorem ordinary {before after : State} {task next : Task}
    (step : core task before [.pending next] after) : Step (pending before task) (pending after next) :=
  SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary step)

private theorem presents : Presents record frame := by
  have graph : RawBindingReadout.ofRecord record = RawBindingScopeExit.graph frame := by cbv
  refine ⟨by decide +kernel,?_,fun name => congrArg (List.lookup name) graph⟩
  intro group member
  rcases List.mem_singleton.mp member with rfl
  exact ⟨by decide +kernel,by decide +kernel⟩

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

private theorem failed_read :
    HEPullRawCast.Read (snapshot true).read source limits request rangeState.names checked.names [(rawError,record)] := by
  apply (HEPullRawCast.read_exact ..).mpr
  exact ⟨30,.exhausted [blue],by cbv,rfl⟩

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
