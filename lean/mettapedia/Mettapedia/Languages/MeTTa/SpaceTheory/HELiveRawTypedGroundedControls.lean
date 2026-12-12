module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedEvaluation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuse
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls
-- cbv reduces Nat.repr in TypeReadSupply.freeSuffix
import all Init.Data.Repr

/-!
# The grounded reply checks its range in the reached named space

A producer changes which imported type assignment is visible, then
emits a value. The current space does not share that assignment.
Only the selected space after the producer admits the value.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 2500
set_option maxHeartbeats 2500000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Machines.ReadOnlyQuery (run)
open Mettapedia.Machines.VersionedValidation (RetainedDecision resolve)
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.Machines.ProgressObservation (observePath)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval (IsErrorRel SelectedTypePolicy)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (scopedLookup)
open Spec.Type.Presentation (TypeSubst)
open HERawTypedPreparation (CastReads Presents)
open HERawEquationEntry (Call)
open HELiveRawReturns (Session Site)
open HELiveRawBodies
open ScheduledAlternatives (Source SourceStep)
open HEImportedSymbolTypes.Examples (afterOneEdit editVersion edit_is_versioning)

protected def hook : GroundedValue := .custom "Executor" "install-then-emit"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (hook)
protected def good : Atom := .symbol "Ready"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (good)
protected def bad : Atom := .symbol "Stale"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (bad)
protected def emitted : Value := .symbol "ticket"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (emitted)
protected def invocation : Value := .expression .active [.grounded hook]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (invocation)
protected def call : Call := ⟨invocation,good,[],[],[]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (call)
protected def payload (selected : Bool) : GroundedValue := .custom "Space" (if selected then "named" else "current")
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (payload)
protected def declarations (world : Nat) (space : Bool) : Space :=
  .ofList [.expression [.symbol ":",emitted.erase,if space && world == 1 then good else bad]]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (declarations)

protected def importsAt (world : Nat) (space : Bool) : HEImportedSymbolTypes.Snapshot :=
  ⟨⟨⟨Space.empty,[7]⟩,fun origin => if origin = 7 then declarations world space else Space.empty⟩,1⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (importsAt)

protected def current (world : Nat) : Cut 1 := if world = 1 then 1 else 0
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (current)
protected def timeline (space : Bool) := afterOneEdit (importsAt 0 space) (importsAt 1 space)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (timeline)
protected def snapshot (world : Nat) (space : Bool) : HEImportedSymbolTypes.Snapshot := timeline space (current world)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (snapshot)

protected def base : Environment Bool Nat where
  view := declarations
  services := {contextPayload := payload, nativeCall := fun _ _ _ _ _ _ _ _ => False}
  dispatch := {executable := fun value => value = .grounded hook, outcome := fun _ _ _ => False}
  lookup := scopedLookup
  equations := fun _ _ _ _ _ => none
  classes := fun _ _ => RawBindingReconciliation.structural
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (base)

protected def reply : HERawGroundedInvocation.PrimitiveReply := .ok [(emitted,none)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (reply)
protected def executeWord (expected : HERawGroundedInvocation.PrimitiveReply) : HERawGroundedInvocation.ExecuteBindings Bool Nat :=
  fun space world op args supplied reached =>
    space = true ∧ world = 0 ∧ op = hook ∧ args = [] ∧ supplied = expected ∧ reached = 1
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (executeWord)
protected def execute := executeWord reply
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (execute)
protected def env := HERawGroundedInvocation.installExecution base execute
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (env)
protected def signature : SelectedTypePolicy := ⟨.expression [.symbol "->",good],[],good,rfl⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (signature)
protected def site : Site Bool Nat := ⟨0,.head ⟨⟨[],[],.active,.grounded hook,[],good⟩,signature⟩,false,[],[],none,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (site)
protected def source := HEImportedPullControls.source
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (source)
protected def limits : HEPullRawCast.Limits := ⟨10,10⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (limits)
protected def casts (space : Bool) : CastReads Nat := ⟨TypeSubst,source,limits,fun world => (snapshot world space).read,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (casts)
protected def depth := 10
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (depth)

protected abbrev State := Session Nat Nat
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (State)
protected abbrev Task := Work Bool Nat
protected abbrev Job := ExpressionCollection.Job HELiveRawTypedGroundedControls.Task Atom Answer
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (Job)
protected abbrev Conf := Source State Job Answer
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (Conf)
private abbrev core := Instruction (Parent := Nat) env .ready casts depth
protected abbrev machine := machineInstruction (Parent := Nat) env .ready casts depth
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (machine)
private abbrev Step := SourceStep machine
private abbrev Path := Relation.ReflTransGen Step

protected def start : State := {ambient := 0, names := ⟨[],0⟩, parentScope := fun _ => some []}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (start)
protected def entered := enterTypedEvalc env site true start [] call
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (entered)
protected def reached : State := afterGrounded entered.state 1 (.occurrences [(emitted,[])])
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (reached)
protected def rangeFrame := prepareTypedRange (payload true) env.rangeReturnToken start.names [] call
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (rangeFrame)
private def cursor := rangeFrame.cursor call (payload true) start.sharedScopes.length
protected def args : HERawRangeContinuation.Args := ⟨invocation,emitted,.ofAtom good,payload true⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (args)
protected def resumption : HERawRangeContinuation.Resumption :=
  ⟨args,rangeFrame.allocation.names.returned,env.rangeReturnToken⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (resumption)
protected def layout := resumption.layout rangeFrame.saved.scope rangeFrame.saved.scope
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (layout)
protected def armed := prepareRangeCheck entered.site resumption layout [] reached
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (armed)
protected def rangeState := armed.2
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (rangeState)
private def inRange := entered.site.withSavedScope armed.1.scope
private def destination : Destination Bool Nat := .range entered.site armed.1.readback
protected def demand := ReturnDemand.ofCall call call.range
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (demand)
protected def rangeDemand : ReturnDemand := {HELiveRawTypedGroundedControls.demand with caller := invocation.erase, reduced := invocation, expected := good}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (rangeDemand)
protected def request := rangeDemand.request [] emitted Bindings.empty
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (request)
protected def plans (world : Nat) (space : Bool) :=
  (run (snapshot world space).read (HEPullRawCast.plan source limits request 30 rangeState.names)).answer
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (plans)
protected def checked : State := {rangeState with names := (plans 1 true).2}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (checked)
protected def rejected := Value.ofAtom (mkError emitted.erase (.badType good bad))
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (rejected)
protected def pending (state : State) (work : HELiveRawTypedGroundedControls.Task) : Conf := ⟨state,[.ordinary work],[]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (pending)
protected def published : Conf := ⟨checked,[],[.raw (emitted,[])]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (published)

private theorem ordinary {before after : State} {work next : HELiveRawTypedGroundedControls.Task}
    (event : core work before [.pending next] after) : Step (pending before work) (pending after next) :=
  SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary event)

private theorem served :
    env.groundedAt entered.state entered.lookup call depth .materialized .emitted
      (.occurrences [(emitted,[])]) reached.ambient :=
  (HERawGroundedInvocation.reached_source_entry_exact base execute entered.state entered.lookup call depth
    .materialized .emitted (.occurrences [(emitted,[])]) reached.ambient).mpr
      ⟨rfl,rfl,rfl,.active,hook,[],reply,by cbv,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,by cbv⟩

private theorem to_range :
    Path (pending start (.invoke site call .typed (.named true)))
      (pending rangeState (.entry inRange rangeDemand emitted [] destination .primitiveMetta)) := by
  have issue : Step (pending start (.invoke site call .typed (.named true)))
      (pending reached (.nativeOccurrence entered.site entered.receiver call .materialized .emitted (emitted,[]))) := by
    apply ordinary
    refine Instruction.groundedPlain (site := site) (call := call) (before := start) (receiver := .typed)
      (targetSpace := .named true) (entered := entered) ?_ rfl served (by cbv)
    simp [Receiver.mayInvoke, call, invocation, Value.erase, IsErrorRel]
  have exposes : Step (pending reached (.nativeOccurrence entered.site entered.receiver call .materialized .emitted (emitted,[])))
      (pending reached (.produced entered.site entered.receiver demand .emitted emitted [])) :=
    ordinary (Instruction.nativeOccurrence (mode := .materialized) (reply := (emitted,[])))
  have receives : Step (pending reached (.produced entered.site entered.receiver demand .emitted emitted []))
      (pending reached (.functionValue entered.site demand cursor emitted [])) :=
    ordinary (Instruction.emittedValue (by simp [functionHead,emitted,Value.erase]))
  have resumed := range_receives_at_suffix (env := env) (policy := .ready) (casts := casts)
    (bounds := depth) (site := entered.site) (demand := demand) (cursor := cursor)
    (saved := rangeFrame.saved) (address := start.sharedScopes.length) (before := reached)
    (value := emitted) (projected := emitted) (frame := []) (kept := []) (schedule := ⟨[],[]⟩)
    [] [] rfl rfl ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
    (resume_range_exact.mpr ⟨resumption,layout,by cbv,rfl,prepare_checked_range (by cbv)⟩)
  have guard : Step (pending rangeState (.rangeCheck entered.site demand armed.1 []))
      (pending rangeState (.entry inRange rangeDemand emitted [] destination .primitiveMetta)) :=
    ordinary (Instruction.rangeGuard (by
      change armed.1.afterGuard 0 entered.site demand [] = _
      rw [pending_range_unbounded]
      change some (Work.entry inRange
        { HELiveRawTypedGroundedControls.demand with
          caller := invocation.erase
          reduced := invocation
          expected := (Value.ofAtom good).erase } emitted [] destination .primitiveMetta) = _
      simp only [Value.erase_ofAtom,rangeDemand]))
  exact ((((Relation.ReflTransGen.single issue).tail exposes).tail receives).trans resumed).tail guard

private theorem empty_classes : Presents Bindings.empty [] := by
  refine ⟨List.nodup_nil,?_,fun _ => rfl⟩
  intro _ absent
  cases absent

private theorem known_range :
    HEPullRawCast.Read (snapshot 1 true).read source limits request rangeState.names checked.names
      [(emitted,Bindings.empty)] := by
  apply (HEPullRawCast.read_exact ..).mpr
  exact ⟨30,.selected (.matched good Bindings.empty []),by cbv,rfl⟩

private theorem returns_from_range :
    Path (pending rangeState (.entry inRange rangeDemand emitted [] destination .primitiveMetta)) published := by
  have checks : Step (pending rangeState (.entry inRange rangeDemand emitted [] destination .primitiveMetta))
      (pending checked (.castReturn inRange (emitted,Bindings.empty) destination)) := by
    apply ordinary
    exact Instruction.cast (visible := []) (word := [(emitted,Bindings.empty)]) (reached := checked.names)
      (by cbv) (by cbv) empty_classes known_range
  have returns : Step (pending checked (.castReturn inRange (emitted,Bindings.empty) destination))
      (pending checked (.rangeReadback entered.site armed.1.readback emitted [])) :=
    ordinary (Instruction.finishCast (visible := []) (schedule := ⟨[],[]⟩) (by cbv) empty_classes
      ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)))
  have readback : Path (pending checked (.rangeReadback entered.site armed.1.readback emitted []))
      (pending checked (.returnValue entered.site emitted [])) := fixed_range_readback_at_suffix [] [] (by cbv)
  have leaves : Step (pending checked (.returnValue entered.site emitted [])) published :=
    SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary
      (Instruction.returnValue (visible := []) (schedule := ⟨[],[]⟩) rfl
        ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))))
  exact (((Relation.ReflTransGen.single checks).tail returns).trans readback).tail leaves

theorem an_emission_uses_the_named_space_after_the_actual_effect :
    ∃ (first last : Fired (ScheduledAlternatives.machine Unit machine)) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit (pending start (.invoke site call .typed (.named true)))) ∧
      Represents last (ScheduledAlternatives.quiescent Unit published) ∧
      observePath (publication (ScheduledAlternatives.machine Unit machine)) path = [.raw (emitted,[])] :=
  ScheduledAlternatives.source_run_fires Unit (to_range.trans returns_from_range)

theorem the_earlier_world_and_the_current_space_give_the_wrong_range_word :
    HEPullRawCast.Read (snapshot 0 true).read source limits request rangeState.names (plans 0 true).2
      [(rejected,Bindings.empty)] ∧
    HEPullRawCast.Read (snapshot 1 false).read source limits request rangeState.names (plans 1 false).2
      [(rejected,Bindings.empty)] := by
  constructor <;> apply (HEPullRawCast.read_exact ..).mpr <;>
    exact ⟨30,.exhausted [bad],by cbv,rfl⟩

protected def version (space : Bool) := editVersion (importsAt 0 space) (importsAt 1 space)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (version)
protected def reuse (space : Bool) : CastReads Nat :=
  CastReads.versioned source limits (fun cut => (timeline space cut).read) current id (version space)
    (edit_is_versioning (importsAt 0 space) (importsAt 1 space))
    (fun world plan => some (RetainedDecision.save (fun cut => (timeline space cut).read) id (version space)
      plan (earlier := 0) (Fin.zero_le (current world))))
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (reuse)

theorem a_reached_import_edit_recomputes_the_range_and_preserves_publication :
    let plan := HEPullRawCast.plan source limits request 30 rangeState.names
    let retained := RetainedDecision.save (fun cut => (timeline true cut).read) id (version true) plan
      (earlier := 0) (reached := 1) (by decide)
    (resolve plan 1 (some retained)).2 = .recomputed ∧
      HELiveRawPublicReports.ObservesFiring Unit env .ready reuse depth start checked
        (.invoke site call .typed (.named true)) [] (.completed [(emitted,[])]) := by
  refine ⟨by cbv,?_⟩
  apply (firing_observation_without_reuse Unit env .ready reuse depth start checked _ [] _).mpr
  change HELiveRawPublicReports.ObservesFiring Unit env .ready casts depth start checked
    (.invoke site call .typed (.named true)) [] (.completed [(emitted,[])])
  obtain ⟨first,last,path,origin,stop,observed⟩ := an_emission_uses_the_named_space_after_the_actual_effect
  refine ⟨first,last,path,origin,?_,?_⟩
  · simpa only [observed,published] using stop
  · rw [observed]
    rfl

protected def diagnostic (last : Bool) : Value :=
  .expression .active [.symbol "Error",.symbol (if last then "second" else "first"),.symbol "failed"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (diagnostic)
protected def diagnosticReply : HERawGroundedInvocation.PrimitiveReply :=
  .ok [(diagnostic false,none),(diagnostic true,none)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (diagnosticReply)
protected def diagnosticEnv := HERawGroundedInvocation.installExecution base (executeWord diagnosticReply)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (diagnosticEnv)
private abbrev diagnosticCore := Instruction (Parent := Nat) diagnosticEnv .ready casts depth
protected abbrev diagnosticMachine := machineInstruction (Parent := Nat) diagnosticEnv .ready casts depth
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (diagnosticMachine)
private abbrev DiagnosticStep := SourceStep diagnosticMachine
private abbrev DiagnosticPath := Relation.ReflTransGen DiagnosticStep

private def emissionJob (last : Bool) : HELiveRawTypedGroundedControls.Task :=
  .nativeOccurrence entered.site entered.receiver call .materialized .emitted (diagnostic last,[])
protected def diagnosticAnswer (last : Bool) : Answer := .raw (diagnostic last,[])
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (diagnosticAnswer)
private def diagnosticArgs (last : Bool) : HERawRangeContinuation.Args :=
  ⟨invocation,diagnostic last,.ofAtom good,payload true⟩
private def diagnosticResumption (last : Bool) : HERawRangeContinuation.Resumption :=
  ⟨diagnosticArgs last,rangeFrame.allocation.names.returned,diagnosticEnv.rangeReturnToken⟩
private def diagnosticLayout (last : Bool) :=
  (diagnosticResumption last).layout rangeFrame.saved.scope rangeFrame.saved.scope

private theorem pending_diagnostic {work next : HELiveRawTypedGroundedControls.Task} (waiting : List Job) (past : List Answer)
    (event : diagnosticCore work reached [.pending next] reached) :
    DiagnosticStep ⟨reached,waiting ++ [.ordinary work],past⟩ ⟨reached,waiting ++ [.ordinary next],past⟩ :=
  SourceStep.pop (waiting := waiting) (past := past) (ExpressionCollection.Instruction.ordinary event)

private theorem one_diagnostic_publishes_through_the_range (last : Bool) (waiting : List Job) (past : List Answer) :
    DiagnosticPath ⟨reached,waiting ++ [.ordinary (emissionJob last)],past⟩
      ⟨reached,waiting,past ++ [diagnosticAnswer last]⟩ := by
  have bare : HERawGroundedInvocation.readValue .materialized [] (diagnostic last) = diagnostic last := by
    cases last <;> cbv
  have produced : diagnosticCore (emissionJob last) reached
      [.pending (.produced entered.site entered.receiver demand .emitted (diagnostic last) [])] reached := by
    have source := Instruction.nativeOccurrence (env := diagnosticEnv) (policy := .ready) (casts := casts) (bounds := depth)
      (site := entered.site) (receiver := entered.receiver) (call := call) (mode := .materialized)
      (provenance := .emitted) (before := reached) (reply := (diagnostic last,[]))
    simpa only [bare,emissionJob,HELiveRawTypedGroundedControls.demand] using source
  have received : diagnosticCore (.produced entered.site entered.receiver demand .emitted (diagnostic last) []) reached
      [.pending (.functionValue entered.site demand cursor (diagnostic last) [])] reached :=
    Instruction.emittedValue (by cases last <;> simp [diagnostic,Value.erase,functionHead])
  have resume : HERawRangeContinuation.reachedReadback rangeFrame.saved reached.sharedScopes start.sharedScopes.length
      (diagnostic last) = some (diagnosticResumption last,diagnosticLayout last) := by
    cases last <;> cbv
  have range := range_receives_at_suffix (env := diagnosticEnv) (policy := .ready) (casts := casts)
    (bounds := depth) (site := entered.site) (demand := demand) (cursor := cursor)
    (saved := rangeFrame.saved) (address := start.sharedScopes.length) (before := reached)
    (value := diagnostic last) (projected := diagnostic last) (frame := []) (kept := []) (schedule := ⟨[],[]⟩)
    waiting past rfl rfl ((RawBindingScopeExit.exit_exact ..).mpr (by cases last <;> cbv))
    (resume_range_exact.mpr ⟨diagnosticResumption last,diagnosticLayout last,resume,rfl,
      prepare_stopped_range (value := diagnostic last) (by cases last <;> cbv)⟩)
  have readback : DiagnosticPath ⟨reached,waiting ++ [.ordinary (.rangeReadback entered.site
      (diagnosticLayout last).shortcutWord (diagnostic last) [])],past⟩
      ⟨reached,waiting ++ [.ordinary (.returnValue entered.site (diagnostic last) [])],past⟩ :=
    fixed_range_readback_at_suffix waiting past (by cases last <;> cbv)
  have returned : diagnosticCore (.returnValue entered.site (diagnostic last) []) reached
      [.finished (diagnosticAnswer last)] reached :=
    Instruction.returnValue (visible := []) (schedule := ⟨[],[]⟩) rfl
      ((RawBindingScopeExit.exit_exact ..).mpr (by cases last <;> cbv))
  exact ((((Relation.ReflTransGen.single (pending_diagnostic waiting past produced)).tail
    (pending_diagnostic waiting past received)).trans range).trans readback).tail
      (SourceStep.pop (waiting := waiting) (past := past) (ExpressionCollection.Instruction.ordinary returned))

protected def bothReports : Conf := ⟨reached,[],[diagnosticAnswer true,diagnosticAnswer false]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls (bothReports)

theorem emitted_diagnostics_publish_in_pending_stack_order :
    ∃ (first last : Fired (ScheduledAlternatives.machine Unit diagnosticMachine)) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit (pending start (.invoke site call .typed (.named true)))) ∧
      Represents last (ScheduledAlternatives.quiescent Unit bothReports) ∧
      observePath (publication (ScheduledAlternatives.machine Unit diagnosticMachine)) path =
        [diagnosticAnswer true,diagnosticAnswer false] := by
  have supplied :
      diagnosticEnv.groundedAt entered.state true call depth .materialized .emitted
        (.occurrences [(diagnostic false,[]),(diagnostic true,[])]) 1 :=
    (HERawGroundedInvocation.reached_source_entry_exact base (executeWord diagnosticReply) entered.state true call depth
      .materialized .emitted (.occurrences [(diagnostic false,[]),(diagnostic true,[])]) 1).mpr
        ⟨rfl,rfl,rfl,.active,hook,[],diagnosticReply,by cbv,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,by cbv⟩
  have clean : ¬IsErrorRel call.reduced.erase := by simp [call,invocation,Value.erase,IsErrorRel]
  have queued : DiagnosticStep (pending start (.invoke site call .typed (.named true)))
      ⟨reached,[.ordinary (emissionJob false),.ordinary (emissionJob true)],[]⟩ := by
    have issued := generated_plain_grounded_word_step diagnosticEnv .ready casts depth site (.named true) start [] call .materialized
      [(diagnostic false,[]),(diagnostic true,[])] 1 [] [] clean rfl supplied (by cbv)
    have same : afterGrounded entered.state 1 (.occurrences [(diagnostic false,[]),(diagnostic true,[])]) = reached := by cbv
    exact same ▸ issued
  have second := one_diagnostic_publishes_through_the_range true [.ordinary (emissionJob false)] []
  have first := one_diagnostic_publishes_through_the_range false [] [diagnosticAnswer true]
  exact ScheduledAlternatives.source_run_fires Unit (((Relation.ReflTransGen.single queued).trans second).trans first)

#print axioms an_emission_uses_the_named_space_after_the_actual_effect
#print axioms the_earlier_world_and_the_current_space_give_the_wrong_range_word
#print axioms a_reached_import_edit_recomputes_the_range_and_preserves_publication
#print axioms emitted_diagnostics_publish_in_pending_stack_order

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedGroundedControls
