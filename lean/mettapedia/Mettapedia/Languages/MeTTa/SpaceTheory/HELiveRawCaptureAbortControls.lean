module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReports
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls

/-!
# A malformed capture can still run its operand

The first operand of an overlong capture changes the reached world.
A nonempty child then prevents the next sibling from running; an
all-Empty child word fails at finalization instead. Neither exposes a
captured packet.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 2300000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureAbortControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval (SelectedTypePolicy)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (scopedLookup)
open Spec.Type.Presentation (TypeSubst)
open HELiveRawReturns (Session Site)
open HELiveRawBodies
open HERawTypedPreparation (CastReads)
open HERawFunctionFrames (Cursor)
open HERawNativePrimitive (Invocation Emission)
open HELiveRawPublicReports (ObservesFiring public_execution_iff)
open ScheduledAlternatives (Offer Source SourceStep)

protected def address : GroundedValue := .custom "Space" "home"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureAbortControls (address)
protected def hook : GroundedValue := .custom "Native" "write"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureAbortControls (hook)
protected def invocation : Invocation := ⟨.active,.symbol "write-data",hook,.expression .held []⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureAbortControls (invocation)
protected def extra : List Value := [.symbol "surplus"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureAbortControls (extra)
protected def input : Value := .expression .held (.symbol "collapse-bind" :: invocation.atom :: extra)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureAbortControls (input)
protected def output (productive : Bool) : Value := if productive then .symbol "answer" else .ofAtom Atom.empty
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureAbortControls (output)
protected def later : Value := .symbol "older-sibling"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureAbortControls (later)

protected def emissions (productive : Bool) : List (Emission Nat) :=
  (if productive then [⟨1,(later,[])⟩] else []) ++ [⟨1,(output productive,[])⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureAbortControls (emissions)

protected def nativeEnv (outputs : List (Emission Nat)) : Environment Unit Nat where
  view _ _ := Space.empty
  services := {contextPayload := fun _ => address, nativeCall := fun _ _ _ _ _ _ _ _ => False}
  dispatch := {executable := fun _ => False, outcome := fun _ _ _ => False}
  lookup := scopedLookup
  equations := fun _ _ _ _ _ => none
  classes := fun _ _ => RawBindingReconciliation.structural
  diagnostics := { (HERawPrimitiveFaults.Access.structural (fun (_ : Unit) => address)) with
    kind := fun _ kind token => if kind = .nativeFunction ∧ token = hook then some true else none }
  callNative _ before token operand classes word reached :=
    token = hook ∧ operand = invocation.args ∧ classes = [] ∧ word = outputs ∧ reached = before + 1
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureAbortControls (nativeEnv)

protected def env (productive : Bool) := nativeEnv (emissions productive)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureAbortControls (env)

protected def snapshot : HEImportedSymbolTypes.Snapshot := ⟨⟨⟨Space.empty,[]⟩,fun _ => Space.empty⟩,0⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureAbortControls (snapshot)
protected def views (_ : Unit) : CastReads Nat := ⟨TypeSubst,HEImportedPullControls.source,⟨1,1⟩,fun _ => snapshot.read,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureAbortControls (views)
protected def signature : SelectedTypePolicy := ⟨.expression [.symbol "->",Atom.atomType],[],Atom.atomType,rfl⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureAbortControls (signature)
protected def site : Site Unit Nat := ⟨0,.head ⟨⟨[],[],.active,.symbol "authored",[],Atom.atomType⟩,signature⟩,(),[],[],none,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureAbortControls (site)
protected abbrev State := Session Nat Nat
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureAbortControls (State)
private abbrev Task := Work Unit Nat
private abbrev Job := ScheduledJob Unit Nat
private abbrev Conf := Source State Job Answer
protected def initial : State := {ambient := 0, names := ⟨[],0⟩, parentScope := fun _ => none}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureAbortControls (initial)
def written : State := {initial with ambient := 1, sharedScopes := [[]]}
private def demand := ReturnDemand.atRoot input
private def root : Cursor := ⟨input,[],[],.root⟩
private def child : Cursor := ⟨invocation.atom,[],[],.operandResult (some (.capture extra)) (some 1)⟩
private def native (value : Value) : Cursor := ⟨value,[],[],.callResult invocation.saved 0⟩
private def parent : LocalParents := [(demand,child)]
private def nativeWork (value : Value) : Task := .functionBody site demand (native value) [] parent
private def openChild : Task := .openCaptureOperand site demand [] invocation.atom [] (some 1) extra
private def childWork : Task := .functionBody site demand child []
private def olderWork (productive : Bool) : List Task := if productive then [nativeWork later] else []
private def jobs (productive : Bool) : List Job := (olderWork productive).map .ordinary
private def toRun (productive : Bool) := (olderWork productive ++ [nativeWork (output productive)]).map (Offer.pending (Answer := Answer))
private def region := captureRegion site demand (.minimal demand root []) [] .held invocation.atom [] (some 1) extra
private abbrev core (productive : Bool) := Instruction (Parent := Nat) (env productive) .ready views 0
private abbrev machine (productive : Bool) := machineInstruction (Parent := Nat) (env productive) .ready views 0
private abbrev Step (productive : Bool) := SourceStep (machine productive)
private abbrev Path (productive : Bool) := Relation.ReflTransGen (Step productive)
private abbrev Child (productive : Bool) := ExpressionCollection.ChildStep (machine productive) region.completion
private abbrev Descends (productive : Bool) := Relation.ReflTransGen (Child productive)
private def pending (state : State) (work : Task) : Conf := ⟨state,[.ordinary work],[]⟩
private def inside (state : State) (waiting : List Job) (work : Task) : Conf := ⟨state,waiting ++ [.ordinary work],[]⟩
private def enclosed (state : Conf) : Conf := ExpressionCollection.enclose [] invocation.atom.erase [] state region.completion
private def received (productive : Bool) : Conf := ⟨written,jobs productive,[.raw (output productive,[])]⟩

private theorem moveChild {productive : Bool} {before after : State} {work next : Task} (waiting : List Job)
    (stage : core productive work before [.pending next] after)
    (same : region.completion.atChild [] (.ordinary work) = (.ordinary work : Job) := by rfl) :
    Child productive (inside before waiting work) (inside after waiting next) := by
  have fires : machine productive (region.completion.atChild [] (.ordinary work)) before [.pending (.ordinary next)] after := by
    rw [same]
    exact ExpressionCollection.Instruction.ordinary stage
  exact ExpressionCollection.ChildStep.pop (inside := waiting) (received := []) (work := .ordinary work) fires

private theorem empty_exit (value : Value) : RawBindingScopeExit.Exits [] [].contains ⟨[],[]⟩ value value [] := by
  apply (RawBindingScopeExit.exit_exact ..).mpr
  simp [RawBindingScopeExit.exit,RawBindingScopeExit.complete,RawBindingScopeExit.names,
    RawBindingScopeExit.retire,RawBindingScopeExit.expose,RawBindingScopeExit.departing,Value.substitute_identity]

private theorem child_writes (productive : Bool) :
    Child productive (pending initial childWork) (inside written (jobs productive) (nativeWork (output productive))) := by
  have ready : HERawNativePrimitive.Ready (env productive).diagnostics 0 invocation.atom invocation := ⟨rfl,by cbv⟩
  have provides : nativePrimitiveOffers (env productive).diagnostics.display 0
      site (.minimal demand child []) demand invocation [] (emissions productive) = some (toRun productive) := by
    cases productive <;> cbv
  have shared : scopeAfterNative initial.sharedScopes invocation child.scope (emissions productive) = [[]] := by
    cases productive <;> cbv
  have ran : core productive childWork initial (toRun productive) written := by
    have step := Instruction.functionNativePrimitive (env := env productive) (policy := .ready) (casts := views)
      (bounds := 0) (site := site) (demand := demand) (cursor := child) (parents := [])
      (before := initial) (after := 1) (frame := []) (invocation := invocation) (word := emissions productive)
      ready ⟨rfl,rfl,rfl,rfl,rfl⟩ provides
    simpa only [childWork,written,shared] using step
  have scheduled : machine productive (region.completion.atChild [] (.ordinary childWork)) initial
      ((toRun productive).map ExpressionCollection.embedOffer) written :=
    ExpressionCollection.Instruction.ordinary ran
  have opens := ExpressionCollection.ChildStep.pop (completion := region.completion) (inside := []) (received := [])
    (work := .ordinary childWork) scheduled
  cases productive <;> exact opens

private theorem child_replies (productive : Bool) :
    Descends productive (inside written (jobs productive) (nativeWork (output productive))) (received productive) := by
  let value := output productive
  let waiting := jobs productive
  let comesBack := Work.functionChild site demand (native value) value [] parent
  let shares := Work.functionValue site demand child value []
  let forwards := Work.functionChild site demand child value []
  have body : Child productive (inside written waiting (nativeWork value)) (inside written waiting comesBack) :=
    moveChild waiting (Instruction.bodyTerminal (body_depth_unbounded ..)
      (by cases productive <;> dsimp only [value] <;> cbv) (empty_exit value))
  have toParent : Child productive (inside written waiting comesBack) (inside written waiting shares) :=
    moveChild waiting (Instruction.frameDoneInside rfl rfl rfl)
  have exit : Child productive (inside written waiting shares) (inside written waiting forwards) :=
    moveChild waiting (Instruction.functionValue (empty_exit value))
  have word : machine productive (region.completion.atChild [] (.ordinary forwards)) written [.finished (.raw (value,[]))] written :=
    ExpressionCollection.Instruction.ordinary (Instruction.operandDone rfl rfl)
  have push : Child productive (inside written waiting forwards) (received productive) :=
    ExpressionCollection.ChildStep.pop (inside := waiting) (received := []) (work := .ordinary forwards) word
  exact (((Relation.ReflTransGen.single body).tail toParent).tail exit).tail push

private theorem capture_reaches_the_effect_and_reply (productive : Bool) :
    Path productive (pending initial (.start site input)) (enclosed (received productive)) := by
  have start : Step productive (pending initial (.start site input)) (pending initial (.functionBody site demand root [])) :=
    SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary
      (Instruction.start (activation := ⟨.pending input,demand,root,[]⟩) (by cbv)))
  have openRegion : Step productive (pending initial (.functionBody site demand root [])) (enclosed (pending initial openChild)) :=
    SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.enter (Opens.bodyCapture rfl))
  have installs : Child productive (pending initial openChild) (pending initial childWork) :=
    moveChild [] (Instruction.openCaptureOperand (activation := ⟨.pending invocation.atom,demand,child,[]⟩) (by cbv))
  have privateWord := ((Relation.ReflTransGen.single installs).tail (child_writes productive)).trans (child_replies productive)
  exact ((Relation.ReflTransGen.single start).tail openRegion).trans
    (ExpressionCollection.collect_observed_run [] invocation.atom.erase [] privateWord)

theorem the_first_nonempty_occurrence_aborts_before_its_older_sibling :
    ObservesFiring Unit (env true) .ready views 0 initial written (.start site input) [] (.aborted (.captureAppend input) []) := by
  let active : Job := .collect invocation.atom.erase [.ordinary (nativeWork later)] [.raw (output true,[])] region.completion
  have fails : AbortsAt (env true) written active (.captureAppend input) := by
    apply AbortsAt.collection (older := []) (child := .ordinary (nativeWork later))
    have interrupted : region.completion.atChild [.raw (output true,[])] (.ordinary (nativeWork later)) =
        (.ordinary (.hostAbort (.captureAppend input)) : Job) := by
      have kept : expression.keep (.raw (output true, [])) = true := by
        simp [expression, output, Answer.value, Value.erase, isEmptyAtom, Atom.empty, BEq.beq, Atom.beq]
      unfold region captureRegion
      simp only [extra,List.isEmpty_cons,Bool.false_eq_true,ite_false]
      apply ExpressionCollection.Completion.interrupts_child
      simp [kept, List.any_cons, input, extra]
    rw [interrupted]
    exact AbortsAt.retained
  apply (public_execution_iff Unit (env true) .ready views 0 initial written _ [] _).mp
  exact ⟨[],⟨[],active,capture_reaches_the_effect_and_reply true,fails⟩,rfl⟩

theorem all_empty_replies_reach_the_malformed_finalizer :
    ObservesFiring Unit (env false) .ready views 0 initial written (.start site input) [] (.aborted (.captureFinalize input) []) := by
  let task : Task := .hostAbort (.captureFinalize input)
  have closeWord : machine false (.collect invocation.atom.erase [] [.raw (output false,[])] region.completion) written
      [.pending (.ordinary task)] written := by
    unfold region captureRegion
    simp only [extra,List.isEmpty_cons,Bool.false_eq_true,ite_false]
    exact ExpressionCollection.close_batch_exact.mpr ⟨rfl,by cbv⟩
  have closes : Step false (enclosed (received false)) (pending written task) :=
    SourceStep.pop (waiting := []) (past := []) closeWord
  apply (public_execution_iff Unit (env false) .ready views 0 initial written _ [] _).mp
  exact ⟨[],⟨[],.ordinary task,(capture_reaches_the_effect_and_reply false).tail closes,AbortsAt.retained⟩,rfl⟩

section Published

protected def bad : Value := .expression .held [.symbol "collapse-bind"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureAbortControls (bad)
private def rootDemand := ReturnDemand.atRoot invocation.atom
private def nativeRoot : Cursor := ⟨invocation.atom,[],[],.root⟩
private def nativeParents : LocalParents := [(rootDemand,nativeRoot)]
private def emittedTask (value : Value) : Task := .functionBody site rootDemand (native value) [] nativeParents
private def emittedAnswer (word : String) : Answer := .raw (.symbol word,[])
protected def issued : List (Emission Nat) := [⟨1,(bad,[])⟩,⟨1,(.symbol "second",[])⟩,⟨1,(.symbol "first",[])⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureAbortControls (issued)
protected def reporting := nativeEnv issued
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureAbortControls (reporting)
private abbrev reportCore := Instruction (Parent := Nat) reporting .ready views 0
private abbrev reportMachine := machineInstruction (Parent := Nat) reporting .ready views 0
private abbrev ReportPath := Relation.ReflTransGen (SourceStep reportMachine)
private def onTop (waiting : List Job) (work : Task) (past : List Answer) : Conf :=
  ⟨written,waiting ++ [.ordinary work],past⟩

private theorem public_move {work next : Task} (waiting : List Job) (past : List Answer)
    (step : reportCore work written [.pending next] written) :
    SourceStep reportMachine (onTop waiting work past) (onTop waiting next past) :=
  SourceStep.pop (waiting := waiting) (past := past) (ExpressionCollection.Instruction.ordinary step)

private theorem a_native_leaf_publishes (name : String) (waiting : List Job) (past : List Answer) :
    ReportPath (onTop waiting (emittedTask (.symbol name)) past) ⟨written,waiting,past ++ [emittedAnswer name]⟩ := by
  let value := Value.symbol name
  have leaf := public_move waiting past (Instruction.bodyTerminal (env := reporting) (policy := .ready)
    (casts := views) (bounds := 0) (site := site) (demand := rootDemand) (cursor := native value)
    (frame := []) (parents := nativeParents) (before := written)
    (body_depth_unbounded ..) (by simp [native,value,Value.erase,Spec.Eval.Minimal.embeddedInstruction]) (empty_exit value))
  have leaves : SourceStep reportMachine (onTop waiting (.functionChild site rootDemand (native value) value [] nativeParents) past)
      (onTop waiting (.functionValue site rootDemand nativeRoot value []) past) :=
    public_move waiting past (Instruction.frameDoneInside rfl rfl rfl)
  have atRoot : SourceStep reportMachine (onTop waiting (.functionValue site rootDemand nativeRoot value []) past)
      (onTop waiting (.functionChild site rootDemand nativeRoot value []) past) :=
    public_move waiting past ((root_value_step_iff rfl).mpr ⟨rfl,rfl⟩)
  have report : SourceStep reportMachine (onTop waiting (.functionChild site rootDemand nativeRoot value []) past)
      ⟨written,waiting,past ++ [emittedAnswer name]⟩ :=
    SourceStep.pop (waiting := waiting) (past := past)
      (ExpressionCollection.Instruction.ordinary (Instruction.operandDone rfl rfl))
  exact (((Relation.ReflTransGen.single leaf).tail leaves).tail atRoot).tail report

theorem an_abort_keeps_the_already_published_order :
    ObservesFiring Unit reporting .ready views 0 initial written (.start site invocation.atom) []
      (.aborted (.missingCaptureOperand bad) [(.symbol "first",[]),(.symbol "second",[])]) := by
  let failing : Job := .ordinary (emittedTask bad)
  let later : Job := .ordinary (emittedTask (.symbol "second"))
  have enter : SourceStep reportMachine (pending initial (.start site invocation.atom))
      (pending initial (.functionBody site rootDemand nativeRoot [])) :=
    SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary
      (Instruction.start (activation := ⟨.pending invocation.atom,rootDemand,nativeRoot,[]⟩) (by cbv)))
  have offers : reportCore (.functionBody site rootDemand nativeRoot []) initial
      [.pending (emittedTask bad),.pending (emittedTask (.symbol "second")),.pending (emittedTask (.symbol "first"))] written := by
    have scopes : scopeAfterNative initial.sharedScopes invocation nativeRoot.scope issued = [[]] := by cbv
    have supplies : nativePrimitiveOffers reporting.diagnostics.display 0 site (.minimal rootDemand nativeRoot [])
        rootDemand invocation nativeRoot.scope issued =
        some [.pending (emittedTask bad),.pending (emittedTask (.symbol "second")),.pending (emittedTask (.symbol "first"))] := by cbv
    have runs := Instruction.functionNativePrimitive (env := reporting) (policy := .ready) (casts := views)
      (bounds := 0) (site := site) (demand := rootDemand) (cursor := nativeRoot) (frame := []) (parents := []) (before := initial)
      (invocation := invocation) (word := issued) (after := 1) ⟨rfl,by cbv⟩ ⟨rfl,rfl,rfl,rfl,rfl⟩ supplies
    simpa only [written,scopes] using runs
  have installs : SourceStep reportMachine (pending initial (.functionBody site rootDemand nativeRoot []))
      (onTop [failing,later] (emittedTask (.symbol "first")) []) :=
    SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary offers)
  have first := a_native_leaf_publishes "first" [failing,later] []
  have second := a_native_leaf_publishes "second" [failing] [emittedAnswer "first"]
  have failed : AbortsAt reporting written failing (.missingCaptureOperand bad) := AbortsAt.missingOperand rfl
  apply (public_execution_iff Unit reporting .ready views 0 initial written _ [] _).mp
  refine ⟨[emittedAnswer "first",emittedAnswer "second"],⟨[],failing,?_,failed⟩,by cbv⟩
  exact (((Relation.ReflTransGen.single enter).tail installs).trans first).trans second

#print axioms an_abort_keeps_the_already_published_order

end Published

#print axioms the_first_nonempty_occurrence_aborts_before_its_older_sibling
#print axioms all_empty_replies_reach_the_malformed_finalizer

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureAbortControls
