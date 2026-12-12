module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
-- Kernel cbv reduction needs Nat.repr body from Init.Data.Repr for RawBindingSnapshots.handle.
import all Init.Data.Repr

/-!
# Reached raw HE unify

A successful primitive reads its template in the actual merged frame.
Only rebuilt ancestors reopen. A failed match returns its else template
without a second read at the primitive boundary; entering by eval can
already have read that template, along with the rest of the input.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1600
set_option maxHeartbeats 1500000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ProgressObservation (observePath)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval (IsErrorRel IsEmptyOrErrorRel SelectedTypePolicy)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (WorldEnvironment scopedLookup)
open Spec.Type.Presentation (TypeSubst)
open HERawTypedPreparation (CastReads)
open HELiveRawReturns (Session Site)
open HELiveRawBodies
open HERawFunctionFrames (Cursor)
open HERawEquationEntry (Call)
open ScheduledAlternatives (Source SourceStep)

protected def env : Environment Bool Unit where
  view _ _ := Space.empty
  services := {
    contextPayload := fun name => .custom "Space" (toString name)
    nativeCall := fun _ _ _ _ _ _ _ _ => False
  }
  dispatch := {executable := fun _ => False,outcome := fun _ _ _ => False}
  lookup := scopedLookup
  equations := fun _ _ _ _ _ => none
  classes := fun _ _ => RawBindingReconciliation.structural
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (env)

protected def typeSource : HEImportedPullApplicability.TypeSource TypeSubst where
  external := fun kind key => .grounded (.custom kind key)
  freshName := "subtype"
  comparisons := .structural (· == ·)
  probes := 2
  matcher := HEInferenceFamilies.Matcher.ofTotal [] (fun frame actual expected => if actual = expected then [frame] else []) TypeSubst.apply
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (typeSource)

protected def snapshot : HEImportedSymbolTypes.Snapshot := ⟨⟨⟨Space.empty,[]⟩,fun _ => Space.empty⟩,1⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (snapshot)
protected def casts : CastReads Unit := ⟨TypeSubst,typeSource,⟨10,10⟩,fun _ => snapshot.read,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (casts)
protected def sig : SelectedTypePolicy := ⟨.expression [.symbol "->",Atom.atomType],[],Atom.atomType,rfl⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (sig)
protected def site : Site Bool Nat :=
  ⟨0,.head ⟨⟨[],[],.active,.symbol "caller",[],Atom.atomType⟩,sig⟩,false,[],[],none,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (site)
protected def access : HERawSnapshotRestore.Access :=
  ⟨RawBindingReconciliation.structural,
    fun l r => some ((Value.grounded l).erase == (Value.grounded r).erase),24,
    fun _ value => some (Atom.toString value.erase)⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (access)
protected def start : Session Unit Nat :=
  { ambient := ()
    names := ⟨[],0⟩
    parentScope := fun _ => some []
    snapshotAccess := some access }
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (start)
private def activeProfile := access.profile.atSnapshots access.compareGround start.snapshots access.equalityDepth
def demand : ReturnDemand := ⟨.symbol "caller",.symbol "caller",Atom.atomType,[],none⟩
protected def bounds := 10
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (bounds)

protected def key := "local"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (key)
protected def picked : Value := .symbol "picked"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (picked)
protected def group : RawBindingScopeExit.Class := ⟨[key],key,some picked⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (group)
protected def classes : RawBindingScopeExit.Frame := [group]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (classes)
protected def held : Value := .expression .held [.symbol "quoted"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (held)
protected def template : Value := .expression .held [.symbol "return",.expression .held [.symbol "pair",.var key,held]]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (template)
protected def result : Value := .expression .active [.symbol "pair",picked,held]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (result)
private def returned : Value := .expression .active [.symbol "return",result]
protected def unused : Value := .symbol "unused"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (unused)
protected def source : Value := .expression .active [.symbol "unify",.var key,picked,template,unused]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (source)
protected def cursor : Cursor := ⟨source,[],[],.functionResult⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (cursor)
private def receiver : Receiver := .minimal demand cursor []
private def exitLocal : RawBindingScopeExit.Schedule := ⟨[key],[⟨key,[]⟩]⟩

protected abbrev State := Session Unit Nat
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (State)
protected abbrev Task := Work Bool Nat
protected abbrev Conf := Source State HELiveRawUnifyControls.Task Answer
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (Conf)
protected abbrev instruction : ScheduledAlternatives.Instruction State HELiveRawUnifyControls.Task Answer :=
  Instruction env .ready (fun _ => casts) bounds
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (instruction)
protected abbrev Step := SourceStep instruction
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (Step)
protected abbrev Path := Relation.ReflTransGen Step

protected def pending (work : HELiveRawUnifyControls.Task) : Conf := ⟨start,[work],[]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (pending)
protected def finished (answer : Answer) : Conf := ⟨start,[],[answer]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (finished)

private theorem move {work job : HELiveRawUnifyControls.Task}
    (stepped : instruction work start [.pending job] start) : Step (pending work) (pending job) :=
  SourceStep.pop (waiting := []) (past := []) stepped

private theorem publish {work : HELiveRawUnifyControls.Task} {answer : Answer}
    (stepped : instruction work start [.finished answer] start) : Step (pending work) (finished answer) :=
  SourceStep.pop (waiting := []) (past := []) stepped

private theorem materialized : RawBindingReadout.materialize (RawBindingScopeExit.graph classes) template = returned := by
  cbv

theorem a_local_consequent_reaches_the_parent_without_leaking_its_binding :
    HELiveRawUnifyControls.Path (pending (.functionBody site demand cursor [])) (finished (.raw (result,[]))) := by
  have entered : Step (pending (.functionBody site demand cursor []))
      (pending (.unifyOccurrence site receiver demand [] (.bound template classes))) := by
    apply move
    have sourceRead : HERawUnify.Reads env.dispatch start.bindingProfile bounds [] cursor.atom [.bound template classes] :=
      HERawUnify.Reads.covered (profile := activeProfile) (word := [classes]) rfl (by cbv)
    exact Instruction.functionUnify sourceRead
  have read : Step (pending (.unifyOccurrence site receiver demand [] (.bound template classes)))
      (pending (.functionValue site demand cursor returned classes)) := by
    apply move
    rw [← materialized]
    exact Instruction.unifyOccurrence (.bound template classes)
  have exit : Step (pending (.functionValue site demand cursor returned classes))
      (pending (.functionChild site demand cursor returned [])) :=
    move (Instruction.functionValue (schedule := exitLocal) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)))
  have child : Step (pending (.functionChild site demand cursor returned [])) (pending (.returned site demand result [])) :=
    move (Instruction.frameDone rfl rfl rfl)
  have parent : Step (pending (.returned site demand result [])) (pending (.entry site demand result [])) := by
    apply move
    have step := Instruction.projectReturn (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := bounds)
      (site := site) (demand := demand) (before := start) (frame := []) (value := result)
      (visible := []) (schedule := ⟨[],[]⟩) (projected := result) (kept := []) rfl
      ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
    have queued : afterReturn site demand result [] = [.pending (.entry site demand result [])] := by cbv
    simpa only [queued] using step
  have delivered : Step (pending (.entry site demand result [])) (finished (.raw (result,[]))) := by
    apply publish
    have metatype : Spec.Eval.MetaTypeRel result.erase Atom.expressionType := by
      rw [show result.erase = .expression [.symbol "pair",picked.erase,held.erase] by cbv]
      exact .expression _
    exact Instruction.deliver (.pass (by simp [result,Value.erase,IsEmptyOrErrorRel,IsErrorRel,Atom.empty])
      metatype (.inl rfl))
  exact (((((Relation.ReflTransGen.single entered).tail read).tail exit).tail child).tail parent).tail delivered

theorem the_materialized_answer_is_an_actual_transform_publication :
    ∃ (first last : Fired (ScheduledAlternatives.machine Unit instruction)) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit (pending (.functionBody site demand cursor []))) ∧
      Represents last (ScheduledAlternatives.quiescent Unit (finished (.raw (result,[])))) ∧
      observePath (publication (ScheduledAlternatives.machine Unit instruction)) path = [.raw (result,[])] :=
  ScheduledAlternatives.source_run_fires Unit a_local_consequent_reaches_the_parent_without_leaking_its_binding

protected def missing : Value := .expression .active [.symbol "unify",.symbol "A",.symbol "B",unused,.var key]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (missing)
protected def missingCursor : Cursor := ⟨missing,[key],[],.functionResult⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (missingCursor)
protected def missingCall : Call := ⟨missing,Atom.atomType,[],[key],classes⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (missingCall)
protected def missingDemand := ReturnDemand.ofCall missingCall Atom.atomType
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (missingDemand)

/-- The else branch is not an extra substitution pass. Direct body execution
can still give a retained variable to its parent, whereas eval has already
substituted that variable in its input. Both carry the very same frame. -/
theorem else_keeps_the_frame_and_the_template_at_actual_entry :
    HELiveRawUnifyControls.Path (pending (.functionBody site demand missingCursor classes))
      (pending (.functionValue site demand missingCursor (.var key) classes)) ∧
    HELiveRawUnifyControls.Path (pending (.invoke site missingCall))
      (pending (.returned site missingDemand picked classes)) := by
  constructor
  · have first : Step (pending (.functionBody site demand missingCursor classes))
        (pending (.unifyOccurrence site (.minimal demand missingCursor []) demand classes (.unchanged (.var key)))) := by
      apply move
      have sourceRead : HERawUnify.Reads env.dispatch start.bindingProfile bounds classes missingCursor.atom
          [.unchanged (.var key)] := .covered (profile := activeProfile) (word := []) rfl (by cbv)
      exact Instruction.functionUnify sourceRead
    exact (Relation.ReflTransGen.single first).tail (move (Instruction.unifyOccurrence (.unchanged _)))
  · have first : Step (pending (.invoke site missingCall))
        (pending (.unifyOccurrence site .typed missingDemand classes (.unchanged picked))) := by
      apply move
      refine Instruction.invokeUnify (site := site) (call := missingCall) (receiver := .typed)
        (targetSpace := .current) (before := start) (word := [.unchanged picked]) ?_ ?_ ?_
      · simp [Receiver.mayInvoke,missingCall,missing,Value.erase,IsErrorRel]
      · rintro ⟨_,_,_,impossible⟩
        exact impossible
      · have input : missingCall.input =
            .expression .active [.symbol "unify",.symbol "A",.symbol "B",unused,picked] := by cbv
        rw [input]
        exact .covered (profile := activeProfile) (word := []) rfl (by cbv)
    exact (Relation.ReflTransGen.single first).tail (move (Instruction.unifyOccurrence (.unchanged _)))

theorem a_cutoff_cannot_offer_the_else_template (word : List HERawUnify.Reply) :
    ¬HERawUnify.Reads env.dispatch start.bindingProfile 0 classes missing word := by
  intro attempted
  obtain ⟨_,_,_,covered,_⟩ := (HERawUnify.well_formed_reads_exact ..).mp attempted
  rw [HERawUnify.capture_at_zero] at covered
  cases covered

protected def malformed : Value := .expression .held [.symbol "unify",.symbol "A",.symbol "B",.symbol "C"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (malformed)
protected def malformedCursor : Cursor := ⟨malformed,[key],[],.functionResult⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (malformedCursor)

/-- Malformed syntax gets the original structural error even with no
matching budget; it is neither an empty query nor the else branch. -/
theorem malformed_syntax_reports_a_structural_error_at_zero :
    Relation.ReflTransGen (SourceStep (Instruction env .ready (fun _ => casts) 0 : ScheduledAlternatives.Instruction State HELiveRawUnifyControls.Task Answer))
      (pending (.functionBody site demand malformedCursor classes))
      (pending (.functionValue site demand malformedCursor (HERawUnify.arityError env.dispatch malformed) classes)) := by
  have reading : HERawUnify.Reads env.dispatch start.bindingProfile 0 classes malformed
      [.unchanged (HERawUnify.arityError env.dispatch malformed)] :=
    .badArity (by decide)
  exact (Relation.ReflTransGen.single (SourceStep.pop (waiting := []) (past := [])
    (Instruction.functionUnify reading))).tail
    (SourceStep.pop (waiting := []) (past := []) (Instruction.unifyOccurrence (.unchanged _)))

protected def badArityText : String :=
  "expected: (unify <atom> <pattern> <then> <else>), found: (unify A B C)"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (badArityText)

protected def checkingRenderer : Spec.Eval.GroundedDispatch :=
  { env.dispatch with
    unifyBadArityMessage := fun atom =>
      if atom == .expression [.symbol "unify",.symbol "A",.symbol "B",.symbol "C"] then badArityText
      else "different source" }
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (checkingRenderer)

theorem malformed_error_preserves_its_held_subject_without_a_profile :
    HERawUnify.Reads checkingRenderer none 0 classes malformed
      [.unchanged (HERawUnify.arityError checkingRenderer malformed)] ∧
    HERawUnify.arityError checkingRenderer malformed =
      .expression .active [.symbol "Error",malformed,.symbol badArityText] ∧
    (HERawUnify.arityError env.dispatch malformed).erase =
      mkUnifyBadArityError malformed.erase := by
  refine ⟨.badArity (by decide),by cbv,?_⟩
  exact HERawUnify.arity_error_erases env.dispatch malformed

protected def activeCaller : RawBindingScopeExit.Frame := [⟨[key],key,some (held.withStatus .active)⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (activeCaller)
protected def heldMatch : RawBindingScopeExit.Frame := [⟨[key],key,some held⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (heldMatch)
protected def markedTemplate : Value := .expression .held [.symbol "box",.var key]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (markedTemplate)
protected def markedInput : Value := .expression .active [.symbol "unify",.var key,held,markedTemplate,unused]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (markedInput)
protected def markedCursor : Cursor := ⟨markedInput,[key],[],.operandResult⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (markedCursor)
private def markedReceiver : Receiver := .minimal demand markedCursor []

theorem the_matched_mark_wins_over_the_callers_equal_erasure :
    held.erase = (held.withStatus .active).erase ∧
      HELiveRawUnifyControls.Path (pending (.functionBody site demand markedCursor activeCaller))
        (pending (.functionValue site demand markedCursor (.expression .active [.symbol "box",held]) heldMatch)) := by
  refine ⟨(Value.erase_withStatus held .active).symm,?_⟩
  have compared : HERawUnify.capture activeProfile activeCaller (.var key) held bounds = some [heldMatch] := by cbv
  have ready : HERawUnify.Reads env.dispatch start.bindingProfile bounds activeCaller markedInput [.bound markedTemplate heldMatch] :=
    .covered (profile := activeProfile) (word := [heldMatch]) rfl compared
  have enter : Step (pending (.functionBody site demand markedCursor activeCaller))
      (pending (.unifyOccurrence site markedReceiver demand activeCaller (.bound markedTemplate heldMatch))) :=
    move (Instruction.functionUnify (before := start) (site := site) (demand := demand) (cursor := markedCursor)
      (frame := activeCaller) (parents := []) ready)
  have materializes : RawBindingReadout.materialize (RawBindingScopeExit.graph heldMatch) markedTemplate =
      .expression .active [.symbol "box",held] := by cbv
  have returnIt := Instruction.unifyOccurrence (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := bounds)
    (site := site) (demand := demand) (receiver := markedReceiver) (caller := activeCaller) (before := start)
    (HERawUnify.Returns.bound markedTemplate heldMatch)
  rw [materializes] at returnIt
  exact (Relation.ReflTransGen.single enter).tail (move returnIt)

protected def innerShared : RawBindingScopeExit.Frame := [⟨["a","b"],"a",none⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (innerShared)
protected def innerApart : RawBindingScopeExit.Frame := [⟨["a"],"a",none⟩,⟨["b"],"b",none⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (innerApart)
protected def linkTo (position : Nat) : RawBindingScopeExit.Frame :=
  [⟨["link"],"link",some (.grounded (RawBindingSnapshots.handle position))⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (linkTo)
protected def history : RawBindingSnapshots.Store := [innerShared,innerApart,linkTo 0,linkTo 1]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (history)
protected def sourceHandle : Value := .grounded (RawBindingSnapshots.handle 2)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (sourceHandle)
protected def targetHandle : Value := .grounded (RawBindingSnapshots.handle 3)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (targetHandle)
protected def samePayload : Value := .symbol "same-payload"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (samePayload)
protected def addressInput : Value := .expression .active [.symbol "unify",sourceHandle,targetHandle,samePayload,unused]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (addressInput)
protected def addressCursor : Cursor := ⟨addressInput,[key],[],.operandResult⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (addressCursor)
protected def addressReceiver : Receiver := .minimal demand addressCursor []
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (addressReceiver)
protected def addressedState : State := {start with snapshots := history}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (addressedState)
protected def restrictedAccess : HERawSnapshotRestore.Access := {access with equalityDepth := 2}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (restrictedAccess)
protected def restrictedState : State := {addressedState with snapshotAccess := some restrictedAccess}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls (restrictedState)
private def addressProfile := access.profile.atSnapshots access.compareGround history access.equalityDepth
private def restrictedProfile := restrictedAccess.profile.atSnapshots restrictedAccess.compareGround history restrictedAccess.equalityDepth

theorem live_unify_compares_the_reached_nested_payloads_or_waits :
    instruction (.functionBody site demand addressCursor classes) addressedState
      [.pending (.unifyOccurrence site addressReceiver demand classes (.bound samePayload classes))] addressedState ∧
    ∀ word, ¬HERawUnify.Reads env.dispatch restrictedState.bindingProfile bounds classes addressInput word := by
  constructor
  · have compared : HERawUnify.capture addressProfile classes sourceHandle targetHandle bounds = some [classes] := by cbv
    have ready : HERawUnify.Reads env.dispatch addressedState.bindingProfile bounds classes addressInput
        [.bound samePayload classes] := .covered (profile := addressProfile) (word := [classes]) rfl compared
    exact Instruction.functionUnify (before := addressedState) (site := site) (demand := demand) (cursor := addressCursor)
      (frame := classes) (parents := []) ready
  · intro word attempted
    obtain ⟨profile,_,supplied,compared,_⟩ := (HERawUnify.well_formed_reads_exact ..).mp attempted
    have selected : restrictedState.bindingProfile = some restrictedProfile := rfl
    have same := Option.some.inj (supplied.symm.trans selected)
    subst profile
    have pendingComparison : HERawUnify.capture restrictedProfile classes sourceHandle targetHandle bounds = none := by cbv
    rw [pendingComparison] at compared
    cases compared

#print axioms a_local_consequent_reaches_the_parent_without_leaking_its_binding
#print axioms the_materialized_answer_is_an_actual_transform_publication
#print axioms else_keeps_the_frame_and_the_template_at_actual_entry
#print axioms a_cutoff_cannot_offer_the_else_template
#print axioms malformed_syntax_reports_a_structural_error_at_zero
#print axioms malformed_error_preserves_its_held_subject_without_a_profile
#print axioms the_matched_mark_wins_over_the_callers_equal_erasure
#print axioms live_unify_compares_the_reached_nested_payloads_or_waits

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls
