import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

/-!
# Reached raw HE unify

A successful primitive reads its template in the actual merged frame.
Only rebuilt ancestors reopen. A failed match returns its else template
without a second read at the primitive boundary; entering by eval can
already have read that template, along with the rest of the input.
-/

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
open HERawTypedPreparation (Presents CastReads)
open HELiveRawReturns (Session Site)
open HELiveRawBodies
open HERawFunctionFrames (Cursor)
open HERawEquationEntry (Call)
open ScheduledAlternatives (Source SourceStep)

private def env : WorldEnvironment Bool Unit where
  view _ _ := Space.empty
  services := {
    contextPayload := fun name => .custom "Space" (toString name)
    nativeCall := fun _ _ _ _ _ _ _ _ => False
  }
  dispatch := {executable := fun _ => False,outcome := fun _ _ _ => False}
  lookup := scopedLookup

private def typeSource : HEImportedPullApplicability.TypeSource TypeSubst where
  external := fun kind key => .grounded (.custom kind key)
  freshName := "subtype"
  alpha := (· == ·)
  probes := 2
  matcher := ⟨[],fun frame actual expected => if actual = expected then [frame] else [],TypeSubst.apply⟩

private def snapshot : HEImportedSymbolTypes.Snapshot := ⟨⟨⟨Space.empty,[]⟩,fun _ => Space.empty⟩,1⟩
private def casts : CastReads Unit := ⟨TypeSubst,typeSource,⟨10,10⟩,fun _ => snapshot.read⟩
private def sig : SelectedTypePolicy := ⟨.expression [.symbol "->",Atom.atomType],[],Atom.atomType,rfl⟩
private def site : Site Bool Nat :=
  ⟨0,.head ⟨⟨[],[],.active,.symbol "caller",[],Atom.atomType⟩,sig⟩,false,[],[],none⟩
private def start : Session Unit Nat := ⟨(),⟨[],0⟩,fun _ => some [],[]⟩
private def demand : ReturnDemand := ⟨.symbol "caller",.symbol "caller",Atom.atomType,[]⟩
private def bounds := 10

private def key := "local"
private def picked : Value := .symbol "picked"
private def group : RawBindingScopeExit.Class := ⟨[key],key,some picked⟩
private def classes : RawBindingScopeExit.Frame := [group]
private def merged := Bindings.empty.assign key picked.erase
private def held : Value := .expression .held [.symbol "quoted"]
private def template : Value := .expression .held [.symbol "return",.expression .held [.symbol "pair",.var key,held]]
private def result : Value := .expression .active [.symbol "pair",picked,held]
private def returned : Value := .expression .active [.symbol "return",result]
private def unused : Value := .symbol "unused"
private def source : Value := .expression .active [.symbol "unify",.var key,picked,template,unused]
private def cursor : Cursor := ⟨source,[],[],.functionResult⟩
private def receiver : Receiver := .minimal demand cursor []
private def exitLocal : RawBindingScopeExit.Schedule := ⟨[key],[⟨key,[]⟩]⟩

private theorem empty_presents : Presents Bindings.empty [] := by
  refine ⟨List.nodup_nil,?_,fun _ => rfl⟩
  intro _ present
  cases present

private theorem merged_presents : Presents merged classes := by
  have graph : RawBindingReadout.ofRecord merged = RawBindingScopeExit.graph classes := by cbv
  refine ⟨by decide +kernel,?_,fun name => congrArg (List.lookup name) graph⟩
  intro chosen member
  rcases List.mem_singleton.mp member with rfl
  exact ⟨by decide +kernel,by decide +kernel⟩

private abbrev State := Session Unit Nat
private abbrev Task := Work Bool Nat
private abbrev Conf := Source State Task Answer
private abbrev instruction : ScheduledAlternatives.Instruction State Task Answer :=
  Instruction env .ready (fun _ => casts) bounds
private abbrev Step := SourceStep instruction
private abbrev Path := Relation.ReflTransGen Step

private def pending (work : Task) : Conf := ⟨start,[work],[]⟩
private def finished (answer : Answer) : Conf := ⟨start,[],[answer]⟩

private theorem move {work job : Task}
    (stepped : instruction work start [.pending job] start) : Step (pending work) (pending job) :=
  SourceStep.pop (waiting := []) (past := []) stepped

private theorem publish {work : Task} {answer : Answer}
    (stepped : instruction work start [.finished answer] start) : Step (pending work) (finished answer) :=
  SourceStep.pop (waiting := []) (past := []) stepped

private theorem materialized : RawBindingReadout.materialize (RawBindingScopeExit.graph classes) template = returned := by
  cbv

theorem a_local_consequent_reaches_the_parent_without_leaking_its_binding :
    Path (pending (.functionBody site demand cursor [])) (finished (.raw (result,[]))) := by
  have entered : Step (pending (.functionBody site demand cursor []))
      (pending (.unifyOccurrence site receiver demand [] (.bound template merged))) := by
    apply move
    have sourceRead : HERawUnify.Reads env.dispatch bounds [] cursor.atom [.bound template merged] :=
      HERawUnify.Reads.covered (decision := .consequent merged []) empty_presents (by cbv)
    exact Instruction.functionUnify sourceRead
  have read : Step (pending (.unifyOccurrence site receiver demand [] (.bound template merged)))
      (pending (.functionValue site demand cursor returned classes)) := by
    apply move
    rw [← materialized]
    exact Instruction.unifyOccurrence (.bound merged_presents)
  have exit : Step (pending (.functionValue site demand cursor returned classes))
      (pending (.functionChild site demand cursor returned [])) :=
    move (Instruction.functionValue (schedule := exitLocal) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)))
  have child : Step (pending (.functionChild site demand cursor returned [])) (pending (.returned site demand result [])) :=
    move (Instruction.functionDone rfl rfl rfl)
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

private def missing : Value := .expression .active [.symbol "unify",.symbol "A",.symbol "B",unused,.var key]
private def missingCursor : Cursor := ⟨missing,[key],[],.functionResult⟩
private def missingCall : Call := ⟨missing,Atom.atomType,[],[key],classes⟩
private def missingDemand := ReturnDemand.ofCall missingCall Atom.atomType

/-- The else branch is not an extra substitution pass. Direct body execution
can still give a retained variable to its parent, whereas eval has already
substituted that variable in its input. Both carry the very same frame. -/
theorem else_keeps_the_frame_and_the_template_at_actual_entry :
    Path (pending (.functionBody site demand missingCursor classes))
      (pending (.functionValue site demand missingCursor (.var key) classes)) ∧
    Path (pending (.invoke site missingCall))
      (pending (.returned site missingDemand picked classes)) := by
  constructor
  · have first : Step (pending (.functionBody site demand missingCursor classes))
        (pending (.unifyOccurrence site (.minimal demand missingCursor []) demand classes (.unchanged (.var key)))) := by
      apply move
      have sourceRead : HERawUnify.Reads env.dispatch bounds classes missingCursor.atom [.unchanged (.var key)] :=
        .covered (decision := .otherwise) merged_presents (by cbv)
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
        exact .covered (decision := .otherwise) merged_presents (by cbv)
    exact (Relation.ReflTransGen.single first).tail (move (Instruction.unifyOccurrence (.unchanged _)))

theorem a_cutoff_cannot_offer_the_else_template (word : List HERawUnify.Reply) :
    ¬HERawUnify.Reads env.dispatch 0 classes missing word := by
  intro attempted
  obtain ⟨_,_,_,covered,_⟩ := (HERawUnify.well_formed_reads_exact ..).mp attempted
  rw [HERawUnify.capture_at_zero] at covered
  cases covered

private def malformed : Value := .expression .active [.symbol "unify",.symbol "A"]
private def malformedCursor : Cursor := ⟨malformed,[key],[],.functionResult⟩

/-- Malformed syntax gets the original structural error even with no
matching budget; it is neither an empty query nor the else branch. -/
theorem malformed_syntax_reports_a_structural_error_at_zero :
    Relation.ReflTransGen (SourceStep (Instruction env .ready (fun _ => casts) 0 : ScheduledAlternatives.Instruction State Task Answer))
      (pending (.functionBody site demand malformedCursor classes))
      (pending (.functionValue site demand malformedCursor (HERawUnify.arityError env.dispatch malformed) classes)) := by
  have reading : HERawUnify.Reads env.dispatch 0 classes malformed [.unchanged (HERawUnify.arityError env.dispatch malformed)] :=
    .badArity (by decide)
  exact (Relation.ReflTransGen.single (SourceStep.pop (waiting := []) (past := [])
    (Instruction.functionUnify reading))).tail
    (SourceStep.pop (waiting := []) (past := []) (Instruction.unifyOccurrence (.unchanged _)))

#print axioms a_local_consequent_reaches_the_parent_without_leaking_its_binding
#print axioms the_materialized_answer_is_an_actual_transform_publication
#print axioms else_keeps_the_frame_and_the_template_at_actual_entry
#print axioms a_cutoff_cannot_offer_the_else_template
#print axioms malformed_syntax_reports_a_structural_error_at_zero

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawUnifyControls
