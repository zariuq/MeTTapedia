module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReports
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls

/-!
# Separating host abort, language overflow, and completion

The controls use authored programs and their reached agendas. The
same empty expression returns below the limit and aborts at it. A
private collector does not turn that abort into a captured error.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1700
set_option maxHeartbeats 1900000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawHostControls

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
open HELiveRawPublicReports (ObservesSource ObservesFiring public_execution_iff)
open ScheduledAlternatives (Offer Source SourceStep)

protected def address : GroundedValue := .custom "Space" "home"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawHostControls (address)
protected def env (maximum : Nat) : Environment Unit Unit where
  view _ _ := Space.empty
  services := {contextPayload := fun _ => address, nativeCall := fun _ _ _ _ _ _ _ _ => False}
  dispatch := {executable := fun _ => False, outcome := fun _ _ _ => False}
  lookup := scopedLookup
  equations := fun _ _ _ _ _ => none
  classes := fun _ _ => RawBindingReconciliation.structural
  maxStackDepth := maximum
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawHostControls (env)

protected def snapshot : HEImportedSymbolTypes.Snapshot := ⟨⟨⟨Space.empty,[]⟩,fun _ => Space.empty⟩,0⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawHostControls (snapshot)
protected def views (_ : Unit) : CastReads Unit := ⟨TypeSubst,HEImportedPullControls.source,⟨1,1⟩,fun _ => snapshot.read,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawHostControls (views)
protected def signature : SelectedTypePolicy := ⟨.expression [.symbol "->",Atom.atomType],[],Atom.atomType,rfl⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawHostControls (signature)
protected def site : Site Unit Nat := ⟨0,.head ⟨⟨[],[],.active,.symbol "authored",[],Atom.atomType⟩,signature⟩,(),[],[],none,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawHostControls (site)
protected abbrev State := Session Unit Nat
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawHostControls (State)
private abbrev Task := Work Unit Nat
private abbrev Job := ScheduledJob Unit Nat
private abbrev Conf := Source State Job Answer
protected def initial : State := {ambient := (), names := ⟨[],0⟩, parentScope := fun _ => none}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawHostControls (initial)
private abbrev core (maximum : Nat) := Instruction (Parent := Nat) (env maximum) .ready views 0
protected abbrev machine (maximum : Nat) := machineInstruction (Parent := Nat) (env maximum) .ready views 0
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawHostControls (machine)
private abbrev Step (maximum : Nat) := SourceStep (machine maximum)
private abbrev Path (maximum : Nat) := Relation.ReflTransGen (Step maximum)
private def pending (work : Task) : Conf := ⟨initial,[.ordinary work],[]⟩

protected def empty : Value := .expression .held []
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawHostControls (empty)
private def root (input : Value) : Cursor := ⟨input,[],[],.root⟩
private def active (input : Value) : Task := .functionBody site (ReturnDemand.atRoot input) (root input) []
protected def emptyAbort (maximum depth : Nat) := HostAbort.emptyHead empty maximum depth
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawHostControls (emptyAbort)
protected def missingOperand : Value := .expression .held [.symbol "collapse-bind"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawHostControls (missingOperand)

private theorem moves {maximum : Nat} {work next : Task}
    (step : core maximum work initial [.pending next] initial) : Step maximum (pending work) (pending next) :=
  SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary step)

private theorem launch {maximum : Nat} {input : Value}
    (installed : installRoot ((env maximum).diagnostics.display ()) input =
      some ⟨.pending input,ReturnDemand.atRoot input,root input,[]⟩) :
    Step maximum (pending (.start site input)) (pending (active input)) :=
  moves (Instruction.start installed)

private theorem failed_here : AbortsAt (env 1) initial (.ordinary (active empty)) (emptyAbort 1 1) :=
  AbortsAt.emptyHead rfl (by cbv)

theorem the_pending_empty_expression_aborts_at_the_limit :
    ObservesFiring Unit (env 1) .ready views 0 initial initial (.start site empty) [] (.aborted (emptyAbort 1 1) []) := by
  apply (public_execution_iff Unit (env 1) .ready views 0 initial initial _ [] _).mp
  exact ⟨[],⟨[],.ordinary (active empty),Relation.ReflTransGen.single (launch (by cbv)),failed_here⟩,rfl⟩

theorem the_same_expression_returns_with_one_frame_of_headroom :
    ObservesFiring Unit (env 2) .ready views 0 initial initial (.start site empty) [] (.completed [(empty,[])]) := by
  have enter : Step 2 (pending (.start site empty)) (pending (active empty)) := launch (by cbv)
  have reaches : Step 2 (pending (active empty))
      (pending (.functionChild site (ReturnDemand.atRoot empty) (root empty) empty [])) :=
    moves (Instruction.bodyTerminal (schedule := ⟨[],[]⟩) (by cbv) (by cbv) ((Cursor.root_exit_exact rfl).mpr ⟨rfl,rfl⟩))
  have exits : Step 2 (pending (.functionChild site (ReturnDemand.atRoot empty) (root empty) empty []))
      ⟨initial,[],[.raw (empty,[])]⟩ :=
    SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary (Instruction.operandDone rfl rfl))
  obtain ⟨first,last,path,starts,stops,reports⟩ :=
    ScheduledAlternatives.source_run_fires Unit (((Relation.ReflTransGen.single enter).tail reaches).tail exits)
  simp only [pending,List.length_nil,List.drop_zero] at reports
  refine ⟨first,last,path,starts,?_,?_⟩
  · simpa only [reports] using stops
  · rw [reports]
    rfl

theorem an_abort_is_not_an_exhausted_empty_answer :
    ∀ reached, ¬ ObservesSource (env 1) .ready views 0 initial reached (.start site empty) [] (.completed []) := by
  rintro reached ⟨_,evaluated,_⟩
  obtain ⟨installed,activeFrame,parsed,known,completed⟩ := completed_authored_input_iff.mp evaluated
  have installedFrame : installRoot ((env 1).diagnostics.display ()) empty = some activeFrame := by
    unfold installRoot
    rw [parsed.exact]
    exact known
  have expected : installRoot ((env 1).diagnostics.display ()) empty =
      some ⟨.pending empty,ReturnDemand.atRoot empty,root empty,[]⟩ := by cbv
  obtain rfl := Option.some.inj (installedFrame.symm.trans expected)
  cases completed with
  | fire attempted _ => exact failed_here.no_instruction _ _ attempted

theorem a_missing_capture_operand_aborts_before_opening_a_child :
    ObservesSource (env 0) .ready views 0 initial initial (.start site missingOperand) []
      (.aborted (.missingCaptureOperand missingOperand) []) := by
  refine ⟨[],⟨[],.ordinary (active missingOperand),Relation.ReflTransGen.single (launch (by cbv)),?_⟩,rfl⟩
  exact AbortsAt.missingOperand rfl

protected def unknown : Cursor := ⟨empty,[],[],.operandResult⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawHostControls (unknown)

theorem an_unknown_depth_is_neither_a_return_nor_an_abort :
    let work := Work.functionBody site (ReturnDemand.atRoot empty) unknown []
    (∀ offers after, ¬ machine 1 (.ordinary work) initial offers after) ∧
    (∀ fault, ¬ AbortsAt (env 1) initial (.ordinary work) fault) := by
  have notLocated : bodyDepthGuard 1 none unknown [] = .unlocated := by cbv
  have blocked : bodyDepthGuard (env 1).maxStackDepth (initial.parentSourceDepth site.parent) unknown [] ≠ .enter := by
    change bodyDepthGuard 1 none unknown [] ≠ .enter
    rw [notLocated]
    decide
  constructor
  · intro offers after ran
    cases ran with
    | ordinary normal =>
      have overflow := ((blocked_body_step_iff blocked).mp normal).1
      change bodyDepthGuard 1 none unknown [] = .overflow at overflow
      rw [notLocated] at overflow
      cases overflow
    | enter opening =>
      cases opening with
      | bodyCapture shape => simp [unknown,empty] at shape
  · intro fault stops
    cases stops with
    | emptyHead depth _ =>
      change (none : Option Nat) = some _ at depth
      cases depth
    | missingOperand shape => simp [unknown,empty] at shape

protected def capture : Value := .expression .active [.symbol "collapse-bind",empty]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawHostControls (capture)
private def demand := ReturnDemand.atRoot capture
private def child : Cursor := ⟨empty,[],[],.operandResult (some .capture) (some 1)⟩
private def opening := Work.openCaptureOperand site demand [] empty [] (some 1)
private def receiver := Receiver.minimal demand (root capture) []
private def completion := (captureRegion site demand receiver [] .active empty [] (some 1)).completion
private def childActive := Work.functionBody site demand child []
private def collecting (work : Task) : Job := .collect empty.erase [.ordinary work] [] completion

theorem an_inline_collection_cannot_swallow_a_host_abort :
    AbortedRun (env 2) .ready views 0 initial (.start site capture) initial (emptyAbort 2 2) [] := by
  have enters : Step 2 (pending (.start site capture)) (pending (active capture)) := launch (by cbv)
  have opens : Step 2 (pending (active capture)) ⟨initial,[collecting opening],[]⟩ :=
    SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.enter (Opens.bodyCapture rfl))
  have installed : core 2 opening initial [.pending childActive] initial :=
    Instruction.openCaptureOperand (activation := ⟨.pending empty,demand,child,[]⟩) (by cbv)
  have begins : Step 2 ⟨initial,[collecting opening],[]⟩ ⟨initial,[collecting childActive],[]⟩ :=
    SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.child
      (inside := []) (work := .ordinary opening) (received := []) (completion := completion)
      (ExpressionCollection.Instruction.ordinary installed))
  refine ⟨[],collecting childActive,((Relation.ReflTransGen.single enters).tail opens).tail begins,?_⟩
  exact AbortsAt.collection (older := []) (child := .ordinary childActive) (AbortsAt.emptyHead rfl (by cbv))

#print axioms the_pending_empty_expression_aborts_at_the_limit
#print axioms the_same_expression_returns_with_one_frame_of_headroom
#print axioms an_abort_is_not_an_exhausted_empty_answer
#print axioms a_missing_capture_operand_aborts_before_opening_a_child
#print axioms an_unknown_depth_is_neither_a_return_nor_an_abort
#print axioms an_inline_collection_cannot_swallow_a_host_abort

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawHostControls
