import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodyDepth
import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls

/-!
# Inline HE capture keeps the reached source stack

At the same program and frame, limit two captures the operand's marked
overflow; limit three captures the operand's held value. Starting a
separate interpreter for the operand would miss the first overflow.
-/

set_option autoImplicit false
set_option maxRecDepth 2800
set_option maxHeartbeats 2100000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureDepthControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Machines.ProgressObservation (observePath)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval (SelectedTypePolicy)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (scopedLookup)
open Spec.Type.Presentation (TypeSubst)
open HELiveRawReturns (Session Site)
open HELiveRawBodies
open HERawTypedPreparation (CastReads)
open HERawFunctionFrames (Cursor)
open ScheduledAlternatives (Offer Source SourceStep)

private def address (named : Bool) : GroundedValue := .custom "Space" (if named then "named" else "current")
private def env (maximum : Nat) : Environment Bool Unit where
  view _ _ := Space.empty
  services := {contextPayload := address, nativeCall := fun _ _ _ _ _ _ _ _ => False}
  dispatch := {executable := fun _ => False, outcome := fun _ _ _ => False}
  lookup := scopedLookup
  equations := fun _ _ _ _ _ => none
  classes := fun _ _ => RawBindingReconciliation.structural
  maxStackDepth := maximum

private def snapshot : HEImportedSymbolTypes.Snapshot := ⟨⟨⟨Space.empty,[]⟩,fun _ => Space.empty⟩,0⟩
private def views (_ : Bool) : CastReads Unit := ⟨TypeSubst,HEImportedPullControls.source,⟨10,10⟩,fun _ => snapshot.read,none⟩
private def signature : SelectedTypePolicy := ⟨.expression [.symbol "->",Atom.atomType],[],Atom.atomType,rfl⟩
private def site : Site Bool Nat :=
  ⟨0,.head ⟨⟨[],[],.active,.symbol "caller",[],Atom.atomType⟩,signature⟩,false,[],[],none,none⟩

private abbrev State := Session Unit Nat
private abbrev Task := Work Bool Nat
private abbrev Job := ExpressionCollection.Job Task Atom Answer
private abbrev Conf := Source State Job Answer
private abbrev core (maximum : Nat) := Instruction (Parent := Nat) (env maximum) .ready views 0
private abbrev machine (maximum : Nat) := machineInstruction (Parent := Nat) (env maximum) .ready views 0
private abbrev Step (maximum : Nat) := SourceStep (machine maximum)
private abbrev Path (maximum : Nat) := Relation.ReflTransGen (Step maximum)

private def held : Value := .expression .held [.symbol "held",.symbol "inside"]
private def operand : Value := .expression .held [.symbol "metta",held,.ofAtom Atom.atomType,.grounded (address true)]
private def input : Value := .expression .active [.symbol "collapse-bind",operand]
private def diagnostic := HERawStackDepth.diagnostic operand
private def demand := ReturnDemand.atRoot input
private def initial : State := {ambient := (), names := ⟨[],0⟩, parentScope := fun _ => none}
private def root : Cursor := ⟨input,[],[],.root⟩
private def child : Cursor := ⟨operand,[],[],.operandResult (some .capture) (some 1)⟩
private def receiver := Receiver.minimal demand child []
private def receive := Work.captureBindings site demand (.minimal demand root []) []
private def completion := ExpressionCollection.Completion.batch receive (observeCapture .active [])
private def opensOperand := Work.openCaptureOperand site demand [] operand [] (some 1)
private abbrev Child (maximum : Nat) := ExpressionCollection.ChildStep (machine maximum) completion
private def pending (world : State) (work : Task) : Conf := ⟨world,[.ordinary work],[]⟩
private def inside (work : Task) := pending initial work
private def captured (result : Value) := RawBindingSnapshots.capture initial.snapshots [(result,[])]
private def published (result : Value) : Conf :=
  ⟨{initial with snapshots := (captured result).2},[],[.raw ((captured result).1,[])]⟩

private theorem moves {maximum : Nat} {before after : State} {work next : Task}
    (fired : core maximum work before [.pending next] after) : Step maximum (pending before work) (pending after next) :=
  SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary fired)

private theorem child_moves {maximum : Nat} {work next : Task}
    (fired : core maximum work initial [.pending next] initial) (unobserved : observeCapture .active [] [] work = work := by rfl) :
    Child maximum (inside work) (inside next) := by
  have issued : machine maximum (completion.atChild [] (.ordinary work)) initial [.pending (.ordinary next)] initial := by
    simp only [completion,ExpressionCollection.Completion.atChild,unobserved]
    exact ExpressionCollection.Instruction.ordinary fired
  exact ExpressionCollection.ChildStep.pop (inside := []) (received := []) (work := ExpressionCollection.Job.ordinary work) issued

private theorem installed (maximum : Nat) :
    installCaptureOperand ((env maximum).diagnostics.display ()) [] operand demand (some 1) =
      some ⟨.pending operand,demand,child,[]⟩ := by cbv

theorem the_inline_operand_does_not_start_a_fresh_stack :
    pendingBodyDepth (some 100) child [] = some 2 ∧
    HERawStackDepth.atInstruction 2 (some 1) true operand = .enter ∧
    bodyDepthGuard 2 none child [] = .overflow := by
  have depth := capture_operand_depth (installed 2) (some 100)
  have layout : HERawFunctionFrames.plan .throughFunctions [] operand [] = ⟨.pending operand,[]⟩ :=
    (HERawFunctionFrames.Installs.pending (by rfl)).exact
  rw [layout] at depth
  exact ⟨depth,by cbv,by cbv⟩

private theorem emptyExit (value : Value) : RawBindingScopeExit.Exits [] [].contains ⟨[],[]⟩ value value [] := by
  apply (RawBindingScopeExit.exit_exact ..).mpr
  simp [RawBindingScopeExit.exit,RawBindingScopeExit.complete,RawBindingScopeExit.names,
    RawBindingScopeExit.retire,RawBindingScopeExit.expose,RawBindingScopeExit.departing,Value.substitute_identity]

private theorem closes_with {maximum : Nat} {result : Value}
    (operandRun : Relation.ReflTransGen (Child maximum) (inside (.functionBody site demand child []))
      (inside (.functionValue site demand child result []))) :
    Path maximum (pending initial (.start site input)) (published result) := by
  have first : Step maximum (pending initial (.start site input)) (inside (.functionBody site demand root [])) :=
    moves (Instruction.start (activation := ⟨.pending input,demand,root,[]⟩) (by cbv))
  have enters : Step maximum (inside (.functionBody site demand root []))
      (ExpressionCollection.enclose [] operand.erase [] (inside opensOperand) completion) :=
    SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.enter (Opens.bodyCapture rfl))
  have installs : Child maximum (inside opensOperand) (inside (.functionBody site demand child [])) :=
    child_moves (Instruction.openCaptureOperand (installed maximum))
  have leaves : Child maximum (inside (.functionValue site demand child result []))
      (inside (.functionChild site demand child result [])) :=
    child_moves (Instruction.functionValue (emptyExit result))
  have childDone : Child maximum (inside (.functionChild site demand child result []))
      ⟨initial,[],[.raw (result,[])]⟩ := by
    have issued : machine maximum (completion.atChild [] (.ordinary (.functionChild site demand child result [])))
        initial [.finished (.raw (result,[]))] initial :=
      ExpressionCollection.Instruction.ordinary (Instruction.operandDone rfl rfl)
    exact ExpressionCollection.ChildStep.pop (completion := completion) (inside := []) (received := [])
      (work := ExpressionCollection.Job.ordinary (Work.functionChild site demand child result [])) issued
  have childTrace := (((Relation.ReflTransGen.single installs).trans operandRun).tail leaves).tail childDone
  have completed := ExpressionCollection.completed_observed_batch [] operand.erase [] receive (observeCapture .active []) childTrace
  let packet := (captured result).1
  let reached := {initial with snapshots := (captured result).2}
  have packs : Step maximum (inside (receive [.raw (result,[])]))
      (pending reached (.functionValue site demand root packet [])) :=
    moves (Instruction.captureBindings (snapshot_rows_from_raw [(result,[])]))
  have exposes : Step maximum (pending reached (.functionValue site demand root packet []))
      (pending reached (.functionChild site demand root packet [])) :=
    moves (Instruction.functionValue (schedule := ⟨[],[]⟩) ((Cursor.root_exit_exact rfl).mpr ⟨rfl,rfl⟩))
  have finishes : Step maximum (pending reached (.functionChild site demand root packet [])) (published result) :=
    SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary (Instruction.operandDone rfl rfl))
  exact (((((Relation.ReflTransGen.single first).tail enters).trans completed).tail packs).tail exposes).tail finishes

theorem overflow_is_retained_in_the_captured_packet :
    let runner := ScheduledAlternatives.machine Unit (machine 2)
    ∃ (first last : Fired runner) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit (pending initial (.start site input))) ∧
      Represents last (ScheduledAlternatives.quiescent Unit (published diagnostic)) ∧
      observePath (publication runner) path = [.raw ((captured diagnostic).1,[])] := by
  have stops : Child 2 (inside (.functionBody site demand child []))
      (inside (.functionValue site demand child diagnostic [])) := child_moves (Instruction.functionOverflow (by cbv))
  exact ScheduledAlternatives.source_run_fires Unit (closes_with (Relation.ReflTransGen.single stops))

theorem one_more_frame_of_headroom_captures_the_held_operand :
    Path 3 (pending initial (.start site input)) (published held) := by
  have identifies : HERawInvocationSyntax.Identifies address (address true) true := by
    refine ⟨rfl,?_⟩
    intro other same
    cases other with
    | false => exact ((by decide : address false ≠ address true) same).elim
    | true => rfl
  have valid : HERawInvocationSyntax.TypedMetta address operand held Atom.atomType true := by
    simpa only [operand,Value.erase_ofAtom] using HERawInvocationSyntax.TypedMetta.named
      (status := .held) (operand := held) (expected := Value.ofAtom Atom.atomType) identifies
  let opened := mettaChild site demand receiver operand held Atom.atomType true []
  have enters : Child 3 (inside (.functionBody site demand child [])) (inside opened) :=
    child_moves (Instruction.functionMetta valid (by cbv))
  have returns : Child 3 (inside opened) (inside (.functionValue site demand child held [])) :=
    child_moves (Instruction.deliver (origin := .primitiveMetta) (HERawInvocationSyntax.metta_atom_demand ..))
  exact closes_with ((Relation.ReflTransGen.single enters).tail returns)

#print axioms the_inline_operand_does_not_start_a_fresh_stack
#print axioms overflow_is_retained_in_the_captured_packet
#print axioms one_more_frame_of_headroom_captures_the_held_operand

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureDepthControls
