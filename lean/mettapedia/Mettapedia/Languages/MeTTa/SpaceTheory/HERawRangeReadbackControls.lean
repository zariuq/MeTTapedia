import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeSchedule
import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls

/-!
# Separating examples for the generated HE range return

An extended waiting scope is not the native instruction's copied
scope. A legitimate intermediate exit can also change a returned
name even though the final projection discards both names.
-/

set_option autoImplicit false
set_option maxRecDepth 2300
set_option maxHeartbeats 1800000

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeReadbackControls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Spec.Eval.Entry (Value)
open HERawRangeContinuation

private def held (name : String) : Value := .expression .held [.symbol "Reply",.var name]
private def failure (name : String) : Value := .expression .active [.symbol "Error",held name,.symbol "Stopped"]
private def native : GroundedValue := .custom "NativeFunc" "metta_call_return"
private def space : GroundedValue := .custom "Space" "named"
private def original : List String := ["retained"]
private def supplied : Args := ⟨.expression .active [.symbol "f",.var "retained"],failure "exiting",.ofAtom Atom.atomType,space⟩
private def resumption : Resumption := ⟨supplied,"private-return",native⟩
private def call : HERawEquationEntry.Call := ⟨supplied.invocation,Atom.atomType,[],original,[]⟩
private def names : Names := ⟨"private-result","private-return"⟩
private def saved := chain names call space native original
private def liveScopes := HERawFunctionFrames.SharedScopes.inherit [saved.scope] 0 ["exiting","only-in-function"]
private def reached : List String := (liveScopes[0]?).getD []
private def layout := resumption.layout saved.scope reached

theorem the_layout_uses_the_generated_template_and_the_live_scope_address :
    reachedReadback saved liveScopes 0 (failure "exiting") = some (resumption,layout) ∧
      reachedReadback saved [] 0 (failure "exiting") = none := by cbv

theorem late_names_extend_the_saved_function_but_not_the_native_instruction :
    layout.functionScope.contains "only-in-function" = true ∧
      layout.nativeScope.contains "only-in-function" = false ∧ layout.chain.scope.contains "only-in-function" = false := by cbv

private def starting : RawBindingScopeExit.Frame := [⟨["exiting","retained"],"exiting",none⟩]
private def afterAlias : RawBindingScopeExit.Frame := [⟨["retained"],"retained",none⟩]
private def preservesBoth : RawBindingScopeExit.Schedule := ⟨["exiting","retained"],[]⟩
private def redisplays : RawBindingScopeExit.Schedule := ⟨["exiting","retained"],[⟨"exiting",["retained"]⟩]⟩
private def outsideOne : RawBindingScopeExit.Schedule := ⟨["retained"],[⟨"retained",[]⟩]⟩
private def outsideBoth : RawBindingScopeExit.Schedule :=
  ⟨["exiting","retained"],[⟨"exiting",["retained"]⟩,⟨"retained",[]⟩]⟩
private def noNames (_ : String) := false

theorem the_reached_range_readback_cannot_be_replaced_by_the_outer_exit :
    supplied.shortcut = some (failure "exiting") ∧
    Readback layout.shortcutWord (failure "exiting",starting) (failure "retained",afterAlias) ∧
    RawBindingScopeExit.Exits afterAlias noNames outsideOne (failure "retained") (failure "retained") [] ∧
    RawBindingScopeExit.Exits starting noNames outsideBoth (failure "exiting") (failure "exiting") [] ∧
    (failure "retained").erase ≠ (failure "exiting").erase := by
  have nativeExit : RawBindingScopeExit.Exits starting layout.nativeScope.contains preservesBoth
      (failure "exiting") (failure "exiting") starting := (RawBindingScopeExit.exit_exact ..).mpr (by cbv)
  have functionExit : RawBindingScopeExit.Exits starting layout.functionScope.contains preservesBoth
      (failure "exiting") (failure "exiting") starting := (RawBindingScopeExit.exit_exact ..).mpr (by cbv)
  have chainExit : RawBindingScopeExit.Exits starting layout.chain.scope.contains redisplays
      (failure "exiting") (failure "retained") afterAlias := (RawBindingScopeExit.exit_exact ..).mpr (by cbv)
  have callerExit : RawBindingScopeExit.Exits afterAlias layout.invocationScope.contains ⟨["retained"],[]⟩
      (failure "retained") (failure "retained") afterAlias := (RawBindingScopeExit.exit_exact ..).mpr (by cbv)
  have streamed : Readback layout.shortcutWord (failure "exiting",starting) (failure "retained",afterAlias) := by
    apply Readback.expose nativeExit
    apply Readback.expose functionExit
    apply Readback.expose chainExit
    apply Readback.fill
    have binder : layout.chain.binder = "private-return" := rfl
    have supported : atomVariables (failure "retained").erase = ["retained"] := by cbv
    have fresh : layout.chain.binder ∉ atomVariables (failure "retained").erase := by rw [binder,supported]; decide
    rw [result_slot_of_fresh layout.chain.binder (failure "retained") fresh]
    exact .expose callerExit (.done _)
  have distinct : (failure "retained").erase ≠ (failure "exiting").erase := by
    have erasure (name : String) : (failure name).erase =
        .expression [.symbol "Error",.expression [.symbol "Reply",.var name],.symbol "Stopped"] := by
      simp only [failure,held,Value.erase,List.map_cons,List.map_nil]
    rw [erasure "retained",erasure "exiting"]
    intro same
    have payload := (List.cons.inj (List.cons.inj (Atom.expression.inj same)).2).1
    have var := (List.cons.inj (List.cons.inj (Atom.expression.inj payload)).2).1
    exact (by decide : ("retained" : String) ≠ "exiting") (Atom.var.inj var)
  exact ⟨by cbv,streamed,(RawBindingScopeExit.exit_exact ..).mpr (by cbv),
    (RawBindingScopeExit.exit_exact ..).mpr (by cbv),distinct⟩

theorem a_private_fill_keeps_the_inserted_mark_or_leaves_the_cyclic_occurrence :
    HERawFunctionFrames.fill "private" (held "retained") (returnAtom (.var "private")) = returnAtom (held "retained") ∧
    HERawFunctionFrames.fill "private" (held "private") (returnAtom (.var "private")) = returnAtom (.var "private") := by
  constructor
  · rw [fill_return_atom,result_slot_of_fresh]
    have supported : atomVariables (held "retained").erase = ["retained"] := by cbv
    rw [supported]
    decide
  · cbv

private def checkedResult := held "retained"
private def checkedArgs : Args := {supplied with received := checkedResult}
private def checkedLayout := ({resumption with args := checkedArgs} : Resumption).layout saved.scope reached
private def keepsFrame : RawBindingScopeExit.Frame := [⟨["retained"],"retained",some (held "open")⟩]
private def inner := checkedLayout.checkedChild checkedArgs "inner-return"

theorem a_checked_held_result_survives_every_protecting_scope :
    checkedArgs.shortcut = none ∧
      Readback (checkedLayout.checkedWord checkedArgs "inner-return") (checkedResult,keepsFrame) (checkedResult,keepsFrame) := by
  refine ⟨by cbv,readback_of_retained_frame ?_⟩
  intro action used
  change action ∈ ([.expose inner.scope,.fillPrivate inner.binder,
    .expose (checkedLayout.nativeScope ++ inner.scope),.expose checkedLayout.functionScope,
    .expose checkedLayout.chain.scope,.fillPrivate checkedLayout.chain.binder,.expose checkedLayout.invocationScope] : List ReturnAction) at used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (cbv; simp [RawBindingScopeExit.names,List.mem_cons])
  · intro found
    exact (by decide : ("inner-return" : String) ≠ "retained") (List.mem_singleton.mp found)
  · intro found
    exact (by decide : ("private-return" : String) ≠ "retained") (List.mem_singleton.mp found)

private def wrongTemplate : Value := .expression .active [
  .symbol "chain",.expression .active [.symbol "function",supplied.returnNativeInstruction native],
  .var "private-return",returnAtom (.var "unrelated")]

theorem a_mismatched_private_binder_is_not_a_generated_return :
    decodeResumption wrongTemplate = none := by cbv

section Scheduled

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Machines.ProgressObservation (observePath)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval (SelectedTypePolicy)
open Spec.Type.Presentation (TypeSubst)
open HELiveRawReturns (Session Site)
open HELiveRawBodies
open HERawTypedPreparation (CastReads)
open ScheduledAlternatives (Source SourceStep)

private def env : Environment Unit Unit where
  view _ _ := Space.empty
  services := {contextPayload := fun _ => space, nativeCall := fun _ _ _ _ _ _ _ _ => False}
  dispatch := {executable := fun _ => False, outcome := fun _ _ _ => False}
  lookup := Spec.Eval.Completed.scopedLookup
  equations := fun _ _ _ _ _ => none
  classes := fun _ _ => RawBindingReconciliation.structural
  maxStackDepth := 1

private def snapshot : HEImportedSymbolTypes.Snapshot := ⟨⟨⟨Space.empty,[]⟩,fun _ => Space.empty⟩,0⟩
private def views (_ : Unit) : CastReads Unit := ⟨TypeSubst,HEImportedPullControls.source,⟨1,1⟩,fun _ => snapshot.read,none⟩
private def signature : SelectedTypePolicy := ⟨.expression [.symbol "->",Atom.atomType],[],Atom.atomType,rfl⟩
private def site : Site Unit Nat := ⟨0,.head ⟨⟨[],[],.active,.symbol "caller",[],Atom.atomType⟩,signature⟩,(),[],[],none,none⟩
private def world : Session Unit Nat :=
  { ambient := ()
    names := ⟨[names.result,names.returned],2⟩
    parentScope := fun _ => some []
    sharedScopes := liveScopes }
private def cursor := (⟨evalOperand call space,saved.scope,[],.rangeResult saved 0⟩ : HERawFunctionFrames.Cursor)
private def demand := ReturnDemand.ofCall call Atom.atomType
private abbrev steps := machineInstruction (Parent := Nat) env .ready views 0
private abbrev State := Source (Session Unit Nat) (ExpressionCollection.Job (Work Unit Nat) Atom Answer) Answer
private def pending (work : Work Unit Nat) : State := ⟨world,[.ordinary work],[]⟩
private def result : State := ⟨world,[],[.raw (failure "retained",[])]⟩

/-- The changed scheduler, not just the readback relation, publishes
the name chosen by the generated intermediate return. -/
theorem the_scheduled_range_reports_the_intermediate_alias :
    let schedule := ScheduledAlternatives.machine Unit steps
    ∃ (first last : Fired schedule) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit
        (pending (.functionValue site demand cursor (failure "exiting") starting))) ∧
      Represents last (ScheduledAlternatives.quiescent Unit result) ∧
      observePath (publication schedule) path = [.raw (failure "retained",[])] := by
  have caseStudy := the_reached_range_readback_cannot_be_replaced_by_the_outer_exit
  obtain ⟨stopped,word,outer,_,_⟩ := caseStudy
  have read := the_layout_uses_the_generated_template_and_the_live_scope_address.1
  have expose : cursor.Exits world.sharedScopes starting preservesBoth (failure "exiting") (failure "exiting") starting :=
    (RawBindingScopeExit.exit_exact ..).mpr (by cbv)
  have resumed : Relation.ReflTransGen (SourceStep steps)
      (pending (.functionValue site demand cursor (failure "exiting") starting))
      (pending (.rangeReadback site layout.shortcutWord (failure "exiting") starting)) :=
    range_receives_at_suffix [] [] rfl rfl expose
      (resume_range_exact.mpr ⟨resumption,layout,read,rfl,prepare_stopped_range stopped⟩)
  have returns : Relation.ReflTransGen (SourceStep steps)
      (pending (.rangeReadback site layout.shortcutWord (failure "exiting") starting))
      (pending (.returnValue site (failure "retained") afterAlias)) :=
    range_readback_at_suffix [] [] word
  have publishes : SourceStep steps (pending (.returnValue site (failure "retained") afterAlias)) result :=
    SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary
      (Instruction.returnValue (visible := []) rfl outer))
  exact ScheduledAlternatives.source_run_fires Unit ((resumed.trans returns).tail publishes)

#print axioms the_scheduled_range_reports_the_intermediate_alias

end Scheduled

#print axioms the_layout_uses_the_generated_template_and_the_live_scope_address
#print axioms late_names_extend_the_saved_function_but_not_the_native_instruction
#print axioms the_reached_range_readback_cannot_be_replaced_by_the_outer_exit
#print axioms a_private_fill_keeps_the_inserted_mark_or_leaves_the_cyclic_occurrence
#print axioms a_checked_held_result_survives_every_protecting_scope
#print axioms a_mismatched_private_binder_is_not_a_generated_return

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeReadbackControls
