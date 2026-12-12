module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEvaluation

@[expose] public section

/-!
# Returning a reached HE primitive diagnostic

A malformed primitive issues one pending return in the reached session.
The normal receiver, not the diagnostic rule, exposes its bindings and
decides whether anything gets published.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval.Entry (Value Status)
open Spec.Eval.Completed (Policy)
open Spec.Eval.Minimal (HostCall)
open HELiveRawReturns (Session Site)
open HERawEquationEntry (Call)
open HERawTypedPreparation (CastReads)
open HERawInvocationSyntax (Target)
open HERawPrimitiveFaults (Access Reads inspect inspect_exact no_diagnostic_for_unlisted_head)
open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open ScheduledAlternatives (Offer EvalAgenda)

variable {Context World Parent : Type} [DecidableEq Parent]

private theorem conflict {payload : Context → GroundedValue} {access : Access World payload}
    {world : World} {input result : Value} (fault : Reads access world input result)
    (noFault : inspect access world input = none) : False := by
  have supplied := (inspect_exact ..).mpr fault
  rw [noFault] at supplied
  cases supplied

private theorem unify_not_this_fault {payload : Context → GroundedValue} {access : Access World payload}
    {world : World} {input result : Value} {dispatch profile bounds frame word}
    (fault : Reads access world input result) (unified : HERawUnify.Reads dispatch profile bounds frame input word) : False := by
  cases unified <;> exact conflict fault rfl

private theorem restore_not_this_fault {payload : Context → GroundedValue} {access : Access World payload}
    {world : World} {input result : Value} (fault : Reads access world input result)
    (restores : HERawSnapshotRestore.Recognizes input) : False := by
  obtain ⟨_,_,rfl⟩ := restores
  exact conflict fault rfl

theorem invoked_diagnostic_step_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {call : Call}
    {receiver : Receiver} {targetSpace : Target Context} {before reached : Session World Parent} {result : Value}
    {offers : List (Offer (Work Context Parent) Answer)}
    (permitted : receiver.mayInvoke call.reduced) (notNative : ¬HostCall env.dispatch call.input.erase)
    (direct : ¬EmbeddedStackInput call.input)
    (fault : Reads env.diagnostics before.ambient call.input result) :
    Instruction env policy casts bounds (.invoke site call receiver targetSpace) before offers reached ↔
      reached = before ∧
        offers = [.pending (receiveProduced site (ReturnDemand.ofCall call call.range) result call.frame receiver)] := by
  constructor
  · intro entered
    cases entered with
    | typedError stopped => exact (permitted stopped).elim
    | query _ ordinary _ _ _ _ => cases ordinary.2.symm.trans fault.embedded
    | variableRefusal _ ordinary _ _ => cases ordinary.2.symm.trans fault.embedded
    | embeddedLocal _ _ valid => exact (conflict fault (HERawPrimitiveFaults.valid_local_has_no_diagnostic _ _ valid)).elim
    | invokeUnify _ _ unified => exact (unify_not_this_fault fault unified).elim
    | invokeRestore _ _ restores => exact (restore_not_this_fault fault restores).elim
    | invokeEmbedded _ _ entered _ => exact (direct entered).elim
    | invokeNativePrimitive _ _ ready _ _ _ => exact (ready.no_fault fault).elim
    | grounded _ _ native _ => exact (notNative native.host).elim
    | invokeFault _ _ _ diagnosed =>
      cases fault.unique diagnosed
      exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .invokeFault permitted notNative direct fault

theorem body_diagnostic_step_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {cursor : HERawFunctionFrames.Cursor} {frame : RawBindingScopeExit.Frame} {parents : LocalParents}
    {before reached : Session World Parent} {result : Value} {offers : List (Offer (Work Context Parent) Answer)}
    (fault : Reads env.diagnostics before.ambient cursor.atom result)
    (allowed : bodyDepthGuard env.maxStackDepth (before.parentSourceDepth site.parent) cursor parents = .enter) :
    Instruction env policy casts bounds (.functionBody site demand cursor frame parents) before offers reached ↔
      reached = before ∧ offers = [.pending (.functionValue site demand cursor result frame parents)] := by
  constructor
  · intro entered
    cases entered with
    | bodyTerminal _ terminal _ => cases terminal.symm.trans fault.embedded
    | functionInvoke valid => exact (conflict fault (HERawPrimitiveFaults.valid_eval_has_no_diagnostic _ _ valid)).elim
    | functionMetta valid _ => exact (conflict fault (HERawPrimitiveFaults.valid_metta_has_no_diagnostic _ _ valid)).elim
    | functionOverflow exceeds => rw [allowed] at exceeds; cases exceeds
    | functionLocal valid => exact (conflict fault (HERawPrimitiveFaults.valid_local_has_no_diagnostic _ _ valid)).elim
    | functionUnify unified => exact (unify_not_this_fault fault unified).elim
    | functionRestore restores => exact (restore_not_this_fault fault restores).elim
    | functionNativePrimitive ready _ _ => exact (ready.no_fault fault).elim
    | functionFault diagnosed _ =>
      cases fault.unique diagnosed
      exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .functionFault fault allowed

theorem invoked_diagnostic_completion_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {call : Call}
    {receiver : Receiver} {targetSpace : Target Context} {before reached : Session World Parent} {result : Value}
    {reports : List Answer} (permitted : receiver.mayInvoke call.reduced)
    (notNative : ¬HostCall env.dispatch call.input.erase) (direct : ¬EmbeddedStackInput call.input)
    (fault : Reads env.diagnostics before.ambient call.input result) :
    ExpressionCollection.CompletedCall (Instruction env policy casts bounds) expression (Opens policy env.dispatch)
      before (.invoke site call receiver targetSpace) reports reached ↔
    EvalAgenda (machineInstruction env policy casts bounds) before
      [.ordinary (receiveProduced site (ReturnDemand.ofCall call call.range) result call.frame receiver)] reports reached := by
  constructor
  · intro completed
    cases completed with
    | direct entered rest =>
      obtain ⟨rfl,rfl⟩ := (invoked_diagnostic_step_iff permitted notNative direct fault).mp entered
      exact rest
    | delimited opened _ _ => cases opened
  · intro rest
    exact .direct (Instruction.invokeFault permitted notNative direct fault) rest

theorem body_diagnostic_completion_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {cursor : HERawFunctionFrames.Cursor} {frame : RawBindingScopeExit.Frame} {parents : LocalParents}
    {before reached : Session World Parent} {result : Value} {reports : List Answer}
    (fault : Reads env.diagnostics before.ambient cursor.atom result)
    (allowed : bodyDepthGuard env.maxStackDepth (before.parentSourceDepth site.parent) cursor parents = .enter) :
    ExpressionCollection.CompletedCall (Instruction env policy casts bounds) expression (Opens policy env.dispatch)
      before (.functionBody site demand cursor frame parents) reports reached ↔
    EvalAgenda (machineInstruction env policy casts bounds) before
      [.ordinary (.functionValue site demand cursor result frame parents)] reports reached := by
  constructor
  · intro completed
    cases completed with
    | direct entered rest =>
      obtain ⟨rfl,rfl⟩ := (body_diagnostic_step_iff fault allowed).mp entered
      exact rest
    | delimited opened _ _ =>
      cases opened with
      | bodyCapture shape =>
        exact (conflict fault (shape.symm ▸ no_diagnostic_for_unlisted_head _ _ _ _ _ rfl)).elim
  · intro rest
    exact .direct (Instruction.functionFault fault allowed) rest

theorem rejected_wrapper_step_exact {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {kind : HERawFunctionFrames.WrapperKind} {cursor : HERawFunctionFrames.Cursor}
    {frame : RawBindingScopeExit.Frame} {parents : LocalParents} {before reached : Session World Parent}
    {offers : List (Offer (Work Context Parent) Answer)} :
    Instruction env policy casts bounds (.rejectedWrapper site demand kind cursor frame parents) before offers reached ↔
      ∃ shown, HERawFunctionFrames.opening cursor.atom = .malformed kind ∧
        env.diagnostics.display before.ambient cursor.atom = some shown ∧ reached = before ∧
        offers = [.pending (.functionValue site demand cursor (kind.diagnostic cursor.atom shown) frame parents)] := by
  constructor
  · intro issued
    cases issued with
    | finishRejectedWrapper malformed displayed => exact ⟨_,malformed,displayed,rfl,rfl⟩
  · rintro ⟨_,malformed,displayed,rfl,rfl⟩
    exact .finishRejectedWrapper malformed displayed

protected theorem malformed_has_function_head {value : Value}
    (malformed : HERawFunctionFrames.opening value = .malformed .function) : functionHead value := by
  unfold HERawFunctionFrames.opening at malformed
  split at malformed <;> cases malformed
  rename_i _status tail _wrong
  exact ⟨tail.map Value.erase,by simp [Value.erase]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies (malformed_has_function_head)

theorem rejected_function_emission_exact {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {receiver : Receiver} {value : Value} {frame : RawBindingScopeExit.Frame} {before reached : Session World Parent}
    {offers : List (Offer (Work Context Parent) Answer)}
    (bad : HERawFunctionFrames.opening value = .malformed .function) :
    Instruction env policy casts bounds (.produced site receiver demand .emitted value frame) before offers reached ↔
      ∃ visible shown schedule leaf kept, receiver.outerNames site before = some visible ∧
        env.diagnostics.display before.ambient value = some shown ∧
        RawBindingScopeExit.Exits frame (visible ++ receiver.localScope ++ atomVariables demand.caller).contains schedule
          (HERawFunctionFrames.WrapperKind.function.diagnostic value shown) leaf kept ∧
        reached = before ∧ offers = [.pending (receiveProduced site demand leaf kept receiver)] := by
  constructor
  · intro issued
    cases issued with
    | emittedValue nonfunction => exact (nonfunction (malformed_has_function_head bad)).elim
    | emittedFunction shape _ _ _ =>
      rw [shape] at bad
      cases bad
    | rejectedFunction _ visible displayed exposed => exact ⟨_,_,_,_,_,visible,displayed,exposed,rfl,rfl⟩
  · rintro ⟨_,_,_,_,_,visible,displayed,exposed,rfl,rfl⟩
    exact .rejectedFunction bad visible displayed exposed

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

end
