module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEmbeddedMetta

@[expose] public section

/-!
# Inline capture in the reached HE invocation

Capture saves the depth of the active instruction once. Its operand
uses that delimiter as the base of its local stack, including when the
capture itself replaced a typed call's generated evalc.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval.Entry (Value Status)
open Spec.Eval.Completed (Policy)
open HELiveRawReturns (Session Site)
open HERawEquationEntry (Call)
open HERawFunctionFrames (Cursor plan)
open HERawInvocationSyntax (Target)
open HERawTypedPreparation (CastReads)

variable {Context World Parent : Type}

theorem capture_region_is_exact {policy : Policy} {dispatch : Spec.Eval.GroundedDispatch}
    {site : Site Context Parent} {demand : ReturnDemand} {cursor : Cursor} {parents : LocalParents}
    {frame : RawBindingScopeExit.Frame} {before after : Session World Parent} {status : Status} {operand : Value}
    {surplus : List Value}
    {region : ExpressionCollection.Region (Work Context Parent) Atom Answer}
    (shape : cursor.atom = .expression status (.symbol "collapse-bind" :: operand :: surplus)) :
    Opens policy dispatch before (.functionBody site demand cursor frame parents) region after ↔
      region = captureRegion site demand (.minimal demand cursor parents) cursor.scope status operand frame
        (pendingBodyDepth (before.parentSourceDepth site.parent) cursor parents) surplus ∧ after = before := by
  constructor
  · intro opened
    cases opened with
    | bodyCapture seen =>
      have equal := Value.expression.inj (shape.symm.trans seen)
      obtain ⟨sameOperand,sameSurplus⟩ := List.cons.inj (List.cons.inj equal.2).2
      cases equal.1
      cases sameOperand
      cases sameSurplus
      exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .bodyCapture shape

variable [DecidableEq Parent]

private theorem capture_offset (older : Option Nat) (wrappers : Nat) :
    (older.map (· + 2)).map (· + wrappers + 1) = older.map (· + 3 + wrappers) := by
  cases older <;> simp only [Option.map_none,Option.map_some,Option.some.injEq]
  omega

/-- Starting a typed capture first installs its generated range. At
the next source boundary, opening the operand keeps that entire stack
and puts the operand's active instruction just above its new wrappers. -/
theorem typed_capture_operand_at_reached_depth {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {target : Target Context}
    {before : Session World Parent} {call : Call} {entered : EnteredEmbedded Context World Parent}
    {status : Status} {operand : Value}
    (clean : Receiver.mayInvoke call.reduced .typed)
    (notNative : ¬Spec.Eval.Minimal.HostCall env.dispatch call.input.erase)
    (written : call.input = .expression status [.symbol "collapse-bind",operand])
    (installed : enterEmbedded env site .typed target before call = some entered) :
    let active := entered.activation
    let live := entered.evalc
    let task := Work.functionBody live.site active.demand active.cursor call.frame active.parents
    let handlerDepth := (before.parentSourceDepth site.parent).map (· + 2)
    Instruction env policy casts bounds (.invoke site call .typed target) before [.pending task] live.state ∧
      Opens policy env.dispatch live.state task
        (captureRegion live.site active.demand (.minimal active.demand active.cursor active.parents) active.cursor.scope
          status operand call.frame handlerDepth) live.state ∧
      ∀ child : BodyActivation,
        installCaptureOperand (env.diagnostics.display live.state.ambient) active.cursor.scope operand active.demand
          handlerDepth = some child →
        pendingBodyDepth (live.state.parentSourceDepth live.site.parent) child.cursor child.parents =
          (before.parentSourceDepth site.parent).map
            (· + 3 + (plan .throughFunctions active.cursor.scope operand []).frames.length) := by
  have primitive : HERawFunctionFrames.opening call.input = .primitive := by rw [written]; rfl
  have depth := entered_typed_primitive_preserves_evalc_depth primitive installed
  have loaded := installed
  rw [enter_typed_primitive_exact _ _ _ _ _ primitive] at loaded
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp loaded
  refine ⟨Instruction.invokeEmbedded clean notNative (by rw [written]; exact .capture) installed,?_,?_⟩
  · exact (capture_region_is_exact written).mpr ⟨by rw [depth],rfl⟩
  · intro child operandInstalled
    rw [capture_operand_depth operandInstalled]
    exact capture_offset (before.parentSourceDepth site.parent) _

#print axioms capture_region_is_exact
#print axioms typed_capture_operand_at_reached_depth

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

end
