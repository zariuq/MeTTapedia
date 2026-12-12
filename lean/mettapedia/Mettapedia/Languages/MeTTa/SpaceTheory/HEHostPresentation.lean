module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEFocusPresentations
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEInvocationOffers

/-! Native producers may inspect the frame they are given. Transport under
binding presentation requires laws about those primitive operations. The
annotated binding merge and caller continuation remain language rules. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEHostPresentation

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open RecursiveTasks.Contextual (Continuation)
open FramePresentation (Agrees)
open CheckedNativeOutcome (PlanAgreement)
open HEInvocationEntry (Input Mode Request)
open HEGroundedInvocationPort (Call nextLeaf native_continuation entry reached)
open HEFocused (Focus Leaf Parent NativeRequest)
open HEFocusPresentations

variable {Context World : Type}

structure Ports (services : WorldServices Context World) (worlds : World → World → Prop) : Prop where
  native {label : Context} {first second next : World} {name operation argument : Atom}
      {before after : Frame} {answers : List Result} :
    worlds first second → Agrees before after → services.nativeCall label first name operation argument before answers next →
    ∃ answers' next', services.nativeCall label second name operation argument after answers' next' ∧
      worlds next next' ∧ Results answers answers'
  grounded {label : Context} {first second next : World} {live : List Atom} {scope : List String}
      {before after : Frame} {value : Entry.Value} {outcome : GroundedResult Entry.Value} :
    worlds first second → Agrees before after → services.groundedAt label first live scope before value outcome next →
    ∃ next', services.groundedAt label second live scope after value outcome next' ∧ worlds next next'

theorem plans {p : Policy} {dispatch : Spec.Eval.GroundedDispatch} {operator : Atom} {arguments : List Atom}
    {original : Entry.Value} {expected : Option Atom} {before after : Frame} (same : Agrees before after)
    {outcome : GroundedResult Entry.Value} {plan : NativeReplyPlan}
    (source : NativeOutcomeRel p dispatch operator arguments original expected before outcome plan) :
    ∃ plan', NativeOutcomeRel p dispatch operator arguments original expected after outcome plan' ∧ PlanAgreement plan plan' := by
  cases source with
  | @success head tail rows prepared =>
    have changed := (NativeRowsRel.represent_before_iff same.bindings).mpr prepared
    rw [same.represent] at changed
    cases rows with
    | nil => exact ⟨_, .success changed, singleton _ same⟩
    | cons first rest => exact ⟨_, .success changed, results_refl _⟩
  | empty => exact ⟨_, .empty, singleton _ same⟩
  | runtimeError msg => exact ⟨_, .runtimeError msg, singleton _ same⟩
  | noReduce => exact ⟨_, .noReduce, singleton _ same⟩
  | incorrectArgument => exact ⟨_, .incorrectArgument, singleton _ same⟩

theorem native_move (env : WorldEnvironment Context World) (p : Policy) {worlds : World → World → Prop}
    (ports : Ports env.services worlds) {world world' : World} (live : worlds world world') (label : Context)
    (request : NativeRequest) {frame : Frame} (related : Agrees request.frame frame)
    {stack stack' : List Continuation} (pending : Stacks stack stack') {parents parents' : List (Parent Context)}
    (saved : Parents Context parents parents') {emitted emitted' : List Result} (history : Results emitted emitted')
    {source : Focus Context World}
    (moved : HEExecutablePorts.Move env p ⟨world, label, .work request.task, stack, parents, emitted⟩ source) :
    ∃ target, HEExecutablePorts.Move env p
      ⟨world', label, .work ({ request with frame := frame } : NativeRequest).task, stack', parents', emitted'⟩ target ∧
      FocusAgrees worlds source target := by
  obtain ⟨results, next, authorized, rfl⟩ := (HEFocused.native_step_iff request world label stack parents emitted source).mp moved
  obtain ⟨results', next', performed, reached, outcomes⟩ := ports.native live related authorized
  exact ⟨_, (HEFocused.native_step_iff _ world' label stack' parents' emitted' _).mpr ⟨results', next', performed, rfl⟩,
    ⟨reached, rfl, .returning outcomes, pending, saved, history⟩⟩

private def anotherCaller {dispatch : Spec.Eval.GroundedDispatch} {input : Input} {mode : Mode}
    (call : Call dispatch input mode) (frame : Frame) : Call dispatch {input with frame := frame} mode :=
  ⟨call.operator, call.arguments, call.shape, call.executable, fun expected equal => call.safe expected equal⟩

private theorem leaves {dispatch : Spec.Eval.GroundedDispatch} {input : Input} {mode : Mode}
    (call : Call dispatch input mode) (frame : Frame) {a b : NativeReplyPlan} (related : PlanAgreement a b) :
    LeafAgrees (nextLeaf dispatch input mode call a) (nextLeaf dispatch {input with frame := frame} mode (anotherCaller call frame) b) := by
  cases a <;> cases b
  · exact .returning related
  · cases related
  · cases related
  · exact .work (.boundaryBatch related)

theorem grounded_move (env : WorldEnvironment Context World) (p : Policy) {worlds : World → World → Prop}
    (ports : Ports env.services worlds) {world world' : World} (live : worlds world world') (label : Context)
    (input : Input) (mode : Mode) (call : Call env.dispatch input mode) {frame : Frame} (related : Agrees input.frame frame)
    {stack stack' : List Continuation} (pending : Stacks stack stack') {parents parents' : List (Parent Context)}
    (saved : Parents Context parents parents') {emitted emitted' : List Result} (history : Results emitted emitted')
    {source : Focus Context World} (moved : HEExecutablePorts.Move env p (entry world label input mode stack parents emitted) source) :
    ∃ target, HEExecutablePorts.Move env p (entry world' label {input with frame := frame} mode stack' parents' emitted') target ∧
      FocusAgrees worlds source target := by
  obtain ⟨reply, next, body, front, licensed, scheduled, rfl⟩ :=
    (HEInvocationEntry.step_iff env p (.invoke input mode) world label stack parents emitted source).mp moved
  have route := (HEInvocationOffers.Route.grounded call).covers_lane licensed
  cases reply <;> simp only [HEInvocationOffers.replyLane, HEInvocationOffers.Route.lane, Option.some.injEq, reduceCtorEq] at route
  case native op args answer =>
    obtain ⟨_, shape, _, outcome, performed, completed⟩ := licensed
    obtain ⟨rfl, rfl⟩ := List.cons.inj (Atom.expression.inj (shape.symm.trans call.shape))
    obtain ⟨next', produced, worldAgreement⟩ := ports.grounded live related performed
    obtain ⟨answer', prepared, answers⟩ := plans related completed
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((native_continuation p env.dispatch input mode call answer).symm.trans scheduled))
    let q : Input := {input with frame := frame}
    let target := reached env.dispatch next' label q mode (anotherCaller call frame) answer' stack' parents' emitted'
    have execute := native_continuation p env.dispatch q mode (anotherCaller call frame) answer'
    refine ⟨target, (HEInvocationEntry.step_iff env p (.invoke q mode) world' label stack' parents' emitted' target).mpr
      ⟨.native _ _ answer', next', _, [], ⟨(anotherCaller call frame).safe, call.shape, call.executable, outcome, produced, prepared⟩,
        execute, rfl⟩, ?_⟩
    exact ⟨worldAgreement, rfl, leaves call frame answers, pending, saved, history⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HEHostPresentation
