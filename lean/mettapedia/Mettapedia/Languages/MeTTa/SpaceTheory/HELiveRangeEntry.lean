module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangePublication

/-!
# A checked range enters before its outer return

A configured depth check does not publish. If the decoded demand
allows direct delivery, the selected value reaches the readback
without entering the cast service or an interpreted child.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session Site)
open HERawTypedPreparation (CastReads Presents)
open RawBindingScopeExit (Frame Schedule)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open ScheduledAlternatives (EvalWork EvalAgenda Offer)

variable {Context Parent World : Type} [DecidableEq Parent]

theorem completed_range_guard_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {range : PendingRange} {frame : Frame} {before reached : Session World Parent} {reports : List Answer} :
    EvalWork (machineInstruction env policy casts bounds) before (.ordinary (.rangeCheck site demand range frame))
      reports reached ↔ ∃ next, range.afterGuard env.maxStackDepth site demand frame = some next ∧
        EvalWork (machineInstruction env policy casts bounds) before (.ordinary next) reports reached := by
  constructor
  · intro ran
    cases ran with
    | fire starts pending =>
      cases starts with
      | enter impossible => cases impossible
      | ordinary step =>
        cases step with
        | rangeGuard found => exact ⟨_,found,EvalAgenda.singleton_iff.mp pending⟩
  · rintro ⟨next,found,ran⟩
    exact EvalWork.fire (instruction := machineInstruction env policy casts bounds)
      (ExpressionCollection.Instruction.ordinary (Instruction.rangeGuard found)) (EvalAgenda.singleton_iff.mpr ran)

/-- Invert the guard when it selects a specific continuation, including
the case where that continuation reads back the overflow diagnostic. -/
theorem completed_range_after_guard {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {range : PendingRange} {frame : Frame} {before reached : Session World Parent} {reports : List Answer}
    {next : Work Context Parent} (guard : range.afterGuard env.maxStackDepth site demand frame = some next) :
    EvalWork (machineInstruction env policy casts bounds) before (.ordinary (.rangeCheck site demand range frame))
      reports reached ↔ EvalWork (machineInstruction env policy casts bounds) before (.ordinary next) reports reached := by
  rw [completed_range_guard_iff]
  constructor
  · rintro ⟨other,found,ran⟩
    obtain rfl := Option.some.inj (guard.symm.trans found)
    exact ran
  · intro ran
    exact ⟨next,guard,ran⟩

theorem completed_range_delivery_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {range : PendingRange} {frame : Frame} {before reached : Session World Parent} {reports : List Answer}
    (delivery : HERawInvocationSyntax.mettaEntryAction policy.reentry range.args.received.status
      range.args.received.erase range.args.range.erase = .deliver) :
    EvalWork (machineInstruction env policy casts bounds) before (.ordinary (range.enter site demand frame)) reports reached ↔
      EvalWork (machineInstruction env policy casts bounds) before
        (.ordinary (.rangeReadback site range.readback range.args.received frame)) reports reached := by
  constructor
  · intro ran
    unfold PendingRange.enter at ran
    generalize received : range.args.received = value at ran delivery ⊢
    clear received
    cases ran with
    | fire starts pending =>
      cases starts with
      | enter opened =>
        cases opened with
        | range interprets => cases delivery.symm.trans interprets
      | ordinary step =>
        cases step with
        | deliver _ => exact EvalAgenda.singleton_iff.mp pending
        | cast castsValue _ _ _ => cases delivery.symm.trans castsValue
  · intro ran
    have step : Instruction env policy casts bounds (range.enter site demand frame) before
        [.pending (.rangeReadback site range.readback range.args.received frame)] before := by
      unfold PendingRange.enter
      apply Instruction.deliver
      exact delivery
    exact EvalWork.fire (instruction := machineInstruction env policy casts bounds)
      (ExpressionCollection.Instruction.ordinary step) (EvalAgenda.singleton_iff.mpr ran)

theorem completed_checked_delivery_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {range : PendingRange} {frame : Frame} {before reached : Session World Parent} {reports : List Answer}
    (guard : range.guard env.maxStackDepth = .enter)
    (delivery : HERawInvocationSyntax.mettaEntryAction policy.reentry range.args.received.status
      range.args.received.erase range.args.range.erase = .deliver) :
    EvalWork (machineInstruction env policy casts bounds) before (.ordinary (.rangeCheck site demand range frame))
      reports reached ↔ EvalWork (machineInstruction env policy casts bounds) before
        (.ordinary (.rangeReadback site range.readback range.args.received frame)) reports reached :=
  by
    have found : range.afterGuard env.maxStackDepth site demand frame = some (range.enter site demand frame) := by
      simp only [PendingRange.afterGuard, guard]
    exact (completed_range_after_guard found).trans (completed_range_delivery_iff delivery)

omit [DecidableEq Parent] in
private theorem cast_offer_order (site : Site Context Parent) (destination : Destination Context Parent)
    (word : List HEPullRawCast.Result) :
    (((castReturns site word destination).map (ExpressionCollection.embedOffer (Original := Atom))).filterMap
      Offer.work?).reverse =
      word.reverse.map (fun raw => ExpressionCollection.Job.ordinary (.castReturn site raw destination)) := by
  simp [castReturns, List.map_map, List.filterMap_map, List.map_reverse, Function.comp_def,
    ExpressionCollection.embedOffer, Offer.work?]

omit [DecidableEq Parent] in
private theorem cast_offer_no_publication (site : Site Context Parent) (destination : Destination Context Parent)
    (word : List HEPullRawCast.Result) :
    ((castReturns site word destination).map (ExpressionCollection.embedOffer (Original := Atom))).filterMap
      Offer.answer? = [] := by
  simp [castReturns, List.map_map, List.filterMap_map, Function.comp_def, ExpressionCollection.embedOffer, Offer.answer?]

/-- The cast reads at the decoded scope and type in the reached world.
All occurrences offered by the first viable type are scheduled;
stack order, not the cast read itself, reverses their processing. -/
theorem completed_range_cast_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {range : PendingRange} {frame : Frame} {before reached : Session World Parent} {reports : List Answer}
    (chooses : HERawInvocationSyntax.mettaEntryAction policy.reentry range.args.received.status
      range.args.received.erase range.args.range.erase = .cast) :
    EvalWork (machineInstruction env policy casts bounds) before (.ordinary (range.enter site demand frame)) reports reached ↔
      ∃ record names word, Presents record frame ∧
        (casts site.typeContext).Casts before.ambient
          ⟨range.scope,range.args.invocation.erase :: demand.live,range.args.received,range.args.range.erase,record⟩
          before.names names word ∧
        EvalAgenda (machineInstruction env policy casts bounds) {before with names := names}
          (word.reverse.map fun raw => .ordinary (.castReturn (site.withSavedScope range.scope) raw (.range site range.readback)))
          reports reached := by
  constructor
  · intro ran
    unfold PendingRange.enter at ran
    generalize received : range.args.received = value at ran chooses ⊢
    clear received
    cases ran with
    | fire starts pending =>
      cases starts with
      | enter opened =>
        cases opened with
        | range interprets => cases chooses.symm.trans interprets
      | ordinary step =>
        cases step with
        | deliver kept => cases chooses.symm.trans kept
        | cast _ visible shape castsWord =>
          obtain rfl := Option.some.inj visible
          exact ⟨_,_,_,shape,castsWord,
            by simpa only [cast_offer_order, cast_offer_no_publication, List.nil_append] using pending⟩
  · rintro ⟨record,names,word,shape,castsWord,pending⟩
    have step : Instruction env policy casts bounds (range.enter site demand frame) before
        (castReturns (site.withSavedScope range.scope) word (.range site range.readback)) {before with names := names} := by
      unfold PendingRange.enter
      exact .cast chooses rfl shape castsWord
    have later : EvalAgenda (machineInstruction env policy casts bounds) {before with names := names}
        (((castReturns (site.withSavedScope range.scope) word (.range site range.readback)).map
          (ExpressionCollection.embedOffer (Original := Atom))).filterMap Offer.work?).reverse reports reached := by
      rw [cast_offer_order]
      exact pending
    simpa only [cast_offer_no_publication, List.nil_append] using EvalWork.fire (instruction := machineInstruction env policy casts bounds)
      (ExpressionCollection.Instruction.ordinary step) later

/-- Each cast occurrence returns through the copied check scope first.
The outer return remains pending with the exact marked value and frame. -/
theorem completed_range_cast_reply_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent}
    {range : PendingRange} {raw : HEPullRawCast.Result} {before reached : Session World Parent} {reports : List Answer} :
    EvalWork (machineInstruction env policy casts bounds) before
      (.ordinary (.castReturn (site.withSavedScope range.scope) raw (.range site range.readback))) reports reached ↔
      ∃ (frame : Frame) (schedule : Schedule) (value : Value) (kept : Frame), Presents raw.2 frame ∧
        RawBindingScopeExit.Exits frame range.scope.contains schedule raw.1 value kept ∧
        EvalWork (machineInstruction env policy casts bounds) before
          (.ordinary (.rangeReadback site range.readback value kept)) reports reached := by
  constructor
  · intro ran
    cases ran with
    | fire starts pending =>
      cases starts with
      | enter impossible => cases impossible
      | ordinary step =>
        cases step with
        | finishCast visible shape exited =>
          obtain rfl := Option.some.inj visible
          exact ⟨_,_,_,_,shape,exited,EvalAgenda.singleton_iff.mp pending⟩
  · rintro ⟨_,_,_,_,shape,exited,pending⟩
    exact EvalWork.fire (instruction := machineInstruction env policy casts bounds)
      (ExpressionCollection.Instruction.ordinary (Instruction.finishCast rfl shape exited))
      (EvalAgenda.singleton_iff.mpr pending)

/-- Re-entering an interpreted expression uses the existing private
child evaluator. All its effects reach the final child world before
the selected occurrences are released to the saved range readback. -/
theorem completed_interpreted_range_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {range : PendingRange} {frame : Frame} {before reached : Session World Parent} {reports : List Answer}
    {status : Spec.Eval.Entry.Status} {head : Value} {arguments : List Value}
    (shape : range.args.received = .expression status (head :: arguments))
    (chooses : HERawInvocationSyntax.mettaEntryAction policy.reentry range.args.received.status
      range.args.received.erase range.args.range.erase = .interpret) :
    EvalWork (machineInstruction env policy casts bounds) before (.ordinary (range.enter site demand frame)) reports reached ↔
      ∃ between raw,
        EvalAgenda (machineInstruction env policy casts bounds) before
          [.ordinary (.select (site.withSavedScope range.scope)
            (written status head arguments range.args.range.erase (range.args.invocation.erase :: demand.live)) frame)] raw between ∧
        ExpressionCollection.Closes (machineInstruction env policy casts bounds) expression
          (Value.expression status (head :: arguments)).erase (.selected (Destination.range site range.readback).collector)
          between raw reports reached := by
  rw [← ExpressionCollection.completed_call_iff (underlying := Instruction env policy casts bounds)
    (policy := expression) (opening := Opens policy env.dispatch)]
  unfold PendingRange.enter
  rw [shape]
  apply interpreted_entry_completion_iff
  change HERawInvocationSyntax.mettaEntryAction policy.reentry status
    (Value.expression status (head :: arguments)).erase range.args.range.erase = .interpret
  simpa only [shape, Value.status] using chooses

#print axioms completed_range_guard_iff
#print axioms completed_range_after_guard
#print axioms completed_range_delivery_iff
#print axioms completed_checked_delivery_iff
#print axioms completed_range_cast_iff
#print axioms completed_range_cast_reply_iff
#print axioms completed_interpreted_range_iff

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
