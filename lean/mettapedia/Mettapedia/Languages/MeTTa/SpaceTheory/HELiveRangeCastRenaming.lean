module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawCastReplay
public import Mettapedia.Languages.MeTTa.HE.RawBindingRecordReadoutCoordinates
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeEntry

/-!
# Corresponding cast occurrences return through both scopes

An accepted raw cast record presents its classes through logical
reads and membership. The correspondence does not require finite
renewal of the record. Its replies still visit the inner check scope
and the live outer caller in order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawTypedPreparation

open Mettapedia.Languages.MeTTa.HE
open Spec.Bindings.ScopeObservation (renameBindings renameBindings_eqClassOrdered)
open RawBindingScopeExit (Class Frame names_renamed renameFrame graph_reads_renamed)

theorem Presents.renamed (p : Equiv.Perm String) {record : Bindings} {frame : Frame}
    (shape : Presents record frame) : Presents (renameBindings p record) (renameFrame p frame) := by
  constructor
  · rw [names_renamed]
    exact shape.distinct.map p.injective
  · intro group present
    obtain ⟨prior,seen,rfl⟩ := List.mem_map.mp present
    obtain ⟨member,same⟩ := shape.partition prior seen
    simp only [Class.rename,renameBindings_eqClassOrdered]
    exact ⟨List.mem_map.mpr ⟨prior.representative,member,rfl⟩,same.map p⟩
  · intro name
    obtain ⟨before,rfl⟩ := p.surjective name
    rw [RawBindingReadout.record_reads_renamed p record before,graph_reads_renamed p frame before,shape.reads before]

#print axioms Presents.renamed

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawTypedPreparation

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session Site)
open HERawTypedPreparation (CastReads Presents)
open HELiveRawPublicReports (RenamedAnswer)
open HERawRangeContinuation (renameReturned scope_contains_renamed)
open RawBindingScopeExit (renameFrame)
open Spec.Eval.Entry (Value)
open Spec.Bindings.ScopeObservation (renameBindings)
open Spec.Eval.Completed (Policy)
open TypeReadSupply (Supply)
open ScheduledAlternatives (EvalWork EvalAgenda)

variable {Context Parent World : Type} [DecidableEq Parent]

/-- No cast or producer is called on either side of this boundary.
The two completed returns can use different environments. -/
theorem completed_range_cast_reply_related {env otherEnv : Environment Context World} {policy : Policy}
    {leftCasts rightCasts : Context → CastReads World} {bounds : Nat} {left right : Site Context Parent}
    {range : PendingRange} {raw : HEPullRawCast.Result} {first firstEnd second : Session World Parent}
    {reports : List Answer} (p : Equiv.Perm String)
    (caller : right.visible second = (left.visible first).map (List.map p))
    (ran : EvalWork (machineInstruction env policy leftCasts bounds) first
      (.ordinary (.castReturn (left.withSavedScope range.scope) raw (.range left range.readback))) reports firstEnd) :
    firstEnd = first ∧ ∃ replies, EvalWork (machineInstruction otherEnv policy rightCasts bounds) second
      (.ordinary (.castReturn (right.withSavedScope (range.scope.map p)) (HEPullRawCast.renameResult p raw)
        (.range right (range.readback.map (HERawRangeContinuation.ReturnAction.rename p))))) replies second ∧
      List.Forall₂ (RenamedAnswer p) reports replies := by
  obtain ⟨frame,schedule,value,kept,shape,projection,returned⟩ := completed_range_cast_reply_iff.mp ran
  obtain ⟨inner,visible,exitSchedule,out,outerFrame,read,found,exits,same,rfl⟩ :=
    (completed_range_publication_iff (source := (value,kept))).mp returned
  refine ⟨same,[.raw (out.rename p,renameFrame p outerFrame)],?_,
    .cons (.raw ⟨rfl,RawBindingScopeExit.graph_reads_renamed p outerFrame⟩) .nil⟩
  have innerExit : RawBindingScopeExit.Exits (renameFrame p frame) (range.scope.map p).contains
      (schedule.rename p) (raw.1.rename p) (value.rename p) (renameFrame p kept) := by
    rw [scope_contains_renamed]
    exact projection.renamed p
  apply (completed_range_cast_reply_iff (range := range.rename p) (site := right)).mpr
  refine ⟨renameFrame p frame,schedule.rename p,value.rename p,renameFrame p kept,shape.renamed p,innerExit,?_⟩
  refine (completed_range_publication_iff (source := (value.rename p,renameFrame p kept))).mpr
    ⟨renameReturned p inner,visible.map p,exitSchedule.rename p,_,_,read.renamed p,by rw [caller,found]; rfl,?_,rfl,rfl⟩
  rw [scope_contains_renamed]
  exact exits.renamed p

/-- This is the ordered agenda of already-issued cast occurrences.
The cast itself hands it the reverse of the type service's offer word. -/
abbrev castReplyAgenda (site : Site Context Parent) (range : PendingRange) (order : List HEPullRawCast.Result) :
    List (ExpressionCollection.Job (Work Context Parent) Atom Answer) :=
  order.map fun raw => .ordinary (.castReturn (site.withSavedScope range.scope) raw (.range site range.readback))

theorem range_cast_reply_agenda_related {env otherEnv : Environment Context World} {policy : Policy}
    {leftCasts rightCasts : Context → CastReads World} {bounds : Nat} {left right : Site Context Parent}
    {range : PendingRange} (p : Equiv.Perm String) (order : List HEPullRawCast.Result)
    {first firstEnd second : Session World Parent} {reports : List Answer}
    (caller : right.visible second = (left.visible first).map (List.map p))
    (ran : EvalAgenda (machineInstruction env policy leftCasts bounds) first (castReplyAgenda left range order) reports firstEnd) :
    firstEnd = first ∧ ∃ replies, EvalAgenda (machineInstruction otherEnv policy rightCasts bounds) second
      (castReplyAgenda right (range.rename p) (order.map (HEPullRawCast.renameResult p))) replies second ∧
      List.Forall₂ (RenamedAnswer p) reports replies := by
  induction order generalizing first firstEnd reports with
  | nil =>
    cases ran
    exact ⟨rfl,[],.empty _,.nil⟩
  | cons raw later ih =>
    cases ran with
    | cons occurrence rest =>
      obtain ⟨rfl,part,arrived,aligned⟩ := completed_range_cast_reply_related (otherEnv := otherEnv) (rightCasts := rightCasts) p caller occurrence
      obtain ⟨same,tail,continued,more⟩ := ih caller rest
      exact ⟨same,part ++ tail,.cons arrived continued,List.rel_append aligned more⟩

abbrev rangeCastRequest (range : PendingRange) (demand : ReturnDemand) (record : Bindings) : HEPullRawCast.Request :=
  ⟨range.scope,range.args.invocation.erase :: demand.live,range.args.received,range.args.range.erase,record⟩

theorem range_cast_request_renamed (p : Equiv.Perm String) (range : PendingRange) (demand : ReturnDemand)
    (record : Bindings) :
    rangeCastRequest (range.rename p) (demand.rename p) (renameBindings p record) =
      (rangeCastRequest range demand record).rename p := by
  simp only [rangeCastRequest,PendingRange.rename,ReturnDemand.rename,HEPullRawCast.Request.rename,
    HERawRangeContinuation.Args.rename,Value.rename_erase,List.map_cons]

/-- A corresponding type read is the only service obligation at this
boundary. The actual scheduler then processes its complete word in
order, under the same map, through both projections. -/
theorem completed_range_cast_related {env : Environment Context World} {policy : Policy}
    {leftCasts rightCasts : Context → CastReads World} {bounds : Nat} {left right : Site Context Parent}
    {range : PendingRange} {demand : ReturnDemand} {frame : RawBindingScopeExit.Frame}
    {first firstEnd second : Session World Parent} {reports : List Answer} (p : Equiv.Perm String)
    (chooses : HERawInvocationSyntax.mettaEntryAction policy.reentry range.args.received.status
      range.args.received.erase range.args.range.erase = .cast)
    (caller : right.visible second = (left.visible first).map (List.map p))
    (reads : ∀ record issued word,
      (leftCasts left.typeContext).Casts first.ambient (rangeCastRequest range demand record) first.names issued word →
      ∃ otherIssued, (rightCasts right.typeContext).Casts second.ambient ((rangeCastRequest range demand record).rename p)
        second.names otherIssued (word.map (HEPullRawCast.renameResult p)))
    (ran : EvalWork (machineInstruction env policy leftCasts bounds) first (.ordinary (range.enter left demand frame))
      reports firstEnd) :
    ∃ (issued : Supply) (otherIssued : Supply) (replies : List Answer),
      firstEnd = {first with names := issued} ∧
      EvalWork (machineInstruction env policy rightCasts bounds) second
        (.ordinary ((range.rename p).enter right (demand.rename p) (renameFrame p frame)))
        replies {second with names := otherIssued} ∧ List.Forall₂ (RenamedAnswer p) reports replies := by
  obtain ⟨record,issued,word,shape,actual,agenda⟩ := (completed_range_cast_iff chooses).mp ran
  obtain ⟨otherIssued,otherActual⟩ := reads record issued word actual
  have sameCaller : right.visible {second with names := otherIssued} =
      (left.visible {first with names := issued}).map (List.map p) := caller
  obtain ⟨same,replies,replayed,agrees⟩ :=
    range_cast_reply_agenda_related (otherEnv := env) (rightCasts := rightCasts) p word.reverse sameCaller agenda
  refine ⟨issued,otherIssued,replies,same,?_,agrees⟩
  apply (completed_range_cast_iff ((range.enter_action_renamed p policy.reentry).trans chooses)).mpr
  refine ⟨renameBindings p record,otherIssued,word.map (HEPullRawCast.renameResult p),shape.renamed p,?_,?_⟩
  · change (rightCasts right.typeContext).Casts second.ambient
      (rangeCastRequest (range.rename p) (demand.rename p) (renameBindings p record)) second.names otherIssued _
    rw [range_cast_request_renamed]
    exact otherActual
  · simpa only [List.map_reverse] using replayed

#print axioms completed_range_cast_reply_related
#print axioms range_cast_reply_agenda_related
#print axioms range_cast_request_renamed
#print axioms completed_range_cast_related

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
