module

public import Mettapedia.Languages.MeTTa.HE.RawBindingScopeExitSupport
public import Mettapedia.Languages.MeTTa.HE.RawBindingRecordSupport
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScope
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECanonicalReportScope

/-!
# Names carried by the reached range reports

Cast records present their exact raw names. Both scope exits and the
saved readback preserve known support, including the private result
slot when its read is cyclic. Public observation adds only the
explicitly requested readout keys.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawTypedPreparation

open Mettapedia.Languages.MeTTa.HE
open Spec.Bindings.ScopeObservation (specBindingVars)
open RawBindingReconciliation (frameSupport termSupport)
open RawBindingScopeExit (Frame graph_lookup_member)
open RawBindingNarrowing (payloadNames)
open RawBindingReadout (Slot record_lookup_support)

theorem Presents.frame_supported {record : Bindings} {frame : Frame} (shape : Presents record frame) :
    frameSupport frame ⊆ specBindingVars record := by
  intro name used
  obtain ⟨group,listed,member⟩ := List.mem_flatMap.mp used
  let slot := group.payload.elim (.representative group.representative) Slot.assigned
  have seen (key : String) (within : key ∈ group.members) :
      key ∈ specBindingVars record ∧ ∀ value, slot = .assigned value → termSupport value ⊆ specBindingVars record :=
    record_lookup_support record key slot ((shape.reads key).trans (graph_lookup_member shape.distinct listed within))
  have representative : group.representative ∈ group.members := (shape.partition group listed).1
  rcases List.mem_append.mp member with inClass | contents
  · exact (seen name inClass).1
  · rcases List.mem_cons.mp contents with rfl | inPayload
    · exact (seen group.representative representative).1
    · cases stored : group.payload with
      | none => simp [payloadNames,stored] at inPayload
      | some value =>
        have same : slot = .assigned value := by simp only [slot,stored,Option.elim_some]
        exact (seen group.representative representative).2 value same
          (by simpa only [payloadNames,stored,Option.elim_some,termSupport,Function.comp_apply] using inPayload)

#print axioms Presents.frame_supported

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawTypedPreparation

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval.Entry (Value)
open RawBindingReconciliation (termSupport frameSupport)
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation (privateBinding)

theorem resultSlot_supported (name : String) (value : Value) {live : List String}
    (keyKnown : name ∈ live) (input : termSupport value ⊆ live) : termSupport (resultSlot name value) ⊆ live := by
  have bounded : (privateBinding name value).BoundedBy live := by
    intro key slot lookup mentioned member
    obtain ⟨earlier,later,layout,_⟩ := List.lookup_eq_some_iff.mp lookup
    have entry : (key,slot) ∈ privateBinding name value := by rw [layout]; simp
    have same := (Prod.mk.inj (List.mem_singleton.mp entry)).2
    rw [same] at member
    exact input member
  have read := (RawBindingReadout.resolves (privateBinding name value) ⟨[],name⟩).support bounded
  unfold resultSlot
  cases found : RawBindingReadout.resolve (privateBinding name value) ⟨[],name⟩ with
  | value out => simpa only [found,RawBindingReadout.Reply.support] using read
  | missing | cycle =>
    intro key present
    have names : key ∈ [name] := by simpa only [termSupport,Value.erase,atomVariables] using present
    obtain rfl := List.mem_singleton.mp names
    exact keyKnown

theorem Readback.support {word : List ReturnAction} {source result : Reply} {live : List String}
    (read : Readback word source result) (savedNames : word.flatMap ReturnAction.names ⊆ live)
    (input : termSupport source.1 ⊆ live) (bindings : frameSupport source.2 ⊆ live) :
    termSupport result.1 ⊆ live ∧ frameSupport result.2 ⊆ live := by
  induction read with
  | done _ => exact ⟨input,bindings⟩
  | expose project _ ih =>
    have kept := project.support bindings input
    exact ih (fun _ found => savedNames (List.mem_append_right _ found)) kept.1 kept.2
  | @fill name _ value frame result _ ih =>
    have binder : name ∈ live := savedNames (List.mem_append_left _ List.mem_cons_self)
    exact ih (fun _ found => savedNames (List.mem_append_right _ found))
      (resultSlot_supported name value binder input) bindings

#print axioms resultSlot_supported
#print axioms Readback.support

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReports

open Mettapedia.Languages.MeTTa.HE
open RawBindingReconciliation (termSupport frameSupport)
open RawBindingReadout (materialize materialize_support frame_slots_bounded frame_resolve_support resolve)
open RawBindingScopeExit (Frame graph)
open HELiveRawBodies (Answer)
open HECanonicalReports (traceNames reportNames valueNames valueNames_eq_atomVariables environmentNames)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)

def RawAnswerSupported (live : List String) : Answer → Prop
  | .raw (value,frame) => termSupport value ⊆ live ∧ frameSupport frame ⊆ live
  | .ordinary _ => False

def RawWordSupported (live : List String) (reports : List Answer) : Prop :=
  ∀ answer ∈ reports, RawAnswerSupported live answer

private theorem read_name_supported (frame : Frame) (key : String) {live : List String}
    (keyKnown : key ∈ live) (frameKnown : frameSupport frame ⊆ live) : termSupport (readName (graph frame) key) ⊆ live := by
  have support := frame_resolve_support frame ⟨[],key⟩
  unfold readName
  cases read : resolve (graph frame) ⟨[],key⟩ with
  | value value =>
    intro name seen
    exact frameKnown (support (by simpa only [read,RawBindingReadout.Reply.support] using seen))
  | missing | cycle =>
    intro name seen
    have same : name ∈ [key] := by simpa only [termSupport,Value.erase,atomVariables] using seen
    obtain rfl := List.mem_singleton.mp same
    exact keyKnown

private theorem environment_readout_supported (frame : Frame) (keys : List String) {live : List String}
    (keyKnown : keys ⊆ live) (frameKnown : frameSupport frame ⊆ live) :
    environmentNames (keys.map fun name => (name, readName (graph frame) name)) ⊆ live := by
  induction keys with
  | nil => exact fun _ seen => by cases seen
  | cons key rest ih =>
    intro name seen
    simp only [List.map_cons,environmentNames,List.mem_cons,List.mem_append] at seen
    have root := keyKnown List.mem_cons_self
    rcases seen with rfl | fromValue | later
    · exact root
    · exact read_name_supported frame key root frameKnown
        (by simpa only [termSupport,valueNames_eq_atomVariables] using fromValue)
    · exact ih (fun _ found => keyKnown (List.mem_cons_of_mem _ found)) later

theorem raw_presentation_supported (keys : List String) {value : Value} {frame : Frame} {live : List String}
    (keyKnown : keys ⊆ live) (valueKnown : termSupport value ⊆ live) (frameKnown : frameSupport frame ⊆ live) :
    reportNames (presentRaw keys (value,frame)) ⊆ live := by
  have marked := materialize_support (graph frame) value
    (fun key slot found _ name => frameKnown (frame_slots_bounded frame key slot found name)) valueKnown
  intro name member
  rcases List.mem_append.mp member with result | bindings
  · exact marked (by simpa only [presentRaw,termSupport,valueNames_eq_atomVariables] using result)
  · exact environment_readout_supported frame keys keyKnown frameKnown bindings

theorem published_raw_word_supported (policy : Policy) (keys : List String) {reports : List Answer} {live : List String}
    (keyKnown : keys ⊆ live) (known : RawWordSupported live reports) :
    traceNames ((word policy keys reports).map fun report => [report]) ⊆ live := by
  intro name seen
  obtain ⟨batch,printed,inside⟩ := List.mem_flatMap.mp seen
  obtain ⟨presentation,reported,rfl⟩ := List.mem_map.mp printed
  obtain ⟨answer,uttered,rfl⟩ := List.mem_map.mp reported
  cases answer with
  | ordinary result => exact (known _ uttered).elim
  | raw raw =>
    obtain ⟨value,frame⟩ := raw
    obtain ⟨term,bindings⟩ := known _ uttered
    exact raw_presentation_supported keys keyKnown term bindings (by simpa [present] using inside)

#print axioms raw_presentation_supported
#print axioms published_raw_word_supported

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReports

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session Site)
open HERawTypedPreparation (CastReads)
open HELiveRawPublicReports (RawWordSupported RenamedAnswer)
open HERawRangeContinuation (ReturnAction)
open RawBindingScopeExit (Frame renameFrame)
open Spec.Eval.Completed (Policy)
open ScheduledAlternatives (EvalWork EvalAgenda)
open TypeReadSupply (Supply)
open IndexedSpaceQuery (NameExtension)

variable {Context Parent World : Type} [DecidableEq Parent]

theorem cast_reply_reports_supported {env : Environment Context World} {policy : Policy} {casts : Context → CastReads World}
    {bounds : Nat} {site : Site Context Parent} {range : PendingRange} {raw : HEPullRawCast.Result}
    {first reached : Session World Parent} {reports : List Answer} {live : List String}
    (received : HEPullRawCast.resultNames raw ⊆ live) (saved : range.readback.flatMap ReturnAction.names ⊆ live)
    (ran : EvalWork (machineInstruction env policy casts bounds) first
      (.ordinary (.castReturn (site.withSavedScope range.scope) raw (.range site range.readback))) reports reached) :
    RawWordSupported live reports := by
  obtain ⟨frame,schedule,value,kept,shape,projection,returned⟩ := completed_range_cast_reply_iff.mp ran
  obtain ⟨inner,visible,exitSchedule,out,outerFrame,read,found,exits,same,rfl⟩ :=
    (completed_range_publication_iff (source := (value,kept))).mp returned
  have projected := projection.support (fun _ member => received (List.mem_append_right _ (shape.frame_supported member)))
    (fun _ member => received (List.mem_append_left _ member))
  have passed := read.support saved projected.1 projected.2
  have answer := exits.support passed.2 passed.1
  intro report issued
  obtain rfl := List.mem_singleton.mp issued
  exact answer

theorem range_cast_agenda_reports_supported {env : Environment Context World} {policy : Policy} {casts : Context → CastReads World}
    {bounds : Nat} {site : Site Context Parent} {range : PendingRange} (order : List HEPullRawCast.Result)
    {first reached : Session World Parent} {reports : List Answer} {live : List String}
    (received : order.flatMap HEPullRawCast.resultNames ⊆ live) (saved : range.readback.flatMap ReturnAction.names ⊆ live)
    (ran : EvalAgenda (machineInstruction env policy casts bounds) first (castReplyAgenda site range order) reports reached) :
    RawWordSupported live reports := by
  induction order generalizing first reached reports with
  | nil => cases ran; exact fun _ issued => by cases issued
  | cons raw tail ih =>
    cases ran with
    | cons occurrence rest =>
      have here := cast_reply_reports_supported (range := range) (live := live)
        (fun _ member => received (List.mem_append_left _ member)) saved occurrence
      have later := ih (fun _ member => received (List.mem_append_right _ member)) rest
      intro answer issued
      exact (List.mem_append.mp issued).elim (here answer) (later answer)

/-- The issued word and the final reported support use the same
witness of name growth from the actual indexed cast. -/
theorem completed_indexed_symbol_range_reports_related {env otherEnv : Environment Context World} {policy : Policy}
    {bounds : Nat} {left right : Site Context Parent} {range : PendingRange} {demand : ReturnDemand} {frame : Frame}
    {first firstEnd second : Session World Parent} {reports : List Answer}
    (view : Context → World → HEImportedRawTypes.Snapshot) (object : RawReducedTypes.UndefinedObject)
    (external : RetainedTypePayloads.ExternalView) (base otherBase : String) (ground : AtomComparison.GroundEquality)
    (probes : Nat) (limits : HEPullRawCast.Limits) (p : Equiv.Perm String) (live : List String) (subject : String)
    (views : HEImportedRawTypes.RelatedViews (view left.typeContext first.ambient) (view right.typeContext second.ambient))
    (symbolic : range.args.received.erase = .symbol subject)
    (chooses : HERawInvocationSyntax.mettaEntryAction policy.reentry range.args.received.status
      range.args.received.erase range.args.range.erase = .cast)
    (caller : right.visible second = (left.visible first).map (List.map p))
    (known : range.returnNames (left.visible first) ⊆ live ++ range.scope)
    (keepFirst : live ⊆ first.names.used) (keepSecond : live.map p ⊆ second.names.used) :
    let leftCasts := fun context => CastReads.indexedAt (view context) first.ambient object external base ground probes limits
    let rightCasts := fun depth context => CastReads.indexedAt (view context) second.ambient object external otherBase ground probes
      ⟨limits.orderedDepth,depth⟩
    EvalWork (machineInstruction env policy leftCasts bounds) first (.ordinary (range.enter left demand frame)) reports firstEnd →
    ∃ (q : Equiv.Perm String) (reached : List String) (required : Nat) (issued otherIssued : Supply),
      NameExtension p (live ++ range.scope) q reached ∧ reached ⊆ issued.used ∧ reached.map q ⊆ otherIssued.used ∧
      firstEnd = {first with names := issued} ∧ RawWordSupported reached reports ∧
      ∀ depth, required ≤ depth → ∃ replies, EvalWork (machineInstruction otherEnv policy (rightCasts depth) bounds) second
        (.ordinary ((range.rename p).enter right (demand.rename p) (renameFrame p frame)))
        replies {second with names := otherIssued} ∧ List.Forall₂ (RenamedAnswer q) reports replies := by
  dsimp only
  intro ran
  obtain ⟨q,reached,required,issued,otherIssued,word,extension,leftUsed,rightUsed,same,names,agenda,replay⟩ :=
    completed_indexed_symbol_range_cast_with_word (otherEnv := otherEnv) view object external base otherBase ground probes limits p live subject
      views symbolic chooses caller known keepFirst keepSecond ran
  refine ⟨q,reached,required,issued,otherIssued,extension,leftUsed,rightUsed,same,?_,replay⟩
  apply range_cast_agenda_reports_supported word.reverse _ _ agenda
  · intro name used
    obtain ⟨raw,found,mentioned⟩ := List.mem_flatMap.mp used
    exact names (List.mem_flatMap.mpr ⟨raw,List.mem_reverse.mp found,mentioned⟩)
  · intro name used
    exact extension.keeps (known (List.mem_append_right _ (List.mem_append_left _ used)))

#print axioms cast_reply_reports_supported
#print axioms range_cast_agenda_reports_supported
#print axioms completed_indexed_symbol_range_reports_related

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
