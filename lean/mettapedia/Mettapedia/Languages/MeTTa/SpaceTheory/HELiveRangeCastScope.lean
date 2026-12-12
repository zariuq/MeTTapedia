module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastRenaming
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastCoordinates

/-!
# A growing cast returns through the reached caller

The paired cast is entered at the old coordinates. Its type read can
extend the map, but the saved readback and the reached outer visibility
remain the same. The existing agenda runs every offered occurrence,
last first, through the two source scopes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation

theorem names_map_agrees {p q : Equiv.Perm String} {live names : List String}
    (known : names ⊆ live) (same : ∀ name ∈ live, p name = q name) : names.map p = names.map q :=
  List.map_congr_left (fun name member => same name (known member))

def ReturnAction.names : ReturnAction → List String
  | .expose scope => scope
  | .fillPrivate binder => [binder]

theorem ReturnAction.rename_agrees (action : ReturnAction) {p q : Equiv.Perm String} {live : List String}
    (known : action.names ⊆ live) (same : ∀ name ∈ live, p name = q name) :
    action.rename p = action.rename q := by
  cases action with
  | expose scope => exact congrArg ReturnAction.expose (names_map_agrees known same)
  | fillPrivate binder => exact congrArg ReturnAction.fillPrivate (same binder (known List.mem_cons_self))

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawTypedPreparation

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE

/-- Choose the profile of the indexed source at the reached world. Its
queries still go to the requested world; the correspondence below uses
the service at its chosen world. -/
def CastReads.indexedAt {World : Type} (view : World → HEImportedRawTypes.Snapshot) (reached : World)
    (object : RawReducedTypes.UndefinedObject) (external : RetainedTypePayloads.ExternalView)
    (base : String) (ground : AtomComparison.GroundEquality) (probes : Nat) (limits : HEPullRawCast.Limits) : CastReads World :=
  ⟨_,HERawInferenceFamilies.indexedAt (view reached) object external base ground probes,
    limits,fun world => (view world).read,none⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawTypedPreparation

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session Site)
open HERawTypedPreparation (CastReads)
open HELiveRawPublicReports (RenamedAnswer)
open HERawRangeContinuation (ReturnAction names_map_agrees)
open RawBindingScopeExit (Frame renameFrame)
open Spec.Bindings.ScopeObservation (renameBindings)
open Spec.Eval.Completed (Policy)
open TypeReadSupply (Supply)
open IndexedSpaceQuery (NameExtension)
open ScheduledAlternatives (EvalWork EvalAgenda)

/-- The saved readback has its own binders and copied scopes. It does
not replace the names of the outer parent read at publication. -/
def PendingRange.returnNames (range : PendingRange) (visible : Option (List String)) : List String :=
  range.scope ++ (range.readback.flatMap ReturnAction.names ++ visible.toList.flatten)

theorem visible_word_renaming_agrees {p q : Equiv.Perm String} {live : List String} (visible : Option (List String))
    (known : visible.toList.flatten ⊆ live) (same : ∀ name ∈ live, p name = q name) :
    visible.map (List.map p) = visible.map (List.map q) := by
  cases visible with
  | none => rfl
  | some names =>
    simp only [Option.map_some,Option.some.injEq]
    exact names_map_agrees (fun _ member => known (by simpa using member)) same

theorem castReplyAgenda_agrees {Context Parent : Type} {p q : Equiv.Perm String} {live : List String}
    (site : Site Context Parent) (range : PendingRange) (visible : Option (List String)) (word : List HEPullRawCast.Result)
    (known : range.returnNames visible ⊆ live) (same : ∀ name ∈ live, p name = q name) :
    castReplyAgenda site (range.rename p) word = castReplyAgenda site (range.rename q) word := by
  have copied : range.scope.map p = range.scope.map q :=
    names_map_agrees (fun _ member => known (List.mem_append_left _ member)) same
  have readback : range.readback.map (ReturnAction.rename p) = range.readback.map (ReturnAction.rename q) := by
    apply List.map_congr_left
    intro action occurs
    apply action.rename_agrees (live := live) _ same
    intro name member
    exact known (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨action,occurs,member⟩)))
  simp only [castReplyAgenda,PendingRange.rename,copied,readback]

variable {Context Parent World : Type} [DecidableEq Parent]

/-- The service may select its final name map after the actual left
read. The pending return still runs through the old saved code and
the reached parent. The validation bound of the right cast is separate
from both the source's type-search limit and its agenda order. -/
theorem completed_range_cast_with_growing_names {env otherEnv : Environment Context World} {policy : Policy}
    {leftCasts : Context → CastReads World} {rightCasts : Nat → Context → CastReads World}
    {bounds : Nat} {left right : Site Context Parent} {range : PendingRange} {demand : ReturnDemand} {frame : Frame}
    {first firstEnd second : Session World Parent} {reports : List Answer} (p : Equiv.Perm String) (live : List String)
    (chooses : HERawInvocationSyntax.mettaEntryAction policy.reentry range.args.received.status
      range.args.received.erase range.args.range.erase = .cast)
    (caller : right.visible second = (left.visible first).map (List.map p))
    (known : range.returnNames (left.visible first) ⊆ live ++ range.scope)
    (reads : ∀ record issued word,
      (leftCasts left.typeContext).Casts first.ambient (rangeCastRequest range demand record) first.names issued word →
      ∃ (q : Equiv.Perm String) (reached : List String) (required : Nat) (otherIssued : Supply),
        NameExtension p (live ++ range.scope) q reached ∧ reached ⊆ issued.used ∧ reached.map q ⊆ otherIssued.used ∧
        word.flatMap HEPullRawCast.resultNames ⊆ reached ∧
        ∀ depth, required ≤ depth → (rightCasts depth right.typeContext).Casts second.ambient
          ((rangeCastRequest range demand record).rename p) second.names otherIssued (word.map (HEPullRawCast.renameResult q)))
    (ran : EvalWork (machineInstruction env policy leftCasts bounds) first (.ordinary (range.enter left demand frame))
      reports firstEnd) :
    ∃ (q : Equiv.Perm String) (reached : List String) (required : Nat) (issued otherIssued : Supply)
        (word : List HEPullRawCast.Result),
      NameExtension p (live ++ range.scope) q reached ∧ reached ⊆ issued.used ∧ reached.map q ⊆ otherIssued.used ∧
      firstEnd = {first with names := issued} ∧
      word.flatMap HEPullRawCast.resultNames ⊆ reached ∧
      EvalAgenda (machineInstruction env policy leftCasts bounds) {first with names := issued}
        (castReplyAgenda left range word.reverse) reports firstEnd ∧
      ∀ depth, required ≤ depth → ∃ replies, EvalWork (machineInstruction otherEnv policy (rightCasts depth) bounds) second
        (.ordinary ((range.rename p).enter right (demand.rename p) (renameFrame p frame)))
        replies {second with names := otherIssued} ∧ List.Forall₂ (RenamedAnswer q) reports replies := by
  obtain ⟨record,issued,word,shape,actual,agenda⟩ := (completed_range_cast_iff chooses).mp ran
  obtain ⟨q,reached,required,otherIssued,growth,a,b,wordNames,replayedRead⟩ := reads record issued word actual
  have same (name : String) (member : name ∈ live ++ range.scope) : p name = q name := (growth.agrees name member).symm
  have nextCaller : right.visible {second with names := otherIssued} =
      (left.visible {first with names := issued}).map (List.map q) :=
    caller.trans (visible_word_renaming_agrees (left.visible first)
      (fun _ member => known (List.mem_append_right _ (List.mem_append_right _ member))) same)
  have unchanged : firstEnd = {first with names := issued} := by
    obtain ⟨endEq,_,_,_⟩ := range_cast_reply_agenda_related (otherEnv := otherEnv) (rightCasts := rightCasts required)
      q word.reverse nextCaller agenda
    exact endEq
  refine ⟨q,reached,required,issued,otherIssued,word,growth,a,b,unchanged,wordNames,agenda,?_⟩
  intro depth enough
  obtain ⟨_,replies,replayed,agrees⟩ :=
    range_cast_reply_agenda_related (otherEnv := otherEnv) (rightCasts := rightCasts depth) q word.reverse nextCaller agenda
  refine ⟨replies,?_,agrees⟩
  apply (completed_range_cast_iff ((range.enter_action_renamed p policy.reentry).trans chooses)).mpr
  refine ⟨renameBindings p record,otherIssued,word.map (HEPullRawCast.renameResult q),shape.renamed p,?_,?_⟩
  · change (rightCasts depth right.typeContext).Casts second.ambient
      (rangeCastRequest (range.rename p) (demand.rename p) (renameBindings p record)) second.names otherIssued _
    rw [range_cast_request_renamed]
    exact replayedRead depth enough
  · change EvalAgenda (machineInstruction otherEnv policy (rightCasts depth) bounds) {second with names := otherIssued}
      (castReplyAgenda right (range.rename p) (word.map (HEPullRawCast.renameResult q)).reverse) replies _
    rw [← List.map_reverse,castReplyAgenda_agrees right range (left.visible first) _ known same]
    exact replayed

/-- In the existing indexed symbol instance the cast-read premise is
discharged by the actual annotation opener and subtype pulls. Both
type services are constructed with the profile at their reached view. -/
theorem completed_indexed_symbol_range_cast_with_word {env otherEnv : Environment Context World} {policy : Policy}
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
    ∃ (q : Equiv.Perm String) (reached : List String) (required : Nat) (issued otherIssued : Supply)
        (word : List HEPullRawCast.Result),
      NameExtension p (live ++ range.scope) q reached ∧ reached ⊆ issued.used ∧ reached.map q ⊆ otherIssued.used ∧
      firstEnd = {first with names := issued} ∧
      word.flatMap HEPullRawCast.resultNames ⊆ reached ∧
      EvalAgenda (machineInstruction env policy leftCasts bounds) {first with names := issued}
        (castReplyAgenda left range word.reverse) reports firstEnd ∧
      ∀ depth, required ≤ depth → ∃ replies, EvalWork (machineInstruction otherEnv policy (rightCasts depth) bounds) second
        (.ordinary ((range.rename p).enter right (demand.rename p) (renameFrame p frame)))
        replies {second with names := otherIssued} ∧ List.Forall₂ (RenamedAnswer q) reports replies := by
  dsimp only
  intro ran
  refine completed_range_cast_with_growing_names p live chooses caller known ?_ ran
  intro record issued word actual
  obtain ⟨q,reached,required,otherIssued,growth,wordNames,a,b,replayed⟩ :=
    HEPullRawCast.indexed_symbol_cast_growing views object external base otherBase ground probes p live subject
      (request := rangeCastRequest range demand record) symbolic keepFirst keepSecond actual
  have scopeKept : live ++ range.scope ⊆ live ++ (rangeCastRequest range demand record).typeScope := by
    intro name member
    rcases List.mem_append.mp member with earlier | inner
    · exact List.mem_append_left _ earlier
    · apply List.mem_append_right
      simp only [HEPullRawCast.Request.typeScope,Spec.Eval.invocationTypeScope,List.mem_append]
      tauto
  exact ⟨q,reached,required,otherIssued,
    ⟨fun _ member => growth.keeps (scopeKept member),fun _ member => growth.agrees _ (scopeKept member)⟩,a,b,wordNames,replayed⟩

/-- The replay without exposing the issued word or its left agenda. -/
theorem completed_indexed_symbol_range_cast_related {env : Environment Context World} {policy : Policy}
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
      firstEnd = {first with names := issued} ∧
      ∀ depth, required ≤ depth → ∃ replies, EvalWork (machineInstruction env policy (rightCasts depth) bounds) second
        (.ordinary ((range.rename p).enter right (demand.rename p) (renameFrame p frame)))
        replies {second with names := otherIssued} ∧ List.Forall₂ (RenamedAnswer q) reports replies := by
  dsimp only
  intro ran
  obtain ⟨q,reached,required,issued,otherIssued,_,extension,leftKnown,rightKnown,same,_,_,replay⟩ :=
    completed_indexed_symbol_range_cast_with_word (otherEnv := env) view object external base otherBase ground probes limits p live subject
      views symbolic chooses caller known keepFirst keepSecond ran
  exact ⟨q,reached,required,issued,otherIssued,extension,leftKnown,rightKnown,same,replay⟩

#print axioms castReplyAgenda_agrees
#print axioms completed_range_cast_with_growing_names
#print axioms completed_indexed_symbol_range_cast_with_word
#print axioms completed_indexed_symbol_range_cast_related

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
