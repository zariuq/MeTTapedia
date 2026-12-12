module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeInstalledScope
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReportSupport

/-!
# A generated function return reaches the indexed cast

The saved range is read at its actual shared address after projection.
Its checked child allocates a private name, then the type search can
allocate more. The two extensions compose; neither changes the names
of the reached caller or the scope at which the return is delivered.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session Site)
open HERawTypedPreparation (CastReads)
open HERawFunctionFrames (Chain Cursor Finish)
open HERawRangeContinuation (Resumption rangeInputNames allocateCheck reachedReadback_renamed reached_readback_exact
  resumeResumption layout_renamed shortcut_renamed)
open HELiveRawPublicReports (RenamedAnswer RawWordSupported)
open IndexedSpaceQuery (NameExtension)
open RawBindingScopeExit (Frame Schedule renameFrame)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open ScheduledAlternatives (EvalWork)
open TypeReadSupply (Supply)

variable {Context Parent World : Type} [DecidableEq Parent]

/-- Start at the reached function value, before reading the saved
parent and allocating the checked child. The supplied exit and
readback select the actual left branch. The right branch uses its own
allocation and indexed read, then the ordinary range return agenda. -/
theorem completed_generated_symbol_range_related {env otherEnv : Environment Context World} {policy : Policy} {bounds : Nat}
    {cursor : Cursor} {saved : Chain} {address : Nat} {value projected : Value}
    {frame kept : Frame} {schedule : Schedule} {first firstEnd second : Session World Parent} {reports : List Answer}
    (view : Context → World → HEImportedRawTypes.Snapshot) (object : RawReducedTypes.UndefinedObject)
    (external : RetainedTypePayloads.ExternalView) (base otherBase : String) (ground : AtomComparison.GroundEquality)
    (probes : Nat) (limits : HEPullRawCast.Limits) (p : Equiv.Perm String) (live : List String) (subject : String)
    (left right : Site Context Parent) (demand : ReturnDemand)
    (views : HEImportedRawTypes.RelatedViews (view left.typeContext first.ambient) (view right.typeContext second.ambient))
    (sameMaximum : otherEnv.maxStackDepth = env.maxStackDepth)
    (sameSpace : env.services.contextPayload left.typeContext = otherEnv.services.contextPayload right.typeContext)
    (parentDepth : first.parentSourceDepth left.parent = second.parentSourceDepth right.parent)
    (scopes : second.sharedScopes = first.sharedScopes.map (List.map p))
    (leftNames : live ⊆ first.names.used) (rightNames : live.map p ⊆ second.names.used)
    (caller : right.visible second = (left.visible first).map (List.map p))
    (outerKnown : (left.visible first).toList.flatten ⊆ live) (demandKnown : demand.names ⊆ live)
    (generated : cursor.finish = .rangeResult saved address) (empty : cursor.chains = [])
    (exited : cursor.Exits first.sharedScopes frame schedule value projected kept)
    (reached : List String) (resumed : Resumption)
    (atAddress : first.sharedScopes[address]? = some reached) (decoded : resumeResumption saved projected = some resumed)
    (named : resumed.args.space = env.services.contextPayload left.typeContext) (checked : resumed.args.shortcut = none)
    (symbolic : resumed.args.received.erase = .symbol subject)
    (chooses : HERawInvocationSyntax.mettaEntryAction policy.reentry resumed.args.received.status
      resumed.args.received.erase resumed.args.range.erase = .cast) :
    let a := prepareRangeCheck left resumed (resumed.layout saved.scope reached) kept first
    let leftCasts := fun context => CastReads.indexedAt (view context) first.ambient object external base ground probes limits
    let rightCasts := fun depth context => CastReads.indexedAt (view context) second.ambient object external otherBase ground probes
      ⟨limits.orderedDepth,depth⟩
    a.1.guard env.maxStackDepth = .enter →
    EvalWork (machineInstruction env policy leftCasts bounds) a.2 (.ordinary (.rangeCheck left demand a.1 kept)) reports firstEnd →
    EvalWork (machineInstruction env policy leftCasts bounds) first (.ordinary (.functionValue left demand cursor value frame))
      reports firstEnd ∧
    ∃ (q : Equiv.Perm String) (outgoing : List String) (required : Nat) (issued otherIssued : Supply),
      NameExtension p live q outgoing ∧ outgoing ⊆ issued.used ∧ outgoing.map q ⊆ otherIssued.used ∧
      firstEnd = {first with names := issued} ∧ RawWordSupported outgoing reports ∧
      ∀ depth, required ≤ depth → ∃ replies,
        EvalWork (machineInstruction otherEnv policy (rightCasts depth) bounds) second
          (.ordinary (.functionValue right (demand.rename p) (cursor.rename p) (value.rename p) (renameFrame p frame)))
          replies {second with names := otherIssued} ∧ List.Forall₂ (RenamedAnswer q) reports replies := by
  dsimp only
  let layout := resumed.layout saved.scope reached
  let movedLayout := (resumed.rename p).layout (saved.scope.map p) (reached.map p)
  let a := prepareRangeCheck left resumed layout kept first
  let b := prepareRangeCheck right (resumed.rename p) movedLayout (renameFrame p kept) second
  let incoming := rangeInputNames resumed saved.scope reached kept
  let held := (allocateCheck first.names layout kept).binder :: (live ++ incoming)
  intro guard ran
  have leftReadback : HERawRangeContinuation.reachedReadback saved first.sharedScopes address projected = some (resumed,layout) :=
    reached_readback_exact.mpr ⟨reached,atAddress,decoded,rfl⟩
  have leftResume : resumeRange env left demand saved address projected kept first =
      some (.rangeCheck left demand a.1 kept,a.2) :=
    resume_range_exact.mpr ⟨resumed,layout,leftReadback,named,prepare_checked_range checked⟩
  refine ⟨(completed_range_arrival_iff generated empty).mpr ⟨schedule,projected,kept,_,a.2,exited,leftResume,ran⟩,?_⟩
  obtain ⟨mid,registered,installed,frameAgrees,aNames,bNames⟩ :=
    prepareRangeCheck_related p live first second leftNames rightNames left right parentDepth resumed saved.scope reached kept
  have stays (name : String) (member : name ∈ live) : p name = mid name :=
    (registered.agrees name (List.mem_append_left _ member)).symm
  have demandAgrees := demand.rename_agrees demandKnown stays
  have nextCaller : right.visible b.2 = (left.visible a.2).map (List.map mid) :=
    caller.trans (visible_word_renaming_agrees (left.visible first) outerKnown stays)
  have protectedReturn : a.1.returnNames (left.visible a.2) ⊆ held ++ a.1.scope :=
    fun _ member => List.mem_append_left _
      (installed_range_return_names left first resumed saved.scope reached live kept outerKnown member)
  have leftGuard : a.1.afterGuard env.maxStackDepth left demand kept = some (a.1.enter left demand kept) := by
    change a.1.guard env.maxStackDepth = .enter at guard
    simp only [PendingRange.afterGuard,guard]
  have entered := (completed_range_after_guard leftGuard).mp ran
  obtain ⟨q,outgoing,required,issued,otherIssued,searched,knownA,knownB,same,supported,replay⟩ :=
    completed_indexed_symbol_range_reports_related (otherEnv := otherEnv) (first := a.2) (second := b.2) view object external base otherBase ground
      probes limits mid held subject views symbolic chooses nextCaller protectedReturn aNames bNames entered
  have grew := (NameExtension.expose p live incoming).trans (registered.trans (NameExtension.expose mid held a.1.scope |>.trans searched))
  refine ⟨q,outgoing,required,issued,otherIssued,grew,knownA,knownB,same.trans rfl,supported,?_⟩
  intro depth enough
  obtain ⟨replies,replayed,agrees⟩ := replay depth enough
  refine ⟨replies,?_,agrees⟩
  have rightReadback : HERawRangeContinuation.reachedReadback (saved.rename p) second.sharedScopes address (projected.rename p) =
      some (resumed.rename p,movedLayout) := by
    rw [scopes,reachedReadback_renamed,leftReadback,Option.map_some]
    exact congrArg (fun savedLayout => some (resumed.rename p,savedLayout)) (layout_renamed p resumed saved.scope reached).symm
  have otherChecked : (resumed.rename p).args.shortcut = none := by
    simp only [Resumption.rename,shortcut_renamed,checked,Option.map_none]
  have rightResume : resumeRange otherEnv right (demand.rename p) (saved.rename p) address (projected.rename p) (renameFrame p kept) second =
      some (.rangeCheck right (demand.rename p) b.1 (renameFrame p kept),b.2) :=
    resume_range_exact.mpr ⟨resumed.rename p,movedLayout,rightReadback,named.trans sameSpace,prepare_checked_range otherChecked⟩
  have rightGuard : b.1.guard otherEnv.maxStackDepth = .enter := by
    change b.1 = a.1.rename mid at installed
    rw [installed,PendingRange.guard_renamed,sameMaximum]
    exact guard
  have rightEnter : b.1.afterGuard otherEnv.maxStackDepth right (demand.rename p) (renameFrame p kept) =
      some (b.1.enter right (demand.rename p) (renameFrame p kept)) := by
    simp only [PendingRange.afterGuard,rightGuard]
  rw [← installed,← demandAgrees,frameAgrees] at replayed
  have guarded := (completed_range_after_guard rightEnter).mpr replayed
  have rightFinish : (cursor.rename p).finish = .rangeResult (saved.rename p) address := by
    simp only [Cursor.rename,generated,Finish.rename]
  have rightChains : (cursor.rename p).chains = [] := by simp only [Cursor.rename,empty,List.map_nil]
  have rightExit := exited.renamed p
  rw [← scopes] at rightExit
  exact (completed_range_arrival_iff rightFinish rightChains).mpr
    ⟨schedule.rename p,projected.rename p,renameFrame p kept,_,b.2,rightExit,rightResume,guarded⟩

#print axioms completed_generated_symbol_range_related

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
