module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCheckedArrival

/-!
# One ordered replay for direct returns and indexed symbolic checks

The jobs are the original emitted occurrences or equation hits. Read
the actual completion at the installed receiver once. A stop, direct
delivery, or overflow needs no query on replay; an entered symbolic
cast contributes the sufficient depth of its own reached read.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session Site)
open HERawEquationEntry (Call)
open HERawTypedPreparation (CastReads)
open HELiveRawPublicReports (RawWordSupported word supported_raw_agenda_replay)
open IndexedSpaceQuery (NameExtension OutputCoordinates)
open Spec.Eval.Completed (Policy)
open ScheduledAlternatives (EvalWork EvalAgenda)

def emittedReplyCoordinates : OutputCoordinates EmittedReply :=
  ⟨EmittedReply.support,EmittedReply.rename,fun _ _ _ item known same => item.rename_agrees known same⟩

variable {Context Parent World : Type} [DecidableEq Parent]

/-- Classification applies to the actual decode reached by each waiting
occurrence. No right-hand execution or report law is assumed. The common
depth is the maximum of the required symbolic checks, with zero used
for a sibling that returns without consulting the type service. -/
theorem mixed_emitted_agenda_related {env otherEnv : Environment Context World} {policy : Policy} {bounds : Nat}
    (view : Context → World → HEImportedRawTypes.Snapshot) (object : RawReducedTypes.UndefinedObject)
    (external : RetainedTypePayloads.ExternalView) (base otherBase : String) (ground : AtomComparison.GroundEquality)
    (probes : Nat) (limits : HEPullRawCast.Limits) (left right : Site Context Parent) (leftWorld rightWorld : World)
    (parentDepth : Option Nat) (entry : TypedReplyEntry) (otherCall : Call) (otherReceiver : Receiver)
    (sameMaximum : otherEnv.maxStackDepth = env.maxStackDepth)
    (sameSpace : env.services.contextPayload left.typeContext = otherEnv.services.contextPayload right.typeContext)
    (views : HEImportedRawTypes.RelatedViews (view left.typeContext leftWorld) (view right.typeContext rightWorld))
    (entries : List EmittedReply) (p : Equiv.Perm String) (live keys : List String)
    {first second last : Session World Parent} {reports : List Answer}
    (admitted : ∀ item ∈ entries, startsFunction item.value = false ∧ entry.symbolicReentry env policy left item)
    (keyKnown : keys ⊆ live) (waiting : entries.flatMap EmittedReply.support ⊆ live)
    (initial : TypedReplyWorlds left right leftWorld rightWorld parentDepth entry
      (env.services.contextPayload left.typeContext) env.rangeReturnToken otherCall otherReceiver p live first second) :
    let space := env.services.contextPayload left.typeContext
    let leftJob := EmittedReply.job left entry.call (entry.receiver space env.rangeReturnToken)
    let rightJob := EmittedReply.job right otherCall otherReceiver
    let leftCasts := fun context => CastReads.indexedAt (view context) leftWorld object external base ground probes limits
    let rightCasts := fun depth context => CastReads.indexedAt (view context) rightWorld object external otherBase ground probes
      ⟨limits.orderedDepth,depth⟩
    EvalAgenda (machineInstruction env policy leftCasts bounds) first (entries.map leftJob) reports last →
    ∃ (q : Equiv.Perm String) (reached : List String) (required : Nat) (otherLast : Session World Parent),
      NameExtension p live q reached ∧
      TypedReplyWorlds left right leftWorld rightWorld parentDepth entry space env.rangeReturnToken
        otherCall otherReceiver q reached last otherLast ∧ RawWordSupported reached reports ∧
      ∀ depth, required ≤ depth → ∃ replies, EvalAgenda (machineInstruction otherEnv policy (rightCasts depth) bounds) second
        ((entries.map (EmittedReply.rename p)).map rightJob) replies otherLast ∧
        word policy (keys.map p) replies = (word policy keys reports).map (HECanonicalReports.renameReport q) := by
  dsimp only
  intro ran
  let space := env.services.contextPayload left.typeContext
  let prepared := prepareTypedRange space env.rangeReturnToken entry.supply entry.visible entry.call
  let cursor := prepared.cursor entry.call space entry.address
  let demand := ReturnDemand.ofCall entry.call entry.call.range
  let rightDemand := ReturnDemand.ofCall otherCall otherCall.range
  let rightCasts := fun depth context => CastReads.indexedAt (view context) rightWorld object external otherBase ground probes
    ⟨limits.orderedDepth,depth⟩
  refine supported_raw_agenda_replay policy keys emittedReplyCoordinates
    (EmittedReply.job left entry.call (entry.receiver space env.rangeReturnToken)) (EmittedReply.job right otherCall otherReceiver)
    (TypedReplyWorlds left right leftWorld rightWorld parentDepth entry space env.rangeReturnToken otherCall otherReceiver)
    _ _ entries ?_ p live keyKnown waiting initial ran
  intro start names a b reached item reports member state known completed
  obtain ⟨plain,permitted⟩ := admitted item member
  have ordinary : startsFunction (item.rename start).value = false := (item.plain_renamed start).trans plain
  have returns := (EmittedReply.plain_job_iff plain).mp completed
  have split := completed_installed_receiver_return_split (env := env) (otherEnv := otherEnv) (otherBounds := bounds)
    (leftDemand := demand) (rightDemand := rightDemand) start names sameMaximum sameSpace state
    (fun _ name => known (item.value_supported name)) (fun _ name => known (item.frame_supported name)) returns
  rcases split with ⟨next,retained,otherLast,growth,supported,paired,_,replies,run,aligned⟩ | reenter
  · refine ⟨next,retained,0,otherLast,growth,paired,supported,?_⟩
    intro depth _
    refine ⟨replies,(EmittedReply.plain_job_iff ordinary).mpr ?_,aligned⟩
    simpa only [EmittedReply.value_renamed,EmittedReply.frame_renamed] using run (rightCasts depth)
  · obtain ⟨schedule,projected,kept,range,ready,exited,arrived,guard,kind,entered⟩ := reenter
    obtain ⟨subject,symbolic,cast⟩ := permitted exited arrived guard kind
    obtain ⟨resumed,here,available,decoded,named,checked,shape⟩ := checked_resume_exact.mp arrived
    let w := prepareRangeCheck left resumed (resumed.layout prepared.saved.scope here) kept a
    have shape' : w = (range,ready) := shape
    have symbolicArgs : resumed.args.received.erase = .symbol subject := by
      change w.1.args.received.erase = .symbol subject
      rw [shape']
      exact symbolic
    have castArgs : w.1.entryChoice policy = .cast := by rw [shape']; exact cast
    have enterGuard : w.1.guard env.maxStackDepth = .enter := by rw [shape']; exact guard
    have chosen : range.afterGuard env.maxStackDepth left demand kept = some (range.enter left demand kept) := by
      simp only [PendingRange.afterGuard,guard]
    have checkedRun : EvalWork (machineInstruction env policy
        (fun context => CastReads.indexedAt (view context) a.ambient object external base ground probes limits) bounds)
        w.2 (.ordinary (.rangeCheck left demand w.1 kept)) reports reached := by
      rw [shape',state.worlds.leftAmbient]
      exact (completed_range_after_guard chosen).mpr entered
    have availableViews : HEImportedRawTypes.RelatedViews (view left.typeContext a.ambient) (view right.typeContext b.ambient) := by
      simpa only [state.worlds.leftAmbient,state.worlds.rightAmbient] using views
    obtain ⟨_,next,retained,required,issued,otherIssued,growth,leftUsed,rightUsed,final,supported,replay⟩ :=
      completed_generated_symbol_range_related (otherEnv := otherEnv) (first := a) (second := b) (cursor := cursor) (saved := prepared.saved)
        (address := entry.address) view object external base otherBase ground probes limits start names subject left right demand
        availableViews sameMaximum sameSpace (state.leftDepth.trans state.rightDepth.symm) state.scopes
        state.worlds.leftNames state.worlds.rightNames state.worlds.caller state.worlds.callerKnown
        (fun _ name => state.entryKnown (entry.call_supported space env.rangeReturnToken (call_range_demand_supported entry.call name)))
        rfl rfl exited here resumed available decoded named checked symbolicArgs castArgs enterGuard checkedRun
    refine ⟨next,retained,required,{b with names := otherIssued},growth,?_,supported,?_⟩
    · rw [final]
      exact state.with_names growth leftUsed rightUsed
    · intro depth enough
      obtain ⟨replies,run,aligned⟩ := replay depth enough
      refine ⟨replies,(EmittedReply.plain_job_iff ordinary).mpr ?_,aligned⟩
      simpa only [state.worlds.rightAmbient,state.receiverAligned,TypedReplyEntry.receiver,TypedRangeFrame.receiver,
        Receiver.rename,List.map_nil,receiveProduced,EmittedReply.value_renamed,EmittedReply.frame_renamed] using run

#print axioms mixed_emitted_agenda_related

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
