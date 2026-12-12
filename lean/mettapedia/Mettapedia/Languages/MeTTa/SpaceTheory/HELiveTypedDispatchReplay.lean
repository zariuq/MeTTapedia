module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedMixedReplyAgenda

/-!
# Replaying the word actually issued by typed dispatch

At typed entry the caller allocates its receiver. The producer may then
change the ambient world or extend the name supply. The waiting word
runs from those reached states, using the very receiver that dispatch
installed and without moving the pre-existing stack or report prefix.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session Site)
open HERawEquationEntry (Call)
open HERawTypedPreparation (CastReads)
open HERawRangeContinuation (names_map_agrees)
open HELiveRawPublicReports (RawWordSupported word)
open IndexedSpaceQuery (NameExtension)
open Spec.Eval.Completed (Policy)
open ScheduledAlternatives (Source SourceStep EvalAgenda)
open TypeReadSupply (Supply)

variable {Context Parent World : Type}

/-- Changing the ambient world and name supply does not reopen a typed
receiver or its parent. All the name evidence here is the evidence
exported by the paired dispatch, not a second invocation. -/
theorem typed_reached_world_pair (env : Environment Context World)
    (site otherSite : Site Context Parent) (label otherLabel : Context) (first second : Session World Parent)
    (call : Call) (p mid : Equiv.Perm String) (live visible readyNames : List String)
    (after otherAfter : World) (issued otherIssued : Supply)
    (beforeScope : site.visible first = some visible) (otherScope : otherSite.visible second = some (visible.map p))
    (depth : first.parentSourceDepth site.parent = second.parentSourceDepth otherSite.parent)
    (growth : NameExtension p (live ++ (visible ++ call.support)) mid readyNames) :
    let a := enterTypedEvalc env site label first visible call
    let b := enterTypedEvalc env otherSite otherLabel second (visible.map p) (call.rename p)
    let entry := TypedReplyEntry.atInvocation first visible call
    let payload := env.services.contextPayload label
    b.receiver = a.receiver.rename mid →
    b.state.sharedScopes = a.state.sharedScopes.map (List.map mid) →
    entry.support payload env.rangeReturnToken ⊆ readyNames →
    a.state.sharedScopes.flatten ⊆ readyNames →
    readyNames ⊆ issued.used → readyNames.map mid ⊆ otherIssued.used →
    TypedReplyWorlds a.site b.site after otherAfter (first.parentSourceDepth site.parent) entry payload env.rangeReturnToken
      (call.rename p) b.receiver mid readyNames {a.state with ambient := after, names := issued}
      {b.state with ambient := otherAfter, names := otherIssued} := by
  dsimp only
  intro receiver scopes entryKnown scopeKnown leftKnown rightKnown
  refine ⟨⟨rfl,rfl,?_,?_,leftKnown,rightKnown⟩,rfl,depth.symm,scopes,scopeKnown,entryKnown,?_,receiver⟩
  · change otherSite.visible second = (site.visible first).map (List.map mid)
    rw [otherScope,beforeScope,Option.map_some]
    exact congrArg some (names_map_agrees (live := live ++ (visible ++ call.support))
      (fun _ found => List.mem_append_right _ (List.mem_append_left _ found)) (fun name member => (growth.agrees name member).symm))
  · change (site.visible first).toList.flatten ⊆ readyNames
    rw [beforeScope,Option.toList_some,List.flatten_cons,List.flatten_nil,List.append_nil]
    exact fun _ member => growth.keeps (List.mem_append_right _ (List.mem_append_left _ member))
  · exact call.rename_agrees (fun _ item => List.mem_append_right live (List.mem_append_right visible item))
      (fun name member => (growth.agrees name member).symm)

abbrev TypedReplyJob (Context Parent : Type) := ExpressionCollection.Job (Work Context Parent) Atom Answer
abbrev TypedReplyConfig (Context Parent World : Type) := Source (Session World Parent) (TypedReplyJob Context Parent) Answer

variable [DecidableEq Parent]

/-- Splice the actual dispatch on each side before the replay of the
issued word. The right producer step is independent of the validation
depth needed later by its issued checks. -/
theorem replay_paired_issued_word {env otherEnv : Environment Context World} {policy : Policy} {bounds : Nat}
    (view : Context → World → HEImportedRawTypes.Snapshot) (object : RawReducedTypes.UndefinedObject)
    (external : RetainedTypePayloads.ExternalView) (base otherBase : String) (ground : AtomComparison.GroundEquality)
    (probes : Nat) (limits : HEPullRawCast.Limits) (left right : Site Context Parent) (leftWorld rightWorld : World)
    (parentDepth : Option Nat) (entry : TypedReplyEntry) (otherCall : Call) (otherReceiver : Receiver)
    (sameMaximum : otherEnv.maxStackDepth = env.maxStackDepth)
    (sameSpace : env.services.contextPayload left.typeContext = otherEnv.services.contextPayload right.typeContext)
    (views : HEImportedRawTypes.RelatedViews (view left.typeContext leftWorld) (view right.typeContext rightWorld))
    (entries : List EmittedReply) (p : Equiv.Perm String) (live keys : List String)
    (leftStart rightStart : TypedReplyConfig Context Parent World)
    (waiting otherWaiting : List (TypedReplyJob Context Parent)) (past otherPast : List Answer)
    {first second last : Session World Parent} {reports : List Answer}
    (admitted : ∀ item ∈ entries, startsFunction item.value = false ∧ entry.symbolicReentry env policy left item)
    (keyKnown : keys ⊆ live) (known : entries.flatMap EmittedReply.support ⊆ live)
    (initial : TypedReplyWorlds left right leftWorld rightWorld parentDepth entry
      (env.services.contextPayload left.typeContext) env.rangeReturnToken otherCall otherReceiver p live first second) :
    let leftJobs := entries.map (EmittedReply.job left entry.call
      (entry.receiver (env.services.contextPayload left.typeContext) env.rangeReturnToken))
    let rightJobs := (entries.map (EmittedReply.rename p)).map (EmittedReply.job right otherCall otherReceiver)
    let leftCasts := fun context => CastReads.indexedAt (view context) leftWorld object external base ground probes limits
    let rightCasts := fun depth context => CastReads.indexedAt (view context) rightWorld object external otherBase ground probes
      ⟨limits.orderedDepth,depth⟩
    let leftMachine := machineInstruction env policy leftCasts bounds
    let rightMachine := fun depth => machineInstruction otherEnv policy (rightCasts depth) bounds
    SourceStep leftMachine leftStart ⟨first,waiting ++ leftJobs.reverse,past⟩ →
    (∀ depth, SourceStep (rightMachine depth) rightStart ⟨second,otherWaiting ++ rightJobs.reverse,otherPast⟩) →
    EvalAgenda leftMachine first leftJobs reports last →
    ∃ (q : Equiv.Perm String) (reached : List String) (required : Nat) (otherLast : Session World Parent),
      NameExtension p live q reached ∧ RawWordSupported reached reports ∧
      Relation.ReflTransGen (SourceStep leftMachine) leftStart ⟨last,waiting,past ++ reports⟩ ∧
      ∀ depth, required ≤ depth → ∃ replies, Relation.ReflTransGen (SourceStep (rightMachine depth))
        rightStart ⟨otherLast,otherWaiting,otherPast ++ replies⟩ ∧
        word policy (keys.map p) replies = (word policy keys reports).map (HECanonicalReports.renameReport q) := by
  dsimp only
  intro dispatch otherDispatch ran
  obtain ⟨q,reached,required,otherLast,growth,_,supported,replay⟩ :=
    mixed_emitted_agenda_related (env := env) (otherEnv := otherEnv) (policy := policy) (bounds := bounds)
      view object external base otherBase ground probes limits left right leftWorld rightWorld parentDepth entry otherCall
      otherReceiver sameMaximum sameSpace views entries p live keys admitted keyKnown known initial ran
  refine ⟨q,reached,required,otherLast,growth,supported,?_,?_⟩
  · exact (Relation.ReflTransGen.single dispatch).trans (ran.to_source_run waiting past)
  · intro depth enough
    obtain ⟨replies,ranRight,readout⟩ := replay depth enough
    exact ⟨replies,(Relation.ReflTransGen.single (otherDispatch depth)).trans (ranRight.to_source_run otherWaiting otherPast),readout⟩

#print axioms typed_reached_world_pair
#print axioms replay_paired_issued_word

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
