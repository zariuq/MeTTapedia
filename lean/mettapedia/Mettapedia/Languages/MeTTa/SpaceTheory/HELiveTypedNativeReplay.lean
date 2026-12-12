module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedDispatchReplay

/-!
# Paired typed native dispatch through publication

The paired callback establishes the reached worlds and the emitted
occurrences. Replay uses that actual packet in stack order. It reads
types in the worlds reached by the callbacks, rather than at call entry.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session Site)
open HERawEquationEntry (Call)
open HERawInvocationSyntax (Target)
open HERawGroundedInvocation (ExecuteBindings NativeOccurrence PrimitiveReply Outcome installExecution renameOccurrence readValue)
open HERawTypedPreparation (CastReads)
open HELiveRawPublicReports (RawWordSupported word)
open RawBindingReconciliation (ProfileRenaming)
open IndexedSpaceQuery (NameExtension)
open Spec.Eval (IsErrorRel)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open ScheduledAlternatives (SourceStep EvalAgenda)

variable {Context Parent World : Type} [DecidableEq Parent]

theorem paired_typed_native_replay (env : Environment Context World)
    (execute otherExecute : ExecuteBindings Context World) (policy : Policy) (bounds : Nat)
    (view : Context → World → HEImportedRawTypes.Snapshot) (object : RawReducedTypes.UndefinedObject)
    (external : RetainedTypePayloads.ExternalView) (base otherBase : String) (ground : AtomComparison.GroundEquality)
    (probes : Nat) (limits : HEPullRawCast.Limits) (site otherSite : Site Context Parent) (target otherTarget : Target Context)
    (first second : Session World Parent) (after otherAfter : World) (call : Call) (packet : List NativeOccurrence)
    (p : Equiv.Perm String) (live visible keys : List String)
    (waiting otherWaiting : List (TypedReplyJob Context Parent)) (past otherPast : List Answer)
    (clean : ¬IsErrorRel call.reduced.erase)
    (beforeScope : site.visible first = some visible) (otherScope : otherSite.visible second = some (visible.map p))
    (sameSpace : env.services.contextPayload (target.read site.typeContext) =
      env.services.contextPayload (otherTarget.read otherSite.typeContext))
    (parentDepth : first.parentSourceDepth site.parent = second.parentSourceDepth otherSite.parent)
    (leftNames : live ⊆ first.names.used) (rightNames : live.map p ⊆ second.names.used)
    (oldScopes : second.sharedScopes = first.sharedScopes.map (List.map p)) (known : first.sharedScopes.flatten ⊆ live)
    (keyKnown : keys ⊆ live)
    (views : HEImportedRawTypes.RelatedViews (view (target.read site.typeContext) after) (view (otherTarget.read otherSite.typeContext) otherAfter))
    (profiles : ∀ next names, NameExtension p (live ++ (visible ++ call.support)) next names →
      ProfileRenaming next (env.bindingProfile {first with ambient := after} (target.read site.typeContext))
        (env.bindingProfile {second with ambient := otherAfter} (otherTarget.read otherSite.typeContext)))
    (effects : ∀ next names, NameExtension p (live ++ (visible ++ call.support)) next names →
      ∀ operator arguments reply, execute (target.read site.typeContext) first.ambient operator arguments reply after →
        otherExecute (otherTarget.read otherSite.typeContext) second.ambient operator (arguments.map (Value.rename next))
          (PrimitiveReply.rename next reply) otherAfter)
    {last : Session World Parent} {reports : List Answer} :
    let a := enterTypedEvalc env site (target.read site.typeContext) first visible call
    let entry := TypedReplyEntry.atInvocation first visible call
    let left := installExecution env execute
    let right := installExecution env otherExecute
    let leftCasts := fun context => CastReads.indexedAt (view context) after object external base ground probes limits
    let rightCasts := fun depth context => CastReads.indexedAt (view context) otherAfter object external otherBase ground probes
      ⟨limits.orderedDepth,depth⟩
    let leftMachine := machineInstruction left policy leftCasts bounds
    let rightMachine := fun depth => machineInstruction right policy (rightCasts depth) bounds
    left.groundedAt a.state a.lookup call bounds .materialized .emitted (.occurrences packet) after →
    (∀ one ∈ packet, startsFunction (readValue .materialized one.2 one.1) = false ∧
      entry.symbolicReentry left policy a.site (.inl one)) →
    EvalAgenda leftMachine (afterGrounded a.state after (.occurrences packet))
      (nativePendingWord a.site a.receiver call packet).reverse reports last →
    ∃ (q : Equiv.Perm String) (reached : List String) (required : Nat) (otherLast : Session World Parent),
      NameExtension p (live ++ (visible ++ call.support)) q reached ∧ RawWordSupported reached reports ∧
      Relation.ReflTransGen (SourceStep leftMachine)
        ⟨first,waiting ++ [.ordinary (.invoke site call .typed target)],past⟩ ⟨last,waiting,past ++ reports⟩ ∧
      ∀ depth, required ≤ depth → ∃ replies, Relation.ReflTransGen (SourceStep (rightMachine depth))
        ⟨second,otherWaiting ++ [.ordinary (.invoke otherSite (call.rename p) .typed otherTarget)],otherPast⟩
        ⟨otherLast,otherWaiting,otherPast ++ replies⟩ ∧
        word policy (keys.map p) replies = (word policy keys reports).map (HECanonicalReports.renameReport q) := by
  dsimp only
  intro served admitted finished
  let context := target.read site.typeContext
  let otherContext := otherTarget.read otherSite.typeContext
  let a := enterTypedEvalc env site context first visible call
  let b := enterTypedEvalc env otherSite otherContext second (visible.map p) (call.rename p)
  let left := installExecution env execute
  let right := installExecution env otherExecute
  let leftCasts := fun context => CastReads.indexedAt (view context) after object external base ground probes limits
  let rightCasts := fun depth context => CastReads.indexedAt (view context) otherAfter object external otherBase ground probes
    ⟨limits.orderedDepth,depth⟩
  obtain ⟨mid,names,registered,receiver,scopes,entryNames,scopeNames,packetNames,leftUsed,rightUsed,dispatch,otherDispatch⟩ :=
    paired_typed_emission_dispatch env execute otherExecute policy bounds leftCasts site otherSite target otherTarget
      first second after otherAfter call packet p live visible waiting otherWaiting past otherPast clean beforeScope otherScope
      sameSpace leftNames rightNames oldScopes known profiles effects served (fun one member => (admitted one member).1)
  let leftReached := afterGrounded a.state after (.occurrences packet)
  let rightReached := afterGrounded b.state otherAfter (.occurrences (packet.map (renameOccurrence mid)))
  have initial := typed_reached_world_pair env site otherSite context otherContext first second call p mid live visible names
    after otherAfter leftReached.names rightReached.names beforeScope otherScope parentDepth registered receiver scopes entryNames
    scopeNames leftUsed rightUsed
  let entries : List EmittedReply := (packet.map Sum.inl).reverse
  have admittedJobs : ∀ item ∈ entries, startsFunction item.value = false ∧
      (TypedReplyEntry.atInvocation first visible call).symbolicReentry left policy a.site item := by
    intro item issued
    obtain ⟨one,member,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp issued)
    exact admitted one member
  have namesKnown : entries.flatMap EmittedReply.support ⊆ names := by
    intro name mentioned
    obtain ⟨item,issued,mentioned⟩ := List.mem_flatMap.mp mentioned
    obtain ⟨one,member,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp issued)
    exact packetNames (List.mem_flatMap.mpr ⟨one,member,mentioned⟩)
  have leftJobs : entries.map (EmittedReply.job a.site call a.receiver) = (nativePendingWord a.site a.receiver call packet).reverse := by
    change ((packet.map Sum.inl).reverse.map (EmittedReply.job a.site call a.receiver)) = _
    rw [List.map_reverse,← native_pending_emitted_jobs]
  have rightJobs : ((entries.map (EmittedReply.rename mid)).map (EmittedReply.job b.site (call.rename p) b.receiver)).reverse =
      nativePendingWord b.site b.receiver (call.rename p) (packet.map (renameOccurrence mid)) := by
    simp only [entries,List.map_reverse,List.reverse_reverse,nativePendingWord,List.map_map,Function.comp_def,EmittedReply.rename,EmittedReply.job]
  obtain ⟨q,reached,required,final,growth,supported,ran,replay⟩ :=
    replay_paired_issued_word (env := left) (otherEnv := right) (policy := policy) (bounds := bounds)
      (first := leftReached) (second := rightReached) (last := last) (reports := reports)
      view object external base otherBase ground probes limits a.site b.site after otherAfter (first.parentSourceDepth site.parent)
      (TypedReplyEntry.atInvocation first visible call) (call.rename p) b.receiver rfl sameSpace views entries mid names keys
      ⟨first,waiting ++ [.ordinary (.invoke site call .typed target)],past⟩
      ⟨second,otherWaiting ++ [.ordinary (.invoke otherSite (call.rename p) .typed otherTarget)],otherPast⟩
      waiting otherWaiting past otherPast admittedJobs (fun _ name => registered.keeps (List.mem_append_left _ (keyKnown name)))
      namesKnown initial (by
        change SourceStep (machineInstruction left policy leftCasts bounds) _
          ⟨leftReached,waiting ++ (entries.map (EmittedReply.job a.site call a.receiver)).reverse,past⟩
        rw [leftJobs,List.reverse_reverse]
        exact dispatch)
      (fun depth => by
        change SourceStep (machineInstruction right policy (rightCasts depth) bounds) _
          ⟨rightReached,otherWaiting ++ ((entries.map (EmittedReply.rename mid)).map
            (EmittedReply.job b.site (call.rename p) b.receiver)).reverse,otherPast⟩
        rw [rightJobs]
        exact otherDispatch (rightCasts depth))
      (by
        change EvalAgenda (machineInstruction left policy leftCasts bounds) leftReached
          (entries.map (EmittedReply.job a.site call a.receiver)) reports last
        rw [leftJobs]
        exact finished)
  refine ⟨q,reached,required,final,registered.trans growth,supported,ran,?_⟩
  intro depth enough
  obtain ⟨replies,ranRight,readout⟩ := replay depth enough
  have sameKeys : keys.map mid = keys.map p :=
    List.map_congr_left (fun name member => registered.agrees name (List.mem_append_left _ (keyKnown member)))
  exact ⟨replies,ranRight,sameKeys ▸ readout⟩

#print axioms paired_typed_native_replay

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
