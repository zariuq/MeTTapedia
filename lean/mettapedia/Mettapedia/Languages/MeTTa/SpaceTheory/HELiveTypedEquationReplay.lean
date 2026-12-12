module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedDispatchReplay

/-!
# Paired typed equation lookup through publication

The paired lookup must actually issue the equation bodies. The same
installed receiver then runs those bodies in stack order. An absent
read or a completed empty read is not an issued body word.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session Site)
open HERawEquationEntry (Call)
open HERawInvocationSyntax (Target refusesQuery)
open HERawSpaceQuery (Dispatch Hit)
open HERawTypedPreparation (CastReads)
open HELiveRawPublicReports (RawWordSupported word)
open IndexedSpaceQuery (NameExtension ProfileRenamingOn)
open OrderedSpaceReads (ReaderRenamingOn)
open Spec.Eval (IsErrorRel NonGroundedCallRel)
open Spec.Eval.Completed (Policy)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open ScheduledAlternatives (SourceStep EvalAgenda)
open TypeReadSupply (Supply)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies (opened_function_flag)

variable {Context Parent World : Type} [DecidableEq Parent]

theorem paired_typed_equation_replay (env : Environment Context World) (policy : Policy) (bounds : Nat)
    (view : Context → World → HEImportedRawTypes.Snapshot) (object : RawReducedTypes.UndefinedObject)
    (external : RetainedTypePayloads.ExternalView) (base otherBase : String) (ground : AtomComparison.GroundEquality)
    (probes : Nat) (limits : HEPullRawCast.Limits) (site otherSite : Site Context Parent) (target otherTarget : Target Context)
    (first second : Session World Parent) (call : Call) (head : Hit) (rest : List Hit) (issued : Supply)
    (p : Equiv.Perm String) (live visible keys : List String)
    (waiting otherWaiting : List (TypedReplyJob Context Parent)) (past otherPast : List Answer)
    (clean : ¬IsErrorRel call.reduced.erase) (ordinary : NonGroundedCallRel env.dispatch call.input.erase)
    (queries : refusesQuery call.input.erase = false)
    (enabled : ∀ atom, env.dispatch.executable (renameTypeVars p atom) ↔ env.dispatch.executable atom)
    (beforeScope : site.visible first = some visible) (otherScope : otherSite.visible second = some (visible.map p))
    (sameSpace : env.services.contextPayload (target.read site.typeContext) =
      env.services.contextPayload (otherTarget.read otherSite.typeContext))
    (parentDepth : first.parentSourceDepth site.parent = second.parentSourceDepth otherSite.parent)
    (leftNames : live ⊆ first.names.used) (rightNames : live.map p ⊆ second.names.used)
    (oldScopes : second.sharedScopes = first.sharedScopes.map (List.map p)) (known : first.sharedScopes.flatten ⊆ live)
    (keyKnown : keys ⊆ live)
    (views : HEImportedRawTypes.RelatedViews (view (target.read site.typeContext) first.ambient)
      (view (otherTarget.read otherSite.typeContext) second.ambient))
    (profiles : ProfileRenamingOn p live (env.bindingProfile first (target.read site.typeContext))
      (env.bindingProfile second (otherTarget.read otherSite.typeContext)))
    (readers : ReaderRenamingOn p live (env.bindingProfile first (target.read site.typeContext))
      (env.bindingProfile second (otherTarget.read otherSite.typeContext)) bounds
      (env.equations first.ambient (target.read site.typeContext)) (env.equations second.ambient (otherTarget.read otherSite.typeContext)))
    {last : Session World Parent} {reports : List Answer} :
    let a := enterTypedEvalc env site (target.read site.typeContext) first visible call
    let entry := TypedReplyEntry.atInvocation first visible call
    let decision : Dispatch := .bodies call.range head rest
    let leftCasts := fun context => CastReads.indexedAt (view context) first.ambient object external base ground probes limits
    let rightCasts := fun depth context => CastReads.indexedAt (view context) second.ambient object external otherBase ground probes
      ⟨limits.orderedDepth,depth⟩
    let leftMachine := machineInstruction env policy leftCasts bounds
    let rightMachine := fun depth => machineInstruction env policy (rightCasts depth) bounds
    env.readEquation a.state a.lookup bounds call = some (decision,issued) →
    (∀ hit ∈ head :: rest, startsFunction hit.result = false ∧ entry.symbolicReentry env policy a.site (.inr hit)) →
    EvalAgenda leftMachine {a.state with names := issued} (equationPendingWord a.site call a.receiver decision).reverse reports last →
    ∃ (q : Equiv.Perm String) (reached : List String) (required : Nat) (otherLast : Session World Parent),
      NameExtension p (live ++ (visible ++ call.support)) q reached ∧ RawWordSupported reached reports ∧
      Relation.ReflTransGen (SourceStep leftMachine)
        ⟨first,waiting ++ [.ordinary (.invoke site call .typed target)],past⟩ ⟨last,waiting,past ++ reports⟩ ∧
      ∀ depth, required ≤ depth → ∃ replies, Relation.ReflTransGen (SourceStep (rightMachine depth))
        ⟨second,otherWaiting ++ [.ordinary (.invoke otherSite (call.rename p) .typed otherTarget)],otherPast⟩
        ⟨otherLast,otherWaiting,otherPast ++ replies⟩ ∧
        word policy (keys.map p) replies = (word policy keys reports).map (HECanonicalReports.renameReport q) := by
  dsimp only
  intro read admitted finished
  let context := target.read site.typeContext
  let otherContext := otherTarget.read otherSite.typeContext
  let a := enterTypedEvalc env site context first visible call
  let b := enterTypedEvalc env otherSite otherContext second (visible.map p) (call.rename p)
  let decision : Dispatch := .bodies call.range head rest
  let leftCasts := fun context => CastReads.indexedAt (view context) first.ambient object external base ground probes limits
  let rightCasts := fun depth context => CastReads.indexedAt (view context) second.ambient object external otherBase ground probes
    ⟨limits.orderedDepth,depth⟩
  have plain : hasOfferedFunction (opened a.site call a.receiver decision) = false := by
    rw [opened_function_flag a.site call a.receiver decision rfl]
    exact List.any_eq_false.mpr fun hit member => by simp [(admitted hit member).1]
  obtain ⟨mid,names,otherIssued,registered,receiver,scopes,entryNames,scopeNames,decisionNames,leftUsed,rightUsed,dispatch,otherDispatch⟩ :=
    paired_typed_equation_dispatch env policy leftCasts bounds site otherSite target otherTarget first second call p live visible
      decision issued waiting otherWaiting past otherPast clean ordinary queries enabled beforeScope otherScope sameSpace leftNames
      rightNames oldScopes known profiles readers read plain
  let leftReached := {a.state with names := issued}
  let rightReached := {b.state with names := otherIssued}
  have initial := typed_reached_world_pair env site otherSite context otherContext first second call p mid live visible names
    first.ambient second.ambient issued otherIssued beforeScope otherScope parentDepth registered receiver scopes entryNames
    scopeNames leftUsed rightUsed
  let entries : List EmittedReply := ((head :: rest).map Sum.inr).reverse
  have admittedJobs : ∀ item ∈ entries, startsFunction item.value = false ∧
      (TypedReplyEntry.atInvocation first visible call).symbolicReentry env policy a.site item := by
    intro item issued
    obtain ⟨hit,member,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp issued)
    exact admitted hit member
  have namesKnown : entries.flatMap EmittedReply.support ⊆ names := by
    intro name mentioned
    obtain ⟨item,issued,mentioned⟩ := List.mem_flatMap.mp mentioned
    obtain ⟨hit,member,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp issued)
    exact decisionNames (List.mem_append_right _ (List.mem_flatMap.mpr ⟨hit,member,mentioned⟩))
  have leftJobs : entries.map (EmittedReply.job a.site call a.receiver) = (equationPendingWord a.site call a.receiver decision).reverse := by
    change (((head :: rest).map Sum.inr).reverse.map (EmittedReply.job a.site call a.receiver)) = _
    rw [List.map_reverse,← equation_pending_emitted_jobs a.site a.receiver call head rest rfl]
  have rangeStable : (call.rename p).range = renameTypeVars mid call.range :=
    congrArg Call.range (call.rename_agrees (fun _ name => List.mem_append_right live (List.mem_append_right visible name))
      (fun name member => (registered.agrees name member).symm))
  have rightJobs : ((entries.map (EmittedReply.rename mid)).map (EmittedReply.job b.site (call.rename p) b.receiver)).reverse =
      equationPendingWord b.site (call.rename p) b.receiver (decision.rename mid) := by
    change _ = equationPendingWord b.site (call.rename p) b.receiver
      (.bodies (renameTypeVars mid call.range) (head.rename mid) (rest.map (Hit.rename mid)))
    rw [← rangeStable,equation_pending_emitted_jobs b.site b.receiver (call.rename p) _ _ rfl]
    simp only [entries,List.map_reverse,List.reverse_reverse,List.map_map,Function.comp_def,List.map_cons,EmittedReply.rename]
  obtain ⟨q,reached,required,final,growth,supported,ran,replay⟩ :=
    replay_paired_issued_word (env := env) (otherEnv := env) (policy := policy) (bounds := bounds)
      (first := leftReached) (second := rightReached) (last := last) (reports := reports)
      view object external base otherBase ground probes limits a.site b.site first.ambient second.ambient
      (first.parentSourceDepth site.parent) (TypedReplyEntry.atInvocation first visible call) (call.rename p) b.receiver
      rfl sameSpace views entries mid names keys ⟨first,waiting ++ [.ordinary (.invoke site call .typed target)],past⟩
      ⟨second,otherWaiting ++ [.ordinary (.invoke otherSite (call.rename p) .typed otherTarget)],otherPast⟩
      waiting otherWaiting past otherPast admittedJobs (fun _ name => registered.keeps (List.mem_append_left _ (keyKnown name)))
      namesKnown initial (by
        change SourceStep (machineInstruction env policy leftCasts bounds) _
          ⟨leftReached,waiting ++ (entries.map (EmittedReply.job a.site call a.receiver)).reverse,past⟩
        rw [leftJobs,List.reverse_reverse]
        exact dispatch)
      (fun depth => by
        change SourceStep (machineInstruction env policy (rightCasts depth) bounds) _
          ⟨rightReached,otherWaiting ++ ((entries.map (EmittedReply.rename mid)).map
            (EmittedReply.job b.site (call.rename p) b.receiver)).reverse,otherPast⟩
        rw [rightJobs]
        exact otherDispatch (rightCasts depth))
      (by
        change EvalAgenda (machineInstruction env policy leftCasts bounds) leftReached
          (entries.map (EmittedReply.job a.site call a.receiver)) reports last
        rw [leftJobs]
        exact finished)
  refine ⟨q,reached,required,final,registered.trans growth,supported,ran,?_⟩
  intro depth enough
  obtain ⟨replies,ranRight,readout⟩ := replay depth enough
  have sameKeys : keys.map mid = keys.map p :=
    List.map_congr_left (fun name member => registered.agrees name (List.mem_append_left _ (keyKnown member)))
  exact ⟨replies,ranRight,sameKeys ▸ readout⟩

#print axioms paired_typed_equation_replay

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
