import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedDispatchReplay

/-!
# A completed empty equation read returns without a new check

An issued `NotReducible` reaches the same installed receiver. The
receiver restores the invocation as the value for its saved readback;
its projections can still read and release bindings. Neither a type
check nor another call is needed, and the name supply is unchanged.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session Site)
open HERawEquationEntry (Call)
open HERawInvocationSyntax (Target refusesQuery)
open HERawSpaceQuery (Dispatch)
open HERawTypedPreparation (CastReads)
open HERawRangeContinuation (Resumption resumeResumption reached_readback_exact)
open HELiveRawPublicReports (RawWordSupported word word_renames)
open IndexedSpaceQuery (NameExtension ProfileRenamingOn)
open OrderedSpaceReads (ReaderRenamingOn)
open RawBindingReconciliation (termSupport frameSupport)
open RawBindingScopeExit (Frame Schedule renameFrame)
open Spec.Eval (IsErrorRel NonGroundedCallRel)
open Spec.Eval.Completed (Policy)
open Spec.Eval.Entry (Value)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open ScheduledAlternatives (EvalWork SourceStep)
open TypeReadSupply (Supply)
open private projected_symbol decode_installed_symbol from Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedReceiverSymbolRange
open private opened_function_flag from Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatch

variable {Context Parent World : Type} [DecidableEq Parent]

/-- Read the actual completed return. A sentinel at this installed
receiver has only the stopped readback continuation, not a check. -/
theorem completed_installed_sentinel_endpoint {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent}
    {first last : Session World Parent} {frame : Frame} {reports : List Answer} (entry : TypedReplyEntry) :
    let payload := env.services.contextPayload site.typeContext
    let saved := prepareTypedRange payload env.rangeReturnToken entry.supply entry.visible entry.call
    let cursor := saved.cursor entry.call payload entry.address
    let demand := ReturnDemand.ofCall entry.call entry.call.range
    EvalWork (machineInstruction env policy casts bounds) first
      (.ordinary (receiveProduced site demand (.ofAtom Atom.notReducible) frame (entry.receiver payload env.rangeReturnToken)))
      reports last →
    last = first ∧ reports.length = 1 ∧
      ¬ ReenteredRange env policy casts bounds site demand cursor saved.saved entry.address (.ofAtom Atom.notReducible) frame
        first last reports := by
  dsimp only
  intro ran
  let payload := env.services.contextPayload site.typeContext
  let saved := prepareTypedRange payload env.rangeReturnToken entry.supply entry.visible entry.call
  let cursor := saved.cursor entry.call payload entry.address
  let demand := ReturnDemand.ofCall entry.call entry.call.range
  let decoded : Resumption := ⟨symbolicReturnArgs entry.call payload "NotReducible",saved.allocation.names.returned,env.rangeReturnToken⟩
  have symbol : Value.ofAtom Atom.notReducible = .symbol "NotReducible" := by simp only [Atom.notReducible,Value.ofAtom]
  have sentinel : resumeResumption saved.saved (.ofAtom Atom.notReducible) = some decoded := by
    rw [symbol]
    exact decode_installed_symbol entry.call payload env.rangeReturnToken entry.supply entry.visible "NotReducible"
  have projection {schedule : Schedule} {projected : Value} {kept : Frame}
      (exited : cursor.Exits first.sharedScopes frame schedule (.ofAtom Atom.notReducible) projected kept) :
      projected = .ofAtom Atom.notReducible := by
    rw [symbol] at exited ⊢
    exact projected_symbol exited
  have stops : decoded.args.shortcut = some entry.call.reduced := by
    simp [decoded,symbolicReturnArgs,HERawRangeContinuation.Args.shortcut,Value.erase,Atom.notReducible]
  have notEntered : ¬ ReenteredRange env policy casts bounds site demand cursor saved.saved entry.address
      (.ofAtom Atom.notReducible) frame first last reports := by
    rintro ⟨schedule,projected,kept,range,ready,exited,resume,_,_,_⟩
    have same := projection exited
    subst projected
    obtain ⟨seen,here,available,read,named,checked,shape⟩ := checked_resume_exact.mp resume
    have fixed := Option.some.inj (read.symm.trans sentinel)
    rw [fixed,stops] at checked
    cases checked
  obtain ⟨schedule,projected,kept,next,ready,exited,resume,continued⟩ :=
    (completed_range_arrival_iff (cursor := cursor) (saved := saved.saved) (address := entry.address) rfl rfl).mp ran
  have same := projection exited
  subst projected
  obtain ⟨seen,layout,opened,named,prepared⟩ := resume_range_exact.mp resume
  obtain ⟨here,available,read,_⟩ := reached_readback_exact.mp opened
  have fixed := Option.some.inj (read.symm.trans sentinel)
  rw [fixed,prepare_stopped_range stops] at prepared
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj prepared
  obtain ⟨_,_,_,_,_,_,_,_,lastEq,reportsEq⟩ :=
    (completed_range_publication_iff (source := (entry.call.reduced,kept))).mp continued
  exact ⟨lastEq,by simp [reportsEq],notEntered⟩

#print axioms completed_installed_sentinel_endpoint

theorem paired_typed_empty_equation_replay (env : Environment Context World) (policy : Policy)
    (casts : Context → CastReads World) (bounds : Nat) (site otherSite : Site Context Parent)
    (target otherTarget : Target Context) (first second : Session World Parent) (call : Call) (issued : Supply)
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
    (profiles : ProfileRenamingOn p live (env.bindingProfile first (target.read site.typeContext))
      (env.bindingProfile second (otherTarget.read otherSite.typeContext)))
    (readers : ReaderRenamingOn p live (env.bindingProfile first (target.read site.typeContext))
      (env.bindingProfile second (otherTarget.read otherSite.typeContext)) bounds
      (env.equations first.ambient (target.read site.typeContext)) (env.equations second.ambient (otherTarget.read otherSite.typeContext)))
    {last : Session World Parent} {reports : List Answer} :
    let a := enterTypedEvalc env site (target.read site.typeContext) first visible call
    let b := enterTypedEvalc env otherSite (otherTarget.read otherSite.typeContext) second (visible.map p) (call.rename p)
    let leftMachine := machineInstruction env policy casts bounds
    env.readEquation a.state a.lookup bounds call = some (.unchanged (call.reduced,call.frame),issued) →
    EvalWork leftMachine {a.state with names := issued}
      (.ordinary (receiveProduced a.site (ReturnDemand.ofCall call call.range) (.ofAtom Atom.notReducible) call.frame a.receiver))
      reports last →
    ∃ (q : Equiv.Perm String) (reached : List String) (otherIssued : Supply) (replies : List Answer),
      NameExtension p (live ++ (visible ++ call.support)) q reached ∧ RawWordSupported reached reports ∧
      last = {a.state with names := issued} ∧ reports.length = 1 ∧
      Relation.ReflTransGen (SourceStep leftMachine)
        ⟨first,waiting ++ [.ordinary (.invoke site call .typed target)],past⟩ ⟨last,waiting,past ++ reports⟩ ∧
      (∀ otherCasts, Relation.ReflTransGen (SourceStep (machineInstruction env policy otherCasts bounds))
        ⟨second,otherWaiting ++ [.ordinary (.invoke otherSite (call.rename p) .typed otherTarget)],otherPast⟩
        ⟨{b.state with names := otherIssued},otherWaiting,otherPast ++ replies⟩) ∧
      word policy (keys.map p) replies = (word policy keys reports).map (HECanonicalReports.renameReport q) := by
  dsimp only
  intro read finished
  let context := target.read site.typeContext
  let otherContext := otherTarget.read otherSite.typeContext
  let a := enterTypedEvalc env site context first visible call
  let b := enterTypedEvalc env otherSite otherContext second (visible.map p) (call.rename p)
  let leftReached := {a.state with names := issued}
  let entry := TypedReplyEntry.atInvocation first visible call
  let decision : Dispatch := .unchanged (call.reduced,call.frame)
  have plain : hasOfferedFunction (opened a.site call a.receiver decision) = false :=
    opened_function_flag a.site call a.receiver decision rfl
  obtain ⟨mid,names,otherIssued,registered,receiver,scopes,entryNames,scopeNames,decisionNames,leftUsed,rightUsed,dispatch,otherDispatch⟩ :=
    paired_typed_equation_dispatch env policy casts bounds site otherSite target otherTarget first second call p live visible
      decision issued waiting otherWaiting past otherPast clean ordinary queries enabled beforeScope otherScope sameSpace leftNames
      rightNames oldScopes known profiles readers read plain
  let rightReached := {b.state with names := otherIssued}
  have initial := typed_reached_world_pair env site otherSite context otherContext first second call p mid live visible names
    first.ambient second.ambient issued otherIssued beforeScope otherScope parentDepth registered receiver scopes entryNames
    scopeNames leftUsed rightUsed
  obtain ⟨same,count,notEntered⟩ := completed_installed_sentinel_endpoint entry finished
  have closed : termSupport (Value.ofAtom Atom.notReducible) ⊆ names := by
    simp [termSupport,Value.erase_ofAtom,Atom.notReducible,atomVariables]
  have frames : frameSupport call.frame ⊆ names := fun _ h => decisionNames (List.mem_append_right _ h)
  have split := completed_installed_receiver_return_split (env := env) (otherEnv := env) (otherBounds := bounds)
    (left := a.site) (right := b.site) (entry := entry) (casts := casts) (value := .ofAtom Atom.notReducible) (frame := call.frame)
    (first := leftReached) (second := rightReached) (firstEnd := last) (reports := reports)
    (leftDemand := ReturnDemand.ofCall call call.range) (rightDemand := ReturnDemand.ofCall (call.rename p) (call.rename p).range)
    mid names rfl sameSpace initial closed frames finished
  rcases split with ⟨q,reached,otherLast,growth,supported,_,_,replies,replay,aligned⟩ | reentered
  · have sentinelFixed : (Value.ofAtom Atom.notReducible).rename mid = .ofAtom Atom.notReducible := by
      simp only [Value.rename_ofAtom,Atom.notReducible,renameTypeVars]
    have finalOnRight : ∀ otherCasts, EvalWork (machineInstruction env policy otherCasts bounds) rightReached
        (.ordinary (receiveProduced b.site (ReturnDemand.ofCall (call.rename p) (call.rename p).range)
          (.ofAtom Atom.notReducible) (renameFrame mid call.frame) b.receiver)) replies otherLast := by
      intro otherCasts
      have ran := replay otherCasts
      rw [sentinelFixed] at ran
      exact ran
    have otherSame := (completed_installed_sentinel_endpoint (TypedReplyEntry.atInvocation second (visible.map p) (call.rename p))
      (finalOnRight casts)).1
    have finalGrowth := registered.trans growth
    have keyImages : keys.map q = keys.map p :=
      List.map_congr_left (fun name member => finalGrowth.agrees name (List.mem_append_left _ (keyKnown member)))
    refine ⟨q,reached,otherIssued,replies,finalGrowth,supported,same,count,?_,?_,keyImages ▸ word_renames policy q keys aligned⟩
    · exact (Relation.ReflTransGen.single dispatch).trans (finished.to_source_run waiting past)
    · intro otherCasts
      change Relation.ReflTransGen (SourceStep (machineInstruction env policy otherCasts bounds)) _
        ⟨rightReached,otherWaiting,otherPast ++ replies⟩
      rw [← otherSame]
      exact (Relation.ReflTransGen.single (otherDispatch otherCasts)).trans ((finalOnRight otherCasts).to_source_run otherWaiting otherPast)
  · exact (notEntered reentered).elim

#print axioms paired_typed_empty_equation_replay

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
