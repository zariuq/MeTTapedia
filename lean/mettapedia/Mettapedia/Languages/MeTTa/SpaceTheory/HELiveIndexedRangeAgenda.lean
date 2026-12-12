module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveSupportedAgendaReplay
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeInstalledScope

/-!
# An agenda of reached indexed symbolic range checks

Each job is the existing range entry, with its saved return demand
and raw frame. The named spaces remain fixed during these reads.
Only the supplies grow, while the actual agenda appends all of the
reached public reports in order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session Site)
open HERawTypedPreparation (CastReads)
open HERawRangeContinuation (Args ReturnAction names_map_agrees)
open HELiveRawPublicReports (RawWordSupported word supported_raw_agenda_replay)
open HECanonicalReports (renameReport)
open RawBindingReconciliation (termSupport term_rename_agrees frameSupport frame_rename_agrees)
open RawBindingScopeExit (Frame renameFrame)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open IndexedSpaceQuery (NameExtension OutputCoordinates)
open ScheduledAlternatives (EvalWork EvalAgenda)

private theorem range_args_agree (args : Args) (p q : Equiv.Perm String) (same : ∀ name ∈ args.scope, p name = q name) :
    args.rename p = args.rename q := by
  have used (value : Value) (present : value ∈ [args.invocation,args.received,args.range]) :
      value.rename p = value.rename q := by
    apply term_rename_agrees value (live := args.scope) _ same
    intro name member
    have erased : value.erase ∈ [args.invocation.erase,args.received.erase,args.range.erase] :=
      List.mem_map.mpr ⟨value,present,rfl⟩
    unfold Args.scope
    rw [atomListVariables_eq_flatMap]
    exact List.mem_flatMap.mpr ⟨value.erase,erased,member⟩
  simp only [Args.rename,used args.invocation List.mem_cons_self,
    used args.received (List.mem_cons_of_mem _ List.mem_cons_self),
    used args.range (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))]

structure RangeCastEntry where
  range : PendingRange
  demand : ReturnDemand
  frame : Frame

def RangeCastEntry.names (entry : RangeCastEntry) : List String :=
  entry.range.args.scope ++ (entry.range.scope ++ (entry.range.readback.flatMap ReturnAction.names ++
    (entry.demand.names ++ frameSupport entry.frame)))

def RangeCastEntry.rename (p : Equiv.Perm String) (entry : RangeCastEntry) : RangeCastEntry :=
  ⟨entry.range.rename p,entry.demand.rename p,renameFrame p entry.frame⟩

theorem RangeCastEntry.rename_agrees (entry : RangeCastEntry) (p q : Equiv.Perm String) (live : List String)
    (known : entry.names ⊆ live) (same : ∀ name ∈ live, p name = q name) : entry.rename p = entry.rename q := by
  have fields : ∀ name ∈ entry.names, p name = q name := fun name member => same name (known member)
  have args := range_args_agree entry.range.args p q (fun name member => fields name (List.mem_append_left _ member))
  have scope : entry.range.scope.map p = entry.range.scope.map q :=
    names_map_agrees (fun _ member => known (List.mem_append_right _ (List.mem_append_left _ member))) same
  have readback : entry.range.readback.map (ReturnAction.rename p) = entry.range.readback.map (ReturnAction.rename q) := by
    apply List.map_congr_left
    intro action listed
    apply action.rename_agrees (live := live) _ same
    intro name member
    apply known
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨action,listed,member⟩)))
  have demand := entry.demand.rename_agrees (fun _ member => known (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _ member))))) same
  have frame := frame_rename_agrees entry.frame (fun _ member => known (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ member))))) same
  simp only [RangeCastEntry.rename,PendingRange.rename,args,scope,readback,demand,frame]

def RangeCastEntry.IsSymbolCast (policy : Policy) (entry : RangeCastEntry) : Prop :=
  ∃ subject, entry.range.args.received.erase = .symbol subject ∧
    HERawInvocationSyntax.mettaEntryAction policy.reentry entry.range.args.received.status
      entry.range.args.received.erase entry.range.args.range.erase = .cast

abbrev SymbolCastEntry (policy : Policy) := {entry : RangeCastEntry // entry.IsSymbolCast policy}

def symbolCastCoordinates (policy : Policy) : OutputCoordinates (SymbolCastEntry policy) where
  support entry := entry.1.names
  rename p entry := ⟨entry.1.rename p, by
    obtain ⟨subject,symbolic,cast⟩ := entry.2
    refine ⟨subject,?_,(entry.1.range.enter_action_renamed p policy.reentry).trans cast⟩
    simp [RangeCastEntry.rename,PendingRange.rename,Args.rename,Value.rename_erase,symbolic]⟩
  agrees p q live entry known same := Subtype.ext (entry.1.rename_agrees p q live known same)

def symbolCastJob {Context Parent : Type} {policy : Policy} (site : Site Context Parent) (entry : SymbolCastEntry policy) :
    ExpressionCollection.Job (Work Context Parent) Atom Answer :=
  .ordinary (entry.1.range.enter site entry.1.demand entry.1.frame)

structure RangeCastWorlds {Context Parent World : Type} (left right : Site Context Parent) (leftWorld rightWorld : World)
    (p : Equiv.Perm String) (live : List String) (first second : Session World Parent) : Prop where
  leftAmbient : first.ambient = leftWorld
  rightAmbient : second.ambient = rightWorld
  caller : right.visible second = (left.visible first).map (List.map p)
  callerKnown : (left.visible first).toList.flatten ⊆ live
  leftNames : live ⊆ first.names.used
  rightNames : live.map p ⊆ second.names.used

variable {Context Parent World : Type} [DecidableEq Parent]

theorem indexed_symbol_range_agenda_related {env : Environment Context World} {policy : Policy} {bounds : Nat}
    (view : Context → World → HEImportedRawTypes.Snapshot) (object : RawReducedTypes.UndefinedObject)
    (external : RetainedTypePayloads.ExternalView) (base otherBase : String) (ground : AtomComparison.GroundEquality)
    (probes : Nat) (limits : HEPullRawCast.Limits) (left right : Site Context Parent) (leftWorld rightWorld : World)
    (views : HEImportedRawTypes.RelatedViews (view left.typeContext leftWorld) (view right.typeContext rightWorld))
    (entries : List (SymbolCastEntry policy)) (p : Equiv.Perm String) (live keys : List String)
    {first second last : Session World Parent} {reports : List Answer}
    (keyKnown : keys ⊆ live) (waiting : entries.flatMap (fun entry => entry.1.names) ⊆ live)
    (initial : RangeCastWorlds left right leftWorld rightWorld p live first second) :
    let leftCasts := fun context => CastReads.indexedAt (view context) leftWorld object external base ground probes limits
    let rightCasts := fun depth context => CastReads.indexedAt (view context) rightWorld object external otherBase ground probes
      ⟨limits.orderedDepth,depth⟩
    EvalAgenda (machineInstruction env policy leftCasts bounds) first (entries.map (symbolCastJob left)) reports last →
    ∃ (q : Equiv.Perm String) (reached : List String) (required : Nat) (otherLast : Session World Parent),
      NameExtension p live q reached ∧ RangeCastWorlds left right leftWorld rightWorld q reached last otherLast ∧
      RawWordSupported reached reports ∧
      ∀ depth, required ≤ depth → ∃ replies, EvalAgenda (machineInstruction env policy (rightCasts depth) bounds) second
        ((entries.map ((symbolCastCoordinates policy).rename p)).map (symbolCastJob right)) replies otherLast ∧
        word policy (keys.map p) replies = (word policy keys reports).map (HECanonicalReports.renameReport q) := by
  dsimp only
  intro ran
  refine supported_raw_agenda_replay policy keys (symbolCastCoordinates policy) (symbolCastJob left) (symbolCastJob right)
    (RangeCastWorlds left right leftWorld rightWorld) _ _ entries ?_ p live keyKnown waiting initial ran
  intro start names a b reached item reports _ state entryKnown completed
  obtain ⟨subject,symbolic,cast⟩ := item.2
  have available : HEImportedRawTypes.RelatedViews (view left.typeContext a.ambient) (view right.typeContext b.ambient) := by
    simpa only [state.leftAmbient,state.rightAmbient] using views
  have saved : item.1.range.returnNames (left.visible a) ⊆ names ++ item.1.range.scope := by
    intro name member
    rcases List.mem_append.mp member with localScope | later
    · exact List.mem_append_right _ localScope
    · rcases List.mem_append.mp later with readback | caller
      · exact List.mem_append_left _ (entryKnown (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ readback))))
      · exact List.mem_append_left _ (state.callerKnown caller)
  have entered : EvalWork (machineInstruction env policy
      (fun context => CastReads.indexedAt (view context) a.ambient object external base ground probes limits) bounds)
      a (symbolCastJob left item) reports reached := by
    simpa only [state.leftAmbient] using completed
  obtain ⟨next,protectedNames,required,issued,otherIssued,extension,leftUsed,rightUsed,same,outputs,replay⟩ :=
    completed_indexed_symbol_range_reports_related (otherEnv := env) (first := a) (second := b) (range := item.1.range)
      (demand := item.1.demand) (frame := item.1.frame) view object external base otherBase ground probes limits start names subject
      available symbolic cast state.caller saved state.leftNames state.rightNames entered
  have grew := (NameExtension.expose start names item.1.range.scope).trans extension
  refine ⟨next,protectedNames,required,{b with names := otherIssued},grew,?_,outputs,?_⟩
  · rw [same]
    exact ⟨state.leftAmbient,state.rightAmbient,state.caller.trans
      (visible_word_renaming_agrees (left.visible a) state.callerKnown (fun name member => (grew.agrees name member).symm)),
      (fun _ member => grew.keeps (state.callerKnown member)),leftUsed,rightUsed⟩
  · intro depth enough
    obtain ⟨replies,run,aligned⟩ := replay depth enough
    exact ⟨replies,by simpa only [state.rightAmbient,symbolCastJob,symbolCastCoordinates,RangeCastEntry.rename] using run,
      aligned⟩

#print axioms RangeCastEntry.rename_agrees
#print axioms indexed_symbol_range_agenda_related

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
