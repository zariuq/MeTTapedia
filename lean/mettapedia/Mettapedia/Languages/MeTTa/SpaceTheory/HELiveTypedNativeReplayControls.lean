module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedNativeReplay
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedMixedReplyAgendaControls

/-!
# The paired native theorem runs the actual mixed callback on both sides

The second host also allows a callback route in the current space.
That difference is irrelevant to the named invocation. Both runs
include the callback dispatch, the symbolic check, and the stopped
error return in the actual stack order.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedNativeReplayControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session)
open HELiveRawBodies
open HERawGroundedInvocation (ExecuteBindings PrimitiveReply installExecution reached_source_entry_exact renameEmission)
open HELiveRawPublicReports (RenamedAnswer canonicalWord word word_renames canonical_word_append_presented_after_extension)
open IndexedSpaceQuery (NameExtension)
open MachineReports.UpToRenaming (Fixes)
open RawBindingReconciliation (structural_renaming newlyAssigned)
open RawBindingScopeExit (Class renameFrame)
open Spec.Eval.Entry (Value)
open ScheduledAlternatives (EvalAgenda SourceStep)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (first second execute host env operation call entry entered view views reads machine mixedOffered mixedResponse response native literal returnedError variableName seeded keys_seeded once subject)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedMixedReplyAgendaControls (castItem mixedStart mixedReports mixed_runs error_is_admitted)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (caller earlier otherEarlier earlierRaw authored requestedKeys)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedSubtypeCursorControls (ground external p)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastControls (limits)

protected def otherExecute : ExecuteBindings Bool Unit := fun named before operator args reply after =>
  execute named before operator args reply after ∨ named = false
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedNativeReplayControls (otherExecute)
protected abbrev otherMachine (depth : Nat) := machineInstruction (Parent := Nat) (installExecution host otherExecute) .ready (reads depth) 0
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedNativeReplayControls (otherMachine)

private theorem effects (next : Equiv.Perm String) (names : List String)
    (registered : NameExtension p (seeded ++ (entry.visible ++ call.support)) next names) :
    ∀ operator arguments reply, execute true () operator arguments reply () →
      otherExecute true () operator (arguments.map (Value.rename next)) (reply.rename next) () := by
  have onAuthored : next "authored" = "authored" :=
    (registered.agrees _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))).trans (by cbv)
  have onInput : next variableName = variableName :=
    (registered.agrees _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))).trans (by cbv)
  intro operator arguments reply ran
  obtain ⟨named,head,args,returned⟩ := ran
  refine .inl ⟨named,head,?_,?_⟩
  · simp only [args,List.map_cons,List.map_nil,Value.rename_var,onAuthored]
  · rcases returned with rfl | rfl
    · exact .inl (by simp [PrimitiveReply.rename,response,native,literal,newlyAssigned,renameEmission,renameFrame,Class.rename,onInput])
    · exact .inr (by simp [PrimitiveReply.rename,mixedResponse,returnedError,literal,renameEmission,onInput])

theorem the_named_native_replay_tolerates_a_different_callback_relation :
    Relation.ReflTransGen (SourceStep machine) ⟨first,[.ordinary (.invoke caller call .typed (.named true))],earlier⟩
      ⟨once,[],earlier ++ mixedReports⟩ ∧
    ∃ (required : Nat) (otherLast : Session Unit Nat),
      ∀ depth, required ≤ depth → ∃ replies, Relation.ReflTransGen (SourceStep (otherMachine depth))
        ⟨second,[.ordinary (.invoke caller (call.rename p) .typed (.named true))],otherEarlier⟩
        ⟨otherLast,[],otherEarlier ++ replies⟩ ∧
        canonicalWord .ready authored (requestedKeys.map p) (otherEarlier ++ replies) =
          canonicalWord .ready authored requestedKeys (earlier ++ mixedReports) := by
  have served : env.groundedAt entered.state entered.lookup call 0 .materialized .emitted (.occurrences mixedOffered) () :=
    (reached_source_entry_exact host execute entered.state entered.lookup call 0 .materialized .emitted (.occurrences mixedOffered) ()).mpr
      ⟨rfl,rfl,rfl,.active,operation,[.var "authored"],mixedResponse,by cbv,rfl,⟨rfl,rfl,rfl,.inr rfl⟩,by cbv⟩
  have admitted : ∀ one ∈ mixedOffered, startsFunction (HERawGroundedInvocation.readValue .materialized one.2 one.1) = false ∧
      (TypedReplyEntry.atInvocation first entry.visible call).symbolicReentry env .ready entered.site (.inl one) := by
    intro one member
    simp only [mixedOffered,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact ⟨by cbv,error_is_admitted⟩
    · exact ⟨by cbv,entry.symbolicReentry_of_symbol env .ready entered.site castItem (subject := subject) (by cbv)⟩
  have finished : EvalAgenda machine mixedStart (nativePendingWord entered.site entered.receiver call mixedOffered).reverse
      mixedReports once := mixed_runs
  obtain ⟨q,reached,required,final,growth,_,left,replay⟩ :=
    paired_typed_native_replay host execute otherExecute .ready 0 view ⟨"type-match"⟩ external "result-type" "result-type"
      ground 6 limits caller caller (.named true) (.named true) first second () () call mixedOffered p seeded entry.visible requestedKeys
      [] [] earlier otherEarlier (by simp [call,Value.erase,Spec.Eval.IsErrorRel]) rfl (by cbv) rfl rfl
      (fun _ known => known) (fun _ known => known) rfl (fun _ absent => by cases absent) keys_seeded views
      (fun next _ _ => structural_renaming next) effects served admitted finished
  refine ⟨left,required,final,?_⟩
  intro depth enough
  obtain ⟨replies,right,readout⟩ := replay depth enough
  refine ⟨replies,right,?_⟩
  have fixed : Fixes (↑authored.toFinset : Set String) p := by
    intro name member
    have same : name = "authored" := by simpa [authored] using member
    subst name
    cbv
  have authoredKnown : authored ⊆ seeded ++ (entry.visible ++ call.support) :=
    fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left ["old"] h))
  have observed :
      HECanonicalReports.traceNames ((word .ready requestedKeys earlier).map fun report => [report]) ⊆
        seeded ++ (entry.visible ++ call.support) := by
    rw [show HECanonicalReports.traceNames ((word .ready requestedKeys earlier).map fun report => [report]) =
      ["old","old","old"] from by cbv]
    intro name member
    have same : name = "old" := by simpa using member
    exact List.mem_append_left _ (keys_seeded (same ▸ (List.mem_cons_self (a := "old"))))
  have previous : List.Forall₂ (RenamedAnswer p) earlier otherEarlier :=
    .cons (.raw ⟨rfl,RawBindingScopeExit.graph_reads_renamed p earlierRaw.2⟩) .nil
  exact canonical_word_append_presented_after_extension .ready authored requestedKeys growth fixed authoredKnown observed
    (word_renames .ready p requestedKeys previous) readout

theorem the_two_callback_relations_really_differ :
    otherExecute false () operation [] mixedResponse () ∧ ¬ execute false () operation [] mixedResponse () :=
  ⟨.inr rfl,fun execution => nomatch execution.1⟩

#print axioms the_named_native_replay_tolerates_a_different_callback_relation
#print axioms the_two_callback_relations_really_differ

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedNativeReplayControls
