module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedMixedReplyAgenda
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReportExtension
-- `cbv` renders the decimal names in the report word, which needs the body of `Nat.repr`
import all Init.Data.Repr

/-!
# A genuine typed reply word mixes a cast and a stopped result

The callback queues a held error containing a live variable and a
symbol. The symbol runs first and reaches the annotation cast. The
other reply then returns its marked error through the same receiver.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 1800

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedMixedReplyAgendaControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session)
open HELiveRawBodies
open HELiveRawPublicReports (RawWordSupported RenamedAnswer canonicalWord word word_renames canonical_word_append_presented_after_extension)
open HERawGroundedInvocation (reached_source_entry_exact renameOccurrence)
open HERawRangeContinuation (Resumption ReturnAction reached_readback_exact)
open IndexedSpaceQuery (NameExtension)
open MachineReports.UpToRenaming (Fixes)
open Spec.Eval.Entry (Value)
open ScheduledAlternatives (EvalWork EvalAgenda SourceStep)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (first second reached env execute host operation call entered moved entry demand cursor range reads view views machine scheduled space literal lastOffered subject completed_literal once reports mixedOffered mixedResponse returnedError errorOccurrence variableName afterPacket pairedPacket paired_after_packet seeded carried held keys_seeded carried_into_held seeded_into_carried)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (caller earlier otherEarlier earlierRaw authored requestedKeys diagnosticType empty_exit)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedSubtypeCursorControls (ground external p)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastControls (limits)

protected abbrev State := Session Unit Nat
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedMixedReplyAgendaControls (State)
protected def castItem : EmittedReply := .inl literal
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedMixedReplyAgendaControls (castItem)
protected def errorItem : EmittedReply := .inl errorOccurrence
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedMixedReplyAgendaControls (errorItem)
protected def jobs := [castItem,errorItem]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedMixedReplyAgendaControls (jobs)
protected def mixedStart := afterPacket mixedOffered
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedMixedReplyAgendaControls (mixedStart)
protected def errorReport : Answer := .raw (returnedError,[])
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedMixedReplyAgendaControls (errorReport)
protected def mixedReports := reports reached ++ [errorReport]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedMixedReplyAgendaControls (mixedReports)
private def stop : Resumption :=
  ⟨⟨call.reduced,returnedError,.ofAtom call.range,space⟩,range.allocation.names.returned,env.rangeReturnToken⟩
private def stopWord (scope : List String) := (stop.layout range.saved.scope scope).shortcutWord

private theorem mixed_source_issued : SourceStep machine
    ⟨first,[.ordinary (.invoke caller call .typed (.named true))],earlier⟩
    ⟨mixedStart,nativePendingWord entered.site entered.receiver call mixedOffered,earlier⟩ := by
  have served : env.groundedAt entered.state entered.lookup call 0 .materialized .emitted (.occurrences mixedOffered) () :=
    (reached_source_entry_exact host execute entered.state entered.lookup call 0 .materialized .emitted (.occurrences mixedOffered) ()).mpr
      ⟨rfl,rfl,rfl,.active,operation,[.var "authored"],mixedResponse,by cbv,rfl,⟨rfl,rfl,rfl,.inr rfl⟩,by cbv⟩
  exact generated_plain_grounded_word_step env .ready (reads limits.sourceDepth) 0 caller (.named true) first entry.visible
    call .materialized mixedOffered () [] earlier (by simp [call,Value.erase,Spec.Eval.IsErrorRel]) rfl served (by cbv)

private theorem error_resume (state : State) (scope : List String)
    (available : state.sharedScopes[entry.address]? = some scope) :
    resumeRange env entered.site demand range.saved entry.address returnedError [] state =
      some (.rangeReadback entered.site (stopWord scope) returnedError [],state) := by
  apply resume_range_exact.mpr
  exact ⟨stop,_,reached_readback_exact.mpr ⟨scope,available,by cbv,rfl⟩,rfl,prepare_stopped_range (by cbv)⟩

protected theorem error_is_admitted : entry.symbolicReentry env .ready entered.site errorItem := by
  dsimp only [TypedReplyEntry.symbolicReentry]
  intro world ready schedule projected kept pendingShape exited arrived _ _
  have materialized : errorItem.value = returnedError := by cbv
  rw [materialized] at exited
  change cursor.Exits world.sharedScopes [] schedule returnedError projected kept at exited
  have scope : cursor.returnScope world.sharedScopes = world.sharedScopes[entry.address]? :=
    HERawFunctionFrames.range_arrival_scope (saved := range.saved) rfl rfl _
  unfold HERawFunctionFrames.Cursor.Exits at exited
  have nonRoot : cursor.atRoot = false := rfl
  simp only [nonRoot,Bool.false_eq_true,ite_false,scope] at exited
  cases atScope : world.sharedScopes[entry.address]? with
  | none => rw [atScope] at exited; exact exited.elim
  | some there =>
    rw [atScope] at exited
    obtain ⟨rfl,rfl⟩ := ((RawBindingScopeExit.exits_retaining_all_iff (fun _ absent => by cases absent)).mp exited).2
    change resumeRange env entered.site demand range.saved entry.address returnedError [] world =
      some (.rangeCheck entered.site demand pendingShape [],ready) at arrived
    rw [error_resume world there atScope] at arrived
    have impossible := (Prod.mk.inj (Option.some.inj arrived)).1
    cases impossible
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedMixedReplyAgendaControls (error_is_admitted)

private theorem mixed_cast : EvalWork machine mixedStart (castItem.job entered.site call entered.receiver)
    (reports reached) once := by
  rw [show mixedStart = reached from by cbv]
  exact completed_literal

private theorem error_finishes : EvalWork machine once (errorItem.job entered.site call entered.receiver) [errorReport] once := by
  apply (EmittedReply.plain_job_iff (item := errorItem) (by cbv)).mpr
  have materialized : errorItem.value = returnedError := by cbv
  rw [materialized]
  apply (completed_range_arrival_iff (cursor := cursor) (saved := range.saved) (address := entry.address) rfl rfl).mpr
  refine ⟨⟨[],[]⟩,returnedError,[],_,once,empty_exit _ _,error_resume once range.saved.scope rfl,?_⟩
  exact completed_range_publication_iff.mpr ⟨(returnedError,[]),["old"],⟨[],[]⟩,returnedError,[],
    HERawRangeContinuation.readback_of_fixed_word (by cbv),rfl,empty_exit _ _,rfl,rfl⟩

protected theorem mixed_runs : EvalAgenda machine mixedStart (jobs.map (EmittedReply.job entered.site call entered.receiver))
    mixedReports once := by
  have later : EvalAgenda machine once [errorItem.job entered.site call entered.receiver] [errorReport] once := by
    simpa only [List.append_nil] using EvalAgenda.cons error_finishes (.empty once)
  exact .cons mixed_cast later
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedMixedReplyAgendaControls (mixed_runs)

theorem the_issued_symbolic_check_and_held_error_complete_in_stack_order :
    Relation.ReflTransGen (SourceStep machine) ⟨first,[.ordinary (.invoke caller call .typed (.named true))],earlier⟩
      ⟨once,[],earlier ++ mixedReports⟩ ∧
    mixedReports.map diagnosticType = [some "Root",none] ∧ mixedReports.getLast? = some errorReport := by
  have completed := mixed_runs.to_source_run [] earlier
  have pending : (jobs.map (EmittedReply.job entered.site call entered.receiver)).reverse =
      nativePendingWord entered.site entered.receiver call mixedOffered := rfl
  rw [pending] at completed
  exact ⟨(Relation.ReflTransGen.single mixed_source_issued).trans completed,by cbv,by cbv⟩

theorem one_replay_preserves_the_mixed_report_word_and_its_waiting_name :
    ∃ (queuedMap finalMap : Equiv.Perm String) (kept : List String) (required : Nat) (otherLast : State),
      NameExtension p carried queuedMap held ∧ NameExtension p seeded finalMap kept ∧ RawWordSupported kept mixedReports ∧
      finalMap variableName = p variableName ∧
      ∀ depth, required ≤ depth → ∃ replies, EvalAgenda (scheduled depth) (pairedPacket mixedOffered queuedMap)
        (nativePendingWord moved.site moved.receiver (call.rename p) (mixedOffered.map (renameOccurrence queuedMap))).reverse
        replies otherLast ∧
        word .ready (requestedKeys.map p) replies = (word .ready requestedKeys mixedReports).map (HECanonicalReports.renameReport finalMap) := by
  obtain ⟨mid,registered,initial⟩ := paired_after_packet mixedOffered
  have admitted : ∀ item ∈ jobs, startsFunction item.value = false ∧ entry.symbolicReentry env .ready entered.site item := by
    intro item member
    simp only [jobs,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact ⟨by cbv,entry.symbolicReentry_of_symbol env .ready entered.site castItem (subject := subject) (by cbv)⟩
    · exact ⟨by cbv,error_is_admitted⟩
  have waiting : jobs.flatMap EmittedReply.support ⊆ held := by
    have actual : jobs.flatMap EmittedReply.support = [variableName] := by cbv
    rw [actual]
    intro name member
    obtain rfl := List.mem_singleton.mp member
    exact carried_into_held (seeded_into_carried (List.mem_append_right _ List.mem_cons_self))
  obtain ⟨q,names,required,final,growth,_,supported,replay⟩ :=
    mixed_emitted_agenda_related (env := env) (otherEnv := env) (policy := .ready) (bounds := 0) view ⟨"type-match"⟩ external
      "result-type" "result-type" ground 6 limits entered.site moved.site () () (some 4) entry (call.rename p) moved.receiver
      rfl rfl views jobs mid held requestedKeys admitted (fun _ h => carried_into_held (seeded_into_carried (keys_seeded h)))
      waiting initial mixed_runs
  have coherent := ((NameExtension.expose p seeded _).trans registered).trans growth
  refine ⟨mid,q,names,required,final,registered,coherent,supported,coherent.agrees _ (List.mem_append_right _ List.mem_cons_self),?_⟩
  intro depth enough
  obtain ⟨replies,ran,readout⟩ := replay depth enough
  have keysStable : requestedKeys.map mid = requestedKeys.map p :=
    List.map_congr_left (fun name h => registered.agrees name (seeded_into_carried (keys_seeded h)))
  exact ⟨replies,ran,keysStable ▸ readout⟩

private theorem mixed_source_issued_on_right (depth : Nat) (queuedMap : Equiv.Perm String)
    (registered : NameExtension p carried queuedMap held) :
    SourceStep (scheduled depth) ⟨second,[.ordinary (.invoke caller (call.rename p) .typed (.named true))],otherEarlier⟩
      ⟨pairedPacket mixedOffered queuedMap,
        nativePendingWord moved.site moved.receiver (call.rename p) (mixedOffered.map (renameOccurrence queuedMap)),otherEarlier⟩ := by
  have fixedName : queuedMap variableName = variableName :=
    (registered.agrees _ (seeded_into_carried (List.mem_append_right _ List.mem_cons_self))).trans (by cbv)
  have packet : mixedOffered.map (renameOccurrence queuedMap) = mixedOffered := by
    simp only [mixedOffered,List.map_cons,List.map_nil,renameOccurrence,errorOccurrence,literal,returnedError,
      Value.rename_expression,Value.rename_symbol,Value.rename_var,fixedName,RawBindingScopeExit.renameFrame]
  have served : env.groundedAt moved.state moved.lookup (call.rename p) 0 .materialized .emitted (.occurrences mixedOffered) () :=
    (reached_source_entry_exact host execute moved.state moved.lookup (call.rename p) 0 .materialized .emitted
      (.occurrences mixedOffered) ()).mpr
      ⟨rfl,rfl,rfl,.active,operation,[.var "authored"],mixedResponse,by cbv,rfl,⟨rfl,rfl,rfl,.inr rfl⟩,by cbv⟩
  simp only [pairedPacket,packet]
  exact generated_plain_grounded_word_step env .ready (reads depth) 0 caller (.named true) second (entry.visible.map p)
    (call.rename p) .materialized mixedOffered () [] otherEarlier
    (by simp [call,HERawEquationEntry.Call.rename,Value.rename_expression,Value.erase,Spec.Eval.IsErrorRel])
    (by cbv) served (by cbv)

theorem the_earlier_report_and_mixed_replies_keep_one_canonical_name_book :
    ∃ (required : Nat) (otherLast : State),
      ∀ depth, required ≤ depth → ∃ replies,
        Relation.ReflTransGen (SourceStep (scheduled depth))
          ⟨second,[.ordinary (.invoke caller (call.rename p) .typed (.named true))],otherEarlier⟩
          ⟨otherLast,[],otherEarlier ++ replies⟩ ∧
        canonicalWord .ready authored (requestedKeys.map p) (otherEarlier ++ replies) =
          canonicalWord .ready authored requestedKeys (earlier ++ mixedReports) := by
  obtain ⟨mid,q,names,required,final,registered,growth,_,_,replay⟩ := one_replay_preserves_the_mixed_report_word_and_its_waiting_name
  refine ⟨required,final,?_⟩
  intro depth enough
  obtain ⟨replies,ran,readout⟩ := replay depth enough
  refine ⟨replies,?_,?_⟩
  · refine (Relation.ReflTransGen.single (mixed_source_issued_on_right depth mid registered)).trans ?_
    simpa only [List.reverse_reverse,List.nil_append] using ran.to_source_run [] otherEarlier
  have fixed : Fixes (↑authored.toFinset : Set String) p := by
    intro name member
    have same : name = "authored" := by simpa [authored] using member
    subst name
    cbv
  have kept : authored ⊆ seeded := fun _ h => List.mem_append_left _ (List.mem_append_left ["old"] h)
  have observed : HECanonicalReports.traceNames ((word .ready requestedKeys earlier).map fun report => [report]) ⊆ seeded := by
    rw [show HECanonicalReports.traceNames ((word .ready requestedKeys earlier).map fun report => [report]) =
      ["old","old","old"] from by cbv]
    intro name member
    have same : name = "old" := by simpa using member
    exact keys_seeded (same ▸ (List.mem_cons_self (a := "old")))
  have previous : List.Forall₂ (RenamedAnswer p) earlier otherEarlier :=
    .cons (.raw ⟨rfl,RawBindingScopeExit.graph_reads_renamed p earlierRaw.2⟩) .nil
  exact canonical_word_append_presented_after_extension .ready authored requestedKeys growth fixed kept observed
    (word_renames .ready p requestedKeys previous) readout

theorem a_malformed_function_is_not_a_plain_error_reply :
    startsFunction (EmittedReply.value (.inl (.expression .active [.symbol "function"],[]))) = true ∧
    startsFunction errorItem.value = false := ⟨by cbv,by cbv⟩

#print axioms the_issued_symbolic_check_and_held_error_complete_in_stack_order
#print axioms one_replay_preserves_the_mixed_report_word_and_its_waiting_name
#print axioms the_earlier_report_and_mixed_replies_keep_one_canonical_name_book
#print axioms a_malformed_function_is_not_a_plain_error_reply

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedMixedReplyAgendaControls
