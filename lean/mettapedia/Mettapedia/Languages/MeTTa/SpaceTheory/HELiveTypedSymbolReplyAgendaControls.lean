import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgenda
import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls

/-!
# Queued replies complete through the generated typed receiver

The grounded call emits a variable with a binding and a literal
symbol. Both pass through the reached range, last offered first.
An equation hit follows its own instruction to the same receiver.
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 1800

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Mettapedia.Machines.ReadOnlyQuery (run)
open HELiveRawReturns (Session)
open HELiveRawBodies
open HERawEquationEntry (Call)
open HERawGroundedInvocation (ExecuteBindings NativeOccurrence PrimitiveReply Outcome installExecution reached_source_entry_exact
  renameOccurrence)
open HERawRangeContinuation (Resumption ReturnAction resumeResumption reached_readback_exact)
open HERawTypedPreparation (CastReads)
open HELiveRawPublicReports (RawWordSupported word)
open IndexedSpaceQuery (NameExtension)
open RawBindingReconciliation (newlyAssigned)
open RawBindingScopeExit (Schedule)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open ScheduledAlternatives (EvalWork EvalAgenda SourceStep)
open TypeReadSupply (Supply)
open private base payload from Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls
open private stable related_reader annotation ground external p live
  from Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedSubtypeCursorControls
open private limits from Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastControls
open private before other caller empty_record empty_exit earlier requestedKeys diagnosticType
  from Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls

private abbrev State := Session Unit Nat
private def operation : GroundedValue := .custom "Executor" "two-symbols"
private def subject := "task"
private def variableName := "native-input"
private def native : NativeOccurrence := (.var variableName,[newlyAssigned variableName (.symbol subject)])
private def literal : NativeOccurrence := (.symbol subject,[])
private def offered : List NativeOccurrence := [native,literal]
private def response : PrimitiveReply := .ok [(native.1,some native.2),(literal.1,none)]
private def returnedError : Value := .expression .held
  [.symbol "Error",.expression .held [.symbol "Subject",.var variableName],.symbol "AfterCast"]
private def errorOccurrence : NativeOccurrence := (returnedError,[])
private def mixedOffered : List NativeOccurrence := [errorOccurrence,literal]
private def mixedResponse : PrimitiveReply := .ok [(returnedError,none),(literal.1,none)]
private def execute : ExecuteBindings Bool Unit := fun named _ operator args reply _ =>
  named = true ∧ operator = operation ∧ args = [.var "authored"] ∧ (reply = response ∨ reply = mixedResponse)
private def host : Environment Bool Unit := {(base 0) with
  dispatch := {(base 0).dispatch with executable := fun value => value = .grounded operation}}
private def env := installExecution host execute
private def view (_ : Bool) (_ : Unit) : HEImportedRawTypes.Snapshot := stable
private theorem views : HEImportedRawTypes.RelatedViews stable stable :=
  ⟨rfl,rfl,related_reader [annotation],fun names keeping => .cons (related_reader [] names keeping) .nil⟩
private def reads (depth : Nat) (named : Bool) : CastReads Unit :=
  CastReads.indexedAt (view named) () ⟨"type-match"⟩ external "result-type" ground 6 ⟨limits.orderedDepth,depth⟩
private abbrev scheduled (depth : Nat) := machineInstruction (Parent := Nat) env .ready (reads depth) 0
private abbrev machine := scheduled limits.sourceDepth
private def call : Call := ⟨.expression .active [.grounded operation,.var "authored"],.symbol "NoCompatibleType",[],[],[]⟩
private def seeded := live ++ [variableName]
private def first : State := {before with names := ⟨seeded,before.names.next⟩}
private def second : State := {other with names := ⟨seeded.map p,other.names.next⟩}
private def entry : TypedReplyEntry := ⟨call,first.names,["old"],first.sharedScopes.length⟩
private def space := payload true
private def entered := enterTypedEvalc env caller true first entry.visible call
private def moved := enterTypedEvalc env caller true second (entry.visible.map p) (call.rename p)
private def reached : State := afterGrounded entered.state () (.occurrences offered)
private def range := prepareTypedRange space env.rangeReturnToken entry.supply entry.visible call
private def cursor := range.cursor call space entry.address
private def demand := ReturnDemand.ofCall call call.range
private def resumed : Resumption := ⟨symbolicReturnArgs call space subject,range.allocation.names.returned,env.rangeReturnToken⟩
private def layout := resumed.layout range.saved.scope range.saved.scope
private theorem subject_checks : ChecksSymbol .ready env.maxStackDepth (some 4) call space subject :=
  ⟨by cbv,by cbv,by cbv⟩

private theorem source_issued : SourceStep machine ⟨first,[.ordinary (.invoke caller call .typed (.named true))],earlier⟩
    ⟨reached,nativePendingWord entered.site entered.receiver call offered,earlier⟩ := by
  have served : env.groundedAt entered.state entered.lookup call 0 .materialized .emitted (.occurrences offered) () :=
    (reached_source_entry_exact host execute entered.state entered.lookup call 0 .materialized .emitted (.occurrences offered) ()).mpr
      ⟨rfl,rfl,rfl,.active,operation,[.var "authored"],response,by cbv,rfl,⟨rfl,rfl,rfl,.inl rfl⟩,by cbv⟩
  exact generated_plain_grounded_word_step env .ready (reads limits.sourceDepth) 0 caller (.named true) first entry.visible
    call .materialized offered () [] earlier (by simp [call,Value.erase,Spec.Eval.IsErrorRel]) rfl served (by cbv)

private def armed (state : State) := prepareRangeCheck entered.site resumed layout [] state
private def request (state : State) := rangeCastRequest (armed state).1 demand Bindings.empty
private def inference := HERawInferenceFamilies.indexedAt stable ⟨"type-match"⟩ external "result-type" ground 6
private def observed (state : State) := (run stable.read
  (HEPullRawCast.plan inference limits (request state) 30 (armed state).2.names)).answer
private def badTypes (state : State) : List Atom := match (observed state).1 with
  | .decided (.exhausted types) => types
  | _ => []
private def issued (state : State) := HEPullRawCast.reports (request state) (.exhausted (badTypes state))
private def next (state : State) : State := {state with names := (observed state).2}
private def report (raw : HEPullRawCast.Result) : Answer := .raw (raw.1,[])
private def reports (state : State) := (issued state).reverse.map report

private theorem finishes_reply (state : State) (visible : entered.site.visible state = some ["old"])
    (raw : HEPullRawCast.Result) (mem : raw ∈ issued state)
    (fixed : (armed state).1.readback.all (fun action => action.fixes? raw.1 []) = true) :
    EvalWork machine (next state)
      (.ordinary (.castReturn (entered.site.withSavedScope (armed state).1.scope) raw (.range entered.site (armed state).1.readback)))
      [report raw] (next state) := by
  have noRecord : raw.2 = Bindings.empty := by
    change raw ∈ (badTypes state).map (fun actual => (_,(request state).before)) at mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl
  have back := HERawRangeContinuation.readback_of_fixed_word fixed
  apply (completed_range_cast_reply_iff (range := (armed state).1) (site := entered.site)).mpr
  refine ⟨[],⟨[],[]⟩,raw.1,[],noRecord ▸ empty_record,empty_exit _ _,?_⟩
  exact (completed_range_publication_iff (site := entered.site) (word := (armed state).1.readback) (source := (raw.1,[]))).mpr
    ⟨(raw.1,[]),["old"],⟨[],[]⟩,raw.1,[],back,visible,empty_exit _ _,rfl,rfl⟩

private theorem finishes_in_stack_order (state : State) (visible : entered.site.visible state = some ["old"])
    (fixed : (issued state).all (fun raw => (armed state).1.readback.all (fun action => action.fixes? raw.1 [])) = true)
    (order : List HEPullRawCast.Result) (available : order ⊆ issued state) :
    EvalAgenda machine (next state) (castReplyAgenda entered.site (armed state).1 order) (order.map report) (next state) := by
  induction order with
  | nil => exact .empty _
  | cons raw tail ih =>
    have mem := available (List.mem_cons_self (a := raw))
    exact .cons (finishes_reply state visible raw mem (List.all_eq_true.mp fixed _ mem))
      (ih fun _ later => available (List.mem_cons_of_mem _ later))

private theorem finished_reply_job (state : State) (item : EmittedReply) (schedule : Schedule)
    (symbolic : item.value = .symbol subject) (visible : entered.site.visible state = some ["old"])
    (address : state.sharedScopes[entry.address]? = some range.saved.scope)
    (exposure : cursor.Exits state.sharedScopes item.frame schedule (.symbol subject) (.symbol subject) [])
    (exhausted : (observed state).1 = .decided (.exhausted (badTypes state)))
    (fixed : (issued state).all (fun raw => (armed state).1.readback.all (fun action => action.fixes? raw.1 [])) = true) :
    EvalWork machine state (item.job entered.site call entered.receiver) (reports state) (next state) := by
  apply (EmittedReply.symbol_job_iff symbolic).mpr
  apply (completed_range_arrival_iff (cursor := cursor) (saved := range.saved) (address := entry.address) rfl rfl).mpr
  refine ⟨schedule,.symbol subject,[],.rangeCheck entered.site demand (armed state).1 [],(armed state).2,exposure,?_,?_⟩
  · apply resume_range_exact.mpr
    exact ⟨resumed,layout,reached_readback_exact.mpr ⟨range.saved.scope,address,by cbv,rfl⟩,rfl,prepare_checked_range (by cbv)⟩
  · apply (completed_range_after_guard (pending_range_unbounded ..)).mpr
    apply (completed_range_cast_iff (range := (armed state).1) (policy := .ready) subject_checks.2.1).mpr
    refine ⟨Bindings.empty,(observed state).2,issued state,empty_record,?_,?_⟩
    · apply (CastReads.casts_exact ..).mpr
      exact (HEPullRawCast.read_exact stable.read inference limits (request state) (armed state).2.names
        (observed state).2 (issued state)).mpr ⟨30,.exhausted (badTypes state),Prod.ext exhausted rfl,rfl⟩
    · exact finishes_in_stack_order state visible fixed (issued state).reverse fun _ mem => List.mem_reverse.mp mem

private abbrev Token := CheckedEmission (ChecksSymbol .ready env.maxStackDepth (some 4) call space)
private def lastOffered : Token := ⟨.inl literal,subject,by cbv,subject_checks⟩
private def firstOffered : Token := ⟨.inl native,subject,by cbv,subject_checks⟩
private def entries := [lastOffered,firstOffered]
private def once := next reached
private def twice := next once
private def twoReports := reports reached ++ reports once
private def retireNative : Schedule := ⟨[variableName],[⟨variableName,[variableName]⟩]⟩

private theorem completed_literal : EvalWork machine reached (lastOffered.1.job entered.site call entered.receiver)
    (reports reached) once :=
  finished_reply_job reached lastOffered.1 ⟨[],[]⟩ (by cbv) rfl rfl (empty_exit _ _) (by cbv) (by cbv)

private theorem completed_variable : EvalWork machine once (firstOffered.1.job entered.site call entered.receiver)
    (reports once) twice := by
  apply finished_reply_job once firstOffered.1 retireNative (by cbv) rfl rfl
  · apply (RawBindingScopeExit.exit_exact ..).mpr
    cbv
  · cbv
  · cbv

private theorem completed_word : EvalAgenda machine reached (entries.map (fun entry => entry.1.job entered.site call entered.receiver))
    twoReports twice := by
  have later : EvalAgenda machine once [firstOffered.1.job entered.site call entered.receiver] (reports once) twice := by
    simpa only [List.append_nil] using EvalAgenda.cons completed_variable (.empty twice)
  exact .cons completed_literal later

theorem the_issued_native_word_completes_last_first :
    Relation.ReflTransGen (SourceStep machine) ⟨first,[.ordinary (.invoke caller call .typed (.named true))],earlier⟩
      ⟨twice,[],earlier ++ twoReports⟩ ∧ twoReports.map diagnosticType = [some "Root",some "Root"] ∧
    native.1 = .var variableName ∧ firstOffered.1.value = .symbol subject := by
  have nativeJobs : (entries.map (fun entry => entry.1.job entered.site call entered.receiver)).reverse =
      nativePendingWord entered.site entered.receiver call offered := rfl
  refine ⟨?_,by cbv,rfl,by cbv⟩
  have run := completed_word.to_source_run [] earlier
  rw [nativeJobs] at run
  exact (Relation.ReflTransGen.single source_issued).trans run

private def hit : HERawSpaceQuery.Hit := ⟨3,.symbol subject,[]⟩

theorem an_equation_hit_completes_through_the_same_installed_receiver :
    EvalWork machine reached (.ordinary (.equationResult entered.site demand hit entered.receiver)) (reports reached) once :=
  finished_reply_job reached (.inr hit) ⟨[],[]⟩ rfl rfl rfl (empty_exit _ _) (by cbv) (by cbv)

private def carried := seeded ++ (entry.visible ++ call.support)
private def held := range.allocation.names.returned :: range.allocation.names.result :: carried
private def afterPacket (packet : List NativeOccurrence) := afterGrounded entered.state () (.occurrences packet)
private def pairedPacket (packet : List NativeOccurrence) (q : Equiv.Perm String) :=
  afterGrounded moved.state () (.occurrences (packet.map (renameOccurrence q)))
private def pairedReached (q : Equiv.Perm String) := pairedPacket offered q

private theorem carried_into_held : carried ⊆ held := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
private theorem seeded_into_carried : seeded ⊆ carried := fun _ h => List.mem_append_left _ h
private theorem old_seeded : "old" ∈ seeded := by decide +kernel
private theorem keys_seeded : requestedKeys ⊆ seeded := by
  intro name member
  have same : name = "old" := by simpa [requestedKeys] using member
  exact same ▸ old_seeded

private theorem paired_after_packet (packet : List NativeOccurrence) :
    ∃ mid, NameExtension p carried mid held ∧
      TypedReplyWorlds entered.site moved.site () () (some 4) entry space env.rangeReturnToken
        (call.rename p) moved.receiver mid held (afterPacket packet) (pairedPacket packet mid) := by
  obtain ⟨mid,registered,paired,scopes,leftUsed,rightUsed⟩ :=
    enterTypedEvalc_related env caller caller true true first second p seeded entry.visible call rfl
      (fun _ known => known) (fun _ known => known) rfl (fun _ absent => by cases absent)
  have opening : NameExtension p carried mid held := registered
  have pairedCaller : moved.site.visible (pairedPacket packet mid) = (entered.site.visible (afterPacket packet)).map (List.map mid) := by
    change some ["moved-old"] = some [mid "old"]
    rw [opening.agrees "old" (seeded_into_carried old_seeded)]
    rfl
  have carriedInput : entry.visible ++ call.support ⊆ carried := fun _ h => List.mem_append_right _ h
  have inputKnown : entry.support space env.rangeReturnToken ⊆ held := by
    intro name member
    rcases List.mem_cons.mp member with returned | member
    · exact List.mem_cons.mpr (.inl returned)
    · rcases List.mem_cons.mp member with result | input
      · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl result))
      · exact carried_into_held (carriedInput input)
  have sharedKnown : (afterPacket packet).sharedScopes.flatten ⊆ held := by
    rw [show (afterPacket packet).sharedScopes = [range.saved.scope] from rfl]
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
    exact fun _ used => carried_into_held (carriedInput (prepared_scope_uses_call_names space env.rangeReturnToken
      entry.supply entry.visible call used))
  have initial : TypedReplyWorlds entered.site moved.site () () (some 4) entry space env.rangeReturnToken
      (call.rename p) moved.receiver mid held (afterPacket packet) (pairedPacket packet mid) := by
    refine ⟨⟨rfl,rfl,pairedCaller,?_,?_,?_⟩,rfl,rfl,scopes,sharedKnown,inputKnown,?_,paired⟩
    · intro name member
      change name ∈ ["old"] at member
      exact carried_into_held (seeded_into_carried (keys_seeded member))
    · intro name member
      exact (Outcome.mem_reserved (.occurrences packet) entered.state.names name).mpr (.inl (leftUsed member))
    · intro name member
      exact (Outcome.mem_reserved (.occurrences (packet.map (renameOccurrence mid))) moved.state.names name).mpr
        (.inl (rightUsed member))
    · exact call.rename_agrees (fun _ h => carriedInput (List.mem_append_right _ h)) (fun name h => (opening.agrees name h).symm)
  exact ⟨mid,opening,initial⟩

theorem the_issued_native_word_replays_without_reinstalling_the_receiver :
    ∃ (queuedMap finalMap : Equiv.Perm String) (kept : List String) (required : Nat) (otherLast : State),
      NameExtension p seeded finalMap kept ∧ RawWordSupported kept twoReports ∧
      ∀ depth, required ≤ depth → ∃ replies, EvalAgenda (scheduled depth) (pairedReached queuedMap)
        (nativePendingWord moved.site moved.receiver (call.rename p) (offered.map (renameOccurrence queuedMap))).reverse
        replies otherLast ∧
        word .ready (requestedKeys.map p) replies = (word .ready requestedKeys twoReports).map (HECanonicalReports.renameReport finalMap) := by
  obtain ⟨mid,opening,initial⟩ := paired_after_packet offered
  have waiting : entries.flatMap (fun entry => entry.1.support) ⊆ held := by
    have mentions : entries.flatMap (fun entry => entry.1.support) = [variableName,variableName,variableName] := by cbv
    rw [mentions]
    intro name member
    have same : name = variableName := by simpa using member
    subst name
    exact carried_into_held (seeded_into_carried (List.mem_append_right _ List.mem_cons_self))
  obtain ⟨q,known,required,final,growth,_,supported,replay⟩ :=
    emitted_symbol_agenda_related (env := env) (policy := .ready) (bounds := 0) view ⟨"type-match"⟩ external
      "result-type" "result-type" ground 6 limits entered.site moved.site () () (some 4) entry (call.rename p) moved.receiver
      rfl views entries mid held requestedKeys (fun _ h => carried_into_held (seeded_into_carried (keys_seeded h)))
      waiting initial completed_word
  refine ⟨mid,q,known,required,final,((NameExtension.expose p seeded _).trans opening).trans growth,supported,?_⟩
  intro depth enough
  obtain ⟨replies,ran,readout⟩ := replay depth enough
  have keysStable : requestedKeys.map mid = requestedKeys.map p :=
    List.map_congr_left (fun name h => opening.agrees name (seeded_into_carried (keys_seeded h)))
  exact ⟨replies,ran,keysStable ▸ readout⟩

private def missing : State := {reached with sharedScopes := []}

theorem a_materialized_reply_does_not_replace_the_missing_receiver_scope {answers : List Answer} {after : State} :
    ¬ EvalWork machine missing (firstOffered.1.job entered.site call entered.receiver) answers after := by
  intro ran
  have received := (EmittedReply.symbol_job_iff (item := firstOffered.1) (subject := subject) (by cbv)).mp ran
  obtain ⟨_,_,_,_,_,_,opened,_⟩ :=
    (completed_range_arrival_iff (cursor := cursor) (saved := range.saved) (address := entry.address) rfl rfl).mp received
  obtain ⟨_,_,readback,_,_⟩ := resume_range_exact.mp opened
  obtain ⟨seen,available,_,_⟩ := reached_readback_exact.mp readback
  have absent : missing.sharedScopes[entry.address]? = none := rfl
  rw [absent] at available
  cases available

#print axioms the_issued_native_word_completes_last_first
#print axioms an_equation_hit_completes_through_the_same_installed_receiver
#print axioms the_issued_native_word_replays_without_reinstalling_the_receiver
#print axioms a_materialized_reply_does_not_replace_the_missing_receiver_scope

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls
