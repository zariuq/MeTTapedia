module

-- Decimal names unfolded when `cbv` decides the fixtures
import all Init.Data.Repr
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgenda
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls

/-!
# Queued replies complete through the generated typed receiver

The grounded call emits a variable with a binding and a literal
symbol. Both pass through the reached range, last offered first.
An equation hit follows its own instruction to the same receiver.
-/

@[expose] public section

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
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (base payload)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedSubtypeCursorControls (stable related_reader annotation ground external p live)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastControls (limits)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (before other caller empty_record empty_exit earlier requestedKeys diagnosticType)

abbrev State := Session Unit Nat
protected def operation : GroundedValue := .custom "Executor" "two-symbols"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (operation)
protected def subject := "task"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (subject)
protected def variableName := "native-input"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (variableName)
protected def native : NativeOccurrence := (.var variableName,[newlyAssigned variableName (.symbol HELiveTypedSymbolReplyAgendaControls.subject)])
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (native)
protected def literal : NativeOccurrence := (.symbol HELiveTypedSymbolReplyAgendaControls.subject,[])
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (literal)
def offered : List NativeOccurrence := [native,literal]
protected def response : PrimitiveReply := .ok [(native.1,some native.2),(literal.1,none)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (response)
protected def returnedError : Value := .expression .held
  [.symbol "Error",.expression .held [.symbol "Subject",.var variableName],.symbol "AfterCast"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (returnedError)
protected def errorOccurrence : NativeOccurrence := (returnedError,[])
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (errorOccurrence)
protected def mixedOffered : List NativeOccurrence := [errorOccurrence,literal]
protected def mixedResponse : PrimitiveReply := .ok [(returnedError,none),(literal.1,none)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (mixedResponse)
protected def execute : ExecuteBindings Bool Unit := fun named _ operator args reply _ =>
  named = true ∧ operator = operation ∧ args = [.var "authored"] ∧ (reply = response ∨ reply = mixedResponse)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (execute)
protected def host : Environment Bool Unit := {(base 0) with
  dispatch := {(base 0).dispatch with executable := fun value => value = .grounded operation}}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (host)
protected def env := installExecution host execute
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (env)
protected def view (_ : Bool) (_ : Unit) : HEImportedRawTypes.Snapshot := stable
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (view)
protected theorem views : HEImportedRawTypes.RelatedViews stable stable :=
  ⟨rfl,rfl,related_reader [annotation],fun names keeping => .cons (related_reader [] names keeping) .nil⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (views)
protected def reads (depth : Nat) (named : Bool) : CastReads Unit :=
  CastReads.indexedAt (HELiveTypedSymbolReplyAgendaControls.view named) () ⟨"type-match"⟩ external "result-type" ground 6 ⟨limits.orderedDepth,depth⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (reads)
protected abbrev scheduled (depth : Nat) := machineInstruction (Parent := Nat) HELiveTypedSymbolReplyAgendaControls.env .ready (HELiveTypedSymbolReplyAgendaControls.reads depth) 0
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (scheduled)
protected abbrev machine := HELiveTypedSymbolReplyAgendaControls.scheduled limits.sourceDepth
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (machine)
protected def call : Call := ⟨.expression .active [.grounded operation,.var "authored"],.symbol "NoCompatibleType",[],[],[]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (call)
protected def seeded := live ++ [variableName]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (seeded)
protected def first : State := {before with names := ⟨seeded,before.names.next⟩}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (first)
protected def second : State := {other with names := ⟨seeded.map p,other.names.next⟩}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (second)
protected def entry : TypedReplyEntry := ⟨HELiveTypedSymbolReplyAgendaControls.call,HELiveTypedSymbolReplyAgendaControls.first.names,["old"],HELiveTypedSymbolReplyAgendaControls.first.sharedScopes.length⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (entry)
protected def space := payload true
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (space)
protected def entered := enterTypedEvalc HELiveTypedSymbolReplyAgendaControls.env caller true HELiveTypedSymbolReplyAgendaControls.first entry.visible HELiveTypedSymbolReplyAgendaControls.call
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (entered)
protected def moved := enterTypedEvalc HELiveTypedSymbolReplyAgendaControls.env caller true HELiveTypedSymbolReplyAgendaControls.second (entry.visible.map p) (HELiveTypedSymbolReplyAgendaControls.call.rename p)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (moved)
protected def reached : State := afterGrounded HELiveTypedSymbolReplyAgendaControls.entered.state () (.occurrences offered)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (reached)
protected def range := prepareTypedRange space HELiveTypedSymbolReplyAgendaControls.env.rangeReturnToken entry.supply entry.visible HELiveTypedSymbolReplyAgendaControls.call
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (range)
protected def cursor := range.cursor HELiveTypedSymbolReplyAgendaControls.call space entry.address
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (cursor)
def demand := ReturnDemand.ofCall HELiveTypedSymbolReplyAgendaControls.call HELiveTypedSymbolReplyAgendaControls.call.range
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (demand)
protected def resumed : Resumption := ⟨symbolicReturnArgs HELiveTypedSymbolReplyAgendaControls.call space HELiveTypedSymbolReplyAgendaControls.subject,range.allocation.names.returned,HELiveTypedSymbolReplyAgendaControls.env.rangeReturnToken⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (resumed)
protected def layout := HELiveTypedSymbolReplyAgendaControls.resumed.layout range.saved.scope range.saved.scope
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (layout)
protected theorem subject_checks : ChecksSymbol .ready HELiveTypedSymbolReplyAgendaControls.env.maxStackDepth (some 4) HELiveTypedSymbolReplyAgendaControls.call space HELiveTypedSymbolReplyAgendaControls.subject :=
  ⟨by cbv,by cbv,by cbv⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (subject_checks)

private theorem source_issued : SourceStep HELiveTypedSymbolReplyAgendaControls.machine ⟨HELiveTypedSymbolReplyAgendaControls.first,[.ordinary (.invoke caller HELiveTypedSymbolReplyAgendaControls.call .typed (.named true))],earlier⟩
    ⟨HELiveTypedSymbolReplyAgendaControls.reached,nativePendingWord HELiveTypedSymbolReplyAgendaControls.entered.site HELiveTypedSymbolReplyAgendaControls.entered.receiver HELiveTypedSymbolReplyAgendaControls.call offered,earlier⟩ := by
  have served : HELiveTypedSymbolReplyAgendaControls.env.groundedAt HELiveTypedSymbolReplyAgendaControls.entered.state HELiveTypedSymbolReplyAgendaControls.entered.lookup HELiveTypedSymbolReplyAgendaControls.call 0 .materialized .emitted (.occurrences offered) () :=
    (reached_source_entry_exact host execute HELiveTypedSymbolReplyAgendaControls.entered.state HELiveTypedSymbolReplyAgendaControls.entered.lookup HELiveTypedSymbolReplyAgendaControls.call 0 .materialized .emitted (.occurrences offered) ()).mpr
      ⟨rfl,rfl,rfl,.active,operation,[.var "authored"],response,by cbv,rfl,⟨rfl,rfl,rfl,.inl rfl⟩,by cbv⟩
  exact generated_plain_grounded_word_step HELiveTypedSymbolReplyAgendaControls.env .ready (HELiveTypedSymbolReplyAgendaControls.reads limits.sourceDepth) 0 caller (.named true) HELiveTypedSymbolReplyAgendaControls.first entry.visible
    HELiveTypedSymbolReplyAgendaControls.call .materialized offered () [] earlier (by simp [HELiveTypedSymbolReplyAgendaControls.call,Value.erase,Spec.Eval.IsErrorRel]) rfl served (by cbv)

protected def armed (state : State) := prepareRangeCheck HELiveTypedSymbolReplyAgendaControls.entered.site HELiveTypedSymbolReplyAgendaControls.resumed HELiveTypedSymbolReplyAgendaControls.layout [] state
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (armed)
def request (state : State) := rangeCastRequest (HELiveTypedSymbolReplyAgendaControls.armed state).1 demand Bindings.empty
def inference := HERawInferenceFamilies.indexedAt stable ⟨"type-match"⟩ external "result-type" ground 6
def observed (state : State) := (run stable.read
  (HEPullRawCast.plan inference limits (request state) 30 (HELiveTypedSymbolReplyAgendaControls.armed state).2.names)).answer
def badTypes (state : State) : List Atom := match (observed state).1 with
  | .decided (.exhausted types) => types
  | _ => []
def issued (state : State) := HEPullRawCast.reports (request state) (.exhausted (badTypes state))
def next (state : State) : State := {state with names := (observed state).2}
def report (raw : HEPullRawCast.Result) : Answer := .raw (raw.1,[])
protected def reports (state : State) := (issued state).reverse.map report
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (reports)

private theorem finishes_reply (state : State) (visible : HELiveTypedSymbolReplyAgendaControls.entered.site.visible state = some ["old"])
    (raw : HEPullRawCast.Result) (mem : raw ∈ issued state)
    (fixed : (HELiveTypedSymbolReplyAgendaControls.armed state).1.readback.all (fun action => action.fixes? raw.1 []) = true) :
    EvalWork HELiveTypedSymbolReplyAgendaControls.machine (next state)
      (.ordinary (.castReturn (HELiveTypedSymbolReplyAgendaControls.entered.site.withSavedScope (HELiveTypedSymbolReplyAgendaControls.armed state).1.scope) raw (.range HELiveTypedSymbolReplyAgendaControls.entered.site (HELiveTypedSymbolReplyAgendaControls.armed state).1.readback)))
      [report raw] (next state) := by
  have noRecord : raw.2 = Bindings.empty := by
    change raw ∈ (badTypes state).map (fun actual => (_,(request state).before)) at mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    rfl
  have back := HERawRangeContinuation.readback_of_fixed_word fixed
  apply (completed_range_cast_reply_iff (range := (HELiveTypedSymbolReplyAgendaControls.armed state).1) (site := HELiveTypedSymbolReplyAgendaControls.entered.site)).mpr
  refine ⟨[],⟨[],[]⟩,raw.1,[],noRecord ▸ empty_record,empty_exit _ _,?_⟩
  exact (completed_range_publication_iff (site := HELiveTypedSymbolReplyAgendaControls.entered.site) (word := (HELiveTypedSymbolReplyAgendaControls.armed state).1.readback) (source := (raw.1,[]))).mpr
    ⟨(raw.1,[]),["old"],⟨[],[]⟩,raw.1,[],back,visible,empty_exit _ _,rfl,rfl⟩

private theorem finishes_in_stack_order (state : State) (visible : HELiveTypedSymbolReplyAgendaControls.entered.site.visible state = some ["old"])
    (fixed : (issued state).all (fun raw => (HELiveTypedSymbolReplyAgendaControls.armed state).1.readback.all (fun action => action.fixes? raw.1 [])) = true)
    (order : List HEPullRawCast.Result) (available : order ⊆ issued state) :
    EvalAgenda HELiveTypedSymbolReplyAgendaControls.machine (next state) (castReplyAgenda HELiveTypedSymbolReplyAgendaControls.entered.site (HELiveTypedSymbolReplyAgendaControls.armed state).1 order) (order.map report) (next state) := by
  induction order with
  | nil => exact .empty _
  | cons raw tail ih =>
    have mem := available (List.mem_cons_self (a := raw))
    exact .cons (finishes_reply state visible raw mem (List.all_eq_true.mp fixed _ mem))
      (ih fun _ later => available (List.mem_cons_of_mem _ later))

private theorem finished_reply_job (state : State) (item : EmittedReply) (schedule : Schedule)
    (symbolic : item.value = .symbol HELiveTypedSymbolReplyAgendaControls.subject) (visible : entered.site.visible state = some ["old"])
    (address : state.sharedScopes[entry.address]? = some range.saved.scope)
    (exposure : HELiveTypedSymbolReplyAgendaControls.cursor.Exits state.sharedScopes item.frame schedule (.symbol HELiveTypedSymbolReplyAgendaControls.subject) (.symbol HELiveTypedSymbolReplyAgendaControls.subject) [])
    (exhausted : (observed state).1 = .decided (.exhausted (badTypes state)))
    (fixed : (issued state).all (fun raw => (HELiveTypedSymbolReplyAgendaControls.armed state).1.readback.all (fun action => action.fixes? raw.1 [])) = true) :
    EvalWork HELiveTypedSymbolReplyAgendaControls.machine state (item.job HELiveTypedSymbolReplyAgendaControls.entered.site HELiveTypedSymbolReplyAgendaControls.call HELiveTypedSymbolReplyAgendaControls.entered.receiver) (reports state) (next state) := by
  apply (EmittedReply.symbol_job_iff symbolic).mpr
  apply (completed_range_arrival_iff (cursor := HELiveTypedSymbolReplyAgendaControls.cursor) (saved := range.saved) (address := entry.address) rfl rfl).mpr
  refine ⟨schedule,.symbol HELiveTypedSymbolReplyAgendaControls.subject,[],.rangeCheck HELiveTypedSymbolReplyAgendaControls.entered.site demand (HELiveTypedSymbolReplyAgendaControls.armed state).1 [],(HELiveTypedSymbolReplyAgendaControls.armed state).2,exposure,?_,?_⟩
  · apply resume_range_exact.mpr
    exact ⟨HELiveTypedSymbolReplyAgendaControls.resumed,HELiveTypedSymbolReplyAgendaControls.layout,reached_readback_exact.mpr ⟨range.saved.scope,address,by cbv,rfl⟩,rfl,prepare_checked_range (by cbv)⟩
  · apply (completed_range_after_guard (pending_range_unbounded ..)).mpr
    apply (completed_range_cast_iff (range := (HELiveTypedSymbolReplyAgendaControls.armed state).1) (policy := .ready) subject_checks.2.1).mpr
    refine ⟨Bindings.empty,(observed state).2,issued state,empty_record,?_,?_⟩
    · apply (CastReads.casts_exact ..).mpr
      exact (HEPullRawCast.read_exact stable.read inference limits (request state) (HELiveTypedSymbolReplyAgendaControls.armed state).2.names
        (observed state).2 (issued state)).mpr ⟨30,.exhausted (badTypes state),Prod.ext exhausted rfl,rfl⟩
    · exact finishes_in_stack_order state visible fixed (issued state).reverse fun _ mem => List.mem_reverse.mp mem

abbrev Token := CheckedEmission (ChecksSymbol .ready HELiveTypedSymbolReplyAgendaControls.env.maxStackDepth (some 4) HELiveTypedSymbolReplyAgendaControls.call space)
protected def lastOffered : Token := ⟨.inl literal,HELiveTypedSymbolReplyAgendaControls.subject,by cbv,subject_checks⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (lastOffered)
def firstOffered : Token := ⟨.inl native,HELiveTypedSymbolReplyAgendaControls.subject,by cbv,subject_checks⟩
def entries := [lastOffered,firstOffered]
protected def once := next HELiveTypedSymbolReplyAgendaControls.reached
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (once)
def twice := next once
def twoReports := reports HELiveTypedSymbolReplyAgendaControls.reached ++ reports once
def retireNative : Schedule := ⟨[variableName],[⟨variableName,[variableName]⟩]⟩

protected theorem completed_literal : EvalWork HELiveTypedSymbolReplyAgendaControls.machine HELiveTypedSymbolReplyAgendaControls.reached (lastOffered.1.job HELiveTypedSymbolReplyAgendaControls.entered.site HELiveTypedSymbolReplyAgendaControls.call HELiveTypedSymbolReplyAgendaControls.entered.receiver)
    (reports HELiveTypedSymbolReplyAgendaControls.reached) once :=
  finished_reply_job HELiveTypedSymbolReplyAgendaControls.reached lastOffered.1 ⟨[],[]⟩ (by cbv) rfl rfl (empty_exit _ _) (by cbv) (by cbv)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (completed_literal)

private theorem completed_variable : EvalWork HELiveTypedSymbolReplyAgendaControls.machine once (firstOffered.1.job HELiveTypedSymbolReplyAgendaControls.entered.site HELiveTypedSymbolReplyAgendaControls.call HELiveTypedSymbolReplyAgendaControls.entered.receiver)
    (reports once) twice := by
  apply finished_reply_job once firstOffered.1 retireNative (by cbv) rfl rfl
  · apply (RawBindingScopeExit.exit_exact ..).mpr
    cbv
  · cbv
  · cbv

private theorem completed_word : EvalAgenda HELiveTypedSymbolReplyAgendaControls.machine HELiveTypedSymbolReplyAgendaControls.reached (entries.map (fun entry => entry.1.job HELiveTypedSymbolReplyAgendaControls.entered.site HELiveTypedSymbolReplyAgendaControls.call HELiveTypedSymbolReplyAgendaControls.entered.receiver))
    twoReports twice := by
  have later : EvalAgenda HELiveTypedSymbolReplyAgendaControls.machine once [firstOffered.1.job HELiveTypedSymbolReplyAgendaControls.entered.site HELiveTypedSymbolReplyAgendaControls.call HELiveTypedSymbolReplyAgendaControls.entered.receiver] (reports once) twice := by
    simpa only [List.append_nil] using EvalAgenda.cons completed_variable (.empty twice)
  exact .cons completed_literal later

theorem the_issued_native_word_completes_last_first :
    Relation.ReflTransGen (SourceStep HELiveTypedSymbolReplyAgendaControls.machine) ⟨HELiveTypedSymbolReplyAgendaControls.first,[.ordinary (.invoke caller HELiveTypedSymbolReplyAgendaControls.call .typed (.named true))],earlier⟩
      ⟨twice,[],earlier ++ twoReports⟩ ∧ twoReports.map diagnosticType = [some "Root",some "Root"] ∧
    native.1 = .var variableName ∧ firstOffered.1.value = .symbol HELiveTypedSymbolReplyAgendaControls.subject := by
  have nativeJobs : (entries.map (fun entry => entry.1.job HELiveTypedSymbolReplyAgendaControls.entered.site HELiveTypedSymbolReplyAgendaControls.call HELiveTypedSymbolReplyAgendaControls.entered.receiver)).reverse =
      nativePendingWord HELiveTypedSymbolReplyAgendaControls.entered.site HELiveTypedSymbolReplyAgendaControls.entered.receiver HELiveTypedSymbolReplyAgendaControls.call offered := rfl
  refine ⟨?_,by cbv,rfl,by cbv⟩
  have run := completed_word.to_source_run [] earlier
  rw [nativeJobs] at run
  exact (Relation.ReflTransGen.single source_issued).trans run

def hit : HERawSpaceQuery.Hit := ⟨3,.symbol HELiveTypedSymbolReplyAgendaControls.subject,[]⟩

theorem an_equation_hit_completes_through_the_same_installed_receiver :
    EvalWork HELiveTypedSymbolReplyAgendaControls.machine HELiveTypedSymbolReplyAgendaControls.reached (.ordinary (.equationResult HELiveTypedSymbolReplyAgendaControls.entered.site demand hit HELiveTypedSymbolReplyAgendaControls.entered.receiver)) (reports HELiveTypedSymbolReplyAgendaControls.reached) once :=
  finished_reply_job HELiveTypedSymbolReplyAgendaControls.reached (.inr hit) ⟨[],[]⟩ rfl rfl rfl (empty_exit _ _) (by cbv) (by cbv)

protected def carried := seeded ++ (entry.visible ++ HELiveTypedSymbolReplyAgendaControls.call.support)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (carried)
protected def held := range.allocation.names.returned :: range.allocation.names.result :: carried
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (held)
protected def afterPacket (packet : List NativeOccurrence) := afterGrounded HELiveTypedSymbolReplyAgendaControls.entered.state () (.occurrences packet)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (afterPacket)
protected def pairedPacket (packet : List NativeOccurrence) (q : Equiv.Perm String) :=
  afterGrounded moved.state () (.occurrences (packet.map (renameOccurrence q)))
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (pairedPacket)
def pairedReached (q : Equiv.Perm String) := pairedPacket offered q

protected theorem carried_into_held : carried ⊆ held := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (carried_into_held)
protected theorem seeded_into_carried : seeded ⊆ carried := fun _ h => List.mem_append_left _ h
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (seeded_into_carried)
private theorem old_seeded : "old" ∈ seeded := by decide +kernel
protected theorem keys_seeded : requestedKeys ⊆ seeded := by
  intro name member
  have same : name = "old" := by simpa [requestedKeys] using member
  exact same ▸ old_seeded
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (keys_seeded)

protected theorem paired_after_packet (packet : List NativeOccurrence) :
    ∃ mid, NameExtension p carried mid held ∧
      TypedReplyWorlds HELiveTypedSymbolReplyAgendaControls.entered.site moved.site () () (some 4) entry space HELiveTypedSymbolReplyAgendaControls.env.rangeReturnToken
        (HELiveTypedSymbolReplyAgendaControls.call.rename p) moved.receiver mid held (afterPacket packet) (pairedPacket packet mid) := by
  obtain ⟨mid,registered,paired,scopes,leftUsed,rightUsed⟩ :=
    enterTypedEvalc_related HELiveTypedSymbolReplyAgendaControls.env caller caller true true HELiveTypedSymbolReplyAgendaControls.first HELiveTypedSymbolReplyAgendaControls.second p seeded entry.visible HELiveTypedSymbolReplyAgendaControls.call rfl
      (fun _ known => known) (fun _ known => known) rfl (fun _ absent => by cases absent)
  have opening : NameExtension p carried mid held := registered
  have pairedCaller : moved.site.visible (pairedPacket packet mid) = (HELiveTypedSymbolReplyAgendaControls.entered.site.visible (afterPacket packet)).map (List.map mid) := by
    change some ["moved-old"] = some [mid "old"]
    rw [opening.agrees "old" (seeded_into_carried old_seeded)]
    rfl
  have carriedInput : entry.visible ++ HELiveTypedSymbolReplyAgendaControls.call.support ⊆ carried := fun _ h => List.mem_append_right _ h
  have inputKnown : entry.support space HELiveTypedSymbolReplyAgendaControls.env.rangeReturnToken ⊆ held := by
    intro name member
    rcases List.mem_cons.mp member with returned | member
    · exact List.mem_cons.mpr (.inl returned)
    · rcases List.mem_cons.mp member with result | input
      · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl result))
      · exact carried_into_held (carriedInput input)
  have sharedKnown : (afterPacket packet).sharedScopes.flatten ⊆ held := by
    rw [show (afterPacket packet).sharedScopes = [range.saved.scope] from rfl]
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
    exact fun _ used => carried_into_held (carriedInput (prepared_scope_uses_call_names space HELiveTypedSymbolReplyAgendaControls.env.rangeReturnToken
      entry.supply entry.visible HELiveTypedSymbolReplyAgendaControls.call used))
  have initial : TypedReplyWorlds HELiveTypedSymbolReplyAgendaControls.entered.site moved.site () () (some 4) entry space HELiveTypedSymbolReplyAgendaControls.env.rangeReturnToken
      (HELiveTypedSymbolReplyAgendaControls.call.rename p) moved.receiver mid held (afterPacket packet) (pairedPacket packet mid) := by
    refine ⟨⟨rfl,rfl,pairedCaller,?_,?_,?_⟩,rfl,rfl,scopes,sharedKnown,inputKnown,?_,paired⟩
    · intro name member
      change name ∈ ["old"] at member
      exact carried_into_held (seeded_into_carried (keys_seeded member))
    · intro name member
      exact (Outcome.mem_reserved (.occurrences packet) HELiveTypedSymbolReplyAgendaControls.entered.state.names name).mpr (.inl (leftUsed member))
    · intro name member
      exact (Outcome.mem_reserved (.occurrences (packet.map (renameOccurrence mid))) moved.state.names name).mpr
        (.inl (rightUsed member))
    · exact HELiveTypedSymbolReplyAgendaControls.call.rename_agrees (fun _ h => carriedInput (List.mem_append_right _ h)) (fun name h => (opening.agrees name h).symm)
  exact ⟨mid,opening,initial⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls (paired_after_packet)

theorem the_issued_native_word_replays_without_reinstalling_the_receiver :
    ∃ (queuedMap finalMap : Equiv.Perm String) (kept : List String) (required : Nat) (otherLast : State),
      NameExtension p seeded finalMap kept ∧ RawWordSupported kept twoReports ∧
      ∀ depth, required ≤ depth → ∃ replies, EvalAgenda (HELiveTypedSymbolReplyAgendaControls.scheduled depth) (pairedReached queuedMap)
        (nativePendingWord moved.site moved.receiver (HELiveTypedSymbolReplyAgendaControls.call.rename p) (offered.map (renameOccurrence queuedMap))).reverse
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
    emitted_symbol_agenda_related (env := HELiveTypedSymbolReplyAgendaControls.env) (policy := .ready) (bounds := 0) view ⟨"type-match"⟩ external
      "result-type" "result-type" ground 6 limits HELiveTypedSymbolReplyAgendaControls.entered.site moved.site () () (some 4) entry (HELiveTypedSymbolReplyAgendaControls.call.rename p) moved.receiver
      rfl HELiveTypedSymbolReplyAgendaControls.views entries mid held requestedKeys (fun _ h => carried_into_held (seeded_into_carried (keys_seeded h)))
      waiting initial completed_word
  refine ⟨mid,q,known,required,final,((NameExtension.expose p seeded _).trans opening).trans growth,supported,?_⟩
  intro depth enough
  obtain ⟨replies,ran,readout⟩ := replay depth enough
  have keysStable : requestedKeys.map mid = requestedKeys.map p :=
    List.map_congr_left (fun name h => opening.agrees name (seeded_into_carried (keys_seeded h)))
  exact ⟨replies,ran,keysStable ▸ readout⟩

def missing : State := {HELiveTypedSymbolReplyAgendaControls.reached with sharedScopes := []}

theorem a_materialized_reply_does_not_replace_the_missing_receiver_scope {answers : List Answer} {after : State} :
    ¬ EvalWork HELiveTypedSymbolReplyAgendaControls.machine missing (firstOffered.1.job HELiveTypedSymbolReplyAgendaControls.entered.site HELiveTypedSymbolReplyAgendaControls.call HELiveTypedSymbolReplyAgendaControls.entered.receiver) answers after := by
  intro ran
  have received := (EmittedReply.symbol_job_iff (item := firstOffered.1) (subject := HELiveTypedSymbolReplyAgendaControls.subject) (by cbv)).mp ran
  obtain ⟨_,_,_,_,_,_,opened,_⟩ :=
    (completed_range_arrival_iff (cursor := HELiveTypedSymbolReplyAgendaControls.cursor) (saved := range.saved) (address := entry.address) rfl rfl).mp received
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
