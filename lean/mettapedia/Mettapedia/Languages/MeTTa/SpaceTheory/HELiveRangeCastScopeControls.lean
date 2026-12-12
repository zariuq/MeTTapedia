module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveIndexedRangeAgenda
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReportExtension
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastControls
-- decide evaluates Nat.repr / toString on fresh binder names
import all Init.Data.Repr
import all Init.Data.ToString.Basic

/-!
# An indexed cast through a saved handler and a live parent

The named type space offers an annotation and two incompatible
subtypes. The three diagnostics have a shared fresh name, and run in
reverse offer order through the copied handler. An earlier publication
has already referred to a different variable belonging to the caller.
Two successive casts exercise the agenda theorem with distinct fresh
names in the second cast and the same reached parent throughout.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (run)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session Site)
open HELiveRawBodies
open HERawRangeContinuation (Readback ReturnAction resultSlot)
open HERawTypedPreparation (CastReads Presents)
open HELiveRawPublicReports (RenamedAnswer canonicalWord canonical_word_append_after_extension)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open RawBindingScopeExit (renameFrame)
open TypeReadSupply (Supply)
open IndexedSpaceQuery (NameExtension)
open MachineReports.UpToRenaming (Fixes)
open ScheduledAlternatives (EvalWork EvalAgenda SourceStep)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (base payload site)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedSubtypeCursorControls (view views stable source subject ground external p live first second keep_first keep_second)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastControls (limits request observed rejected word reached_read)

protected abbrev State := Session Unit Nat
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (State)
private abbrev Job := ExpressionCollection.Job (Work Bool Nat) Atom Answer
protected def caller := site.withTypeContext true
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (caller)
protected def atContext (named : Bool) (_ : Unit) : HEImportedRawTypes.Snapshot := if named then view else stable
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (atContext)
protected def reads (depth : Nat) (named : Bool) : CastReads Unit :=
  CastReads.indexedAt (atContext named) () ⟨"type-match"⟩ external "result-type" ground 6 ⟨limits.orderedDepth,depth⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (reads)
protected abbrev scheduled (depth : Nat) := machineInstruction (Parent := Nat) (base 0) .ready (reads depth) 0
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (scheduled)
protected abbrev machine := scheduled limits.sourceDepth

protected def before : State := ⟨(),first,fun address => if address = caller.parent then some ["old"] else none,[],none,[],fun _ => some 4⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (before)
protected def other : State :=
  {before with names := second, parentScope := fun address => if address = caller.parent then some ["moved-old"] else none}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (other)
protected def finished : State := {before with names := observed.2}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (finished)
protected def noCaller : State := {finished with parentScope := fun _ => none}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (noCaller)
def demand := ReturnDemand.atRoot (.var "authored")
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (demand)
protected def armed : PendingRange :=
  ⟨⟨.var "authored",Value.ofAtom subject,.ofAtom (.symbol "NoCompatibleType"),payload true⟩,
    ["only-request"],some 6,[.expose ["old"],.fillPrivate "old"]⟩

protected def prints (raw : HEPullRawCast.Result) : Answer := .raw (resultSlot "old" raw.1,[])
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (prints)
protected def reports := word.reverse.map prints
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (reports)

protected theorem empty_record : Presents Bindings.empty [] := by
  refine ⟨List.nodup_nil,?_,fun _ => rfl⟩
  intro _ member
  cases member
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (empty_record)

protected theorem empty_exit (visible : List String) (value : Value) :
    RawBindingScopeExit.Exits [] visible.contains ⟨[],[]⟩ value value [] := by
  have complete : RawBindingScopeExit.complete [] visible.contains ⟨[],[]⟩ := by
    simp [RawBindingScopeExit.complete,RawBindingScopeExit.names]
  refine .returnToParent complete ?_ (.nil []) .nil
  exact (RawBindingScopeExit.exposes_iff ..).mpr (by
    simp [RawBindingScopeExit.expose,RawBindingScopeExit.departing,RawBindingScopeExit.names,Value.substitute_identity])
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (empty_exit)

private theorem issues_empty_records (types : List Atom) (raw : HEPullRawCast.Result)
    (mem : raw ∈ HEPullRawCast.reports request (.exhausted types)) : raw.2 = Bindings.empty := by
  change raw ∈ types.map (fun actual =>
    (Value.ofAtom (mkError request.original.erase (.badType request.expected actual)),request.before)) at mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  rfl

private theorem completed_reply (state : State) (visible : caller.visible state = some ["old"])
    (raw : HEPullRawCast.Result) (empty : raw.2 = Bindings.empty) :
    EvalWork HELiveRangeCastScopeControls.machine state (.ordinary (.castReturn (caller.withSavedScope HELiveRangeCastScopeControls.armed.scope) raw (.range caller HELiveRangeCastScopeControls.armed.readback)))
      [prints raw] state := by
  have shape : Presents raw.2 [] := empty ▸ empty_record
  have read : Readback HELiveRangeCastScopeControls.armed.readback (raw.1,[]) (resultSlot "old" raw.1,[]) :=
    .expose (HELiveRangeCastScopeControls.empty_exit _ _) (.fill (.done _))
  apply (completed_range_cast_reply_iff (range := HELiveRangeCastScopeControls.armed) (site := caller)).mpr
  refine ⟨[],⟨[],[]⟩,raw.1,[],shape,HELiveRangeCastScopeControls.empty_exit _ _,?_⟩
  exact (completed_range_publication_iff (site := caller) (word := HELiveRangeCastScopeControls.armed.readback)
    (source := (raw.1,[]))).mpr
    ⟨(resultSlot "old" raw.1,[]),["old"],⟨[],[]⟩,_,[],read,visible,HELiveRangeCastScopeControls.empty_exit _ _,rfl,rfl⟩

private theorem completed_order (state : State) (visible : caller.visible state = some ["old"])
    (order : List HEPullRawCast.Result)
    (empty : ∀ raw ∈ order, raw.2 = Bindings.empty) :
    EvalAgenda HELiveRangeCastScopeControls.machine state (castReplyAgenda caller HELiveRangeCastScopeControls.armed order) (order.map prints) state := by
  induction order with
  | nil => exact .empty _
  | cons raw tail ih =>
    exact .cons (completed_reply state visible raw (empty raw List.mem_cons_self))
      (ih fun later mem => empty later (List.mem_cons_of_mem _ mem))

protected theorem chooses : HERawInvocationSyntax.mettaEntryAction Policy.ready.reentry HELiveRangeCastScopeControls.armed.args.received.status
    HELiveRangeCastScopeControls.armed.args.received.erase HELiveRangeCastScopeControls.armed.args.range.erase = .cast := by cbv
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (chooses)

private theorem left_run : EvalWork HELiveRangeCastScopeControls.machine before (.ordinary (HELiveRangeCastScopeControls.armed.enter caller demand [])) reports finished := by
  apply (completed_range_cast_iff chooses).mpr
  refine ⟨Bindings.empty,observed.2,word,empty_record,?_,?_⟩
  · apply (CastReads.casts_exact ..).mpr
    change HEPullRawCast.Read view.read source limits (rangeCastRequest HELiveRangeCastScopeControls.armed demand Bindings.empty) first observed.2 word
    rw [show rangeCastRequest HELiveRangeCastScopeControls.armed demand Bindings.empty = request from by cbv]
    exact reached_read
  · exact completed_order finished rfl word.reverse
      (fun raw member => issues_empty_records rejected raw (List.mem_reverse.mp member))

protected def diagnosticType (answer : Answer) : Option String :=
  match answer.value.erase with
  | .expression [.symbol "Error",_,.expression [.symbol "BadType",_,.expression (.symbol head :: _)]] => some head
  | _ => none
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (diagnosticType)

theorem the_reached_cast_reports_each_diagnostic_in_stack_order :
    EvalWork HELiveRangeCastScopeControls.machine before (.ordinary (HELiveRangeCastScopeControls.armed.enter caller demand [])) reports finished ∧
      reports.map diagnosticType = [some "Imported",some "Local",some "Root"] :=
  ⟨left_run,by cbv⟩

theorem the_same_cast_offers_cannot_finish_without_the_reached_parent {answer : List Answer} {after : State} :
    ¬ EvalAgenda HELiveRangeCastScopeControls.machine noCaller (castReplyAgenda caller HELiveRangeCastScopeControls.armed word.reverse) answer after := by
  intro ran
  cases order : word.reverse with
  | nil =>
    have lengthEq := congrArg List.length order
    rw [List.length_reverse,HEIndexedRawCastControls.exhausted_diagnostics_keep_the_local_and_imported_types_in_order.2] at lengthEq
    cases lengthEq
  | cons first later =>
    rw [order] at ran
    cases ran with
    | cons occurrence _ =>
      obtain ⟨_,_,value,frame,_,_,inner⟩ := (completed_range_cast_reply_iff (range := HELiveRangeCastScopeControls.armed) (site := caller)).mp occurrence
      obtain ⟨_,_,_,_,_,_,visible,_,_,_⟩ := (completed_range_publication_iff (source := (value,frame))).mp inner
      have missing : caller.visible noCaller = none := rfl
      rw [missing] at visible
      cases visible

protected def earlierRaw : HERawEquationEntry.Result := (.expression .held [.symbol "Already",.var "old"],[])
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (earlierRaw)
protected def earlier : List Answer := [.raw earlierRaw]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (earlier)
protected def otherEarlier : List Answer := [.raw (earlierRaw.1.rename p,renameFrame p earlierRaw.2)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (otherEarlier)
protected def authored : List String := ["authored"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (authored)
protected def requestedKeys : List String := ["old"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (requestedKeys)

private theorem known : HELiveRangeCastScopeControls.armed.returnNames (caller.visible before) ⊆ live ++ HELiveRangeCastScopeControls.armed.scope := by
  have mentions : HELiveRangeCastScopeControls.armed.returnNames (caller.visible before) = ["only-request","old","old","old"] := by cbv
  have kept : live ++ HELiveRangeCastScopeControls.armed.scope = ["authored","old","only-request"] := by cbv
  rw [mentions,kept]
  intro name member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢
  tauto

private theorem already_published : HECanonicalReports.traceNames
    ((HELiveRawPublicReports.word .ready requestedKeys earlier).map fun report => [report]) ⊆ live ++ HELiveRangeCastScopeControls.armed.scope := by
  have mentions : HECanonicalReports.traceNames
      ((HELiveRawPublicReports.word .ready requestedKeys earlier).map fun report => [report]) = ["old","old","old"] := by cbv
  rw [mentions]
  intro name member
  have same : name = "old" := by simpa using member
  subst name
  exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem the_indexed_range_appends_to_the_existing_canonical_word :
    ∃ (q : Equiv.Perm String) (reached : List String) (required : Nat) (otherIssued : Supply),
      NameExtension p (live ++ HELiveRangeCastScopeControls.armed.scope) q reached ∧ reached.map q ⊆ otherIssued.used ∧
      ∀ depth, required ≤ depth → ∃ replies, List.Forall₂ (RenamedAnswer q) reports replies ∧
        Relation.ReflTransGen (SourceStep (scheduled depth))
          ⟨other,[.ordinary ((HELiveRangeCastScopeControls.armed.rename p).enter caller (demand.rename p) (renameFrame p []))],otherEarlier⟩
          ⟨{other with names := otherIssued},[],otherEarlier ++ replies⟩ ∧
        canonicalWord .ready authored (requestedKeys.map p) (otherEarlier ++ replies) =
          canonicalWord .ready authored requestedKeys (earlier ++ reports) := by
  have paired : HEImportedRawTypes.RelatedViews (atContext caller.typeContext before.ambient)
      (atContext caller.typeContext other.ambient) := views
  obtain ⟨q,reached,required,_,otherIssued,growth,_,pairedSupply,_,replay⟩ :=
    completed_indexed_symbol_range_cast_related (right := caller) (second := other)
      atContext ⟨"type-match"⟩ external "result-type" "result-type" ground 6 limits p live "task"
      paired (by cbv) chooses (by cbv) known keep_first keep_second left_run
  refine ⟨q,reached,required,otherIssued,growth,pairedSupply,?_⟩
  intro depth enough
  obtain ⟨replies,ran,agrees⟩ := replay depth enough
  refine ⟨replies,agrees,ran.to_source_run [] otherEarlier,?_⟩
  have fixed : Fixes (↑authored.toFinset : Set String) p := by
    intro name member
    have same : name = "authored" := by simpa [authored] using member
    subst name
    cbv
  have authoredLive : authored ⊆ live ++ HELiveRangeCastScopeControls.armed.scope := fun _ member =>
    List.mem_append_left _ (List.mem_append_left ["old"] member)
  have keysLive : requestedKeys ⊆ live ++ HELiveRangeCastScopeControls.armed.scope := fun _ member =>
    List.mem_append_left _ (List.mem_cons_of_mem "authored" member)
  have earlierAgrees : List.Forall₂ (RenamedAnswer p) earlier otherEarlier :=
    .cons (.raw ⟨rfl,RawBindingScopeExit.graph_reads_renamed p earlierRaw.2⟩) .nil
  exact canonical_word_append_after_extension .ready authored requestedKeys growth fixed authoredLive keysLive
    already_published earlierAgrees agrees

protected def queuedNames := live ++ HELiveRangeCastScopeControls.armed.scope
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (queuedNames)
protected def queuedStart : State := {before with names := ⟨queuedNames,first.next⟩}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (queuedStart)
protected def queuedOther : State := {other with names := ⟨queuedNames.map p,second.next⟩}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (queuedOther)
protected def queuedEntry : SymbolCastEntry .ready := ⟨⟨HELiveRangeCastScopeControls.armed,demand,[]⟩,"task",by cbv,chooses⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (queuedEntry)
protected def queued := [queuedEntry,queuedEntry]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (queued)

protected def queried (state : State) := (run view.read (HEPullRawCast.plan source limits request 30 state.names)).answer
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (queried)

protected def declinedTypes (state : State) : List Atom :=
  match (queried state).1 with
  | .decided (.exhausted types) => types
  | _ => []
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (declinedTypes)

protected def queriedWord (state : State) := HEPullRawCast.reports request (.exhausted (declinedTypes state))
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (queriedWord)
protected def afterQuery (state : State) : State := {state with names := (queried state).2}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (afterQuery)
protected def queryReports (state : State) := (queriedWord state).reverse.map prints
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (queryReports)

private theorem completed_query (state : State) (atCaller : caller.visible state = some ["old"])
    (exhausted : (queried state).1 = .decided (.exhausted (declinedTypes state))) :
    EvalWork HELiveRangeCastScopeControls.machine state (symbolCastJob caller queuedEntry) (queryReports state) (afterQuery state) := by
  apply (completed_range_cast_iff (range := HELiveRangeCastScopeControls.armed) (demand := demand) (site := caller) chooses).mpr
  refine ⟨Bindings.empty,(queried state).2,queriedWord state,empty_record,?_,?_⟩
  · apply (CastReads.casts_exact ..).mpr
    change HEPullRawCast.Read view.read source limits (rangeCastRequest HELiveRangeCastScopeControls.armed demand Bindings.empty)
      state.names (queried state).2 (queriedWord state)
    rw [show rangeCastRequest HELiveRangeCastScopeControls.armed demand Bindings.empty = request from by cbv]
    exact (HEPullRawCast.read_exact ..).mpr ⟨30,.exhausted (declinedTypes state),Prod.ext exhausted rfl,rfl⟩
  · exact completed_order (afterQuery state) atCaller (queriedWord state).reverse
      (fun raw member => issues_empty_records (declinedTypes state) raw (List.mem_reverse.mp member))

protected def onceQueried := afterQuery queuedStart
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (onceQueried)
protected def twiceQueried := afterQuery onceQueried
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (twiceQueried)
protected def bothWords := queryReports queuedStart ++ queryReports onceQueried
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (bothWords)

private theorem completed_queue :
    EvalAgenda HELiveRangeCastScopeControls.machine queuedStart (queued.map (symbolCastJob caller)) bothWords twiceQueried := by
  have later : EvalAgenda HELiveRangeCastScopeControls.machine onceQueried [symbolCastJob caller queuedEntry]
      (queryReports onceQueried) twiceQueried := by
    simpa only [List.append_nil] using
      EvalAgenda.cons (completed_query onceQueried rfl (by cbv)) (.empty twiceQueried)
  exact .cons (completed_query queuedStart rfl (by cbv)) later

private theorem waiting_known : queued.flatMap (fun entry => entry.1.names) ⊆ queuedNames := by
  have enough : queued.flatMap (fun entry => entry.1.names) =
      ["authored","only-request","old","old","authored","authored",
       "authored","only-request","old","old","authored","authored"] := by cbv
  rw [enough,show queuedNames = ["authored","old","only-request"] from by cbv]
  intro name member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢
  tauto

theorem two_indexed_casts_preserve_the_six_reports_in_agenda_order :
    bothWords.map diagnosticType = [some "Imported",some "Local",some "Root",some "Imported",some "Local",some "Root"] ∧
    onceQueried.names.next < twiceQueried.names.next ∧
    ∃ (q : Equiv.Perm String) (reached : List String) (required : Nat) (otherLast : State),
      NameExtension p queuedNames q reached ∧ HELiveRawPublicReports.RawWordSupported reached bothWords ∧
      ∀ depth, required ≤ depth → ∃ replies, EvalAgenda (scheduled depth) queuedOther
        ((queued.map ((symbolCastCoordinates .ready).rename p)).map (symbolCastJob caller)) replies otherLast ∧
        HELiveRawPublicReports.word .ready (requestedKeys.map p) replies =
          (HELiveRawPublicReports.word .ready requestedKeys bothWords).map (HECanonicalReports.renameReport q) := by
  have initial : RangeCastWorlds caller caller () () p queuedNames queuedStart queuedOther :=
    ⟨rfl,rfl,by cbv,fun _ member => List.mem_append_left _ (List.mem_cons_of_mem _ member),fun _ h => h,fun _ h => h⟩
  have keyKnown : requestedKeys ⊆ queuedNames := fun _ member =>
    List.mem_append_left _ (List.mem_cons_of_mem _ member)
  obtain ⟨q,reached,required,otherLast,growth,_,supported,replay⟩ :=
    indexed_symbol_range_agenda_related (env := base 0) (bounds := 0) atContext ⟨"type-match"⟩ external
      "result-type" "result-type" ground 6 limits caller caller () () views queued p queuedNames requestedKeys
      keyKnown waiting_known initial completed_queue
  have advances : decide (onceQueried.names.next < twiceQueried.names.next) = true := by cbv
  exact ⟨by cbv,of_decide_eq_true advances,q,reached,required,otherLast,growth,supported,replay⟩

protected def laterReadback : RangeCastEntry :=
  {queuedEntry.1 with range := {HELiveRangeCastScopeControls.armed with readback := [.expose ["old"],.fillPrivate "waiting-binder"]}}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (laterReadback)

protected def changingOnlyTheWaitingBinder : Equiv.Perm String := Equiv.swap "waiting-binder" "unrelated"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (changingOnlyTheWaitingBinder)

theorem preserving_the_published_word_does_not_preserve_a_pending_binder :
    (HELiveRawPublicReports.word .ready requestedKeys earlier).map (HECanonicalReports.renameReport changingOnlyTheWaitingBinder) =
      HELiveRawPublicReports.word .ready requestedKeys earlier ∧
    (laterReadback.rename changingOnlyTheWaitingBinder).range.readback ≠ laterReadback.range.readback := by
  refine ⟨by cbv,?_⟩
  intro same
  have binder := congrArg (List.flatMap ReturnAction.names) same
  change ["old","unrelated"] = ["old","waiting-binder"] at binder
  exact (by decide : (["old","unrelated"] : List String) ≠ ["old","waiting-binder"]) binder

#print axioms the_reached_cast_reports_each_diagnostic_in_stack_order
#print axioms the_same_cast_offers_cannot_finish_without_the_reached_parent
#print axioms the_indexed_range_appends_to_the_existing_canonical_word
#print axioms two_indexed_casts_preserve_the_six_reports_in_agenda_order
#print axioms preserving_the_published_word_does_not_preserve_a_pending_binder

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls
