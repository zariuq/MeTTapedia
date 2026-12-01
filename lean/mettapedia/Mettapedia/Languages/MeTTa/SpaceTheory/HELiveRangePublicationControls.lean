import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeEntry
import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls
import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls

/-!
# A checked range can finish privately before the caller returns

The generated Atom demand delivers an active expression that the
outer Symbol demand would interpret. The returned occurrence still
needs the outer caller's reached scope and publication boundary.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1800

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangePublicationControls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session Site)
open HELiveRawBodies
open HERawRangeContinuation (Args Resumption Readback chain evalOperand)
open HERawFunctionFrames (Cursor)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open RawBindingScopeExit (Class Frame Schedule)
open HELiveRawPublicReports (RenamedAnswer canonicalWord)
open ScheduledAlternatives (EvalWork SourceStep)
open private base casts payload site from Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls

private abbrev ThisSite := Site Bool Nat
private abbrev State := Session Unit Nat
private abbrev Task := Work Bool Nat
private abbrev Job := ExpressionCollection.Job Task Atom Answer
private abbrev machine := machineInstruction (Parent := Nat) (base 10) .ready casts 0

private def caller : ThisSite := site.withTypeContext true
private def received : Value := .expression .active [.symbol "Reply",.expression .held [.symbol "Keep",.var "outer"]]
private def classes : Frame := [⟨["outer"],"outer",none⟩]
private def retain : Schedule := ⟨["outer"],[]⟩
private def call : HERawEquationEntry.Call :=
  ⟨.expression .active [.symbol "f",.var "outer"],Atom.atomType,[],["outer"],[]⟩
private def outerDemand := ReturnDemand.ofCall call Atom.symbolType
private def token := (base 10).rangeReturnToken
private def saved := chain ⟨"result","returned"⟩ call (payload true) token ["outer"]
private def atAddress : List String := saved.scope ++ ["arrived"]
private def cursor : Cursor := ⟨evalOperand call (payload true),saved.scope,[],.rangeResult saved 0⟩
private def resumed : Resumption := ⟨⟨call.reduced,received,.ofAtom Atom.atomType,payload true⟩,"returned",token⟩
private def layout := resumed.layout saved.scope atAddress
private def callerState (visible : Option (List String)) : State :=
  {ambient := (), names := ⟨["result","returned","outer"],5⟩, parentScope := fun _ => visible,
    sharedScopes := [atAddress], parentSourceDepth := fun _ => some 4}
private def checked (visible : Option (List String)) :=
  prepareRangeCheck caller resumed layout classes (callerState visible)
private def ready := callerState (some ["outer"])
private def missing := callerState none
private def initial : Job := .ordinary (.functionValue caller outerDemand cursor received classes)
private def reported : Answer := .raw (received,classes)

private theorem kept_at_arrival (visible : Option (List String)) :
    cursor.Exits (callerState visible).sharedScopes classes retain received received classes :=
  (RawBindingScopeExit.exit_exact ..).mpr (by cbv)

private theorem resumes (visible : Option (List String)) :
    resumeRange (base 10) caller outerDemand saved 0 received classes (callerState visible) =
      some (.rangeCheck caller outerDemand (checked visible).1 classes,(checked visible).2) := by
  apply resume_range_exact.mpr
  exact ⟨resumed,layout,by cbv,rfl,prepare_checked_range (by cbv)⟩

private theorem entered (visible : Option (List String)) :
    (checked visible).1.guard (base 10).maxStackDepth = .enter := rfl

private theorem delivers (visible : Option (List String)) :
    HERawInvocationSyntax.mettaEntryAction Policy.ready.reentry (checked visible).1.args.received.status
      (checked visible).1.args.received.erase (checked visible).1.args.range.erase = .deliver := by cbv

private theorem private_word (visible : Option (List String)) :
    Readback (checked visible).1.readback (received,classes) (received,classes) :=
  HERawRangeContinuation.readback_of_fixed_word (by cbv)

private theorem kept_at_caller :
    RawBindingScopeExit.Exits classes (["outer"] : List String).contains retain received received classes :=
  (RawBindingScopeExit.exit_exact ..).mpr (by cbv)

private theorem readback_publishes :
    EvalWork machine (checked (some ["outer"])).2
      (.ordinary (.rangeReadback caller (checked (some ["outer"])).1.readback received classes))
      [reported] (checked (some ["outer"])).2 :=
  completed_range_publication_iff.mpr ⟨(received,classes),["outer"],retain,received,classes,
    private_word _,rfl,kept_at_caller,rfl,rfl⟩

theorem the_decoded_atom_demand_and_live_caller_return_the_marked_occurrence :
    HERawInvocationSyntax.mettaEntryAction Policy.ready.reentry received.status received.erase outerDemand.expected = .interpret ∧
      EvalWork machine ready initial [reported] (checked (some ["outer"])).2 := by
  refine ⟨by cbv,(completed_range_arrival_iff (saved := saved) (address := 0) rfl rfl).mpr ?_⟩
  refine ⟨retain,received,classes,_,_,kept_at_arrival _,resumes _,?_⟩
  exact (completed_checked_delivery_iff (entered _) (delivers _)).mpr readback_publishes

theorem a_successful_private_check_cannot_publish_through_a_missing_caller
    {reports : List Answer} {after : State} : ¬ EvalWork machine missing initial reports after := by
  intro ran
  obtain ⟨schedule,projected,kept,next,reached,exits,opened,continued⟩ :=
    (completed_range_arrival_iff (saved := saved) (address := 0) rfl rfl).mp ran
  have localExit : RawBindingScopeExit.Exits classes atAddress.contains schedule received projected kept := exits
  have covers : ∀ name ∈ RawBindingScopeExit.names classes, atAddress.contains name = true := by
    intro name member
    simp [classes,RawBindingScopeExit.names] at member
    subst name
    rfl
  have fixedProjection : projected = received ∧ kept = classes :=
    ((RawBindingScopeExit.exits_retaining_all_iff covers).mp localExit).2
  obtain ⟨rfl,rfl⟩ := fixedProjection
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((resumes none).symm.trans opened))
  have read := (completed_checked_delivery_iff (entered none) (delivers none)).mp continued
  obtain ⟨_,_,_,_,_,_,unavailable,_,_,_⟩ := (completed_range_publication_iff (source := (received,classes))).mp read
  cases unavailable

theorem the_nested_return_retains_its_occurrence_without_publishing :
    SourceStep machine
      ⟨ready,[.collect received.erase [.ordinary (.returnValue caller received classes)] [reported] (.selected none)],[reported]⟩
      ⟨ready,[.collect received.erase [] [reported,reported] (.selected none)],[reported]⟩ :=
  return_to_collector [] [] received.erase [reported] [reported] none rfl kept_at_caller

private def p : Equiv.Perm String := Equiv.swap "outer" "renamed-outer"
private def other : State := { (checked (some ["outer"])).2 with parentScope := fun _ => some ["renamed-outer"] }
private def moved : Answer := .raw (received.rename p, RawBindingScopeExit.renameFrame p classes)

theorem a_second_occurrence_keeps_the_ordinal_of_its_earlier_alias :
    ∃ added,
      Relation.ReflTransGen (SourceStep machine)
        ⟨other,[.ordinary (.rangeReadback caller ((checked (some ["outer"])).1.readback.map
          (HERawRangeContinuation.ReturnAction.rename p)) (received.rename p) (RawBindingScopeExit.renameFrame p classes))],
          [moved]⟩
        ⟨other,[],moved :: added⟩ ∧
      canonicalWord .ready [] ["renamed-outer"] (moved :: added) =
        canonicalWord .ready [] ["outer"] [reported,reported] := by
  have prior : List.Forall₂ (RenamedAnswer p) [reported] [moved] :=
    .cons (.raw ⟨rfl,RawBindingScopeExit.graph_reads_renamed p classes⟩) .nil
  exact range_appends_canonical_report (source := (received,classes)) (second := other) (right := caller)
    p [] ["outer"] (by simp [MachineReports.UpToRenaming.Fixes]) [] prior (by cbv) readback_publishes

private def interpreted : PendingRange :=
  let pending := (checked (some ["outer"])).1
  {pending with args := {pending.args with range := .ofAtom Atom.symbolType}}

theorem an_interpreted_range_really_opens_a_private_child :
    (∃ region, Opens .ready (base 10).dispatch ready (interpreted.enter caller outerDemand classes) region ready ∧
      region.completion = .selected (some (.collectedEntry (.range caller interpreted.readback)))) ∧
    ∀ offers reached,
      ¬ Instruction (base 10) .ready casts 0 (interpreted.enter caller outerDemand classes) ready offers reached := by
  have chooses : HERawInvocationSyntax.mettaEntryAction Policy.ready.reentry interpreted.args.received.status
      interpreted.args.received.erase interpreted.args.range.erase = .interpret := by cbv
  constructor
  · let target := Destination.range caller interpreted.readback
    let child := written .active (.symbol "Reply") [.expression .held [.symbol "Keep",.var "outer"]]
      Atom.symbolType (interpreted.args.invocation.erase :: outerDemand.live)
    refine ⟨⟨received.erase,[.select (caller.withSavedScope interpreted.scope) child classes],.selected target.collector⟩,
      ?_,rfl⟩
    unfold PendingRange.enter
    have actual : interpreted.args.received = received := rfl
    have expected : interpreted.args.range.erase = Atom.symbolType := by cbv
    rw [actual,expected] at chooses ⊢
    dsimp only [received,child,target]
    apply Opens.range
    exact chooses
  · intro offers reached direct
    unfold PendingRange.enter at direct
    cases direct with
    | deliver entered => cases chooses.symm.trans entered
    | cast entered _ _ _ => cases chooses.symm.trans entered

#print axioms the_decoded_atom_demand_and_live_caller_return_the_marked_occurrence
#print axioms a_successful_private_check_cannot_publish_through_a_missing_caller
#print axioms the_nested_return_retains_its_occurrence_without_publishing
#print axioms a_second_occurrence_keeps_the_ordinal_of_its_earlier_alias
#print axioms an_interpreted_range_really_opens_a_private_child

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangePublicationControls

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawBodies
open ScheduledAlternatives (EvalWork EvalAgenda Offer)
open private machine entered producer armed frame rangeState checked rawError finalError key record presents failed_read
  subject request casts from Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls

theorem a_reached_range_binding_turns_the_cast_into_the_expected_diagnostic :
    EvalWork machine rangeState (.ordinary (armed.1.enter entered.site producer frame)) [.raw (finalError,[])] checked := by
  refine (completed_range_cast_iff (by cbv)).mpr ⟨record,checked.names,[(rawError,record)],presents,?_,?_⟩
  · have named : entered.site.typeContext = true := by cbv
    have same :
        (⟨armed.1.scope,armed.1.args.invocation.erase :: producer.live,armed.1.args.received,
          armed.1.args.range.erase,record⟩ : HEPullRawCast.Request) = request := by cbv
    rw [named,same]
    exact failed_read
  · apply EvalAgenda.singleton_iff.mpr
    apply completed_range_cast_reply_iff.mpr
    refine ⟨frame,⟨[key],[]⟩,rawError,frame,presents,(RawBindingScopeExit.exit_exact ..).mpr (by cbv),?_⟩
    exact (completed_range_publication_iff (site := entered.site) (word := armed.1.readback)
      (before := checked) (source := (rawError,frame))).mpr
      ⟨(rawError,frame),[],⟨[key],[⟨key,[]⟩]⟩,finalError,[],HERawRangeContinuation.readback_of_fixed_word (by cbv),
        rfl,(RawBindingScopeExit.exit_exact ..).mpr (by cbv),rfl,rfl⟩

theorem cast_offer_stack_reverses_the_word_without_losing_occurrences :
    let destination := Destination.range entered.site armed.1.readback
    let offers := (castReturns entered.site [(subject,record),(subject,record),(rawError,record)] destination).map
      (ExpressionCollection.embedOffer (Original := Mettapedia.Languages.MeTTa.OSLFCore.Atom))
    (offers.filterMap Offer.work?).reverse =
      [.ordinary (.castReturn entered.site (rawError,record) destination),
        .ordinary (.castReturn entered.site (subject,record) destination),
        .ordinary (.castReturn entered.site (subject,record) destination)] ∧
      offers.filterMap Offer.answer? = [] :=
  ⟨rfl,rfl⟩

#print axioms a_reached_range_binding_turns_the_cast_into_the_expected_diagnostic
#print axioms cast_offer_stack_reverses_the_word_without_losing_occurrences

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastControls
