import Mettapedia.Languages.MeTTa.SpaceTheory.HERawTypedPreparation
import Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedRawTypeReturnOnTransform

/-!
# One ordered Transform path from raw selection to the late `BadType`

The scope exits use the same operand requests and parent names as the
preparatory control. Each class partition is licensed at its reached raw
record. After the tail exposure the last cast can enter ordinary control;
the remainder uses the ordinary argument, call and publication rules.
-/

set_option autoImplicit false
set_option maxRecDepth 1600
set_option maxHeartbeats 1200000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedRawTypeFromSelection

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open HEReachedRawTypeCycle (call cyclic firstDomain secondDomain space literal_applicability_selects_the_cycle)
open HEReachedRawTypeReturn (headRecord beforeHeadReturn afterHeadReturn headReturn argumentsReturn
  firstCastRecord beforeFirstReturn afterFirstReturn firstReturn tailReturn exposedFirst savedSecond reachedSecond
  head_scope_reads_the_selected_cast_record first_scope_reads_the_actual_first_cast selected_head_covered_singleton
  first_operand_covered_singleton the_late_error_is_a_completed_cast_in_scope every_completed_second_cast_keeps_the_frame_empty
  badReply)
open Spec.Eval (SelectedTypePolicy IsEmptyOrErrorRel IsErrorRel invocationTypeScope)
open Spec.Eval.Entry (Value Rel)
open Spec.Eval.Completed (Policy Result scopedLookup rawResult)
open RecursiveTasks.Contextual (Continuation Control WorldConfiguration)
open HERawTypedPreparation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Mettapedia.Machines.ProgressObservation (observePath)

private def site : Site := ⟨[], [], .active, .symbol "weave", [.symbol "a", .symbol "b"], Atom.undefinedType⟩
private def signature : SelectedTypePolicy :=
  ⟨HEReachedRawTypeCycle.arrow, [firstDomain, secondDomain], Atom.atomType, rfl⟩
private def job : Job := ⟨site, signature⟩
private def pickedHead : Value := .symbol "weave"
private def pickedFirst : Value := .symbol "a"
private def first : Request := ⟨pickedFirst, .ofAtom exposedFirst⟩
private def saved : Request := ⟨.symbol "b", .ofAtom savedSecond⟩
private def last : Request := ⟨.symbol "b", .ofAtom reachedSecond⟩

private def emits : FramedPreparation.Instruction Unit Work (Control Space) Continuation :=
  Move (fun _ => space) scopedLookup .ready none

def machine := FramedPreparation.machine HEReachedRawTypeReturnOnTransform.machine emits

private def preparing (work : Work) : Config Unit (Work ⊕ Control Space) Continuation Result := ⟨(), .inl work, [], []⟩

private theorem proceed {current next : Work} (step : emits () current [] () (.inl next) []) :
    machine.Step (preparing current) (preparing next) :=
  FramedPreparation.preparation_step step [] []

private theorem original_entry : Rel Policy.ready.reentry site.readiness site.expression.erase site.expected .interpret := by
  simp only [site, Site.expression, Value.erase, List.map_cons, List.map_nil, Policy.ready]
  refine .expression (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty])
    (by decide +kernel) (.inr rfl)

private theorem symbol_entry (name : String) (expected : Atom) (nonEmpty : name ≠ "Empty")
    (typed : ¬ (expected = Atom.atomType ∨ expected = Atom.symbolType ∨ Atom.symbolType = Atom.variableType)) :
    Rel .reuse .active (.symbol name) expected .cast := by
  refine .cast (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty, nonEmpty]) (.symbol name) typed (.inl ⟨name,rfl⟩) ?_
  intro impossible
  cases impossible

private theorem particular_selection : emits () (.select site Bindings.empty 13) [] () (.inl (.head job cyclic)) [] := by
  have family : getAtomTypes space site.operator.erase = [HEReachedRawTypeCycle.arrow] := by cbv
  have expression : site.expression.erase = call := by cbv
  have demand : site.expected = Atom.undefinedType := rfl
  have parsed : FirstSuccessRecursiveStrategy.readPolicy HEReachedRawTypeCycle.arrow = some signature := by cbv
  refine .selected original_entry ?_ ?_ rfl
  · rw [family, expression, demand]
    exact FirstSuccessRecursiveStrategy.selectionReady_selected parsed
      (by decide +kernel) literal_applicability_selects_the_cycle.1 []
  · rw [family, expression, demand]
    exact .selected (remaining := []) parsed literal_applicability_selects_the_cycle.1

private theorem particular_head_cast : emits () (.head job cyclic) [] () (.inl (.headReturned job pickedHead headRecord)) [] := by
  refine .castHead ?_ ?_
  · simpa only [job, site, Policy.ready, Value.status, Value.erase, signature] using
      (symbol_entry "weave" HEReachedRawTypeCycle.arrow (by decide +kernel) (by decide +kernel))
  · let captured := invocationTypeScope (aroundPending job job.site.operator (requests job))
      (job.signature.functionType :: job.site.live) (.symbol "weave") signature.functionType cyclic
    have inventory : captured =
        ["x", "y", "y", "x", "x", "y", "y", "x", "x", "y", "y", "x", "x", "u", "y", "v", "y", "u", "x", "v"] := by
      dsimp only [captured]
      cbv
    have checked := selected_head_covered_singleton captured (by rw [inventory]; decide +kernel)
      (by rw [inventory]; decide +kernel)
    simpa only [castLookup, scopedLookup, captured, job, site, Value.erase, signature] using checked

private theorem head_classes : Presents headRecord beforeHeadReturn := by
  refine ⟨by decide +kernel, ?_, head_scope_reads_the_selected_cast_record⟩
  intro group present
  simp only [beforeHeadReturn, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl <;> decide +kernel

private theorem first_classes : Presents firstCastRecord beforeFirstReturn := by
  refine ⟨by decide +kernel, ?_, first_scope_reads_the_actual_first_cast⟩
  intro group present
  simp only [beforeFirstReturn, List.mem_singleton] at present
  cases present
  decide +kernel

private theorem empty_classes : Presents Bindings.empty [] := by
  exact ⟨by decide, fun _ impossible => False.elim (List.not_mem_nil impossible), fun _ => rfl⟩

private theorem particular_head_return : emits () (.headReturned job pickedHead headRecord) [] ()
    (.inl (.exposeHead job pickedHead afterHeadReturn)) [] := by
  refine .returnHead (schedule := headReturn) head_classes ((RawBindingScopeExit.exit_exact ..).mpr ?_)
  cbv

private theorem particular_exposure : emits () (.exposeHead job pickedHead afterHeadReturn) [] ()
    (.inl (.operands job pickedHead [] [first,saved] Bindings.empty)) [] := by
  refine .exposeArguments (schedule := argumentsReturn) ((RawBindingScopeExit.exit_exact ..).mpr ?_) empty_classes
  cbv

private theorem particular_first_cast : emits () (.operands job pickedHead [] [first,saved] Bindings.empty) [] ()
    (.inl (.operandReturned job pickedHead [] [saved] pickedFirst firstCastRecord)) [] := by
  refine .castEarlier ?_ ?_
  · simpa only [first, pickedFirst, Policy.ready, Value.status, Value.erase, Value.erase_ofAtom] using
      (symbol_entry "a" exposedFirst (by decide +kernel) (by decide +kernel))
  · let captured := invocationTypeScope (aroundPending job pickedHead [saved]) job.site.live (.symbol "a") exposedFirst Bindings.empty
    have inventory : captured = ["v", "u", "u", "v"] := by dsimp only [captured]; cbv
    have checked := first_operand_covered_singleton captured (by rw [inventory]; decide +kernel)
    simpa only [castLookup, scopedLookup, first, pickedFirst, Value.erase, Value.erase_ofAtom] using checked

private theorem particular_first_return : emits () (.operandReturned job pickedHead [] [saved] pickedFirst firstCastRecord)
    [] () (.inl (.exposeTail job pickedHead [pickedFirst] [saved] afterFirstReturn)) [] := by
  refine .returnOperand (schedule := firstReturn) first_classes ((RawBindingScopeExit.exit_exact ..).mpr ?_)
  cbv

private theorem particular_tail : emits () (.exposeTail job pickedHead [pickedFirst] [saved] afterFirstReturn)
    [] () (.inl (.operands job pickedHead [pickedFirst] [last] Bindings.empty)) [] := by
  refine .exposeArgumentsTail (schedule := tailReturn) ((RawBindingScopeExit.exit_exact ..).mpr ?_) empty_classes
  cbv

private theorem ready_last : FinalFrameSafe space
    (castLookup scopedLookup space job.site.live job.site.scope last.operand last.demand.erase Bindings.empty) last := by
  refine ⟨⟨badReply, ?_⟩, ?_⟩
  · have checked := the_late_error_is_a_completed_cast_in_scope
      (invocationTypeScope job.site.scope job.site.live (.symbol "b") reachedSecond Bindings.empty) (by decide +kernel)
    simpa only [castLookup, scopedLookup, last, Value.erase, Value.erase_ofAtom] using checked
  · intro reports cast
    apply every_completed_second_cast_keeps_the_frame_empty
      (scope := invocationTypeScope job.site.scope job.site.live (.symbol "b") reachedSecond Bindings.empty)
    simpa only [castLookup, scopedLookup, last, Value.erase, Value.erase_ofAtom] using cast

private theorem particular_entry : machine.Step (preparing (.operands job pickedHead [pickedFirst] [last] Bindings.empty))
    (FramedPreparation.ordinaryConfig Work (toWorldConfig HEReachedRawTypeReturnOnTransform.initial)) := by
  have handed : emits () (.operands job pickedHead [pickedFirst] [last] Bindings.empty) [] ()
      (.inr (.work (.arguments job.site.live job.site.scope [last.ordinary] Spec.Eval.Completed.Frame.empty)))
      (assemble job pickedHead [pickedFirst]) := by
    refine Move.enterLast (view := fun (_ : Unit) => space) (provider := scopedLookup) (policy := .ready)
      (world := ()) (job := job) (head := pickedHead) (completed := [pickedFirst]) (final := last) ?_ ready_last
    simpa only [last, Policy.ready, Value.erase, Value.status, Value.erase_ofAtom] using
      (symbol_entry "b" reachedSecond (by decide +kernel) (by decide +kernel))
  have moved := FramedPreparation.preparation_step
    (ordinary := HEReachedRawTypeReturnOnTransform.machine) handed [] []
  have coincides :
      (⟨(), .inr (.work (.arguments job.site.live job.site.scope [last.ordinary] Spec.Eval.Completed.Frame.empty)),
        assemble job pickedHead [pickedFirst] ++ [], []⟩ : Config Unit (Work ⊕ Control Space) Continuation Result) =
      FramedPreparation.ordinaryConfig Work (toWorldConfig HEReachedRawTypeReturnOnTransform.initial) := by cbv
  rw [coincides] at moved
  exact moved

def start : Config Unit (Work ⊕ Control Space) Continuation Result := preparing (.select site Bindings.empty 13)

theorem preparation_reaches_the_ordinary_argument_continuation :
    Relation.ReflTransGen machine.Step start
      (FramedPreparation.ordinaryConfig Work (toWorldConfig HEReachedRawTypeReturnOnTransform.initial)) := by
  apply Relation.ReflTransGen.tail _ particular_entry
  apply Relation.ReflTransGen.tail _ (proceed particular_tail)
  apply Relation.ReflTransGen.tail _ (proceed particular_first_return)
  apply Relation.ReflTransGen.tail _ (proceed particular_first_cast)
  apply Relation.ReflTransGen.tail _ (proceed particular_exposure)
  apply Relation.ReflTransGen.tail _ (proceed particular_head_return)
  apply Relation.ReflTransGen.tail _ (proceed particular_head_cast)
  exact Relation.ReflTransGen.single (proceed particular_selection)

private def finished : WorldConfiguration Space Unit :=
  ⟨(),space,.returning [],[],[HEReachedRawTypeReturnOnTransform.reported]⟩

theorem selection_through_publication_is_one_transform_path :
    ∃ (firstStore lastStore : Fired machine) (path : Quiver.Path firstStore lastStore),
      Represents firstStore start ∧ Represents lastStore (FramedPreparation.ordinaryConfig Work (toWorldConfig finished)) ∧
      observePath (publication machine) path = [HEReachedRawTypeReturnOnTransform.reported] ∧
      (observePath (publication machine) path).map rawResult = badReply := by
  let ordinary := HEReachedRawTypeReturnOnTransform.machine
  have localOrdinary : ordinary.Local :=
    he_world_local space HEReachedRawTypeReturnOnTransform.environment.arguments
  have reached := RecursiveExecution.Contextual.Stateful.source_to_finished
    HEReachedRawTypeReturnOnTransform.reached_cast_and_saved_stack_have_a_source_run
  have remains : Relation.ReflTransGen ordinary.Step
      (toWorldConfig HEReachedRawTypeReturnOnTransform.initial) (toWorldConfig finished) :=
    ((he_world_framed_path_iff HEReachedRawTypeReturnOnTransform.initial finished
      HEReachedRawTypeReturnOnTransform.environment.arguments).mp reached).2
  obtain ⟨firstStore,lastStore,path,before,after,observed⟩ :=
    FramedPreparation.prepared_path_fires (prepare := emits) localOrdinary
      preparation_reaches_the_ordinary_argument_continuation remains
  have word : observePath (publication machine) path = [HEReachedRawTypeReturnOnTransform.reported] := observed
  refine ⟨firstStore,lastStore,path,before,after,word,?_⟩
  rw [word]
  cbv

theorem returning_to_the_old_cyclic_state_cannot_handoff {out : Control Space} {push : List Continuation} :
    ¬emits () (.operands job pickedHead [pickedFirst] [last] cyclic) [] () (.inr out) push :=
  last_nonempty_cannot_handoff (by decide +kernel)

theorem uninspected_applicability_does_not_commit {out : Work ⊕ Control Space} {push : List Continuation} :
    ¬emits () (.select site Bindings.empty 0) [] () out push :=
  uncovered_cannot_select (by cbv)

private def splitPayload : Value := .ofAtom (HEReachedRawTypeCycle.unary "F" (.var "u"))
private def singleX : RawBindingScopeExit.Class := ⟨["x"], "x", some splitPayload⟩
private def splitHead : RawBindingScopeExit.Frame :=
  [singleX, ⟨["v"],"v",some splitPayload⟩, ⟨["hx"],"hx",some splitPayload⟩] ++ beforeHeadReturn.tail

/-- Duplicating an assignment for each alias preserves every immediate
lookup, but changes which names share the payload on departure. -/
theorem equal_lookups_do_not_license_a_split_alias_class :
    (∀ name, (RawBindingReadout.ofRecord headRecord).lookup name = (RawBindingScopeExit.graph splitHead).lookup name) ∧
      ¬Presents headRecord splitHead := by
  constructor
  · have same : RawBindingScopeExit.graph splitHead = RawBindingScopeExit.graph beforeHeadReturn := by cbv
    intro name
    rw [same]
    exact head_scope_reads_the_selected_cast_record name
  · intro alleged
    have first := alleged.partition singleX (by simp [splitHead])
    have wrongShape : ¬ singleX.members.Perm (headRecord.eqClassOrdered singleX.representative) := by decide +kernel
    exact wrongShape first.2

#print axioms preparation_reaches_the_ordinary_argument_continuation
#print axioms selection_through_publication_is_one_transform_path
#print axioms returning_to_the_old_cyclic_state_cannot_handoff
#print axioms uninspected_applicability_does_not_commit
#print axioms equal_lookups_do_not_license_a_split_alias_class

end Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedRawTypeFromSelection
