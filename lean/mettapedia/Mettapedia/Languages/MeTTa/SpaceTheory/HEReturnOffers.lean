module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEExecutablePorts
public import Mettapedia.Machines.OrderedProtocol.CheckedCompletion

/-! A returned batch consumes only its nearest continuation. Its offer
handles both ordinary and snapshot continuations without changing the world. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEReturnOffers

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Completed
open RecursiveTasks.Contextual (Continuation)
open ContextualData (continuationData)
open HEFocused (Focus Leaf Parent)
open HENativeOnTransform (Presentation atom answerField)
open HEBodyReturnOnTransform (replyData returnRead returnRule returnPort frameData ambient outcome_exact)
open Mettapedia.GSLT.Compilation.Uniform
open PureContinuationRules (Width)
open StateRulesOnTheStep (fields)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Machines.OrderedProtocol.Completion (SuccessPriorityRel)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FinitePortQueries (Offer listedRelation)

variable {Context World : Type}

abbrev Prepared (services : WorldServices Context World) (p : Policy) (frame : Continuation) (batch : List Result) :=
  { plan : Leaf × List Continuation // HESnapshotEntry.ReturnPlan services p frame batch plan.1 plan.2 }

def compile (services : WorldServices Context World) (p : Policy) (batch : List Result) :
    (frame : Continuation) → Option (Prepared services p frame batch)
  | .collect _ => match ready : services.snapshots with
    | none => none
    | some snapshots => some ⟨(_, _), .collect ⟨snapshots, ready⟩⟩
  | .publish _ => some ⟨(_, _), .ordinary (.publish (SuccessPriorityRel.selects
      (fun value : Result => isErrorAtom value.1.erase) (batch.map (readResult p))))⟩
  | .singleton => some ⟨(_, _), .ordinary .singleton⟩
  | .branches .. => some ⟨(_, _), .ordinary .branches⟩
  | .tupleTail _ => some ⟨(_, _), .ordinary .tupleTail⟩
  | .arguments .. => some ⟨(_, _), .ordinary .arguments⟩
  | .argumentTail _ => some ⟨(_, _), .ordinary .argumentTail⟩
  | .functionHeads .. => some ⟨(_, _), .ordinary .functionHeads⟩
  | .functionAssemble _ => some ⟨(_, _), .ordinary .functionAssemble⟩
  | .diagnostics .. => some ⟨(_, _), .ordinary .diagnostics⟩
  | .boundaryBatch .. => some ⟨(_, _), .ordinary .boundaryBatch⟩
  | .calls .. => some ⟨(_, _), .ordinary .calls⟩
  | .append _ => some ⟨(_, _), .ordinary .append⟩
  | .prepend _ => some ⟨(_, _), .ordinary .prepend⟩

theorem complete {services : WorldServices Context World} {p : Policy} {frame : Continuation} {batch : List Result}
    {body : Leaf} {front : List Continuation} (needed : HESnapshotEntry.ReturnPlan services p frame batch body front) :
    ∃ chosen : Prepared services p frame batch, compile services p batch frame = some chosen ∧ chosen.val = (body, front) := by
  have present : (compile services p batch frame).isSome = true := by
    cases needed with
    | collect ready =>
      obtain ⟨_, available⟩ := ready
      simp only [compile]
      split
      · rename_i disabled
        rw [available] at disabled
        cases disabled
      · rfl
    | ordinary ordinary => cases ordinary <;> rfl
  cases built : compile services p batch frame with
  | none => simp [built] at present
  | some chosen =>
    refine ⟨chosen, rfl, ?_⟩
    obtain ⟨⟨actual, frames⟩, licensed⟩ := chosen
    cases needed with
    | collect _ => cases licensed with
      | collect _ => rfl
      | ordinary impossible => cases impossible
    | ordinary ordinary => cases licensed with
      | ordinary other => exact Prod.ext (other.functional ordinary).1 (other.functional ordinary).2
      | collect _ => cases ordinary

def offerAt (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)
    (frame : Continuation) (batch : List Result) (chosen : Prepared env.services p frame batch)
    (width : Width) (size : chosen.val.2.length = width.slots.length) : Offer (HEControlOnTransform.operations code env p) :=
  ⟨returnPort width, [atom (continuationData frame), answerField batch], replyData chosen.val.1 chosen.val.2, by
    have input : returnRead env.services p width [atom (continuationData frame), answerField batch]
        (replyData chosen.val.1 chosen.val.2) :=
      ⟨frame, batch, _, _, rfl, chosen.property, size, rfl⟩
    cases width <;> exact input⟩

def offers (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)
    (frame : Continuation) (batch : List Result) : List (Offer (HEControlOnTransform.operations code env p)) :=
  match compile env.services p batch frame with
  | none => []
  | some chosen => ([Width.direct, Width.one] : List Width).filterMap fun width =>
    if count : chosen.val.2.length = width.slots.length then some (offerAt code env p frame batch chosen width count) else none

theorem fires_iff (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)
    (frame : Continuation) (batch : List Result) (world : World) (scope : Context) (stack : List Continuation)
    (parents : List (Parent Context)) (emitted : List Result) {physical : Store Expr} (ready : physical.WellFormed)
    (shown : Rows.bagOf physical =
      {HEControlOnTransform.encodeFocus code ⟨world, scope, .returning batch, frame :: stack, parents, emitted⟩})
    (target : Focus Context World) :
    HEExecutablePorts.EncodedFiring code (offers code env p frame batch) physical target ↔
      HEExecutablePorts.Move env p ⟨world, scope, .returning batch, frame :: stack, parents, emitted⟩ target := by
  constructor
  · exact HEExecutablePorts.reflects code env p _ ready shown
  · intro moved
    obtain ⟨body, front, needed, rfl⟩ := (HESnapshotEntry.return_iff env p frame batch world scope stack parents emitted _).mp moved
    obtain ⟨chosen, built, output⟩ := complete needed
    obtain ⟨width, size⟩ := PureContinuationRules.width_of_length needed.frames_bound
    have size' : chosen.val.2.length = width.slots.length := congrArg (List.length ∘ Prod.snd) output |>.trans size
    have short : width.slots.length ≤ 1 := size ▸ needed.frames_bound
    have uses : width ∈ ([.direct, .one] : List Width) := by cases width <;> simp_all [Width.slots]
    have fragment : Rows.Fragment HEControlOnTransform.rules :=
      ⟨fun _ within => (HEControlOnTransform.ordinary_rule_shape within).1,
        fun _ within => (HEControlOnTransform.ordinary_rule_shape within).2.1,
        fun _ within => (HEControlOnTransform.ordinary_rule_shape within).2.2⟩
    have contains := HEBodyReturnOnTransform.return_rule_mem width short
    have within : returnRule width ∈ HEControlOnTransform.rules := by simp [HEControlOnTransform.rules, contains]
    have offered : listedRelation (offers code env p frame batch) (returnPort width)
        [atom (continuationData frame), answerField batch] (replyData body front) := by
      let point := offerAt code env p frame batch chosen width size'
      refine ⟨point, ?_, rfl, rfl, ?_⟩
      · rw [offers, built]
        exact List.mem_filterMap.mpr ⟨width, uses, dif_pos size'⟩
      · change replyData body front = replyData chosen.val.1 chosen.val.2
        rw [output]
    apply FinitePortQueries.realizes_listed_step _ fragment ready within
    rw [shown, HEControlOnTransform.encode_return]
    let here := ambient code world scope stack parents emitted (answerField batch)
    apply (PureContinuationRules.step_exact _ (.returned (atom (continuationData frame))) (returnPort width) width here _).mpr
    refine ⟨.sym (HEWorkView.leafView body).1, fields (HEWorkView.leafView body).2, frameData front,
      (List.length_map _).trans size, offered, ?_⟩
    change _ = {(PureContinuationRules.outcome
      (ambient code world scope stack parents emitted (answerField batch)) (.sym (HEWorkView.leafView body).1)
      (fields (HEWorkView.leafView body).2) (frameData front))}
    rw [outcome_exact]
    cases body <;> rfl

end Mettapedia.Languages.MeTTa.SpaceTheory.HEReturnOffers
