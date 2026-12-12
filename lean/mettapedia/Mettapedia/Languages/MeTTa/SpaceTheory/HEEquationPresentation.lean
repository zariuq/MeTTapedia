module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEFocusPresentations
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEInvocationOffers
public import Mettapedia.Languages.MeTTa.HE.EquationFrontierAgreement

/-! Equations have two different boundaries. Entry reads the reached
space, including every negative match. Retrying a retained occurrence
uses the saved instance and its constraints, without a new query. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationPresentation

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open Spec.Eval.Steps (EquationWork UnifyCandidateRel)
open RecursiveTasks.Contextual (Continuation)
open FramePresentation (Agrees)
open HEInvocationEntry (Input Mode Request Reply Licensed continuation)
open HEFocused (Focus Leaf Parent)
open HEFocusPresentations
open HENativeOnTransform (Presentation)
open HECheckedLookupPort (ReplyPlan resume)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)

variable {Context World : Type}

def atRequest (request : Request) (world : World) (label : Context) (stack : List Continuation)
    (parents : List (Parent Context)) (history : List Result) : Focus Context World :=
  ⟨world, label, .work request.task, stack, parents, history⟩

theorem invoke (env : WorldEnvironment Context World) (p : Policy) {worlds : World → World → Prop}
    {world world' : World} (live : worlds world world') (label : Context)
    (view : env.view world label = env.view world' label) (input : Input) (mode : Mode) {caller : Frame}
    (frames : Agrees input.frame caller) (notHost : ¬ Minimal.HostCall env.dispatch input.value.erase)
    {stack stack' : List Continuation} (held : Stacks stack stack') {parents parents' : List (Parent Context)}
    (saved : Parents Context parents parents') {seen seen' : List Result} (history : Results seen seen')
    {target : Focus Context World} (source : HEExecutablePorts.Move env p (atRequest (.invoke input mode) world label stack parents seen) target) :
    ∃ target', HEExecutablePorts.Move env p (atRequest (.invoke {input with frame := caller} mode) world' label stack' parents' seen') target' ∧
      FocusAgrees worlds target target' := by
  obtain ⟨reply, next, body, prefixFrames, legal, chosen, rfl⟩ :=
    (HEInvocationEntry.step_iff env p (.invoke input mode) world label stack parents seen target).mp source
  have paired (body' : Leaf) (front' : List Continuation)
      (available : Licensed env p world' label (.invoke {input with frame := caller} mode) reply world')
      (start : continuation p env.dispatch (.invoke {input with frame := caller} mode) reply = some (body', front'))
      (preserved : LeafAgrees body body') (extra : Stacks prefixFrames front') (still : worlds next world') :
      ∃ target', HEExecutablePorts.Move env p
        (atRequest (.invoke {input with frame := caller} mode) world' label stack' parents' seen') target' ∧
        FocusAgrees worlds ⟨next, label, body, prefixFrames ++ stack, parents, seen⟩ target' :=
    ⟨_, (HEInvocationEntry.step_iff env p _ world' label stack' parents' seen' _).mpr
      ⟨reply, world', body', front', available, start, rfl⟩,
      ⟨still, rfl, preserved, List.rel_append extra held, saved, history⟩⟩
  cases reply with
  | error =>
    cases mode with
    | raw _ => exact legal.elim
    | typed _ =>
      cases chosen
      exact paired _ [] ⟨rfl, legal.2⟩ rfl (.returning (singleton _ frames)) .nil (legal.1.symm ▸ live)
  | embedded =>
    have same := legal.1.symm ▸ live
    cases mode with
    | typed _ =>
      cases chosen
      exact paired _ _ ⟨rfl, legal.2⟩ rfl (.work (.invocation frames)) (.cons (.boundaryBatch _ _ _ _) .nil) same
    | raw _ =>
      cases chosen
      exact paired _ [] ⟨rfl, legal.2⟩ rfl (.work (.minimal frames)) .nil same
  | query work =>
    have found := EquationFrontierAgreement.frontier frames.bindings legal.2.2.2
    rw [view] at found
    have available : Licensed env p world' label (.invoke {input with frame := caller} mode) (.query work) world' :=
      ⟨rfl, legal.2.1, legal.2.2.1, found⟩
    have same := legal.1.symm ▸ live
    cases work with
    | nil => cases mode <;> cases chosen <;> exact paired _ [] available rfl (.returning (singleton _ frames)) .nil same
    | cons first rest =>
      cases mode with
      | typed _ => cases chosen; exact paired _ [] available rfl (.work (.equations frames (works_refl _))) .nil same
      | raw _ => cases chosen; exact paired _ [] available rfl (.work (.invocationEquations frames (works_refl _))) .nil same
  | native op args _ => exact (notHost ⟨op, args, legal.2.1, legal.2.2.1⟩).elim
  | exhausted | use _ _ _ => exact legal.elim

theorem retained (env : WorldEnvironment Context World) (p : Policy) {worlds : World → World → Prop}
    {world world' : World} (live : worlds world world') (label : Context) (input : Input) (expected : Option Atom)
    {caller : Frame} (inputs : Agrees input.frame caller) {work work' : List EquationWork} (queue : Works work work')
    {stack stack' : List Continuation} (held : Stacks stack stack') {parents parents' : List (Parent Context)}
    (saved : Parents Context parents parents') {seen seen' : List Result} (history : Results seen seen')
    {target : Focus Context World}
    (source : HEExecutablePorts.Move env p (atRequest (.retained input expected work) world label stack parents seen) target) :
    ∃ target', HEExecutablePorts.Move env p (atRequest (.retained {input with frame := caller} expected work') world' label stack' parents' seen') target' ∧
      FocusAgrees worlds target target' := by
  obtain ⟨reply, next, body, front, legal, chosen, rfl⟩ :=
    (HEInvocationEntry.step_iff env p (.retained input expected work) world label stack parents seen target).mp source
  cases reply with
  | exhausted =>
    obtain ⟨rfl, rfl⟩ := legal
    cases queue
    cases chosen
    exact ⟨_, (HEInvocationEntry.step_iff env p _ world' label stack' parents' seen' _).mpr
      ⟨.exhausted, world', .returning [], [], ⟨rfl, rfl⟩, rfl, rfl⟩, ⟨live, rfl, .returning .nil, held, saved, history⟩⟩
  | use first remaining readout =>
    obtain ⟨rfl, rfl, record, annotated⟩ := legal
    cases queue with
    | @cons _ second _ pending job rest =>
      have recordAgreement : BindingSourceAgreement readout.bindings second.bindings := record.symm ▸ job.bindings
      let renewed := readout.represent second.bindings recordAgreement
      have frame : Agrees readout renewed := ⟨rfl, recordAgreement⟩
      have localRead : Entry.Value.UnifyRel p.rebuilding caller.environment input.value (Entry.Value.ofAtom second.pattern)
          renewed.environment := by simpa only [← inputs.environment, ← job.pattern, renewed, Frame.represent_environment] using annotated
      have sameBody := (frame.read p (Entry.Value.ofAtom first.body)).trans (by rw [job.body])
      let request := Request.retained {input with frame := caller} expected (second :: pending)
      have licensed : Licensed env p world' label request (.use second pending renewed) world' := ⟨rfl, rfl, rfl, localRead⟩
      cases expected with
      | none =>
        cases chosen
        refine ⟨_, (HEInvocationEntry.step_iff env p request world' label stack' parents' seen' _).mpr
          ⟨.use second pending renewed, world', _, _, licensed, rfl, rfl⟩, ⟨live, rfl, .work ?_, ?_, saved, history⟩⟩
        · rw [sameBody]; exact .boundary frame
        · exact .cons (.append (.invocationEquations inputs rest)) held
      | some expected =>
        cases chosen
        refine ⟨_, (HEInvocationEntry.step_iff env p request world' label stack' parents' seen' _).mpr
          ⟨.use second pending renewed, world', _, _, licensed, rfl, rfl⟩, ⟨live, rfl, .work ?_, ?_, saved, history⟩⟩
        · rw [sameBody]; exact .boundary frame
        · exact .cons (.boundaryBatch _ _ _ _) (.cons (.append (.equations inputs rest)) held)
  | error | embedded | query _ | native _ _ _ => exact legal.elim

theorem retained_unique (env : WorldEnvironment Context World) (p : Policy) (world : World) (label : Context)
    (input : Input) (expected : Option Atom) (work : List EquationWork) {first second : Reply} {left right : World}
    (a : Licensed env p world label (.retained input expected work) first left)
    (b : Licensed env p world label (.retained input expected work) second right) : first = second ∧ left = right := by
  cases first <;> cases second <;> try solve | exact a.elim | exact b.elim
  case exhausted.exhausted => exact ⟨rfl, a.1.trans b.1.symm⟩
  case exhausted.use => cases a.2.symm.trans b.2.1
  case use.exhausted => cases b.2.symm.trans a.2.1
  case use.use first rest readout second pending restored =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj (a.2.1.symm.trans b.2.1)
    have sameFrame : readout = restored := by
      apply ContextualData.frameData_injective
      simp only [ContextualData.frameData, a.2.2.1.trans b.2.2.1.symm,
        CheckedAnnotatedUnification.environment_unique a.2.2.2 b.2.2.2]
    exact ⟨congrArg (Reply.use first rest) sameFrame, a.1.trans b.1.symm⟩

/-- An accepted retained query has exactly the source retry transition on
the physical store in the reached world. Its old equation space is not a
parameter of either the computation or its correctness theorem. -/
theorem resume_fires_iff (code : Presentation Context World) (env : WorldEnvironment Context World) (p : Policy)
    (world : World) (label : Context) (input : Input) (expected : Option Atom) (work : List EquationWork)
    (provenance : ∀ job ∈ work, UnifyCandidateRel input.value.erase (Entry.Value.ofAtom job.pattern).erase
      input.frame.bindings job.bindings) (allowance : Nat)
    {plan : ReplyPlan env p world label (.retained input expected work)}
    (computed : resume env p world label input expected work provenance allowance = some plan)
    (stack : List Continuation) (parents : List (Parent Context)) (seen : List Result)
    {physical : Store Expr} (ready : physical.WellFormed)
    (shown : Rows.bagOf physical = {(HEControlOnTransform.encodeFocus code
      (atRequest (.retained input expected work) world label stack parents seen))}) (destination : Focus Context World) :
    HEExecutablePorts.EncodedFiring code
      ((resume env p world label input expected work provenance allowance).toList.flatMap (fun ready => ready.offers code))
      physical destination ↔ HEExecutablePorts.Move env p (atRequest (.retained input expected work) world label stack parents seen) destination := by
  rw [computed]
  simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  constructor
  · exact HEExecutablePorts.reflects code env p (plan.offers code) ready shown
  · intro moved
    obtain ⟨reply, next, body, frames, source, scheduled, rfl⟩ :=
      (HEInvocationEntry.step_iff env p (.retained input expected work) world label stack parents seen destination).mp moved
    obtain ⟨replyEq, worldEq⟩ := retained_unique env p world label input expected work source plan.permitted
    rw [replyEq] at scheduled
    rw [worldEq]
    exact plan.fires_in code scheduled stack parents seen (plan.offers code) (fun _ present => present) ready shown

end Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationPresentation
