module

public import Mettapedia.Languages.MeTTa.HE.CheckedCastPresentation
public import Mettapedia.Languages.MeTTa.HE.CheckedInvocationSelection

/-!
# Ordered invocation selection across frame presentations

A type comparison that returned an annotated frame already has a model.
For a negative comparison, transporting its absence requires that the
target cannot introduce an unmodelled raw success. The finite policy
supplies that primitive condition by definition. Ordered type families,
selected signature, error blocks and frame occurrences are kept.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.InvocationPresentation

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed Spec.Type
open Spec.Match.SolutionTheory (HEAssignmentsNonVariable)
open Spec.Type.RuntimeRefinement (TypeBindingSatisfied)
open FramePresentation (Agrees)
open CheckedInvocationSelection (Profile)

abbrev Modelled (p : Policy) : Prop := ∀ expected actual : Atom, ∀ before output : Bindings,
  p.matching.Rel expected actual before output → ∃ model : String → Atom, TypeBindingSatisfied model output

theorem finite_models {p : Policy} (finite : p.matching = .finite) : Modelled p := by
  intro _ _ _ _ matched
  rw [finite] at matched
  exact matched.2

structure Related (first second : Frame) : Prop where
  agrees : Agrees first second
  oldShape : HEAssignmentsNonVariable first.bindings
  newShape : HEAssignmentsNonVariable second.bindings

abbrev Frames := List.Forall₂ Related

private theorem in_policy {p : Policy} {expected actual : Atom} {before output : Bindings}
    (compared : TypeMatchingPolicy.Rel .finite expected actual before output) :
    p.matching.Rel expected actual before output := CheckedTypeComparison.policy_match compared.1 compared.2 p.matching

theorem renew {p : Policy} {expected actual : Atom} {before after out : Frame} (same : Related before after)
    (source : Frame.TypeRenewRel p expected actual before out) :
    ∃ next, Frame.TypeRenewRel p expected actual after next ∧ Related out next := by
  have left : TypeMatchingPolicy.Rel .finite expected actual before.bindings out.bindings :=
    ⟨source.source, out.certified.satisfiable⟩
  obtain ⟨output, new, agreement, shape⟩ := TypeFramePresentation.compare same.agrees.bindings same.newShape left
  obtain ⟨next, record, renewed⟩ := Frame.TypeRenewRel.of_modelled_match (policy := p) after (in_policy new) new.2
  have leftRead : out = before ∨ Entry.Value.UnifyRel p.rebuilding before.environment
      (Entry.Value.ofAtom expected) (Entry.Value.ofAtom actual) out.environment := by
    cases source with | unchanged _ => exact .inl rfl | unified _ solved => exact .inr solved
  have rightRead : next = after ∨ Entry.Value.UnifyRel p.rebuilding after.environment
      (Entry.Value.ofAtom expected) (Entry.Value.ofAtom actual) next.environment := by
    cases renewed with | unchanged _ => exact .inl rfl | unified _ solved => exact .inr solved
  have bindingAgreement : BindingSourceAgreement out.bindings next.bindings := by rw [record]; exact agreement
  exact ⟨next, renewed, ⟨⟨CheckedCastPresentation.environment_agrees same.agrees bindingAgreement leftRead rightRead,
    bindingAgreement⟩, TypeFramePresentation.output_shape same.oldShape source.source, record.symm ▸ shape⟩⟩

inductive CheckRelated : Sum Atom Frame → Sum Atom Frame → Prop where
  | failed (atom : Atom) : CheckRelated (.inl atom) (.inl atom)
  | accepted {old new : Frame} : Related old new → CheckRelated (.inr old) (.inr new)

theorem check {p : Policy} (models : Modelled p) {expected actual : Atom} {before after : Frame}
    (same : Related before after) {result : Sum Atom Frame} (source : TypeCheckRel p expected before actual result) :
    ∃ target, TypeCheckRel p expected after actual target ∧ CheckRelated result target := by
  cases source with
  | accepted chosen =>
    obtain ⟨next, renewed, related⟩ := renew same chosen
    exact ⟨.inr next, .accepted renewed, .accepted related⟩
  | rejected denied =>
    refine ⟨.inl actual, .rejected ?_, .failed actual⟩
    intro record permitted
    have model := models expected actual after.bindings record permitted
    obtain ⟨old, possible, _, _⟩ := TypeFramePresentation.compare same.agrees.bindings.symm same.oldShape
      ⟨permitted.source, model⟩
    exact denied old (in_policy possible)

theorem checked_batches {first second : List (Sum Atom Frame)} (all : List.Forall₂ CheckRelated first second) :
    Frames (checkedFrames first) (checkedFrames second) ∧ checkedFailures first = checkedFailures second := by
  induction all with
  | nil => exact ⟨.nil, rfl⟩
  | cons item _ ih =>
    cases item with
    | failed _ => exact ⟨ih.1, congrArg₂ List.cons rfl ih.2⟩
    | accepted shape => exact ⟨.cons shape ih.1, ih.2⟩

/-- Preserve a complete ordered family at each pair of reached frames.
It does not select a comparison outcome or an application branch. -/
abbrev LookupPreserved (old new : TypeLookupRel) : Prop :=
  ∀ {a b : Frame}, Related a b → ∀ {subject expected : Atom} {types : List Atom},
    old a.bindings subject expected types → new b.bindings subject expected types

private theorem all_types {p : Policy} (models : Modelled p) {expected : Atom} {before after : Frame}
    (same : Related before after) {actuals : List Atom} {output : List (Sum Atom Frame)}
    (source : List.Forall₂ (TypeCheckRel p expected before) actuals output) :
    ∃ target, List.Forall₂ (TypeCheckRel p expected after) actuals target ∧ List.Forall₂ CheckRelated output target := by
  induction source with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons first _ ih =>
    obtain ⟨head, checked, related⟩ := check models same first
    obtain ⟨tail, remaining, still⟩ := ih
    exact ⟨head :: tail, .cons checked remaining, .cons related still⟩

private theorem return_types {p : Policy} (models : Modelled p) {expected actual : Atom}
    {before after : List Frame} (same : Frames before after) {output : List (Sum Atom Frame)}
    (source : List.Forall₂ (fun frame item => TypeCheckRel p expected frame actual item) before output) :
    ∃ target, List.Forall₂ (fun frame item => TypeCheckRel p expected frame actual item) after target ∧
      List.Forall₂ CheckRelated output target := by
  induction source generalizing after with
  | nil => cases same; exact ⟨[], .nil, .nil⟩
  | cons first _ ih =>
    cases same with
    | cons peer rest =>
      obtain ⟨head, checked, related⟩ := check models peer first
      obtain ⟨tail, remaining, still⟩ := ih rest
      exact ⟨head :: tail, .cons checked remaining, .cons related still⟩

theorem queried {space : Space} {p : Policy} (models : Modelled p) {old new : TypeLookupRel}
    (queries : LookupPreserved old new) {expression argument expected : Atom} {position : Nat}
    {before after output : List Frame} {errors : List Atom} (same : Frames before after)
    (source : ArgumentChecksRel space old p expression argument expected position before output errors) :
    ∃ target, ArgumentChecksRel space new p expression argument expected position after target errors ∧ Frames output target := by
  induction source generalizing after with
  | nil => cases same; exact ⟨[], .nil, .nil⟩
  | cons read observed _ ih =>
    cases same with
    | cons peer rest =>
      obtain ⟨change, mode, related⟩ := all_types models peer observed
      obtain ⟨tail, continued, still⟩ := ih rest
      have stable := checked_batches related
      refine ⟨checkedFrames change ++ tail, ?_, List.rel_append stable.1 still⟩
      rw [stable.2]
      exact .cons (queries peer read) mode continued

theorem operand (profile : Profile) {space : Space} {p : Policy} (models : Modelled p) {old new : TypeLookupRel}
    (queries : LookupPreserved old new) {expression argument expected : Atom} {position : Nat}
    {before after : Frame} {output : List Frame} {errors : List Atom} (same : Related before after)
    (source : profile.admission space old p expression argument expected position before output errors) :
    ∃ target, profile.admission space new p expression argument expected position after target errors ∧ Frames output target := by
  cases profile with
  | historical => exact queried models queries (.cons same .nil) source
  | kind =>
    change KindArgumentAdmissionRel _ _ _ _ _ _ _ _ _ _ at source
    cases source with
    | kind intrinsic held => exact ⟨[after], KindArgumentAdmissionRel.kind intrinsic held, .cons same .nil⟩
    | inferred notHeld deferred =>
      obtain ⟨target, admitted, agrees⟩ := queried models queries (.cons same .nil) deferred
      exact ⟨target, KindArgumentAdmissionRel.inferred notHeld admitted, agrees⟩

theorem incoming (profile : Profile) {space : Space} {p : Policy} (models : Modelled p) {old new : TypeLookupRel}
    (queries : LookupPreserved old new) {expression argument expected : Atom} {position : Nat}
    {before after output : List Frame} {errors : List Atom} (same : Frames before after)
    (source : AdmissionFramesRel profile.admission space old p expression argument expected position before output errors) :
    ∃ target, AdmissionFramesRel profile.admission space new p expression argument expected position after target errors ∧
      Frames output target := by
  induction source generalizing after with
  | nil => cases same; exact ⟨[], .nil, .nil⟩
  | cons first _ ih =>
    cases same with
    | cons peer rest =>
      obtain ⟨head, checked, related⟩ := operand profile models queries peer first
      obtain ⟨tail, continued, still⟩ := ih rest
      exact ⟨head ++ tail, .cons checked continued, List.rel_append related still⟩

theorem arguments (profile : Profile) {space : Space} {p : Policy} (models : Modelled p) {old new : TypeLookupRel}
    (queries : LookupPreserved old new) {expression : Atom} {position : Nat} {actuals formals : List Atom}
    {before after output : List Frame} {errors : List Atom} (same : Frames before after)
    (source : AdmissionArgumentsRel profile.admission space old p expression position actuals formals before output errors) :
    ∃ target, AdmissionArgumentsRel profile.admission space new p expression position actuals formals after target errors ∧
      Frames output target := by
  induction source generalizing after with
  | nil => exact ⟨after, .nil, same⟩
  | cons first _ ih =>
    obtain ⟨next, checked, related⟩ := incoming profile models queries same first
    obtain ⟨last, continued, still⟩ := ih related
    exact ⟨last, .cons checked continued, still⟩

theorem application (profile : Profile) {space : Space} {p : Policy} (models : Modelled p) {old new : TypeLookupRel}
    (queries : LookupPreserved old new) {expression expected : Atom} {signature : SelectedTypePolicy}
    {before after : Frame} {output : List Frame} {errors : List Atom} (same : Related before after)
    (source : AdmissionApplicationRel profile.admission space old p expression expected signature before output errors) :
    ∃ target, AdmissionApplicationRel profile.admission space new p expression expected signature after target errors ∧
      Frames output target := by
  cases source with
  | wrongArity shape impossible => exact ⟨[], .wrongArity shape impossible, .nil⟩
  | checked shape operands returns =>
    obtain ⟨_, afterArguments, covered⟩ := arguments profile models queries (.cons same .nil) operands
    obtain ⟨target, checked, paired⟩ := return_types models covered returns
    have facts := checked_batches paired
    refine ⟨checkedFrames target, ?_, facts.1⟩
    rw [facts.2]
    exact .checked shape afterArguments checked

inductive SelectionRelated : InvocationSelection → InvocationSelection → Prop where
  | selected {signature : SelectedTypePolicy} {before after : List Frame} : Frames before after →
      SelectionRelated (.selected signature before) (.selected signature after)
  | exhausted (errors : List Atom) (tupleEligible : Bool) :
      SelectionRelated (.exhausted errors tupleEligible) (.exhausted errors tupleEligible)

theorem scan (profile : Profile) {space : Space} {p : Policy} (models : Modelled p) {old new : TypeLookupRel}
    (queries : LookupPreserved old new) {expression expected : Atom} {before after : Frame}
    (same : Related before after) {types : List Atom} {first : InvocationSelection}
    (source : AdmissionScanRel profile.admission space old p expression expected before types first) :
    ∃ second, AdmissionScanRel profile.admission space new p expression expected after types second ∧
      SelectionRelated first second := by
  induction source with
  | nil => exact ⟨_, .nil, .exhausted [] false⟩
  | nonFunction noArrow _ ih =>
    obtain ⟨_, scanned, related⟩ := ih
    exact ⟨_, .nonFunction noArrow scanned, by cases related <;> constructor; assumption⟩
  | selected admitted nonempty =>
    obtain ⟨last, checked, frames⟩ := application profile models queries same admitted
    have live : last ≠ [] := by
      intro empty
      have size := frames.length_eq
      rw [empty, List.length_nil] at size
      exact nonempty (List.length_eq_zero_iff.mp size)
    exact ⟨_, .selected checked live, .selected frames⟩
  | rejected admitted _ ih =>
    obtain ⟨_, checked, frames⟩ := application profile models queries same admitted
    cases frames
    obtain ⟨_, continued, related⟩ := ih
    exact ⟨_, .rejected checked continued, by cases related <;> constructor; assumption⟩

theorem selection (profile : Profile) {space : Space} {p : Policy} (models : Modelled p)
    {old new : CastLookup} {expression operator expected : Atom} {live : List Atom} {scope : List String}
    {before after : Frame} (same : Related before after)
    (queries : LookupPreserved (old (invocationTypeScope scope live expression expected before.bindings) space)
      (new (invocationTypeScope scope live expression expected after.bindings) space))
    {first : InvocationSelection} (source : profile.service.selection space old p live scope expression operator expected before first) :
    ∃ second, profile.service.selection space new p live scope expression operator expected after second ∧
      SelectionRelated first second := by
  obtain ⟨types, read, scanned⟩ := (profile.selection_iff space old p live scope expression operator expected before first).mp source
  obtain ⟨second, transformed, related⟩ := scan profile models queries same scanned
  exact ⟨second, (profile.selection_iff space new p live scope expression operator expected after second).mpr
    ⟨types, queries same read, transformed⟩, related⟩

def finitePolicy (p : Policy) : Policy := {p with matching := .finite}

theorem finitePolicy_models (p : Policy) : Modelled (finitePolicy p) := finite_models rfl

private theorem finite_check {p : Policy} {before : Frame} {expected actual : Atom} {result : Sum Atom Frame}
    (checked : TypeCheckRel p expected before actual result) : TypeCheckRel (finitePolicy p) expected before actual result := by
  cases checked with
  | rejected denied => exact .rejected (fun output matched => denied output (in_policy matched))
  | @accepted after renewed =>
    cases renewed with
    | unchanged matched => exact .accepted (.unchanged ⟨matched.source, before.certified.satisfiable⟩)
    | unified matched read => exact .accepted (.unified ⟨matched.source, after.certified.satisfiable⟩ read)

private theorem finite_arguments_checked {space : Space} {lookup : TypeLookupRel} {p : Policy}
    {expression subject expected : Atom} {position : Nat} {incoming reached : List Frame} {errors : List Atom}
    (source : ArgumentChecksRel space lookup p expression subject expected position incoming reached errors) :
    ArgumentChecksRel space lookup (finitePolicy p) expression subject expected position incoming reached errors := by
  induction source with
  | nil => exact .nil
  | cons read checks _ ih => exact .cons read (checks.imp (fun _ _ item => finite_check item)) ih

private theorem finite_operand (profile : Profile) {space : Space} {lookup : TypeLookupRel} {p : Policy}
    {expression subject expected : Atom} {position : Nat} {incoming : Frame} {reached : List Frame} {errors : List Atom}
    (source : profile.admission space lookup p expression subject expected position incoming reached errors) :
    profile.admission space lookup (finitePolicy p) expression subject expected position incoming reached errors := by
  cases profile with
  | historical => exact finite_arguments_checked source
  | kind =>
    change KindArgumentAdmissionRel _ _ _ _ _ _ _ _ _ _ at source
    cases source with
    | kind intrinsic held => exact KindArgumentAdmissionRel.kind intrinsic held
    | inferred notHeld checks => exact KindArgumentAdmissionRel.inferred notHeld (finite_arguments_checked checks)

private theorem finite_frames (profile : Profile) {space : Space} {lookup : TypeLookupRel} {p : Policy}
    {expression subject expected : Atom} {position : Nat} {incoming reached : List Frame} {errors : List Atom}
    (source : AdmissionFramesRel profile.admission space lookup p expression subject expected position incoming reached errors) :
    AdmissionFramesRel profile.admission space lookup (finitePolicy p) expression subject expected position incoming reached errors := by
  induction source with
  | nil => exact .nil
  | cons compared _ ih => exact .cons (finite_operand profile compared) ih

private theorem finite_arguments (profile : Profile) {space : Space} {lookup : TypeLookupRel} {p : Policy}
    {expression : Atom} {position : Nat} {subjects expecteds : List Atom}
    {incoming reached : List Frame} {errors : List Atom}
    (source : AdmissionArgumentsRel profile.admission space lookup p expression position subjects expecteds incoming reached errors) :
    AdmissionArgumentsRel profile.admission space lookup (finitePolicy p) expression position subjects expecteds incoming reached errors := by
  induction source with
  | nil => exact .nil
  | cons compared _ ih => exact .cons (finite_frames profile compared) ih

private theorem finite_application (profile : Profile) {space : Space} {lookup : TypeLookupRel} {p : Policy}
    {expression expected : Atom} {signature : SelectedTypePolicy} {incoming : Frame} {reached : List Frame}
    {errors : List Atom}
    (source : AdmissionApplicationRel profile.admission space lookup p expression expected signature incoming reached errors) :
    AdmissionApplicationRel profile.admission space lookup (finitePolicy p) expression expected signature incoming reached errors := by
  cases source with
  | wrongArity shaped arity => exact .wrongArity shaped arity
  | checked shaped args returned =>
    exact .checked shaped (finite_arguments profile args) (returned.imp (fun _ _ row => finite_check row))

private theorem finite_scan (profile : Profile) {space : Space} {lookup : TypeLookupRel} {p : Policy}
    {expression expected : Atom} {incoming : Frame} {types : List Atom} {selected : InvocationSelection}
    (source : AdmissionScanRel profile.admission space lookup p expression expected incoming types selected) :
    AdmissionScanRel profile.admission space lookup (finitePolicy p) expression expected incoming types selected := by
  induction source with
  | nil => exact .nil
  | nonFunction notArrow _ ih => exact .nonFunction notArrow ih
  | selected work nonempty => exact .selected (finite_application profile work) nonempty
  | rejected work _ ih => exact .rejected (finite_application profile work) ih

/-- Every completed source invocation selection also has a finite-model
derivation with the same output, even for the raw source policy. This is
one direction only: an unfinished raw comparison may not be omitted. -/
theorem selection_to_finite (profile : Profile) {space : Space} {lookup : CastLookup} {p : Policy}
    {live : List Atom} {scope : List String} {expression operator expected : Atom} {before : Frame}
    {outcome : InvocationSelection}
    (source : profile.service.selection space lookup p live scope expression operator expected before outcome) :
    profile.service.selection space lookup (finitePolicy p) live scope expression operator expected before outcome := by
  obtain ⟨types, read, selected⟩ := (profile.selection_iff space lookup p live scope expression operator expected before outcome).mp source
  exact (profile.selection_iff space lookup (finitePolicy p) live scope expression operator expected before outcome).mpr
    ⟨types, read, finite_scan profile selected⟩

end Mettapedia.Languages.MeTTa.HE.InvocationPresentation
