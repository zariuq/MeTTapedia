module

public import Mettapedia.Languages.MeTTa.HE.TypeFramePresentation
public import Mettapedia.Languages.MeTTa.HE.CheckedNativeOutcome

/-!
# An ordered cast across a change of frame presentation

The raw primitive does not act on arbitrary equivalent records. Here two
completed casts use the same ordered family and have the matcher's ordinary
input shape. The certificates carried by their emitted frames make each
selected comparison finite-modelled, even for the raw matching policy.
An incomplete scan is not a completed failure.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.CheckedCastPresentation

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed Spec.Type
open Spec.Match.SolutionTheory (HEAssignmentsNonVariable)
open CheckedCastChoices (Batch onlyFamily)
open CheckedCastBatch (first_applicable unchanged_binding_result_exact)
open CheckedNativeOutcome (ResultAgreement)
open FramePresentation (Agrees)
open Mettapedia.Algorithms.ExhaustiveSearch (Cover)

abbrev Compared (p : Policy) (before : Frame) (expected actual : Atom) (out : Frame) : Prop :=
  p.matching.Rel expected actual before.bindings out.bindings

def errors (original : Entry.Value) (expected : Atom) (before : Frame) (family : List Atom) : List Result :=
  family.map fun actual => castResult original (mkError original.erase (.badType expected actual)) before

inductive Outcome (p : Policy) (before : Frame) (original : Entry.Value) (expected : Atom) (family : List Atom) :
    List Result → Prop where
  | failure (denied : ∀ actual ∈ family, ∀ output, ¬p.matching.Rel expected actual before.bindings output) :
    Outcome p before original expected family (errors original expected before family)
  | success (earlier : List Atom) (actual : Atom) (later : List Atom) {after : Frame} :
      family = earlier ++ actual :: later →
      (∀ prior ∈ earlier, ∀ output, ¬p.matching.Rel expected prior before.bindings output) →
      Compared p before expected actual after →
      (after = before ∨ Entry.Value.UnifyRel p.rebuilding before.environment
        (Entry.Value.ofAtom expected) (Entry.Value.ofAtom actual) after.environment) →
      Outcome p before original expected family [(original, after)]

private theorem errors_exact {p : Policy} {lookup : TypeLookupRel}
    {before : Frame} {original : Entry.Value} {expected : Atom} {types : List Atom} {values : List Result}
    (delivered : List.Forall₂ (CastResultRel p lookup before original expected)
      (types.map fun actual => (mkError original.erase (.badType expected actual), before.bindings)) values) :
    values = errors original expected before types := by
  induction types generalizing values with
  | nil => cases delivered; rfl
  | cons head rest ih =>
    cases delivered with
    | cons one remaining =>
      have frame := unchanged_binding_result_exact rfl one
      exact congrArg₂ List.cons (Prod.ext one.payload frame) (ih remaining)

private theorem reached {p : Policy} {lookup : TypeLookupRel} {before after : Frame} {original expected actual : Atom}
    {family earlier later : List Atom} (order : family = earlier ++ actual :: later)
    (skipped : ∀ prior ∈ earlier, ∀ output, ¬p.matching.Rel expected prior before.bindings output)
    (selected : Compared p before expected actual after)
    (renewed : Frame.CastRenewRel p (onlyFamily lookup family) original expected before after) :
    after = before ∨ Entry.Value.UnifyRel p.rebuilding before.environment
      (Entry.Value.ofAtom expected) (Entry.Value.ofAtom actual) after.environment := by
  cases renewed with
  | same => exact Or.inl rfl
  | matched read positions denied accepted unified =>
    have same := first_applicable (fun type => ∃ output, p.matching.Rel expected type before.bindings output)
      _ _ _ _ _ _ (order.symm.trans (read.2.symm.trans positions))
      (fun prior member ⟨_, permitted⟩ => skipped prior member _ permitted)
      (fun prior member ⟨_, permitted⟩ => denied prior member _ permitted) ⟨_, selected⟩ ⟨_, accepted⟩
    exact Or.inr (same.symm ▸ unified)

theorem outcome {p : Policy} {space : Space} {lookup : TypeLookupRel} {before : Frame}
    {original : Entry.Value} {expected : Atom} {family : List Atom} {values : List Result}
    (source : Batch space p (onlyFamily lookup family) before original expected values) :
    Outcome p before original expected family values := by
  obtain ⟨_, raw, delivered⟩ := source
  cases raw with
  | failure read denied =>
    rw [errors_exact delivered, read.2]
    exact .failure (read.2 ▸ denied)
  | @success _ _ types earlier later actual output read ordered skipped chosen =>
    cases delivered with
    | @cons _ first _ _ returned rest =>
      cases rest
      have exactRecord : first.2.bindings = output := (congrArg Prod.snd returned.readout).symm
      have emitted : first.1 = original := by simpa only [beq_self_eq_true, if_true] using returned.payload
      have selected : Compared p before expected actual first.2 := by
        unfold Compared
        rw [exactRecord]
        exact chosen
      have order := read.2.symm.trans ordered
      have bound := reached order skipped selected returned.renewed
      rw [show first = (original, first.2) from Prod.ext emitted rfl]
      exact .success _ _ _ order skipped selected bound

private theorem modelled {p : Policy} {before after : Frame} {expected actual : Atom}
    (selection : Compared p before expected actual after) :
    TypeMatchingPolicy.Rel .finite expected actual before.bindings after.bindings :=
  ⟨selection.source, after.certified.satisfiable⟩

private theorem relax {expected actual : Atom} {before after : Bindings} (p : Policy)
    (licensed : TypeMatchingPolicy.Rel .finite expected actual before after) :
    p.matching.Rel expected actual before after := CheckedTypeComparison.policy_match licensed.1 licensed.2 p.matching

/-- Once two selected matches impose the same theory, their contextual
unifiers agree on annotated output. This includes an unchanged frame. -/
theorem environment_agrees {p : Policy} {expected actual : Atom} {before after left right : Frame}
    (known : Agrees before after) (bindings : BindingSourceAgreement left.bindings right.bindings)
    (first : left = before ∨ Entry.Value.UnifyRel p.rebuilding before.environment
      (Entry.Value.ofAtom expected) (Entry.Value.ofAtom actual) left.environment)
    (second : right = after ∨ Entry.Value.UnifyRel p.rebuilding after.environment
      (Entry.Value.ofAtom expected) (Entry.Value.ofAtom actual) right.environment) : left.environment = right.environment := by
  rcases first with rfl | old
  · rcases second with rfl | new
    · exact known.environment
    · have certificate := (right.represent after.bindings (bindings.symm.trans known.bindings)).certified
      exact known.environment.trans
        (CheckedAnnotatedUnification.unchanged_of_same_theory new after.certified certificate).symm
  · rcases second with rfl | new
    · have certificate := (left.represent before.bindings (bindings.trans known.bindings.symm)).certified
      exact (CheckedAnnotatedUnification.unchanged_of_same_theory old before.certified certificate).trans known.environment
    · exact CheckedAnnotatedUnification.environment_unique (known.environment ▸ old) new

/-- Complete casts at the same ordered family preserve the selected type,
the annotated result and the binding theory, even when the completed
policies performed raw comparisons. -/
theorem related {p : Policy} {before after : Frame} {value : Entry.Value} {expected : Atom} {family : List Atom}
    (same : Agrees before after) (leftShape : HEAssignmentsNonVariable before.bindings)
    (rightShape : HEAssignmentsNonVariable after.bindings) {first second : List Result}
    (left : Outcome p before value expected family first) (right : Outcome p after value expected family second) :
    List.Forall₂ ResultAgreement first second := by
  cases left with
  | failure rejected =>
    cases right with
    | failure denied =>
      unfold errors
      clear rejected denied
      induction family with
      | nil => exact .nil
      | cons head rest ih => exact .cons ⟨rfl, same.environment, same.bindings⟩ ih
    | success earlier actual later order skipped selected reached =>
      obtain ⟨candidate, licensed, _, _⟩ := TypeFramePresentation.compare same.bindings.symm leftShape (modelled selected)
      exact (rejected actual (by simp [order]) candidate (relax p licensed)).elim
  | success oldPrefix oldType oldSuffix oldOrder oldDenied oldSelected oldRead =>
    cases right with
    | failure denied =>
      obtain ⟨candidate, licensed, _, _⟩ := TypeFramePresentation.compare same.bindings rightShape (modelled oldSelected)
      exact (denied oldType (by simp [oldOrder]) candidate (relax p licensed)).elim
    | success newPrefix newType newSuffix newOrder newDenied newSelected newRead =>
      obtain ⟨candidate, wanted, _, _⟩ := TypeFramePresentation.compare same.bindings.symm leftShape (modelled newSelected)
      have chosen := first_applicable (fun type => ∃ output, TypeMatchingPolicy.Rel .finite expected type before.bindings output)
        oldType newType oldPrefix newPrefix oldSuffix newSuffix (oldOrder.symm.trans newOrder)
        (fun type present ⟨out, model⟩ => oldDenied type present out (relax p model))
        (fun type present ⟨_, model⟩ => by
          obtain ⟨out, licensed, _, _⟩ := TypeFramePresentation.compare same.bindings rightShape model
          exact newDenied type present out (relax p licensed))
        ⟨_, modelled oldSelected⟩ ⟨candidate, wanted⟩
      subst newType
      have output := TypeFramePresentation.outputs_agree same.bindings (modelled oldSelected) (modelled newSelected)
      exact .cons ⟨rfl, environment_agrees same output oldRead newRead, output⟩ .nil

theorem batches {p : Policy} {space : Space} {before after : Frame} {value : Entry.Value} {expected : Atom}
    {left right : TypeLookupRel} {family : List Atom} (same : Agrees before after)
    (leftShape : HEAssignmentsNonVariable before.bindings) (rightShape : HEAssignmentsNonVariable after.bindings)
    {first second : List Result} (source : Batch space p (onlyFamily left family) before value expected first)
    (computed : Batch space p (onlyFamily right family) after value expected second) : List.Forall₂ ResultAgreement first second :=
  related same leftShape rightShape (outcome source) (outcome computed)

private theorem completed_family {p : Policy} {space : Space} {lookup : TypeLookupRel} {before : Frame}
    {value : Entry.Value} {expected : Atom} {allowance : Nat} {family : List Atom}
    (read : lookup before.bindings value.erase expected family)
    {checked : Cover (Batch space p (onlyFamily lookup family) before value expected)}
    (done : CheckedCastChoices.checkSingleFamily p space lookup before value expected allowance family read = some checked) :
    ∃ values, Batch space p (onlyFamily lookup family) before value expected values := by
  unfold CheckedCastChoices.checkSingleFamily at done
  obtain ⟨choice, _, framed⟩ := Option.bind_eq_some_iff.mp done
  split at framed
  · cases framed
  · rename_i produced _
    exact ⟨produced.values, produced.raw, produced.selected, produced.delivered⟩

private theorem reaches_family {p : Policy} {space : Space} {lookup : TypeLookupRel} {before : Frame}
    {value : Entry.Value} {expected : Atom} {allowance : Nat}
    (reader : Cover (lookup before.bindings value.erase expected))
    {catalogue : Cover (Batch space p lookup before value expected)}
    (computed : CheckedCastChoices.checkSingleton p space lookup before value expected allowance reader = some catalogue)
    {family : List Atom} (wanted : lookup before.bindings value.erase expected family) :
    ∃ values, Batch space p (onlyFamily lookup family) before value expected values := by
  let next := fun family legal => CheckedCastChoices.checkSingleFamily p space lookup before value expected allowance family legal
  have ready : (reader.bindKnown next).isSome = true := by
    change ((reader.bindKnown next).bind (fun choices => some (choices.transport (fun _ => CheckedCastChoices.batch_iff.symm)))) =
      some catalogue at computed
    obtain ⟨answer, found, _⟩ := Option.bind_eq_some_iff.mp computed
    rw [found]
    rfl
  unfold Cover.bindKnown at ready
  rw [Option.isSome_map, Cover.collect_ready] at ready
  let member : {item // item ∈ reader.values} := ⟨family, (reader.exact _).mpr wanted⟩
  have checked : (next family wanted).isSome = true := ready member (List.mem_attach _ _)
  obtain ⟨answer, exactRun⟩ := Option.isSome_iff_exists.mp checked
  exact completed_family wanted exactRun

/-- The executable complete catalogue supplies an actual representative
for every source batch under the stated record shape and query relation.
No outcome is used for a family the checker did not complete. -/
theorem represents_checked {p : Policy} {space : Space} {oldLookup newLookup : TypeLookupRel} {before after : Frame}
    {value : Entry.Value} {expected : Atom} {allowance : Nat}
    (same : Agrees before after) (leftShape : HEAssignmentsNonVariable before.bindings)
    (rightShape : HEAssignmentsNonVariable after.bindings)
    (queries : ∀ family, oldLookup before.bindings value.erase expected family → newLookup after.bindings value.erase expected family)
    (reader : Cover (newLookup after.bindings value.erase expected))
    {catalogue : Cover (Batch space p newLookup after value expected)}
    (computed : CheckedCastChoices.checkSingleton p space newLookup after value expected allowance reader = some catalogue)
    {observed : List Result} (source : Batch space p oldLookup before value expected observed) :
    ∃ values ∈ catalogue.values, List.Forall₂ ResultAgreement observed values := by
  obtain ⟨family, legal, localSource⟩ := CheckedCastChoices.batch_iff.mp source
  obtain ⟨values, localTarget⟩ := reaches_family reader computed (queries family legal)
  have target : Batch space p newLookup after value expected values := localTarget.change_lookup (fun _ _ _ _ legal => legal.1)
  exact ⟨values, (catalogue.exact values).mpr target, batches same leftShape rightShape localSource localTarget⟩

end Mettapedia.Languages.MeTTa.HE.CheckedCastPresentation
