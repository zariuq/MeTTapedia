module

public import Mettapedia.Languages.MeTTa.HE.CheckedTypeComparison
public import Mettapedia.Languages.MeTTa.HE.CheckedAnnotatedUnification
public import Mettapedia.Languages.MeTTa.HE.Spec.Type.Conformance
public import Mettapedia.Languages.MeTTa.HE.EquationFreshening

/-!
# An executable ordered cast and its contextual frame

Check the whole ordered type query. A later type is consulted only after a proved mismatch
for the earlier type; a declined comparison gives no result. A successful nontrivial cast
computes its annotated environment with the existing qualified unifier.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.CheckedCastBatch

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type Spec.Type.RuntimeRefinement
open Spec.Eval
open Spec.Eval.Steps (UnifyCandidateRel UnifyConstraintRel)
open Spec.Eval.Completed (Frame Policy Result TypeMatchingPolicy CastResultRel CastLookup castResult raw_castResult)
open Spec.Bindings.ScopeObservation (LogicalMergeRel)
open CheckedTypeComparison (Decision Wild policy_match not_policy_match)

inductive Choice (expected : Atom) (before : Bindings) : List Atom → Type where
  | rejected (types : List Atom)
      (proof : ∀ actual ∈ types, ∀ output, ¬TypeMatchRel expected actual before output) : Choice expected before types
  | selected (earlier : List Atom) (actual : Atom) (later : List Atom) (after : Bindings)
      (skipped : ∀ actual ∈ earlier, ∀ output, ¬TypeMatchRel expected actual before output)
      (valid : TypeMatchRel expected actual before after)
      (unique : ∀ other, TypeMatchRel expected actual before other → other = after)
      (model : ∃ valuation : String → Atom, TypeBindingSatisfied valuation after) :
      Choice expected before (earlier ++ actual :: later)

def Choice.prependMismatch {expected : Atom} {before : Bindings} {types : List Atom}
    (first : Atom) (denied : ∀ after, ¬TypeMatchRel expected first before after)
    (choice : Choice expected before types) : Choice expected before (first :: types) := by
  cases choice with
  | rejected types proof =>
    refine .rejected (first :: types) ?_
    intro candidate present
    rcases List.mem_cons.mp present with rfl | later
    · exact denied
    · exact proof candidate later
  | selected earlier actual later after skipped valid unique model =>
    refine .selected (first :: earlier) actual later after ?_ valid unique model
    intro candidate present
    rcases List.mem_cons.mp present with rfl | older
    · exact denied
    · exact skipped candidate older

def scan (expected : Atom) (before : Frame) : (types : List Atom) → Option (Choice expected before.bindings types)
  | [] => some (.rejected [] (by simp))
  | first :: later =>
    match CheckedTypeComparison.compare before expected first with
    | none => none
    | some (.success after valid unique model) =>
      some (.selected [] first later after (by simp) valid unique model)
    | some (.mismatch denied) => (scan expected before later).map (Choice.prependMismatch first denied)

def Choice.raw {types : List Atom} {expected : Atom} {before : Bindings} (choice : Choice expected before types)
    (subject : Atom) : ResultSet :=
  match choice with
  | .rejected types _ => types.map fun actual => (mkError subject (.badType expected actual), before)
  | .selected _ _ _ after _ _ _ _ => [(subject, after)]

theorem Choice.licensed {types : List Atom} {expected : Atom} {before : Bindings}
    (choice : Choice expected before types) (p : TypeMatchingPolicy)
    (space : Space) (lookup : TypeLookupRel) (subject : Atom) (queried : lookup before subject expected types) :
    TypeCastBatchRel space subject expected before (choice.raw subject) (lookup := lookup) (matching := p.Rel) := by
  cases choice with
  | rejected types proof => exact .failure queried (fun actual present output => not_policy_match (proof actual present) p output)
  | selected earlier actual later after skipped valid unique model =>
    exact .success queried rfl (fun actual present output => not_policy_match (skipped actual present) p output)
      (policy_match valid model p)

theorem first_applicable {A : Type} (accept : A → Prop) (first second : A)
    (oldPrefix newPrefix oldSuffix newSuffix : List A)
    (same : oldPrefix ++ first :: oldSuffix = newPrefix ++ second :: newSuffix)
    (oldRejected : ∀ item ∈ oldPrefix, ¬accept item) (newRejected : ∀ item ∈ newPrefix, ¬accept item)
    (oldAccepted : accept first) (newAccepted : accept second) : first = second := by
  induction oldPrefix generalizing newPrefix with
  | nil =>
    cases newPrefix with
    | nil => exact (List.cons.inj same).1
    | cons head rest =>
      have headEq := (List.cons.inj same).1
      exact (newRejected head List.mem_cons_self (headEq ▸ oldAccepted)).elim
  | cons head rest ih =>
    cases newPrefix with
    | nil =>
      have headEq := (List.cons.inj same).1
      exact (oldRejected head List.mem_cons_self (headEq.symm ▸ newAccepted)).elim
    | cons other rest' =>
      exact ih rest' (List.cons.inj same).2 (fun x member => oldRejected x (List.mem_cons_of_mem _ member))
        (fun x member => newRejected x (List.mem_cons_of_mem _ member))

/-- When the lookup gives the same ordered family, a completed checked scan determines the
source's exact raw batch. This is stronger than agreement between two first-success tests:
every source derivation against that lookup has the same chosen binding record. -/
theorem Choice.raw_exact {types : List Atom} {expected subject : Atom} {before : Bindings}
    {space : Space} {lookup : TypeLookupRel} {p : TypeMatchingPolicy}
    (choice : Choice expected before types) (queries : ∀ other, lookup before subject expected other → other = types)
    {raw : ResultSet} (source : TypeCastBatchRel space subject expected before raw (lookup := lookup) (matching := p.Rel)) :
    raw = choice.raw subject := by
  cases choice with
  | rejected types denied =>
    cases source with
    | @success _ _ sourceTypes earlier later actual after read split rejected permitted =>
      have fromTypes : actual ∈ types := by rw [← queries sourceTypes read, split]; simp
      exact (denied actual fromTypes after permitted.source).elim
    | failure read denied => rw [queries _ read]; rfl
  | selected earlier actual later after skipped permitted unique model =>
    cases source with
    | @success _ _ sourceTypes sourceEarlier sourceLater sourceType sourceOut read split rejected matched =>
      have same := first_applicable (fun type => ∃ out, p.Rel expected type before out) actual sourceType
        earlier sourceEarlier later sourceLater ((queries _ read).symm.trans split)
        (fun prior present ⟨out, valid⟩ => skipped prior present out valid.source)
        (fun prior present ⟨out, valid⟩ => rejected prior present out valid)
        ⟨after, policy_match permitted model p⟩ ⟨sourceOut, matched⟩
      subst sourceType
      rw [unique sourceOut matched.source]
      rfl
    | @failure _ _ sourceTypes read rejected =>
      have found : actual ∈ sourceTypes := by rw [queries _ read]; simp
      exact (rejected actual found after (policy_match permitted model p)).elim

inductive TypeView where
  | literal | withScope

def TypeView.lookup : TypeView → CastLookup
  | .literal => Completed.rawLookup
  | .withScope => Completed.scopedLookup

def TypeView.read (view : TypeView) (scope : List String) (space : Space)
    (bindings : Bindings) (subject expected : Atom) : List Atom :=
  match view with
  | .literal => getAtomTypes space subject
  | .withScope => getAtomTypesScoped scope space bindings subject expected

theorem literal_query (space : Space) (subject : Atom) : StorageTypesRel space subject (getAtomTypes space subject) := by
  have nonempty : getAtomTypes space subject ≠ [] := by
    have check (types : List Atom) : (if types.isEmpty then [Atom.undefinedType] else types) ≠ [] := by
      cases types <;> simp
    exact check _
  obtain ⟨_, found⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨types, related, _⟩ := (Conformance.typeOfRel_iff_mem_getAtomTypes ..).mpr found
  rw [Conformance.typesOfRel_eq_getAtomTypes related]
  exact related

theorem TypeView.read_licensed (view : TypeView) (scope : List String) (space : Space)
    (bindings : Bindings) (subject expected : Atom) :
    view.lookup scope space bindings subject expected (view.read scope space bindings subject expected) := by
  cases view with
  | literal => exact literal_query space subject
  | withScope =>
    change scopedTypeLookup scope space bindings subject expected (getAtomTypesScoped scope space bindings subject expected)
    exact EquationFreshening.getAtomTypesScoped_scopedTypeLookup scope space bindings subject expected
      (literal_query _ _) (fun _ inside => inside)

/-- The actual scoped lookup represents the entire independently admitted type family
under one name map. It fixes the caller's types, constraints and declared retained names. -/
theorem TypeView.scoped_representative (scope : List String) (space : Space) (bindings : Bindings)
    (subject expected : Atom) (candidate : List Atom)
    (allowed : scopedTypeLookup scope space bindings subject expected candidate) :
    ∃ p : Equiv.Perm String,
      (∀ name ∈ invocationTypeScope scope [] subject expected bindings, p name = name) ∧
      TypeView.withScope.read scope space bindings subject expected = candidate.map (renameTypeVars p) := by
  obtain ⟨written, legal, source⟩ := allowed
  have executable := TypeView.read_licensed .withScope scope space bindings subject expected
  obtain ⟨runtimeWritten, exactRead, computed⟩ := executable
  rw [legal.unique exactRead] at source
  exact Spec.Type.Presentation.ScopeObservation.argumentAlphaVariants_public_fixed_permutation source computed

private def oneFamily (types : List Atom) : TypeLookupRel := fun _ _ _ read => read = types

private theorem witness_family {space : Space} {subject expected : Atom} {before : Bindings}
    {lookup : TypeLookupRel} {p : TypeMatchingPolicy} {raw : ResultSet}
    (source : TypeCastBatchRel space subject expected before raw (lookup := lookup) (matching := p.Rel)) :
    ∃ types, lookup before subject expected types ∧
      TypeCastBatchRel space subject expected before raw (lookup := oneFamily types) (matching := p.Rel) := by
  cases source with
  | success read selected skipped valid => exact ⟨_, read, .success rfl selected skipped valid⟩
  | failure read denied => exact ⟨_, read, .failure rfl denied⟩

/-- The executable scope convention does not remove a source cast with different fresh
spellings. Its entire raw batch is represented by the checked scan under one permutation. -/
theorem Choice.raw_scoped_exact (scope : List String) (space : Space) {subject expected : Atom} {before : Bindings}
    {p : TypeMatchingPolicy} {raw : ResultSet}
    (choice : Choice expected before (TypeView.withScope.read scope space before subject expected))
    (source : TypeCastBatchRel space subject expected before raw
      (lookup := scopedTypeLookup scope space) (matching := p.Rel)) :
    ∃ names : Equiv.Perm String,
      (∀ name ∈ invocationTypeScope scope [] subject expected before, names name = name) ∧
      Spec.Eval.Renaming.results names raw = choice.raw subject := by
  obtain ⟨types, read, selected⟩ := witness_family source
  obtain ⟨names, fixed, aligned⟩ := TypeView.scoped_representative scope space before subject expected types read
  obtain ⟨sameSubject, sameDemand, sameBinding⟩ := FirstSuccessSourceReplies.invocation_scope_fixed
    scope subject expected before names fixed
  have rotated := selected.rename names
  rw [sameSubject, sameDemand, sameBinding] at rotated
  refine ⟨names, fixed, choice.raw_exact ?_ rotated⟩
  intro options query
  change options.map (renameTypeVars names.symm) = types at query
  rw [aligned, ← query]
  exact (Spec.Eval.Renaming.atoms_inverse names.symm options).symm

theorem rejection_for_policy {expected : Atom} {before : Frame} {earlier : List Atom}
    (p : Policy) (skipped : ∀ actual ∈ earlier, ∀ out, ¬ TypeMatchRel expected actual before.bindings out) :
    ∀ actual ∈ earlier, ∀ out, ¬ p.matching.Rel expected actual before.bindings out :=
  fun actual member => not_policy_match (skipped actual member) p.matching

theorem modelled_candidate {expected actual : Atom} {before after : Bindings}
    (valid : TypeMatchRel expected actual before after) (different : after ≠ before)
    (model : ∃ valuation : String → Atom, TypeBindingSatisfied valuation after) :
    UnifyConstraintRel (Entry.Value.ofAtom expected).erase (Entry.Value.ofAtom actual).erase before after := by
  have ordinary : expected ≠ Atom.undefinedType ∧ expected ≠ Atom.atomType ∧ actual ≠ Atom.undefinedType ∧ actual ≠ Atom.atomType := by
    have notWild : ¬Wild expected actual := fun wild => different (valid.wildcard_output wild)
    simpa only [Wild, not_or] using notWild
  obtain ⟨a,b,c,d⟩ := ordinary
  obtain ⟨matched, pattern, merged⟩ := valid.structural_of_nonWildcard a b c d
  simpa only [Entry.Value.erase_ofAtom] using
    (show UnifyConstraintRel expected actual before after from ⟨matched, pattern, (merged.logicalMerge model).comm⟩)

def renew (p : Policy) (before : Frame) (lookup : TypeLookupRel) (subject expected actual : Atom)
    (earlier later : List Atom) (after : Bindings) (fuel : Nat)
    (queried : lookup before.bindings subject expected (earlier ++ actual :: later))
    (skipped : ∀ prior ∈ earlier, ∀ out, ¬TypeMatchRel expected prior before.bindings out)
    (valid : TypeMatchRel expected actual before.bindings after)
    (model : ∃ valuation : String → Atom, TypeBindingSatisfied valuation after) :
    Option {frame : Frame // frame.bindings = after ∧ Frame.CastRenewRel p lookup subject expected before frame} :=
  if same : after = before.bindings then some ⟨before, same.symm, .same _⟩
  else
    match solved : CheckedAnnotatedUnification.solve p.rebuilding fuel before.environment
        (Entry.Value.ofAtom expected) (Entry.Value.ofAtom actual) with
    | none => none
    | some env =>
      let exactRead := CheckedAnnotatedUnification.solve_sound p.rebuilding fuel solved
      let frame : Frame := ⟨after, env, exactRead.certifies_constraint before.certified (modelled_candidate valid same model)⟩
      some ⟨frame, rfl, .matched queried rfl (rejection_for_policy p skipped) (policy_match valid model p.matching) exactRead⟩

theorem renew_eventually (p : Policy) (before : Frame) (lookup : TypeLookupRel) (subject expected actual : Atom)
    (earlier later : List Atom) (after : Bindings)
    (queried : lookup before.bindings subject expected (earlier ++ actual :: later))
    (skipped : ∀ prior ∈ earlier, ∀ out, ¬TypeMatchRel expected prior before.bindings out)
    (valid : TypeMatchRel expected actual before.bindings after)
    (model : ∃ valuation : String → Atom, TypeBindingSatisfied valuation after) :
    ∃ cutoff, ∀ allowance, cutoff ≤ allowance → ∃ renewed,
      renew p before lookup subject expected actual earlier later after allowance queried skipped valid model = some renewed := by
  by_cases same : after = before.bindings
  · refine ⟨0, fun _ _ => ⟨⟨before, same.symm, .same _⟩, ?_⟩⟩
    simp only [renew, dite_eq_left same]
  · have compatible := modelled_candidate valid same model
    obtain ⟨environment, unified, _⟩ := Entry.Value.UnifyRel.of_source_constraint (policy := p.rebuilding)
      before.certified compatible
    obtain ⟨cutoff, computes⟩ := CheckedAnnotatedUnification.solve_eventually p.rebuilding unified
    refine ⟨cutoff, fun allowance enough => ?_⟩
    have solved := computes allowance enough
    simp only [renew, dite_eq_right same]
    split
    · rename_i absent
      cases solved.symm.trans absent
    · exact ⟨_, rfl⟩

structure Checked (p : Policy) (lookup : TypeLookupRel) (space : Space)
    (before : Frame) (original : Entry.Value) (expected : Atom) where
  raw : ResultSet
  values : List Result
  selected : TypeCastBatchRel space original.erase expected before.bindings raw
    (lookup := lookup) (matching := p.matching.Rel)
  delivered : List.Forall₂ (CastResultRel p lookup before original expected) raw values

def finish (p : Policy) (space : Space) (lookup : TypeLookupRel) (before : Frame)
    (original : Entry.Value) (expected : Atom) (fuel : Nat) (types : List Atom)
    (queried : lookup before.bindings original.erase expected types) (choice : Choice expected before.bindings types) :
    Option (Checked p lookup space before original expected) := by
  cases choice with
  | rejected types denied =>
    let diagnostic := fun actual => mkError original.erase (.badType expected actual)
    exact some ⟨types.map (fun actual => (diagnostic actual, before.bindings)),
      types.map (fun actual => castResult original (diagnostic actual) before),
      .failure queried (rejection_for_policy p denied), by
        clear queried denied
        induction types with
        | nil => exact .nil
        | cons actual rest ih => exact .cons ⟨(raw_castResult ..).symm, .same _, rfl⟩ ih⟩
  | selected earlier actual later after skipped allowed unique model =>
    exact do
      let renewed ← renew p before lookup original.erase expected actual earlier later after fuel queried skipped allowed model
      let result := castResult original original.erase renewed.val
      return ⟨[(original.erase, after)], [result],
        .success queried rfl (rejection_for_policy p skipped) (policy_match allowed model p.matching),
        .cons ⟨by simp [result, renewed.property.1], renewed.property.2, rfl⟩ .nil⟩

def check (view : TypeView) (scope : List String) (p : Policy) (space : Space) (before : Frame)
    (original : Entry.Value) (expected : Atom) (fuel : Nat) :
    Option (Checked p (view.lookup scope space) space before original expected) := do
  let types := view.read scope space before.bindings original.erase expected
  let complete ← scan expected before types
  finish p space (view.lookup scope space) before original expected fuel types
    (view.read_licensed scope space before.bindings original.erase expected) complete

theorem finish_preserves_raw (p : Policy) (space : Space) (lookup : TypeLookupRel) (before : Frame)
    (original : Entry.Value) (expected : Atom) (fuel : Nat) (types : List Atom)
    (queried : lookup before.bindings original.erase expected types) (choice : Choice expected before.bindings types)
    {checked : Checked p lookup space before original expected}
    (done : finish p space lookup before original expected fuel types queried choice = some checked) :
    checked.raw = choice.raw original.erase := by
  cases choice with
  | rejected types denied =>
    simp only [finish, Option.some.injEq] at done
    subst checked
    rfl
  | selected earlier actual later after skipped valid unique model =>
    simp only [finish] at done
    cases written : renew p before lookup original.erase expected actual earlier later after fuel queried skipped valid model with
    | none => simp [written] at done
    | some frame =>
      simp only [written, bind, Option.bind_some, pure, Option.some.injEq] at done
      subst checked
      rfl

/-- A returned executable cast witnesses the exact ordered source scan it used,
so the literal and scoped converse laws apply to the data actually delivered. -/
theorem check_returns_scan (view : TypeView) (scope : List String) (p : Policy) (space : Space) (before : Frame)
    (original : Entry.Value) (expected : Atom) (fuel : Nat)
    {checked : Checked p (view.lookup scope space) space before original expected}
    (done : check view scope p space before original expected fuel = some checked) :
    let types := view.read scope space before.bindings original.erase expected
    ∃ choice : Choice expected before.bindings types, scan expected before types = some choice ∧
      checked.raw = choice.raw original.erase := by
  let types := view.read scope space before.bindings original.erase expected
  have built : (scan expected before types).bind (fun choice =>
      finish p space (view.lookup scope space) before original expected fuel types
        (view.read_licensed scope space before.bindings original.erase expected) choice) = some checked := done
  obtain ⟨choice, selected, framed⟩ := Option.bind_eq_some_iff.mp built
  exact ⟨choice, selected, finish_preserves_raw p space _ before original expected fuel types _ choice framed⟩

theorem frame_ext {left right : Frame} (binding : left.bindings = right.bindings)
    (environment : left.environment = right.environment) : left = right := by
  cases left
  cases right
  cases binding
  cases environment
  rfl

/-- Once a cast learned a binding, it cannot take the unchanged-frame branch. The legal
first choice and the computed annotated unifier determine its entire contextual result. -/
theorem new_binding_result_exact {p : Policy} {lookup : TypeLookupRel} {before : Frame}
    {original : Entry.Value} {expected : Atom} {raw : ResultPair} {first second : Result}
    (queries : ∀ left right, lookup before.bindings original.erase expected left →
      lookup before.bindings original.erase expected right → left = right)
    (changed : raw.2 ≠ before.bindings)
    (checked : CastResultRel p lookup before original expected raw first)
    (source : CastResultRel p lookup before original expected raw second) : first = second := by
  apply Prod.ext (checked.payload.trans source.payload.symm)
  have leftB : first.2.bindings = raw.2 := (congrArg Prod.snd checked.readout).symm
  have rightB : second.2.bindings = raw.2 := (congrArg Prod.snd source.readout).symm
  have left := checked.renewed
  have right := source.renewed
  clear checked source
  generalize first.2 = firstFrame at left leftB ⊢
  generalize second.2 = secondFrame at right rightB ⊢
  cases left with
  | same => exact (changed leftB.symm).elim
  | matched leftQuery leftAt leftSkipped leftHit leftRead =>
    cases right with
    | same => exact (changed rightB.symm).elim
    | matched rightQuery rightAt rightSkipped rightHit rightRead =>
      have sameType := first_applicable (fun type => ∃ out, p.matching.Rel expected type before.bindings out)
        _ _ _ _ _ _ (leftAt.symm.trans ((queries _ _ leftQuery rightQuery).trans rightAt))
        (fun type member ⟨out, matching⟩ => leftSkipped type member out matching)
        (fun type member ⟨out, matching⟩ => rightSkipped type member out matching)
        ⟨_, leftHit⟩ ⟨_, rightHit⟩
      cases sameType
      exact frame_ext (leftB.trans rightB.symm) (CheckedAnnotatedUnification.environment_unique leftRead rightRead)

/-- A cast whose binding record did not change retains the annotated frame,
even if the source presents its renewal through the unification branch. -/
theorem unchanged_binding_result_exact {p : Policy} {lookup : TypeLookupRel}
    {before : Frame} {original : Entry.Value} {expected : Atom} {raw : ResultPair} {item : Result}
    (unchanged : raw.2 = before.bindings)
    (output : CastResultRel p lookup before original expected raw item) : item.2 = before := by
  have same : item.2.bindings = before.bindings :=
    (congrArg Prod.snd output.readout).symm.trans unchanged
  have renewed := output.renewed
  generalize item.2 = frame at same renewed ⊢
  cases renewed with
  | same => rfl
  | matched _ _ _ _ unified =>
    exact frame_ext same (CheckedAnnotatedUnification.unchanged_of_same_theory unified
      before.certified (same ▸ frame.certified))

/-- A fixed ordered type family determines every annotated result in a given
raw cast batch. -/
theorem emitted_unique {p : Policy} {lookup : TypeLookupRel} {before : Frame}
    {original : Entry.Value} {expected : Atom} {raw : ResultSet} {left right : List Result}
    (queries : ∀ first second, lookup before.bindings original.erase expected first →
      lookup before.bindings original.erase expected second → first = second)
    (computed : List.Forall₂ (CastResultRel p lookup before original expected) raw left)
    (source : List.Forall₂ (CastResultRel p lookup before original expected) raw right) :
    left = right := by
  induction computed generalizing right with
  | nil => cases source; rfl
  | @cons occurrence answer occurrences answers checked tail ih =>
    cases source with
    | cons reported rest =>
      apply congrArg₂ List.cons _ (ih rest)
      by_cases same : occurrence.2 = before.bindings
      · exact Prod.ext (checked.payload.trans reported.payload.symm)
          ((unchanged_binding_result_exact same checked).trans (unchanged_binding_result_exact same reported).symm)
      · exact new_binding_result_exact queries same checked reported

/-- With a literal query policy, the computed cast is the whole answer, not
just one allowed choice. This includes annotations, order, and repeated
diagnostics. Scoped queries instead need an explicit renaming witness. -/
theorem literal_values_exact (scope : List String) (p : Policy) (space : Space) (before : Frame)
    (original : Entry.Value) (expected : Atom) (fuel : Nat)
    {checked : Checked p (TypeView.literal.lookup scope space) space before original expected}
    (done : check .literal scope p space before original expected fuel = some checked)
    {raw : ResultSet} {values : List Result}
    (source : TypeCastBatchRel space original.erase expected before.bindings raw
      (lookup := TypeView.literal.lookup scope space) (matching := p.matching.Rel))
    (emitted : List.Forall₂ (CastResultRel p (TypeView.literal.lookup scope space) before original expected) raw values) :
    values = checked.values := by
  obtain ⟨choice, _, sameRaw⟩ := check_returns_scan .literal scope p space before original expected fuel done
  have exactQuery : ∀ other, TypeView.literal.lookup scope space before.bindings original.erase expected other →
      other = TypeView.literal.read scope space before.bindings original.erase expected :=
    fun _ queried => StorageTypesRel.unique queried (literal_query space original.erase)
  have sourceRaw := (choice.raw_exact exactQuery source).trans sameRaw.symm
  rw [sourceRaw] at emitted
  exact emitted_unique (fun _ _ first second => StorageTypesRel.unique first second) emitted checked.delivered

/-- A completed failure has no modelled match to renew. Its diagnostics retain the exact
incoming activation, one occurrence for every type in the failed query. -/
theorem failed_cast_retains_frame {p : Policy} {lookup : TypeLookupRel} {before : Frame}
    {original : Entry.Value} {expected : Atom} {raw : ResultPair} {item : Result}
    {types : List Atom} (final : ∀ other, lookup before.bindings original.erase expected other → other = types)
    (denied : ∀ type ∈ types, ∀ out, ¬p.matching.Rel expected type before.bindings out)
    (output : CastResultRel p lookup before original expected raw item) : item.2 = before := by
  have renewal := output.renewed
  generalize item.2 = reached at renewal ⊢
  cases renewal with
  | same => rfl
  | matched asked order failed matchesRead _ =>
    refine (denied _ ?_ _ matchesRead).elim
    rw [← final _ asked, order]
    simp

end Mettapedia.Languages.MeTTa.HE.CheckedCastBatch
