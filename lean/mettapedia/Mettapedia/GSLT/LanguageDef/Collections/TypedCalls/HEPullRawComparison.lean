module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullStructuralComparison

@[expose] public section

/-!
# Raw and contextually renewed HE comparison words

A comparison yields raw source binding occurrences before any contextual
renewal. The record may lack a finite valuation; no occurrence can be
erased for that reason. The ordered word and the proof of an empty word
are independent of the choice of a carrier for ensuing evaluation.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawComparison

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type (TypeMatchRel)
open Spec.Eval.Completed (Frame Policy TypeCheckRel)

structure Evidence (before : Bindings) (left right : Atom) (records : List Bindings) : Prop where
  occurrence : ∀ record ∈ records, TypeMatchRel left right before record
  absent : records = [] → ∀ record, ¬ TypeMatchRel left right before record

structure Word (before : Bindings) (left right : Atom) where
  records : List Bindings
  source : Evidence before left right records

def validate (before : Bindings) (left right : Atom) (sourceDepth : Nat) :
    (records : List Bindings) → Option (PLift (Evidence before left right records))
  | [] => do
    let table ← CheckedTypeChoices.rawCheck before left right sourceDepth
    if empty : table.values = [] then
      let absent : ∀ record, ¬ TypeMatchRel left right before record := by
        intro record licensed
        have member := (table.exact record).mpr licensed
        rw [empty] at member
        cases member
      let noOccurrence : ∀ record ∈ ([] : List Bindings), TypeMatchRel left right before record := by
        intro _ present
        cases present
      some ⟨⟨noOccurrence, fun _ => absent⟩⟩
    else none
  | first :: later =>
    if found : (first :: later).all (fun record =>
        decide (record ∈ CheckedTypeChoices.search before left right sourceDepth)) = true then
      some ⟨⟨fun record present => CheckedTypeChoices.search_sound
        (of_decide_eq_true (List.all_eq_true.mp found record present)),
        fun empty => by cases empty⟩⟩
    else none

def compare (before : Bindings) (left right : Atom) (orderedDepth sourceDepth : Nat) :
    Option (Word before left right) := do
  if matchTypesCovered left right before orderedDepth then
    let records := matchTypes left right before orderedDepth
    let evidence ← validate before left right sourceDepth records
    return ⟨records, evidence.down⟩
  else none

theorem ordered {before : Bindings} {left right : Atom} {orderedDepth sourceDepth : Nat}
    {result : Word before left right} (returned : compare before left right orderedDepth sourceDepth = some result)
    (extra : Nat) : result.records = matchTypes left right before (orderedDepth + extra) := by
  unfold compare at returned
  split at returned
  · rename_i covered
    cases found : validate before left right sourceDepth (matchTypes left right before orderedDepth) with
    | none => simp [found] at returned
    | some prior =>
      simp only [found, bind, Option.bind_some, pure, Option.some.injEq] at returned
      subst result
      exact (matchTypesCovered_stable left right before orderedDepth extra covered).symm
  · cases returned

private theorem validate_eventually {before : Bindings} {left right : Atom} {records : List Bindings}
    (source : Evidence before left right records) :
    ∃ lower, ∀ depth, lower ≤ depth →
      ∃ checked, validate before left right depth records = some checked := by
  cases records with
  | nil =>
    obtain ⟨lower, reached⟩ := CheckedTypeChoices.rawCheck_eventually_empty before left right (source.absent rfl)
    refine ⟨lower, fun depth enough => ?_⟩
    obtain ⟨table, checked, empty⟩ := reached depth enough
    simp only [validate, checked, bind, Option.bind_some, dite_eq_left empty]
    exact ⟨⟨source⟩, True.intro⟩
  | cons first later =>
    have bounded : ∀ records : List Bindings,
        (∀ record ∈ records, TypeMatchRel left right before record) →
        ∃ lower, ∀ depth, lower ≤ depth → ∀ record ∈ records,
          record ∈ CheckedTypeChoices.search before left right depth := by
      intro records
      induction records with
      | nil => exact fun _ => ⟨0, fun _ _ _ present => by cases present⟩
      | cons head rest ih =>
        intro good
        obtain ⟨a, first⟩ := CheckedTypeChoices.search_eventually (good head List.mem_cons_self)
        obtain ⟨b, tail⟩ := ih (fun record present => good record (List.mem_cons_of_mem _ present))
        refine ⟨max a b, fun depth enough record present => ?_⟩
        rcases List.mem_cons.mp present with rfl | later
        · exact first depth ((Nat.le_max_left a b).trans enough)
        · exact tail depth ((Nat.le_max_right a b).trans enough) record later
    obtain ⟨lower, reached⟩ := bounded _ source.occurrence
    refine ⟨lower, fun depth enough => ?_⟩
    have all := List.all_eq_true.mpr (fun record present => decide_eq_true (reached depth enough record present))
    simp only [validate, dite_eq_left all]
    exact ⟨⟨source⟩, True.intro⟩

/-- Given a covered source word, increasing the validation budget eventually
returns that very word, even when it cannot be given any finite frame. -/
theorem eventually {before : Bindings} {left right : Atom} {orderedDepth : Nat}
    (covered : matchTypesCovered left right before orderedDepth = true)
    (source : Evidence before left right (matchTypes left right before orderedDepth)) :
    ∃ lower, ∀ depth, lower ≤ depth → ∃ result,
      compare before left right orderedDepth depth = some result ∧
      result.records = matchTypes left right before orderedDepth := by
  obtain ⟨lower, reached⟩ := validate_eventually source
  refine ⟨lower, fun depth enough => ?_⟩
  obtain ⟨proof, valid⟩ := reached depth enough
  simp only [compare, covered, ite_true, valid, bind, Option.bind_some]
  exact ⟨_, rfl, rfl⟩

/-- When both interpretations are available at the same comparison, the
finite-frame result erases to the raw word occurrence for occurrence. -/
theorem agrees_with_renewal {limits : HEPullStructuralComparison.Limits}
    {policy : Policy} {before : Frame} {left right : Atom} {depth : Nat}
    {raw : Word before.bindings left right}
    {checked : HEPullStructuralComparison.Verdict policy before left right
      (matchTypes left right before.bindings limits.orderedDepth)}
    (records : compare before.bindings left right limits.orderedDepth depth = some raw)
    (frames : HEPullStructuralComparison.check limits policy before left right = some checked) :
    checked.frames.map Frame.bindings = raw.records :=
  (HEPullStructuralComparison.check_ordered frames 0).trans (ordered records 0).symm

/-- In the raw profile a permitted record without a finite valuation is not
an empty comparison. Nor can a different presentation of the same match
make it fit in the finite carrier. -/
theorem no_finite_verdict {policy : Policy} {before : Frame} {left right : Atom} {record : Bindings}
    (raw : policy.matching = .raw)
    (matched : TypeMatchRel left right before.bindings record)
    (noModel : ¬ CheckedTypeChoices.Model record) :
    ¬ ∃ verdict, TypeCheckRel policy left before right verdict := by
  rintro ⟨verdict, checked⟩
  cases checked with
  | @accepted after reached =>
    obtain ⟨v, satisfied⟩ := after.certified.satisfiable
    exact noModel ⟨v, ((Spec.Type.MatchModels.same_source matched reached.source).1 v).mpr satisfied⟩
  | rejected absent =>
    apply absent record
    rw [raw]
    exact matched

#print axioms ordered
#print axioms eventually
#print axioms agrees_with_renewal
#print axioms no_finite_verdict

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawComparison

end
