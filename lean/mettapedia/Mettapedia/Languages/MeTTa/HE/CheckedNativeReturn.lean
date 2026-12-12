module

public import Mettapedia.Languages.MeTTa.HE.ScopedCastSearch
public import Mettapedia.Languages.MeTTa.HE.EntryClassification

/-! A completed producer value is kept or cast without reentering its syntax. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.CheckedNativeReturn

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed Spec.Type
open Spec.Type.Conformance (isEmptyOrErrorRel_iff_isEmptyOrError)
open ScopedInvocationSupport (boundedLookup)
open Mettapedia.Algorithms.ExhaustiveSearch (Cover)

protected local instance (value : Atom) : Decidable (IsEmptyOrErrorRel value) :=
  decidable_of_iff _ (isEmptyOrErrorRel_iff_isEmptyOrError value).symm

protected theorem keep_iff (value expected : Atom) :
    (IsEmptyOrErrorRel value ∨ expected = Atom.undefinedType ∨ EntryClassification.RawDemand value expected) ↔
      CompletedNativeKeepRel value expected := by
  constructor
  · rintro (stopped | undefined | atom | raw)
    · exact .inl stopped
    · exact .inr (.inl undefined)
    · exact .inr (.inr (.inl atom))
    · exact .inr (.inr (.inr ⟨_, metaTypeRel_iff.mpr rfl, raw⟩))
  · rintro (stopped | undefined | atom | ⟨kind, intrinsic, allowed⟩)
    · exact .inl stopped
    · exact .inr (.inl undefined)
    · exact .inr (.inr (.inl atom))
    · exact .inr (.inr (.inr ((metaTypeRel_iff.mp intrinsic) ▸ allowed)))
open Mettapedia.Languages.MeTTa.HE.CheckedNativeReturn (keep_iff)

local instance (value expected : Atom) : Decidable (CompletedNativeKeepRel value expected) :=
  decidable_of_iff _ (keep_iff value expected)

/-- Keep is decidable without a read. The cast alternative uses the complete
bounded type catalogue, including returned diagnostics. -/
def check (alphabet scope : List String) (space : Space) (p : Policy) (frame : Frame)
    (value : Entry.Value) (expected : Atom) (allowance : Nat) :
    Option (Cover (NativeCompletedReturnRel space (boundedLookup alphabet scope space) p value expected frame)) :=
  if keep : CompletedNativeKeepRel value.erase expected then
    some (Cover.singleton [(value, frame)] (.keep keep) (fun _ source => by
      cases source with
      | keep => rfl
      | cast denies _ _ => exact (denies keep).elim))
  else do
    let choices ← ScopedCastSearch.checkSingleton alphabet scope space p frame value expected allowance
    return choices.transport (fun _ => by
      constructor
      · rintro ⟨raw, selected, delivered⟩
        exact .cast keep selected delivered
      · intro source
        cases source with
        | keep kept => exact (keep kept).elim
        | cast _ selected delivered => exact ⟨_, selected, delivered⟩)

theorem cast_checked {alphabet scope : List String} {space : Space} {p : Policy} {frame : Frame}
    {value : Entry.Value} {expected : Atom} {allowance : Nat}
    (cannotKeep : ¬CompletedNativeKeepRel value.erase expected)
    {catalogue : Cover (NativeCompletedReturnRel space (boundedLookup alphabet scope space) p value expected frame)}
    (compiled : check alphabet scope space p frame value expected allowance = some catalogue) :
    ∃ accepted, ScopedCastSearch.checkSingleton alphabet scope space p frame value expected allowance = some accepted := by
  simp only [check, dif_neg cannotKeep] at compiled
  obtain ⟨choices, complete, _⟩ := Option.bind_eq_some_iff.mp compiled
  exact ⟨choices, complete⟩

theorem forget_bound {alphabet scope : List String} {space : Space} {p : Policy} {frame : Frame}
    {value : Entry.Value} {expected : Atom} {results : List Result}
    (source : NativeCompletedReturnRel space (boundedLookup alphabet scope space) p value expected frame results) :
    NativeCompletedReturnRel space (scopedLookup scope space) p value expected frame results := by
  cases source with
  | keep keep => exact .keep keep
  | cast declines selected delivered =>
    obtain ⟨_, batch, paired⟩ := ScopedCastSearch.forget_bound ⟨_, selected, delivered⟩
    exact .cast declines batch paired

inductive Choice where
  | keep
  | cast (family : Nat) (selected : CheckedCastChoices.FamilyChoice)

abbrev Selected (alphabet scope : List String) (space : Space) (p : Policy) (frame : Frame)
    (value : Entry.Value) (expected : Atom) :=
  { results : List Result // NativeCompletedReturnRel space (boundedLookup alphabet scope space) p value expected frame results }

/-- Check one completed native return without reentering the syntax or
requiring a catalogue of any other return presentations. -/
def select (alphabet scope : List String) (space : Space) (p : Policy) (frame : Frame)
    (value : Entry.Value) (expected : Atom) (allowance : Nat) (choice : Choice) :
    Option (Selected alphabet scope space p frame value expected) :=
  if kept : CompletedNativeKeepRel value.erase expected then
    match choice with
    | .keep => some ⟨[(value, frame)], .keep kept⟩
    | .cast .. => none
  else
    match choice with
    | .keep => none
    | .cast index recipe => do
      let selected ← ScopedCastSearch.select alphabet scope space p frame value expected allowance index recipe
      let allowed : NativeCompletedReturnRel space (boundedLookup alphabet scope space) p value expected frame selected.val :=
        Exists.elim selected.property fun _ legal => .cast kept legal.1 legal.2
      return ⟨selected.val, allowed⟩

theorem select_eventually (alphabet scope : List String) (space : Space) (p : Policy) (frame : Frame)
    (value : Entry.Value) (expected : Atom) {results : List Result}
    (source : NativeCompletedReturnRel space (boundedLookup alphabet scope space) p value expected frame results) :
    ∃ choice lower, ∀ allowance, lower ≤ allowance → ∃ accepted,
      select alphabet scope space p frame value expected allowance choice = some accepted ∧ accepted.val = results := by
  cases source with
  | keep kept =>
    refine ⟨.keep, 0, fun _ _ => ?_⟩
    simp only [select, dif_pos kept]
    exact ⟨_, rfl, rfl⟩
  | cast notKept cast delivered =>
    obtain ⟨index, recipe, lower, ready⟩ := ScopedCastSearch.select_batch_eventually alphabet scope space p
      frame value expected ⟨_, cast, delivered⟩
    refine ⟨.cast index recipe, lower, fun allowance enough => ?_⟩
    obtain ⟨result, reached, exactResults⟩ := ready allowance enough
    simp only [select, dif_neg notKept, reached, bind, Option.bind_some]
    exact ⟨_, rfl, exactResults⟩

end Mettapedia.Languages.MeTTa.HE.CheckedNativeReturn
