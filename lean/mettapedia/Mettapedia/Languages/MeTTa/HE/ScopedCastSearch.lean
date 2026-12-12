module

public import Mettapedia.Languages.MeTTa.HE.CheckedCastChoices
public import Mettapedia.Languages.MeTTa.HE.ScopedInvocationSupport

/-!
# Checked cast coverage for scoped type families

A finite alphabet needs room for one complete family per observable cast,
not two independent copies of the whole declaration set. A single
permutation maps that witness and its complete contextual output.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.ScopedCastSearch

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Type.Presentation.TypeSubst (typeVarsList)
open Spec.Type.Presentation.ScopeObservation (typeVarsList_renameTypeVars)
open ScopedInvocationSupport (boundedLookup rename_boundedLookup)
open ScopedTypeCatalogue (lookup_iff lookup_represents queryAlphabet Within)
open CheckedCastChoices (Batch FamilyChoice batch_iff)
open Mettapedia.Algorithms.ExhaustiveSearch (Cover)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes)

def reader (alphabet scope : List String) (space : Space) (before : Frame) (original : Entry.Value) (expected : Atom) :
    Cover (boundedLookup alphabet scope space before.bindings original.erase expected) :=
  ⟨ScopedTypeCatalogue.lookup alphabet scope space before.bindings original.erase expected,
    lookup_iff alphabet scope space before.bindings original.erase expected⟩

def check (alphabet scope : List String) (space : Space) (p : Policy) (before : Frame)
    (original : Entry.Value) (expected : Atom) (allowance : Nat) :
    Option (Cover (Batch space p (boundedLookup alphabet scope space) before original expected)) :=
  CheckedCastChoices.check p space (boundedLookup alphabet scope space) before original expected allowance
    (reader alphabet scope space before original expected)

def checkSingleton (alphabet scope : List String) (space : Space) (p : Policy) (before : Frame)
    (original : Entry.Value) (expected : Atom) (allowance : Nat) :
    Option (Cover (Batch space p (boundedLookup alphabet scope space) before original expected)) :=
  CheckedCastChoices.checkSingleton p space (boundedLookup alphabet scope space) before original expected allowance
    (reader alphabet scope space before original expected)

def select (alphabet scope : List String) (space : Space) (p : Policy) (before : Frame)
    (original : Entry.Value) (expected : Atom) (allowance familyIndex : Nat) (choice : FamilyChoice) :
    Option (CheckedCastChoices.Selected space p (boundedLookup alphabet scope space) before original expected) :=
  let types := reader alphabet scope space before original expected
  match read : types.values[familyIndex]? with
  | none => none
  | some family => CheckedCastChoices.replayFamily p space (boundedLookup alphabet scope space) before original expected
    allowance family ((types.exact _).mp (List.mem_of_getElem? read)) choice

private theorem select_at (alphabet scope : List String) (space : Space) (p : Policy) (before : Frame)
    (original : Entry.Value) (expected : Atom) (allowance familyIndex : Nat) (family : List Atom)
    (queried : boundedLookup alphabet scope space before.bindings original.erase expected family)
    (read : (reader alphabet scope space before original expected).values[familyIndex]? = some family)
    (choice : FamilyChoice) :
    select alphabet scope space p before original expected allowance familyIndex choice =
      CheckedCastChoices.replayFamily p space (boundedLookup alphabet scope space) before original expected
        allowance family queried choice := by
  simp only [select]
  split
  · rename_i absent
    cases absent.symm.trans read
  · rename_i family seen
    obtain rfl := Option.some.inj (seen.symm.trans read)
    rfl

theorem select_eventually (alphabet scope : List String) (space : Space) (p : Policy) (before after : Frame)
    (original : Entry.Value) (expected actual : Atom) (earlier later : List Atom) (earlierFuel familyIndex : Nat)
    (read : (reader alphabet scope space before original expected).values[familyIndex]? = some (earlier ++ actual :: later))
    {negative : PLift (∀ tested ∈ earlier, ∀ out, ¬p.matching.Rel expected tested before.bindings out)}
    (skipped : CheckedCastChoices.rejectPrefix p before expected earlierFuel earlier = some negative)
    (retained : Frame.TypeRenewRel p expected actual before after) :
    ∃ lower, ∀ fuel, lower ≤ fuel → ∃ selected,
      select alphabet scope space p before original expected earlierFuel familyIndex (.matched earlier.length fuel after.bindings) =
        some selected ∧ selected.val = [castResult original original.erase after] := by
  let types := reader alphabet scope space before original expected
  have queried := (types.exact _).mp (List.mem_of_getElem? read)
  obtain ⟨m, n, ready⟩ := CheckedCastChoices.selectFamily_eventually p space (boundedLookup alphabet scope space)
    before after original expected actual earlier later earlierFuel queried skipped retained
  refine ⟨max m n, fun fuel enough => ?_⟩
  rw [select_at alphabet scope space p before original expected earlierFuel familyIndex _ queried read]
  exact ready fuel fuel (Nat.le_trans (Nat.le_max_left ..) enough) (Nat.le_trans (Nat.le_max_right ..) enough)

theorem select_batch_eventually (alphabet scope : List String) (space : Space) (p : Policy)
    (before : Frame) (original : Entry.Value) (expected : Atom) {values : List Result}
    (source : Batch space p (boundedLookup alphabet scope space) before original expected values) :
    ∃ familyIndex choice lower, ∀ allowance, lower ≤ allowance → ∃ selected,
      select alphabet scope space p before original expected allowance familyIndex choice = some selected ∧
      selected.val = values := by
  obtain ⟨family, legal, once⟩ := batch_iff.mp source
  let types := reader alphabet scope space before original expected
  obtain ⟨position, read⟩ := List.mem_iff_getElem?.mp ((types.exact family).mpr legal)
  obtain ⟨choice, lower, ready⟩ := CheckedCastChoices.replayFamily_eventually p space (boundedLookup alphabet scope space)
    before original expected family legal once
  refine ⟨position, choice, lower, fun allowance enough => ?_⟩
  rw [select_at alphabet scope space p before original expected allowance position family legal read]
  exact ready allowance enough

theorem forget_bound {alphabet scope : List String} {space : Space} {p : Policy} {before : Frame}
    {original : Entry.Value} {expected : Atom} {results : List Result}
    (prepared : Batch space p (boundedLookup alphabet scope space) before original expected results) :
    Batch space p (scopedLookup scope space) before original expected results :=
  CheckedCastChoices.Batch.change_lookup prepared (fun _ _ _ _ admitted => admitted.1)

theorem normalized_cast (retained scope : List String) (space : Space) (p : Policy)
    (before : Frame) (original : Entry.Value) (expected : Atom) {results : List Result}
    (source : Batch space p (scopedLookup scope space) before original expected results) :
    ∃ names : Equiv.Perm String, Fixes (retained ++ invocationTypeScope scope [] original.erase expected before.bindings) names ∧
      Batch (Renaming.space names space) p
        (boundedLookup (queryAlphabet retained scope space before.bindings original.erase expected)
          (scope.map names) (Renaming.space names space))
        (before.rename names) (original.rename names) (renameTypeVars names expected)
        (results.map (Result.rename names)) := by
  obtain ⟨family, read, batch⟩ := batch_iff.mp source
  obtain ⟨names, held, placed⟩ := lookup_represents retained scope space before.bindings original.erase expected read
  let alphabet := queryAlphabet retained scope space before.bindings original.erase expected
  have fits : Within alphabet (typeVarsList family |>.map names) := by
    rw [← typeVarsList_renameTypeVars]
    exact ((lookup_iff ..).mp placed).2
  have includes : Within (alphabet.map names.symm) (typeVarsList family) := fun name appears =>
    List.mem_map.mpr ⟨names name, fits _ (List.mem_map_of_mem appears), names.symm_apply_apply name⟩
  have bounded : Batch space p (boundedLookup (alphabet.map names.symm) scope space) before original expected results :=
    CheckedCastChoices.Batch.change_lookup batch (fun _ _ _ _ chosen => ⟨chosen.1, chosen.2.symm ▸ includes⟩)
  have whole := CheckedCastChoices.Batch.rename names bounded
  have mapTwice : (alphabet.map names.symm).map names = alphabet := by
    rw [List.map_map, show names ∘ names.symm = id from funext names.apply_symm_apply, List.map_id]
  rw [← renameCastLookup_apply, rename_boundedLookup, mapTwice] at whole
  exact ⟨names, held, whole⟩

end Mettapedia.Languages.MeTTa.HE.ScopedCastSearch
