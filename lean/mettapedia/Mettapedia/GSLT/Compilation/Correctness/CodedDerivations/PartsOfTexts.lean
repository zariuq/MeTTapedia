module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Portions

/-!
# A part of a text

How an inference is read depends on the operations and judgments of its text, and not on the other inferences. So what
the reader finds for a long text, it finds for every part of it. `part xs places` has the entries of a list at some
places.

* `reading_within`: an inference is read in the same way in a text with other inferences.
* `readings_part`: the inferences of a part of a text are read as in the whole text.
* `codes_part`, `settled_part`: so they have the same codes, and they pass the same tests.
* `fits_of_found`: a text is examined one inference after the other.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open ParametricDecode (Declarations)
open FamilyFormation (Reading Position reading readings)

/-! ## The entries at some places -/

/-- The entries of a list at some places, in the order of these places. -/
def part {A : Type} (xs : List A) (places : List Nat) : List A := places.filterMap (xs[·]?)

theorem part_map {A B : Type} (f : A → B) (xs : List A) (places : List Nat) :
    part (xs.map f) places = (part xs places).map f := by
  simp [part, List.map_filterMap]

theorem mem_of_part {A : Type} {xs : List A} {places : List Nat} {x : A} (mem : x ∈ part xs places) : x ∈ xs := by
  obtain ⟨i, _, there⟩ := List.mem_filterMap.mp mem
  exact List.mem_of_getElem? there

/-- Entries at places from `n` on. -/
theorem mem_drop_of_part {A : Type} {xs : List A} {places : List Nat} {n : Nat} (behind : ∀ p ∈ places, n ≤ p) {x : A}
    (mem : x ∈ part xs places) : x ∈ xs.drop n := by
  obtain ⟨i, inside, there⟩ := List.mem_filterMap.mp mem
  refine List.mem_of_getElem? (i := i - n) ?_
  rw [List.getElem?_drop, Nat.add_sub_cancel' (behind i inside)]
  exact there

theorem part_getElem? {A : Type} {xs : List A} : ∀ {places : List Nat}, (∀ p ∈ places, p < xs.length) → ∀ j : Nat,
    (part xs places)[j]? = places[j]?.bind (xs[·]?)
  | [], _, _ => rfl
  | p :: places, inside, j => by
      have here : part xs (p :: places) = xs[p]'(inside p (.head _)) :: part xs places := by
        rw [part, List.filterMap_cons, List.getElem?_eq_getElem (inside p (.head _))]
        rfl
      rw [here]
      cases j with
      | zero => simp [List.getElem?_eq_getElem (inside p (.head _))]
      | succ j =>
          rw [List.getElem?_cons_succ, List.getElem?_cons_succ]
          exact part_getElem? (fun q mem => inside q (.tail _ mem)) j

theorem part_length {A : Type} {xs : List A} : ∀ {places : List Nat}, (∀ p ∈ places, p < xs.length) →
    (part xs places).length = places.length
  | [], _ => rfl
  | p :: places, inside => by
      rw [part, List.filterMap_cons, List.getElem?_eq_getElem (inside p (.head _))]
      exact congrArg (· + 1) (part_length fun q mem => inside q (.tail _ mem))

/-! ## Inferences in a text with other inferences -/

section Readings
variable {K : Sorts} {k : Declarations K} {is rs : List (Scheme K ParametricDecode.Rule)}

/-- An inference of a text, in a text with other inferences. -/
def _root_.Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.Reading.within
    (rs : List (Scheme K ParametricDecode.Rule)) (r : Reading (withRules k is)) : Reading (withRules k rs) :=
  ⟨r.names, ⟨r.scope.context, r.scope.dependencies, r.scope.captures⟩, r.body⟩

private theorem map_bind {A B C : Type} (x : Except String A) (f : A → Except String B) (g : B → C) :
    (x >>= f).map g = x >>= fun a => (f a).map g := by cases x <;> rfl

/-- An inference is read as if it were the only one. -/
theorem reading_alone (i : Fin rs.length) : reading (withRules k rs) i =
    (reading (withRules k [rs.get i]) ⟨0, Nat.zero_lt_one⟩).map (·.within rs) := by
  unfold reading
  rw [map_bind, show SortInference.constraints (withRules k rs) ((withRules k rs).rules.get i).body =
    SortInference.constraints (withRules k [rs.get i]) (rs.get i).body from rfl]
  refine bind_congr fun p => ?_
  rw [map_bind]
  refine bind_congr fun ts => ?_
  rw [map_bind]
  exact rfl

/-- **An inference is read in the same way in a text with other inferences.** -/
theorem reading_within {i : Fin is.length} {j : Fin rs.length} (same : is.get i = rs.get j) :
    reading (withRules k rs) j = (reading (withRules k is) i).map (·.within rs) := by
  rw [reading_alone j, reading_alone i, same]
  cases reading (withRules k [rs.get j]) ⟨0, Nat.zero_lt_one⟩ <;> rfl
end Readings

/-! ## A part of a text -/

section Parts
variable {K : Sorts} {d : Declarations K} (accepted : (readings d).isOk = true) {places : List Nat}
  (inside : ∀ p ∈ places, p < d.rules.length)
include accepted inside

/-- **The inferences of a part of a text are read as in the whole text.** -/
theorem readings_part : readings (withRules d (part d.rules places)) =
    .ok ((part (found d) places).map fun r => Reading.within (k := d) (is := d.rules) (part d.rules places) r) := by
  have count : (found d).length = d.rules.length := found_length accepted
  have inside' : ∀ p ∈ places, p < (found d).length := fun p mem => count ▸ inside p mem
  refine List.mapM_eq_ok_iff_forall₂.mpr (List.forall₂_iff_get.mpr ⟨?_, fun j here there => ?_⟩)
  · rw [List.length_finRange, List.length_map, part_length inside']
    exact part_length inside
  · rw [List.length_finRange] at here
    have small : j < places.length := lt_of_lt_of_eq here (part_length inside)
    have rule := part_getElem? inside j
    have read := part_getElem? inside' j
    rw [List.getElem?_eq_getElem small, Option.bind_some] at rule read
    rw [List.getElem?_eq_getElem here, List.getElem?_eq_getElem (inside _ (List.getElem_mem small))] at rule
    rw [List.length_map] at there
    rw [List.getElem?_eq_getElem there] at read
    obtain ⟨bound, same⟩ := reading_found accepted read.symm
    simp only [List.get_eq_getElem, List.getElem_finRange, Fin.cast_mk, List.getElem_map]
    refine (reading_within (k := d) (is := d.rules) (i := ⟨places[j], bound⟩) (j := ⟨j, here⟩)
      (Option.some.inj rule).symm).trans ?_
    exact congrArg (Except.map _) same

theorem accepted_part : (readings (withRules d (part d.rules places))).isOk = true := by
  rw [readings_part accepted inside]
  rfl

theorem found_part : found (withRules d (part d.rules places)) =
    (part (found d) places).map fun r => Reading.within (k := d) (is := d.rules) (part d.rules places) r := by
  rw [found, readings_part accepted inside]
  rfl

/-- **They have the same codes.** -/
theorem codes_part (F : FormerPlaces K) {codes : List InferenceCode}
    (coded : (found d).map (clauseOf F) = codes) :
    (found (withRules d (part d.rules places))).map (codeProved F) = part codes places := by
  rw [found_part accepted inside, List.map_map, ← coded, part_map]
  rfl

/-- **A test that all inferences at these places pass** is passed by the inferences of the part. -/
theorem settled_part
    (passes : ∀ r ∈ part (found d) places, settled (d := d) (js := d.judgments) (is := d.rules) r = true) :
    ∀ r ∈ found (withRules d (part d.rules places)), settled r = true := by
  rw [found_part accepted inside]
  exact List.forall_mem_map.mpr passes
end Parts

/-- **If every inference that is found asks only for declared judgments and equations, the text fits.** -/
theorem fits_of_found {K : Sorts} {d : Declarations K} (accepted : (readings d).isOk = true)
    (passes : ∀ r ∈ found d, JudgmentsWithProofs.fitting r = true) : JudgmentsWithProofs.fits d = true := by
  unfold JudgmentsWithProofs.fits
  rw [readings_found accepted]
  exact List.all_eq_true.mpr passes

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
