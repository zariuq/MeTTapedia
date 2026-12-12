module

public import Mettapedia.Languages.MeTTa.HE.CheckedCastBatch
public import Mettapedia.Languages.MeTTa.HE.EquationOrbitRows

/-!
# Scoped type families over a finite name alphabet

The allocator keeps the source's sequential freshness within a single query.
The caller may supply a larger alphabet than the query's forbidden scope, so
later queries can still share a name with a retained value when the source
allows it. Order and the identity of each type occurrence are kept.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.ScopedTypeCatalogue

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives
  (Fixes catalogue in_catalogue named_in_alphabet privateNames)
open Spec.Eval (invocationTypeScope scopedTypeLookup)
open Spec.Type (StorageTypesRel)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Type.Presentation.TypeSubst (typeVars typeVarsList)
open Spec.Type.Presentation.Exact (TypeCandidateAlphaVariantRel ArgumentAlphaVariantsRel)
open Spec.Type.Presentation.ScopeObservation
  (renameTypeVars_congr_on_typeVars typeVars_renameTypeVars typeVarsList_renameTypeVars)
open EquationOrbitRows (assignment assignment_map spares spares_length spares_nodup_avoids)

abbrev Within (alphabet : List String) (names : List String) : Prop :=
  ∀ name ∈ names, name ∈ alphabet

theorem within_append {alphabet first second : List String} :
    Within alphabet (first ++ second) ↔ Within alphabet first ∧ Within alphabet second :=
  ⟨fun inside => ⟨fun n h => inside n (List.mem_append_left _ h),
      fun n h => inside n (List.mem_append_right _ h)⟩,
    fun ⟨a, b⟩ n h => (List.mem_append.mp h).elim (a n) (b n)⟩

def keys (source : Atom) : List String := (typeVars source).dedup

def place (source : Atom) (chosen : List String) : Atom :=
  renameTypeVars (assignment (keys source) chosen) source

private theorem place_map (source : Atom) (name : String → String) :
    place source ((keys source).map name) = renameTypeVars name source :=
  renameTypeVars_congr_on_typeVars _ fun _ kept => assignment_map _ _ (List.mem_dedup.mpr kept)

def instances (alphabet avoid : List String) (source : Atom) : List Atom :=
  ((catalogue (alphabet.filter fun name => !avoid.contains name).dedup (keys source).length).filter
    fun names => decide names.Nodup).map (place source)

theorem instance_iff (alphabet avoid : List String) (source target : Atom) :
    target ∈ instances alphabet avoid source ↔
      TypeCandidateAlphaVariantRel avoid source target ∧ Within alphabet (typeVars target) := by
  constructor
  · intro inside
    obtain ⟨chosen, checked, rfl⟩ := List.mem_map.mp inside
    obtain ⟨available, distinct⟩ := List.mem_filter.mp checked
    have slots := List.mem_sections.mp available
    have width : chosen.length = (keys source).length := by simpa using slots.length_eq
    have picked : ∀ name ∈ chosen, name ∈ alphabet ∧ name ∉ avoid := by
      intro name member
      obtain ⟨i, same⟩ := List.get_of_mem member
      have inRange := Nat.lt_of_lt_of_le i.isLt slots.length_eq.le
      have listed := (List.forall₂_iff_get.mp slots).2 i.val i.isLt inRange
      rw [same] at listed
      have filtered : name ∈ alphabet.filter (fun n => !avoid.contains n) :=
        List.mem_dedup.mp (by simpa using listed)
      simpa using (List.mem_filter.mp filtered)
    obtain ⟨p, _, placed⟩ := Mettapedia.Machines.NameSupplies.OrbitRepresentatives.pair_disjoint []
      (keys source) chosen (List.nodup_dedup _) (of_decide_eq_true distinct) width.symm (by simp) (by simp)
    rw [← placed, place_map]
    refine ⟨⟨p, p.injective, rfl, fun name used => (picked (p name) ?_).2⟩, ?_⟩
    · rw [← placed]
      exact List.mem_map_of_mem (List.mem_dedup.mpr used)
    · rw [typeVars_renameTypeVars]
      intro name present
      obtain ⟨original, used, rfl⟩ := List.mem_map.mp present
      exact (picked _ (placed ▸ List.mem_map_of_mem (List.mem_dedup.mpr used))).1
  · rintro ⟨⟨p, injective, rfl, fresh⟩, inside⟩
    rw [typeVars_renameTypeVars] at inside
    apply List.mem_map.mpr
    refine ⟨(keys source).map p, List.mem_filter.mpr ⟨?_, ?_⟩, place_map source p⟩
    · simpa only [List.length_map] using in_catalogue _ ((keys source).map p) (fun name used => by
        obtain ⟨original, member, rfl⟩ := List.mem_map.mp used
        have occurs : original ∈ typeVars source := List.mem_dedup.mp member
        simp [inside _ (List.mem_map_of_mem occurs), fresh original occurs])
    · exact decide_eq_true (List.Nodup.map injective (List.nodup_dedup _))

def families (alphabet : List String) (avoid : List String) : List Atom → List (List Atom)
  | [] => [[]]
  | source :: rest =>
    (instances alphabet avoid source).flatMap fun target =>
      (families alphabet (avoid ++ typeVars target) rest).map (target :: ·)

theorem family_iff (alphabet avoid : List String) (sources targets : List Atom) :
    targets ∈ families alphabet avoid sources ↔
      ArgumentAlphaVariantsRel avoid sources targets ∧ Within alphabet (typeVarsList targets) := by
  induction sources generalizing avoid targets with
  | nil =>
    constructor
    · intro seen
      obtain rfl := List.mem_singleton.mp seen
      exact ⟨.nil _, by simp [typeVarsList, Within]⟩
    · rintro ⟨valid, _⟩
      cases valid
      exact List.mem_singleton_self _
  | cons source rest ih =>
    constructor
    · intro seen
      obtain ⟨head, selected, found⟩ := List.mem_flatMap.mp seen
      obtain ⟨tail, later, rfl⟩ := List.mem_map.mp found
      have first := (instance_iff alphabet avoid source head).mp selected
      have last := (ih (avoid ++ typeVars head) tail).mp later
      exact ⟨.cons first.1 last.1, within_append.mpr ⟨first.2, last.2⟩⟩
    · rintro ⟨variants, inside⟩
      cases variants with
      | @cons _ _ target _ targets first later =>
        obtain ⟨head, tail⟩ := within_append.mp inside
        exact List.mem_flatMap.mpr ⟨target, (instance_iff ..).mpr ⟨first, head⟩,
          List.mem_map.mpr ⟨targets, (ih ..).mpr ⟨later, tail⟩, rfl⟩⟩

def lookup (alphabet scope : List String) (space : Space)
    (bindings : Bindings) (subject expected : Atom) : List (List Atom) :=
  families alphabet (invocationTypeScope scope [] subject expected bindings) (getAtomTypes space subject)

/-- The finite lookup returns exactly the source families whose variables fit
the alphabet. It neither changes the protected scope nor chooses a single
instantiation shared by all invocations. -/
theorem lookup_iff (alphabet scope : List String) (space : Space)
    (bindings : Bindings) (subject expected : Atom) (targets : List Atom) :
    targets ∈ lookup alphabet scope space bindings subject expected ↔
      scopedTypeLookup scope space bindings subject expected targets ∧ Within alphabet (typeVarsList targets) := by
  rw [lookup, family_iff]
  have stored := CheckedCastBatch.literal_query space subject
  constructor
  · rintro ⟨variants, known⟩
    exact ⟨⟨_, stored, variants⟩, known⟩
  · rintro ⟨⟨raw, seen, variants⟩, known⟩
    exact ⟨seen.unique stored ▸ variants, known⟩

theorem variants_name_count {avoid : List String} {raw reached : List Atom}
    (variants : ArgumentAlphaVariantsRel avoid raw reached) :
    (typeVarsList reached).length = (typeVarsList raw).length := by
  induction variants with
  | nil => rfl
  | cons first _ ih =>
    obtain ⟨rename, _, rfl, _⟩ := first
    simp only [typeVarsList, typeVars_renameTypeVars, List.length_append, List.length_map, ih]

def queryAlphabet (retained scope : List String) (space : Space) (bindings : Bindings)
    (subject expected : Atom) : List String :=
  let fixed := retained ++ invocationTypeScope scope [] subject expected bindings
  fixed ++ spares fixed (typeVarsList (getAtomTypes space subject)).length

/-- A single-query bound, relative to the caller's retained names. The same
permutation transports the whole family, not each occurrence separately.
Retained names outside the local avoidance set remain available. -/
theorem lookup_represents (retained scope : List String) (space : Space) (bindings : Bindings)
    (subject expected : Atom) {targets : List Atom}
    (source : scopedTypeLookup scope space bindings subject expected targets) :
    ∃ p : Equiv.Perm String, Fixes (retained ++ invocationTypeScope scope [] subject expected bindings) p ∧
      targets.map (renameTypeVars p) ∈ lookup (queryAlphabet retained scope space bindings subject expected)
        scope space bindings subject expected := by
  obtain ⟨original, declared, types⟩ := source
  let avoid := invocationTypeScope scope [] subject expected bindings
  let fixed := retained ++ avoid
  let spare := spares fixed (typeVarsList (getAtomTypes space subject)).length
  have count : (typeVarsList targets).length = spare.length := by
    rw [spares_length, variants_name_count types, declared.unique (CheckedCastBatch.literal_query space subject)]
  have enough : (privateNames fixed (typeVarsList targets)).length ≤ spare.length := by
    rw [← count]
    exact ((List.dedup_sublist _).trans List.filter_sublist).length_le
  obtain ⟨p, keeps, finite⟩ := named_in_alphabet fixed spare (typeVarsList targets)
    (spares_nodup_avoids ..).1 (spares_nodup_avoids ..).2 enough
  refine ⟨p, keeps, (lookup_iff ..).mpr ⟨⟨original, declared, ?_⟩, ?_⟩⟩
  · have keepsAvoid : avoid.map p = avoid := by
      rw [show avoid.map p = avoid.map id from
        List.map_congr_left (fun name kept => keeps name (List.mem_append_right _ kept)), List.map_id]
    have moved := types.rename_targets p
    change ArgumentAlphaVariantsRel (avoid.map p) original (targets.map (renameTypeVars p)) at moved
    rwa [keepsAvoid] at moved
  · simpa only [queryAlphabet, typeVarsList_renameTypeVars] using finite

end Mettapedia.Languages.MeTTa.HE.ScopedTypeCatalogue
