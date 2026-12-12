module

public import Mettapedia.Languages.MeTTa.HE.CheckedEquationFrontier

/-!
# Finite equation instances over a shared alphabet

Each occurrence chooses an injection on the variables of its own equation. The same alphabet
is available to every occurrence, so this preserves source choices that share a name across
equations as well as choices that separate them. The caller's scope alone is forbidden to the
instances; an additional name fixed by the observer may still be a legal instance name.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.EquationOrbitRows

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (catalogue in_catalogue pair_disjoint)
open Spec.Eval.Steps
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Type.Presentation.TypeSubst (typeVars)
open Spec.Type.Presentation.ScopeObservation (renameTypeVars_congr_on_typeVars typeVars_renameTypeVars)

/-- Reserve enough names from one alphabet instead of one block per equation. -/
def spares (publicNames : List String) : Nat → List String
  | 0 => []
  | n + 1 =>
    let earlier := spares publicNames n
    instanceName (earlier ++ publicNames) [] 0 "fresh" :: earlier

theorem spares_length (publicNames : List String) (size : Nat) : (spares publicNames size).length = size := by
  induction size with
  | zero => rfl
  | succ size ih => simp [spares, ih]

theorem spares_nodup_avoids (publicNames : List String) (size : Nat) :
    (spares publicNames size).Nodup ∧ ∀ name ∈ spares publicNames size, name ∉ publicNames := by
  induction size with
  | zero => simp [spares]
  | succ size ih =>
    let earlier := spares publicNames size
    let name := instanceName (earlier ++ publicNames) [] 0 "fresh"
    have new : name ∉ earlier ++ publicNames := instanceName_not_mem (earlier ++ publicNames) [] 0 "fresh"
    change (name :: earlier).Nodup ∧ ∀ n ∈ name :: earlier, n ∉ publicNames
    refine ⟨List.nodup_cons.mpr ⟨fun listed => new (List.mem_append_left _ listed), ih.1⟩, ?_⟩
    intro n listed
    rcases List.mem_cons.mp listed with rfl | prior
    · exact fun present => new (List.mem_append_right _ present)
    · exact ih.2 n prior

def syntaxNames (left right : Atom) : List String := typeVars left ++ typeVars right
def keys (left right : Atom) : List String := (syntaxNames left right).dedup

def assignment (original chosen : List String) (name : String) : String :=
  ((original.zip chosen).lookup name).getD name

theorem assignment_map (original : List String) (f : String → String) {name : String}
    (key : name ∈ original) : assignment original (original.map f) name = f name := by
  induction original with
  | nil => cases key
  | cons first rest ih =>
    by_cases equal : name = first
    · subst first
      simp [assignment]
    · have tail : name ∈ rest := (List.mem_cons.mp key).resolve_left equal
      have different : (name == first) = false := by simpa using equal
      change (((first, f first) :: rest.zip (rest.map f)).lookup name).getD name = _
      rw [List.lookup_cons, different]
      exact ih tail

def instantiate (left right : Atom) (chosen : List String) : Atom × Atom :=
  let f := assignment (keys left right) chosen
  (renameTypeVars f left, renameTypeVars f right)

theorem instantiate_map (left right : Atom) (f : String → String) :
    instantiate left right ((keys left right).map f) = (renameTypeVars f left, renameTypeVars f right) := by
  apply Prod.ext
  · apply renameTypeVars_congr_on_typeVars
    exact fun name member => assignment_map _ _ (List.mem_dedup.mpr (List.mem_append_left _ member))
  · apply renameTypeVars_congr_on_typeVars
    exact fun name member => assignment_map _ _ (List.mem_dedup.mpr (List.mem_append_right _ member))

def variants (visibleNames alphabet : List String) (left right : Atom) : List (Atom × Atom) :=
  ((catalogue (alphabet.filter fun name => !visibleNames.contains name) (keys left right).length).filter
    fun image => decide image.Nodup).map (instantiate left right)

theorem variant_sound {alphabet : List String} {live : List Atom} {query left right pattern body : Atom}
    {incoming : Bindings}
    (listed : (pattern, body) ∈ variants (EquationScope.visibleNames live query incoming) alphabet left right) :
    AlphaVariantRel live query incoming left right pattern body := by
  obtain ⟨chosen, member, instanceEq⟩ := List.mem_map.mp listed
  obtain ⟨inCatalogue, unique⟩ := List.mem_filter.mp member
  have slots := List.mem_sections.mp inCatalogue
  have width : chosen.length = (keys left right).length := by simpa using slots.length_eq
  have privateChosen (name : String) (seen : name ∈ chosen) : name ∉ EquationScope.visibleNames live query incoming := by
    obtain ⟨i, same⟩ := List.get_of_mem seen
    have inRange := Nat.lt_of_lt_of_le i.isLt slots.length_eq.le
    have filtered : name ∈ alphabet.filter (fun name => !(EquationScope.visibleNames live query incoming).contains name) :=
      by rw [← same]; simpa using (List.forall₂_iff_get.mp slots).2 i.val i.isLt inRange
    simpa using (List.mem_filter.mp filtered).2
  obtain ⟨p, _, images⟩ := pair_disjoint [] (keys left right) chosen (List.nodup_dedup _)
    (of_decide_eq_true unique) width.symm (by simp) (by simp)
  rw [← images, instantiate_map, Prod.mk.injEq] at instanceEq
  obtain ⟨rfl, rfl⟩ := instanceEq
  refine ⟨p, p.injective, EquationFreshening.rename_alpha _ _, EquationFreshening.rename_alpha _ _, ?_⟩
  intro name occurs visible
  have key : name ∈ keys left right := List.mem_dedup.mpr
    (occurs.elim (fun first => List.mem_append_left _ (atomOccurs_mem_typeVars first))
      (fun later => List.mem_append_right _ (atomOccurs_mem_typeVars later)))
  apply privateChosen (p name) (images ▸ List.mem_map_of_mem key)
  exact (EquationScope.mem_visibleNames_iff ..).mpr visible

theorem variant_of_images {visibleNames alphabet : List String} {left right : Atom} (f : String → String)
    (injective : Function.Injective f)
    (available : ∀ name ∈ (keys left right).map f, name ∈ alphabet ∧ name ∉ visibleNames) :
    (renameTypeVars f left, renameTypeVars f right) ∈ variants visibleNames alphabet left right := by
  unfold variants
  refine List.mem_map.mpr ⟨(keys left right).map f, List.mem_filter.mpr ⟨?_, ?_⟩, instantiate_map left right f⟩
  · simpa only [List.length_map] using in_catalogue _ ((keys left right).map f) (fun name member => by
      obtain ⟨kept, safe⟩ := available name member
      simp [kept, safe])
  · exact decide_eq_true (List.Nodup.map injective (List.nodup_dedup _))

theorem variant_complete {alphabet : List String} {live : List Atom}
    {query left right pattern body : Atom} {incoming : Bindings}
    (legal : AlphaVariantRel live query incoming left right pattern body)
    (available : ∀ name ∈ syntaxNames pattern body, name ∈ alphabet) :
    (pattern, body) ∈ variants (EquationScope.visibleNames live query incoming) alphabet left right := by
  obtain ⟨f, injective, leftEq, rightEq, fresh⟩ := legal
  rw [EquationFreshening.alphaRename_eq leftEq, EquationFreshening.alphaRename_eq rightEq] at available ⊢
  apply variant_of_images f injective
  intro name member
  obtain ⟨raw, key, rfl⟩ := List.mem_map.mp member
  have occurs := List.mem_append.mp (List.mem_dedup.mp key)
  refine ⟨available _ ?_, fun visible => fresh raw ?_ ((EquationScope.mem_visibleNames_iff ..).mp visible)⟩
  · simp only [syntaxNames, typeVars_renameTypeVars, List.mem_append]
    exact occurs.imp List.mem_map_of_mem List.mem_map_of_mem
  · exact occurs.imp ((atomOccurs_iff_mem_typeVars ..).mpr) ((atomOccurs_iff_mem_typeVars ..).mpr)

theorem variant_nonempty {visibleNames alphabet spare : List String} {left right : Atom}
    (count : (keys left right).length ≤ spare.length) (distinct : spare.Nodup)
    (available : ∀ name ∈ spare, name ∈ alphabet ∧ name ∉ visibleNames) :
    ∃ pair, pair ∈ variants visibleNames alphabet left right := by
  let requested := spare.take (keys left right).length
  have exactSize : (keys left right).length = requested.length := by
    simp [requested, Nat.min_eq_left count]
  obtain ⟨p, _, picked⟩ := pair_disjoint [] (keys left right) requested (List.nodup_dedup _)
    distinct.take exactSize (by simp) (by simp)
  refine ⟨_, variant_of_images p p.injective ?_⟩
  rw [picked]
  exact fun name listed => available name (List.mem_of_mem_take listed)

end Mettapedia.Languages.MeTTa.HE.EquationOrbitRows
