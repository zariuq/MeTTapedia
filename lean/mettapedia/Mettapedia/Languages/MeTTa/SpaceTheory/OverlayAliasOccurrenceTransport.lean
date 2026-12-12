module

public import Mettapedia.Machines.OrderedDependencyOverlay
public import Mettapedia.Languages.MeTTa.SpaceTheory.RankedAliasOccurrences

/-!
# Alias lookup transports an overlay's provenance

An overlay filters a bounded prefix by position and then appends local
occurrences. Keep the parent labels on the inherited positions that
survive the mask. Only the local suffix receives new labels. Erasure of
these labels commutes with the view and with named head selection.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.OverlayAliasOccurrenceTransport

open Mettapedia.Machines.OrderedDependencyOverlay (Layer)
open PeTTaRetainedAliasGuards (offers)
open Mettapedia.GSLT.Contracts.ScopedAliasDispatch (lookup_index)

variable {A B Key : Type}

def mapLayer (erase : A → B) (layer : Layer A) : Layer B :=
  ⟨layer.ceiling, layer.hidden, layer.own.map erase⟩

private theorem kept_map (hidden : Finset Nat) (erase : A → B) (xs : List (A × Nat)) :
    (xs.filterMap (fun x => if x.2 ∈ hidden then none else some x.1)).map erase =
    (xs.map (fun x => (erase x.1, x.2))).filterMap
      (fun x => if x.2 ∈ hidden then none else some x.1) := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    by_cases h : p.2 ∈ hidden <;> simp [h, ih]

theorem layer_erases (erase : A → B) (layer : Layer A) (parent : List A) :
    (layer.view parent).map erase = (mapLayer erase layer).view (parent.map erase) := by
  simp only [Layer.view, List.map_append, mapLayer, kept_map]
  rw [← List.map_take, List.zipIdx_map]
  rfl

theorem layers_erase (erase : A → B) (layers : List (Layer A)) (parent : List A) :
    (layers.foldl (fun own layer => layer.view own) parent).map erase =
    (layers.map (mapLayer erase)).foldl (fun own layer => layer.view own) (parent.map erase) := by
  induction layers generalizing parent with
  | nil => rfl
  | cons layer tail ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih, layer_erases]

/-- Parent-local indices survive the mask. Only the positions in the
resulting list need to be renumbered for traversal. -/
def kept (layer : Layer A) (parent : List A) : List (A × Nat) :=
  (parent.take layer.ceiling).zipIdx.filter (fun p => decide (p.2 ∉ layer.hidden))

private theorem kept_payloads (hidden : Finset Nat) (xs : List (A × Nat)) :
    (xs.filter (fun p => decide (p.2 ∉ hidden))).map Prod.fst =
    xs.filterMap (fun p => if p.2 ∈ hidden then none else some p.1) := by
  induction xs with
  | nil => rfl
  | cons p tail ih =>
    by_cases h : p.2 ∈ hidden <;> simp [h] <;> simpa using ih

theorem view_has_two_segments (layer : Layer A) (parent : List A) :
    layer.view parent = (kept layer parent).map Prod.fst ++ layer.own := by
  unfold Layer.view kept
  rw [kept_payloads]

theorem inherited_rank_reads_parent (layer : Layer A) (parent : List A)
    (rank position : Nat) (value : A)
    (observed : (kept layer parent)[rank]? = some (value,position)) :
    (layer.view parent)[rank]? = some value ∧
      position < layer.ceiling ∧ position ∉ layer.hidden ∧ parent[position]? = some value := by
  have inKept := List.mem_of_getElem? observed
  have qualified : (value,position) ∈ (parent.take layer.ceiling).zipIdx ∧
      position ∉ layer.hidden := by
    simpa only [kept, List.mem_filter, decide_eq_true_eq] using inKept
  have atPrefix := List.mk_mem_zipIdx_iff_getElem?.mp qualified.1
  have beforeCeiling : position < layer.ceiling := by
    by_contra outside
    have none : (parent.take layer.ceiling)[position]? = none := by
      apply List.getElem?_eq_none
      simpa only [List.length_take] using le_trans (Nat.min_le_left ..) (Nat.le_of_not_gt outside)
    rw [none] at atPrefix
    contradiction
  have prefixRead : parent[position]? = some value := by
    simpa [List.getElem?_take, beforeCeiling] using atPrefix
  refine ⟨?_, beforeCeiling, qualified.2, prefixRead⟩
  have bound : rank < (kept layer parent).length := by
    by_contra outside
    rw [List.getElem?_eq_none (Nat.le_of_not_gt outside)] at observed
    contradiction
  rw [view_has_two_segments, List.getElem?_append_left, List.getElem?_map, observed]
  · rfl
  · simpa only [List.length_map] using bound

theorem local_rank_reads_local (layer : Layer A) (parent : List A) (position : Nat) :
    (layer.view parent)[(kept layer parent).length + position]? = layer.own[position]? := by
  rw [view_has_two_segments, List.getElem?_append_right]
  · simp
  · simpa only [List.length_map] using Nat.le_add_right (kept layer parent).length position

theorem alias_lookup_erases [DecidableEq Key] (erase : A → B)
    (layers : List (Layer A)) (parent : List A) (head : B → Key)
    (normalize : Key → Key) (query : Key) :
    (offers normalize (fun a => head (erase a)) query
      (layers.foldl (fun own layer => layer.view own) parent)).map erase =
    offers normalize head query
      ((layers.map (mapLayer erase)).foldl (fun own layer => layer.view own) (parent.map erase)) := by
  simp only [offers, lookup_index]
  rw [← layers_erase, List.filter_map]
  rfl

section Controls

def inherited : List (Nat × Bool) := [(14, false), (15, false)]
def maskFirst : Layer (Nat × Bool) := ⟨2, {0}, [(16, false)]⟩
def maskSecond : Layer (Nat × Bool) := ⟨2, {1}, [(16, false)]⟩
def sameHead : Bool → Bool := fun _ => true

/-- Equal payloads, the same count and the same filtered rank do not
identify which inherited occurrence survived a mask. -/
theorem equal_overlay_answers_do_not_reveal_backing_origin :
    let first := offers sameHead Prod.snd false (maskFirst.view inherited)
    let second := offers sameHead Prod.snd false (maskSecond.view inherited)
    first.map Prod.snd = second.map Prod.snd ∧
      first[0]? = some (15,false) ∧ second[0]? = some (14,false) ∧
      first[1]? = some (16,false) ∧ second[1]? = some (16,false) := by
  decide_cbv

end Controls
end Mettapedia.Languages.MeTTa.SpaceTheory.OverlayAliasOccurrenceTransport
