module

public import Mettapedia.Languages.MeTTa.SpaceTheory.OverlayAliasOccurrenceTransport
public import Mettapedia.Machines.OrderedDependencyOverlayRank
import all Mettapedia.Languages.MeTTa.SpaceTheory.OverlayAliasOccurrenceTransport
import all Mettapedia.Machines.OrderedDependencyOverlayRank

@[expose] public section

/-!
# Indexed readback of an overlay's inherited occurrences

The ordered overlay specification filters tagged parent positions. The
mask index instead selects on an arithmetic encoding of the removed ranks.
They identify the same inherited atom *and* position, before any equality
quotient or alias lookup projects away that position.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.OverlayIndexedReadback

open Mettapedia.Machines.OrderedDependencyOverlay (Layer)
open Mettapedia.Machines.OrderedDependencyOverlayRank
open OverlayAliasOccurrenceTransport (kept inherited_rank_reads_parent)

variable {A : Type}

private theorem filtered_prefix_count (xs : List A) (keep : A → Bool) (atIndex : Nat)
    (a : A) (value : xs[atIndex]? = some a) (survives : keep a = true) :
    (xs.filter keep)[((xs.take atIndex).filter keep).length]? = some a := by
  have onDrop : (xs.drop atIndex)[0]? = some a := by simpa [List.getElem?_drop] using value
  cases tail : xs.drop atIndex with
  | nil => simp [tail] at onDrop
  | cons head rest =>
    have same : head = a := by simpa [tail] using onDrop
    subst head
    have split : (xs.take atIndex) ++ a :: rest = xs := by
      rw [← tail, List.take_append_drop]
    let rank := ((xs.take atIndex).filter keep).length
    change (xs.filter keep)[rank]? = some a
    calc
      _ = (((xs.take atIndex) ++ a :: rest).filter keep)[rank]? := by rw [split]
      _ = some a := by
        simp only [List.filter_append, List.filter_cons, survives, ↓reduceIte]
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp

private theorem prefix_mask_count (hidden : Finset Nat) (stop : Nat) :
    ((List.range stop).filter fun i => decide (i ∉ hidden)).length =
      (Finset.range stop \ hidden).card := by
  have asSet : ((List.range stop).filter fun i => decide (i ∉ hidden)).toFinset =
      Finset.range stop \ hidden := by
    ext i
    simp
  rw [← asSet, List.toFinset_card_of_nodup (List.nodup_range.filter _)]

theorem unmask_reads_inherited (layer : Layer A) (parent : List A) (mask : Nat → Nat)
    (n rank : Nat) (ordered : ∀ j, j + 1 < n → mask j < mask (j + 1))
    (layout : layer.hidden = (Finset.range n).image mask)
    (length : layer.ceiling ≤ parent.length) (visible : rank < layer.ceiling - n) :
    let raw := unmask mask n rank
    ∃ a, parent[raw]? = some a ∧ (kept layer parent)[rank]? = some (a, raw) ∧
      (layer.view parent)[rank]? = some a := by
  dsimp only
  let raw := unmask mask n rank
  obtain ⟨bound, present, card⟩ := unmask_exact mask n layer.ceiling rank ordered visible
  change raw < layer.ceiling at bound
  have inParent : raw < parent.length := lt_of_lt_of_le bound length
  let a := parent[raw]'inParent
  have orig : parent[raw]? = some a := List.getElem?_eq_getElem inParent
  have zipped : (parent.take layer.ceiling).zipIdx[raw]? = some (a, raw) := by
    simp [bound, orig]
  let visibleIdx := fun i : Nat => decide (i ∉ layer.hidden)
  let keep : A × Nat → Bool := visibleIdx ∘ Prod.snd
  have visibleRaw : raw ∉ layer.hidden := by rwa [layout]
  have yes : keep (a, raw) = true := decide_eq_true visibleRaw
  have read := filtered_prefix_count (parent.take layer.ceiling).zipIdx keep raw (a, raw) zipped yes
  have count : ((((parent.take layer.ceiling).zipIdx).take raw).filter keep).length = rank := by
    have mapCount := List.length_map (as := (((parent.take layer.ceiling).zipIdx).take raw).filter keep) Prod.snd
    dsimp only [keep] at mapCount
    rw [← List.filter_map, List.map_take, List.zipIdx_map_snd] at mapCount
    simp only [List.length_take, min_eq_left length, ← List.range_eq_range', List.take_range,
      min_eq_left (Nat.le_of_lt bound)] at mapCount
    rw [← mapCount]
    unfold visibleIdx
    rw [prefix_mask_count, layout]
    exact card
  rw [count] at read
  exact ⟨a, orig, read, (inherited_rank_reads_parent layer parent rank raw a read).1⟩

/-- Extending past the bounded prefix does not move an inherited occurrence. -/
theorem bounded_view_append (layer : Layer A) (parent trailing : List A)
    (bounded : layer.ceiling ≤ parent.length) :
    layer.view (parent ++ trailing) = layer.view parent := by
  rw [Layer.view, Layer.view, List.take_append_of_le_length bounded]

/-- Removing data before a declaration and appending it after the declaration
leaves the base theory word unchanged. It can change the observed theory
across a fixed positional mask, in either direction. -/
theorem unchanged_base_alias_word_can_cross_mask :
    let m : Layer (Option Nat) := ⟨2, {1}, []⟩
    let before : List (Option Nat) := [none, some 7]
    let after : List (Option Nat) := [some 7, none]
    before.filterMap id = after.filterMap id ∧
      (m.view before).filterMap id = [] ∧ (m.view after).filterMap id = [7] := by
  decide_cbv

end Mettapedia.Languages.MeTTa.SpaceTheory.OverlayIndexedReadback

end
