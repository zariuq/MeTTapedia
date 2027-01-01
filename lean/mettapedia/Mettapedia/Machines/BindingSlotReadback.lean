module

public import Mettapedia.Machines.BindingRepresentative
public import Mettapedia.Machines.BindingSlotMask

/-!
# From a machine word to binding-tree readback

A term may be one child of a larger term. Its parent mask need only
contain its outer support and may also mention slots used by siblings.
The representation computes a rank by counting masked positions. The
semantic reference compresses a binding plan using ordered list lookup.
Their agreement is independent of the signature and of the values
eventually substituted into the term.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.BindingSlot

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting
open SharedTerms (freeAt)
open Delayed.BindingTrees Delayed.BindingTrees.Representative SlotRanks

variable {H : Type} {t : Term H} {xs : List Nat} {d width i : Nat}

theorem count_position (order : xs.Pairwise (· < ·)) (fits : Fits width xs)
    (used : i ∈ xs) :
    below width (encode width xs 0) i = xs.idxOf i := by
  have found := address (depth := 0) (i := i) order fits
    (Or.inr (by simpa only [Nat.sub_zero] using used))
  simpa only [slot, names, Nat.not_lt_zero, ↓reduceIte, Nat.zero_add, Nat.sub_zero] using found

/-- Only indices that cross the current binder boundary are looked up. -/
def byWord (width live d : Nat) (body : Term H) :=
  Plans.run (fun j => .idx (below width live j)) (Plans.prepare d body)

theorem byWord_eq (order : xs.Pairwise (· < ·)) (fits : Fits width xs)
    (covered : ∀ i, freeAt t (i+d) = true → i ∈ xs) :
    byWord width (encode width xs 0) d t = compress xs d t := by
  rw [byWord, compress, Plans.equal]
  intro j requested
  have used := covered j ((Plans.support d j t).mp requested)
  rw [count_position order fits used]

theorem variable_position (order : xs.Pairwise (· < ·)) (fits : Fits width xs)
    (here : Occurs xs d i) :
    byWord width (encode width xs 0) d (.idx i : Term H) =
      .idx (slot width (encode width xs 0) d i) := by
  rw [byWord_eq order fits, at_index, address order fits here]
  · rfl
  · intro j hit
    simp at hit
    have outer : ¬ i < d := by omega
    rw [show j = i-d by omega]
    exact here.resolve_left outer

theorem read_iff (order : xs.Pairwise (· < ·)) (fits : Fits width xs)
    (covered : ∀ i, freeAt t (i+d) = true → i ∈ xs) (σ τ : Nat → Term H) :
    read d σ t = read d τ (byWord width (encode width xs 0) d t) ↔
      ∀ i, freeAt t (i+d) = true → σ i = τ (xs.idxOf i) := by
  rw [byWord_eq order fits covered, read_compress, read_equal]

theorem read_exact (live : Exact d t xs) (fits : Fits width xs)
    (σ τ : Nat → Term H) :
    read d σ t = read d τ (byWord width (encode width xs 0) d t) ↔
      ∀ i ∈ xs, σ i = τ (xs.idxOf i) := by
  rw [byWord_eq live.1 fits (fun i => (live.2 i).mpr), readback_iff live]

end Mettapedia.Machines.BindingSlot
