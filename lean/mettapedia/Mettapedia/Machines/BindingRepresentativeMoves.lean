module

public import Mettapedia.Machines.BindingRepresentativeOrder
public import Mathlib.Data.Finset.Card

/-!
# Comparing a particular movement of the loose variables

Equality of representatives alone only gives the existence of an
increasing placement. To check a proposed placement it suffices to
inspect the support. When both supports fit in a word, equality after
discarding overflow is conclusive as well. If a bit went missing the
two equal representatives could not have had the same live width.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Representative

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting
open Thinnings.ContextualPatterns

variable {H : Type} {t u : Term H} {xs ys : List Nat} {d : Nat} {f : Nat → Nat}

/-- The direction of the placement is fixed, even across gaps. -/
theorem placement_iff (left : Exact d t xs) (right : Exact d u ys) (ord : Increasing xs f) :
    read d (fun i => .idx (f i)) t = u ↔
      compress xs d t = compress ys d u ∧ xs.map f = ys := by
  rw [← Packed.injective d, along left ord, packed_at right, Packed.mk.injEq, and_comm]

/-- Large supports may be tested in one direction. The representative
supplies the reverse cardinality bound. -/
theorem placement_by_membership (left : Exact d t xs) (right : Exact d u ys)
    (ord : Increasing xs f) :
    read d (fun i => .idx (f i)) t = u ↔
      compress xs d t = compress ys d u ∧ ∀ i ∈ xs, f i ∈ ys := by
  rw [placement_iff left right ord]
  refine and_congr_right fun same => ⟨?_, ?_⟩
  · intro eq i mem
    rw [← eq]
    exact List.mem_map_of_mem mem
  · intro cover
    have order := (increasing_iff left.1).mp ord
    have unique : (xs.map f).Nodup := order.imp fun lt => ne_of_lt lt
    have subset : (xs.map f).toFinset ⊆ ys.toFinset := by
      intro k mem
      obtain ⟨i, hit, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
      exact List.mem_toFinset.mpr (eq ▸ cover i hit)
    have eq := Finset.eq_of_subset_of_card_le subset (by
      rw [List.toFinset_card_of_nodup unique, List.toFinset_card_of_nodup right.nodup,
        List.length_map, dense_width left right same])
    exact order.eq_of_mem_iff right.1 fun k => by
      rw [← List.mem_toFinset, eq, List.mem_toFinset]

/-- Insert a block of binders at the indicated cutoff. -/
def insertAt (first count i : Nat) := if i < first then i else i + count

theorem insertAt_strict (first count : Nat) : StrictMono (insertAt first count) := by
  intro i j h
  unfold insertAt
  split_ifs <;> omega

/-- Two insertion points, both measured in the original context.
The higher cutoff takes effect first. -/
def move (first byCount rest extra i : Nat) :=
  i + (if i < first then 0 else byCount) + (if i < rest then 0 else extra)

theorem move_strict (first byCount rest extra : Nat) :
    StrictMono (move first byCount rest extra) := by
  intro i j h
  unfold move
  split_ifs <;> omega

theorem move_decomposition {first rest byCount extra : Nat} (ordered : first ≤ rest ∨ extra = 0) :
    move first byCount rest extra = insertAt first byCount ∘ insertAt rest extra := by
  funext i
  simp only [move, Function.comp_apply, insertAt]
  split_ifs <;> omega

def word (width : Nat) (xs : List Nat) := xs.filter fun i => decide (i < width)

theorem word_placement (left : Exact d t xs) (right : Exact d u ys) (ord : Increasing xs f)
    {width : Nat} (fits : ∀ i ∈ ys, i < width) :
    read d (fun i => .idx (f i)) t = u ↔
      compress xs d t = compress ys d u ∧ word width (xs.map f) = ys := by
  rw [placement_iff left right ord]
  refine and_congr_right fun same => ⟨?_, ?_⟩
  · rintro rfl
    exact List.filter_eq_self.mpr fun i h => decide_eq_true (fits i h)
  · intro compared
    have len : (word width (xs.map f)).length = (xs.map f).length := by
      rw [compared, List.length_map, dense_width left right same]
    have intact : word width (xs.map f) = xs.map f := List.filter_sublist.eq_of_length len
    exact intact.symm.trans compared

/-- An intermediate truncation loses only positions that are still
outside the word after the second insertion. -/
theorem clipped_twice (width first byCount rest extra : Nat) (xs : List Nat)
    (ordered : first ≤ rest ∨ extra = 0) :
    word width ((word width (xs.map (insertAt rest extra))).map (insertAt first byCount)) =
      word width (xs.map (move first byCount rest extra)) := by
  rw [move_decomposition ordered, ← List.map_map]
  generalize xs.map (insertAt rest extra) = ys
  induction ys with
  | nil => rfl
  | cons i is ih =>
    by_cases small : i < width
    · simp [word, small, List.filter_cons] at ih ⊢
      split <;> simp [ih]
    · have large : ¬insertAt first byCount i < width := by unfold insertAt; split <;> omega
      simp [word, small, large] at ih ⊢
      exact ih

theorem compared_twice (left : Exact d t xs) (right : Exact d u ys)
    {width first byCount rest extra : Nat} (ordered : first ≤ rest ∨ extra = 0)
    (fits : ∀ i ∈ ys, i < width) :
    read d (fun i => .idx (move first byCount rest extra i)) t = u ↔
      compress xs d t = compress ys d u ∧
        word width ((word width (xs.map (insertAt rest extra))).map (insertAt first byCount)) = ys := by
  rw [clipped_twice _ _ _ _ _ _ ordered]
  exact word_placement left right (fun _ _ _ _ h => move_strict _ _ _ _ h) fits

end Mettapedia.Machines.Delayed.BindingTrees.Representative
