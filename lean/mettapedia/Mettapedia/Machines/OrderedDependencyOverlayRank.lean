module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Selecting an unmasked position without unfolding the overlay

A sorted mask stores the removed parent positions, not the retained ones.
The removed position `m j` has visible rank `m j - j`. These ranks are
nondecreasing (consecutive removals are allowed to have equal visible ranks).
An upper bound in this smaller word determines the exact parent position.
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.Machines.OrderedDependencyOverlayRank

/-- Partition a descending Boolean word on the half-open interval `[lo, hi)`. -/
def upperCut (kept : Nat → Bool) (lo hi : Nat) : Nat :=
  if h : lo < hi then
    let mid := lo + (hi - lo) / 2
    if kept mid then upperCut kept (mid + 1) hi else upperCut kept lo mid
  else lo
termination_by hi - lo
decreasing_by all_goals omega

theorem upperCut_partition (kept : Nat → Bool) (lo hi : Nat) (bounds : lo ≤ hi)
    (descending : ∀ a b, lo ≤ a → a ≤ b → b < hi → kept b = true → kept a = true) :
    let c := upperCut kept lo hi
    lo ≤ c ∧ c ≤ hi ∧ (∀ j, lo ≤ j → j < c → kept j = true) ∧
      (∀ j, c ≤ j → j < hi → kept j = false) := by
  rw [upperCut]
  split
  next range =>
    dsimp only
    let mid := lo + (hi - lo) / 2
    have midLo : lo ≤ mid := by omega
    have midHi : mid < hi := by omega
    change (let c := if kept mid then upperCut kept (mid + 1) hi else upperCut kept lo mid;
      lo ≤ c ∧ c ≤ hi ∧ (∀ j, lo ≤ j → j < c → kept j = true) ∧
        (∀ j, c ≤ j → j < hi → kept j = false))
    split
    next hit =>
      have ih := upperCut_partition kept (mid + 1) hi (by omega)
        (fun a b ha hab hb yes => descending a b (by omega) hab hb yes)
      dsimp only at ih ⊢
      refine ⟨by omega, ih.2.1, ?_, ih.2.2.2⟩
      intro j hj jc
      by_cases before : j ≤ mid
      · exact descending j mid hj before midHi hit
      · exact ih.2.2.1 j (by omega) jc
    next miss =>
      have ih := upperCut_partition kept lo mid midLo
        (fun a b ha hab hb yes => descending a b ha hab (by omega) yes)
      dsimp only at ih ⊢
      refine ⟨ih.1, by omega, ih.2.2.1, ?_⟩
      intro j jc jh
      by_cases before : j < mid
      · exact ih.2.2.2 j jc before
      · cases q : kept j
        · rfl
        · exact False.elim (miss (descending mid j midLo (by omega) jh q))
  next outside =>
    exact ⟨Nat.le_refl _, bounds, fun _ hj jc => (by omega), fun _ hj jh => (by omega)⟩
termination_by hi - lo
decreasing_by all_goals omega

/-- The source specification counts positions *not* in the image of the
mask, independently of its storage order or its search algorithm. -/
def visibleBefore (mask : Nat → Nat) (count stop : Nat) : Finset Nat :=
  Finset.range stop \ (Finset.range count).image mask

def unmask (mask : Nat → Nat) (count rank : Nat) : Nat :=
  rank + upperCut (fun j => decide (mask j - j ≤ rank)) 0 count

private theorem indexed_growth (mask : Nat → Nat) (count : Nat)
    (ordered : ∀ j, j + 1 < count → mask j < mask (j + 1))
    (i j : Nat) (ij : i ≤ j) (inside : j < count) : mask i + j ≤ mask j + i := by
  induction j with
  | zero => simp [Nat.eq_zero_of_le_zero ij]
  | succ j ih =>
    by_cases h : i ≤ j
    · have a := ih h (by omega)
      have b := ordered j (by omega)
      omega
    · have : i = j + 1 := by omega
      simp [this]

theorem unmask_exact (mask : Nat → Nat) (count ceiling rank : Nat)
    (ordered : ∀ j, j + 1 < count → mask j < mask (j + 1))
    (visible : rank < ceiling - count) :
    let raw := unmask mask count rank
    raw < ceiling ∧ raw ∉ (Finset.range count).image mask ∧
      (visibleBefore mask count raw).card = rank := by
  let test := fun j => decide (mask j - j ≤ rank)
  let cut := upperCut test 0 count
  have parts := upperCut_partition test 0 count (Nat.zero_le _)
      (fun a b _ ab hb hit => by
        have growth := indexed_growth mask count ordered a b ab hb
        have hit' : mask b - b ≤ rank := of_decide_eq_true hit
        exact decide_eq_true (by omega))
  change 0 ≤ cut ∧ cut ≤ count ∧ _ at parts
  have left : ∀ j, j < cut → mask j < rank + cut := by
    intro j hj
    have yes : mask j - j ≤ rank := of_decide_eq_true (parts.2.2.1 j (Nat.zero_le _) hj)
    omega
  have right : ∀ j, cut ≤ j → j < count → rank + cut < mask j := by
    intro j hj hc
    have no : ¬ mask j - j ≤ rank := of_decide_eq_false (parts.2.2.2 j hj hc)
    omega
  have before : (Finset.range (rank + cut) ∩ (Finset.range count).image mask) =
      (Finset.range cut).image mask := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨lt, j, hj, rfl⟩
      exact ⟨j, by by_contra h; have := right j (by omega) hj; omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨left j hj, j, by omega, rfl⟩
  have imageCard : ((Finset.range cut).image mask).card = cut := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb eq
    have aa := Finset.mem_range.mp ha
    have bb := Finset.mem_range.mp hb
    rcases Nat.lt_trichotomy a b with lt | e | lt
    · have grow := indexed_growth mask count ordered a b (by omega) (by omega)
      omega
    · exact e
    · have grow := indexed_growth mask count ordered b a (by omega) (by omega)
      omega
  change rank + cut < ceiling ∧ rank + cut ∉ (Finset.range count).image mask ∧
      (visibleBefore mask count (rank + cut)).card = rank
  refine ⟨by omega, ?_, ?_⟩
  · intro member
    obtain ⟨j, hj, eq⟩ := Finset.mem_image.mp member
    have hc := Finset.mem_range.mp hj
    by_cases jl : j < cut
    · have := left j jl
      omega
    · have := right j (by omega) hc
      omega
  · have card := Finset.card_sdiff_add_card_inter (Finset.range (rank + cut))
        ((Finset.range count).image mask)
    rw [before, imageCard, Finset.card_range] at card
    unfold visibleBefore
    omega

theorem visibleBefore_strict (mask : Nat → Nat) (count a b : Nat) (ab : a < b)
    (survives : a ∉ (Finset.range count).image mask) :
    (visibleBefore mask count a).card < (visibleBefore mask count b).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro j jj
    simp only [visibleBefore, Finset.mem_sdiff, Finset.mem_range] at jj ⊢
    exact ⟨Nat.lt_trans jj.1 ab, jj.2⟩
  · intro eq
    have atB : a ∈ visibleBefore mask count b := by
      simp [visibleBefore, ab, survives]
    rw [← eq] at atB
    simp [visibleBefore] at atB

theorem unmask_unique (mask : Nat → Nat) (count ceiling rank : Nat)
    (ordered : ∀ j, j + 1 < count → mask j < mask (j + 1))
    (visible : rank < ceiling - count) (raw : Nat)
    (survives : raw ∉ (Finset.range count).image mask)
    (atRank : (visibleBefore mask count raw).card = rank) :
    unmask mask count rank = raw := by
  have hit := unmask_exact mask count ceiling rank ordered visible
  rcases Nat.lt_trichotomy (unmask mask count rank) raw with lt | eq | lt
  · have := visibleBefore_strict mask count _ _ lt hit.2.1
    omega
  · exact eq
  · have := visibleBefore_strict mask count _ _ lt survives
    omega

section Controls

def mask (holes : List Nat) (j : Nat) : Nat := holes[j]?.getD 0

example : (List.range 5).map (unmask (mask [1, 2, 4]) 3) = [0, 3, 5, 6, 7] := by
  decide_cbv

/-- Equal payloads on positions 0 and 1 still have different sources when
different positions survive. The upper bound must skip every tied hole. -/
example : unmask (mask [0]) 1 0 = 1 ∧ unmask (mask [1]) 1 0 = 0 ∧
    unmask (mask [0, 1]) 2 0 = 2 := by decide_cbv

end Controls
end Mettapedia.Machines.OrderedDependencyOverlayRank
