module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Powerset

/-!
# Honest intersections of finite quorums

For a fixed validator set of size `n ≥ 3f + 1`, use `n - f` distinct
signers. This threshold works also when `n` is larger than `3f + 1`.
Intersection is a safety fact; availability of enough honest validators
does not imply agreement on a proposal or delivery of their messages.

The second part defines overlap and availability for any finite family of
quorums, and computes both for the family of all sets of at least `q`
participants.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.Quorums

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem honest_intersection (faulty first second : Finset V) (f : Nat)
    (resilience : 3 * f + 1 ≤ Fintype.card V) (faultBound : faulty.card ≤ f)
    (firstSize : Fintype.card V - f ≤ first.card)
    (secondSize : Fintype.card V - f ≤ second.card) :
    ∃ v ∈ first, v ∈ second ∧ v ∉ faulty := by
  have unionBound := Finset.card_le_univ (first ∪ second)
  have count := Finset.card_union_add_card_inter first second
  have overlap : f < (first ∩ second).card := by omega
  by_contra missing
  have contained : first ∩ second ⊆ faulty := by
    intro v hv
    by_contra honest
    exact missing ⟨v, (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2, honest⟩
  have := Finset.card_le_card contained
  omega

theorem honest_available (faulty : Finset V) (f : Nat) (faultBound : faulty.card ≤ f) :
    Fintype.card V - f ≤ (Finset.univ \ faulty).card ∧
      Disjoint (Finset.univ \ faulty) faulty := by
  constructor
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ faulty), Finset.card_univ]
    omega
  · exact Finset.sdiff_disjoint

theorem four_one (faulty first second : Finset (Fin 4))
    (bad : faulty.card ≤ 1) (a : 3 ≤ first.card) (b : 3 ≤ second.card) :
    ∃ v ∈ first, v ∈ second ∧ v ∉ faulty :=
  honest_intersection faulty first second 1 (by decide) bad a b

/-- Two-of-four certificates may intersect only at the equivocating signer. -/
theorem insufficient_threshold :
    let faulty : Finset (Fin 4) := {0}
    let first : Finset (Fin 4) := {0, 1}
    let second : Finset (Fin 4) := {0, 2}
    faulty.card = 1 ∧ first.card = 2 ∧ second.card = 2 ∧ first ∩ second ⊆ faulty := by
  decide

/-! ## Overlap and availability of a family of quorums

Definition 8 and Proposition 9 of L. G. Meredith, "Generating the consensus
logic", 28 December 2026, page 7. For the family of all sets of at least `q`
of `n` participants the note assumes `1 ≤ q ≤ n`. The overlap needs only
`q ≤ n`, by which the family is nonempty; availability needs only `1 ≤ q`, by
which each quorum is nonempty.
-/

section Families

omit [Fintype V]

variable {Q : Finset (Finset V)}

/-- The overlap of a nonempty family of quorums: the least number of common
members of two of its quorums, which may be the same one (Definition 8). -/
def overlap (Q : Finset (Finset V)) (nonempty : Q.Nonempty) : ℕ :=
  (Q ×ˢ Q).inf' (nonempty.product nonempty) fun pair => (pair.1 ∩ pair.2).card

/-- No two quorums have fewer common members than the overlap. -/
theorem overlap_le (nonempty : Q.Nonempty) {J K : Finset V} (hJ : J ∈ Q) (hK : K ∈ Q) :
    overlap Q nonempty ≤ (J ∩ K).card :=
  Finset.inf'_le (fun pair : Finset V × Finset V => (pair.1 ∩ pair.2).card)
    (Finset.mk_mem_product hJ hK)

/-- Two quorums of the family attain the overlap. -/
theorem exists_card_inter_eq_overlap (nonempty : Q.Nonempty) :
    ∃ J ∈ Q, ∃ K ∈ Q, (J ∩ K).card = overlap Q nonempty := by
  obtain ⟨⟨J, K⟩, mem, least⟩ := Finset.exists_mem_eq_inf' (nonempty.product nonempty)
    fun pair : Finset V × Finset V => (pair.1 ∩ pair.2).card
  rw [Finset.mem_product] at mem
  exact ⟨J, mem.1, K, mem.2, least.symm⟩

/-- `f`-overlap: the overlap is at least `f + 1` (Definition 8). -/
def HasOverlap (Q : Finset (Finset V)) (nonempty : Q.Nonempty) (f : ℕ) : Prop :=
  f + 1 ≤ overlap Q nonempty

/-- `(f, u)`-availability: for all disjoint sets `F` of at most `f` and `U` of
at most `u` participants, some quorum is disjoint from `F ∪ U` (Definition 8). -/
def Available (Q : Finset (Finset V)) (f u : ℕ) : Prop :=
  ∀ F U : Finset V, Disjoint F U → F.card ≤ f → U.card ≤ u → ∃ J ∈ Q, Disjoint J (F ∪ U)

/-- `f`-overlap without counting: whichever participants are faulty, at most
`f` of them, any two quorums share one that is not. This is the conclusion of
`honest_intersection`, here for any family. -/
theorem hasOverlap_iff_honest_intersection (nonempty : Q.Nonempty) (f : ℕ) :
    HasOverlap Q nonempty f ↔ ∀ faulty : Finset V, faulty.card ≤ f →
      ∀ J ∈ Q, ∀ K ∈ Q, ∃ v ∈ J, v ∈ K ∧ v ∉ faulty := by
  constructor
  · intro enough faulty bad J hJ K hK
    obtain ⟨v, common, honest⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (bad.trans_lt (enough.trans (overlap_le nonempty hJ hK)))
    rw [Finset.mem_inter] at common
    exact ⟨v, common.1, common.2, honest⟩
  · intro safe
    obtain ⟨J, hJ, K, hK, least⟩ := exists_card_inter_eq_overlap nonempty
    by_contra few
    obtain ⟨v, vJ, vK, honest⟩ := safe (J ∩ K) (least.trans_le (Nat.not_lt.mp few)) J hJ K hK
    exact honest (Finset.mem_inter.mpr ⟨vJ, vK⟩)

end Families

/-- The threshold family: all sets of at least `q` participants. -/
def thresholdFamily (V : Type*) [Fintype V] (q : ℕ) : Finset (Finset V) :=
  {J | q ≤ J.card}

omit [DecidableEq V] in
@[simp]
theorem mem_thresholdFamily {q : ℕ} {J : Finset V} : J ∈ thresholdFamily V q ↔ q ≤ J.card := by
  simp [thresholdFamily]

omit [DecidableEq V] in
theorem thresholdFamily_nonempty {q : ℕ} (hq : q ≤ Fintype.card V) :
    (thresholdFamily V q).Nonempty :=
  ⟨Finset.univ, mem_thresholdFamily.mpr hq⟩

/-- Proposition 9, the overlap. Subtraction is truncated, so this is the larger
of `0` and `2q - n`. -/
theorem overlap_thresholdFamily {q : ℕ} (hq : q ≤ Fintype.card V) :
    overlap (thresholdFamily V q) (thresholdFamily_nonempty hq) = 2 * q - Fintype.card V := by
  apply le_antisymm
  · -- Two sets of `q` participants that together cover as many as possible.
    obtain ⟨W, -, hW⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
      (n := min (2 * q) (Fintype.card V)) (min_le_right _ _)
    obtain ⟨J, hJW, hJ⟩ := Finset.exists_subset_card_eq (s := W) (n := q) (by omega)
    have rest := Finset.card_sdiff_of_subset hJW
    obtain ⟨K, hWK, hKW, hK⟩ := Finset.exists_subsuperset_card_eq
      (Finset.sdiff_subset : W \ J ⊆ W) (n := q) (by omega) (by omega)
    have cover : J ∪ K = W := Finset.Subset.antisymm (Finset.union_subset hJW hKW)
      (sdiff_le_iff.mp hWK)
    have count := Finset.card_union_add_card_inter J K
    have least := overlap_le (thresholdFamily_nonempty hq)
      (mem_thresholdFamily.mpr hJ.ge) (mem_thresholdFamily.mpr hK.ge)
    rw [cover] at count
    omega
  · obtain ⟨J, hJ, K, hK, least⟩ := exists_card_inter_eq_overlap (thresholdFamily_nonempty hq)
    have count := Finset.card_union_add_card_inter J K
    have bound := Finset.card_le_univ (J ∪ K)
    rw [mem_thresholdFamily] at hJ hK
    omega

/-- Proposition 9, `f`-overlap. -/
theorem hasOverlap_thresholdFamily_iff {q : ℕ} (hq : q ≤ Fintype.card V) (f : ℕ) :
    HasOverlap (thresholdFamily V q) (thresholdFamily_nonempty hq) f ↔
      Fintype.card V + f < 2 * q := by
  rw [HasOverlap, overlap_thresholdFamily hq]
  omega

/-- Proposition 9, `(f, u)`-availability, without subtraction. -/
theorem available_thresholdFamily_iff {q : ℕ} (hq : 1 ≤ q) (f u : ℕ) :
    Available (thresholdFamily V q) f u ↔ q + f + u ≤ Fintype.card V := by
  constructor
  · intro available
    -- `F` and `U` as large as possible; if `f + u` exceeds `n`, they cover everyone.
    obtain ⟨F, -, hF⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
      (n := min f (Fintype.card V)) (min_le_right _ _)
    obtain ⟨U, hU, hUcard⟩ := Finset.exists_subset_card_eq (s := Fᶜ)
      (n := min u Fᶜ.card) (min_le_right _ _)
    have apart : Disjoint F U := Finset.disjoint_of_subset_right hU disjoint_compl_right
    obtain ⟨J, hJ, free⟩ := available F U apart (by omega) (by omega)
    have bound := Finset.card_le_univ (J ∪ (F ∪ U))
    rw [Finset.card_union_of_disjoint free, Finset.card_union_of_disjoint apart] at bound
    rw [mem_thresholdFamily] at hJ
    rw [Finset.card_compl] at hUcard
    omega
  · intro enough F U _ hF hU
    refine ⟨(F ∪ U)ᶜ, mem_thresholdFamily.mpr ?_, disjoint_compl_left⟩
    have := Finset.card_union_le F U
    rw [Finset.card_compl]
    omega

/-- Proposition 9, `(f, u)`-availability, in the form of the note. For `1 ≤ q`
truncated subtraction and subtraction of integers agree here. -/
theorem available_thresholdFamily_iff_le_sub {q : ℕ} (hq : 1 ≤ q) (f u : ℕ) :
    Available (thresholdFamily V q) f u ↔ q ≤ Fintype.card V - f - u := by
  rw [available_thresholdFamily_iff hq]
  omega

/-- Quorums of at least three of four participants: whichever one is faulty, two
quorums share another. A quorum remains without any one participant, but not
without two. -/
theorem three_of_four :
    HasOverlap (thresholdFamily (Fin 4) 3) (thresholdFamily_nonempty (by decide)) 1 ∧
      Available (thresholdFamily (Fin 4) 3) 1 0 ∧ ¬ Available (thresholdFamily (Fin 4) 3) 1 1 :=
  ⟨(hasOverlap_thresholdFamily_iff (by decide) 1).mpr (by decide),
    (available_thresholdFamily_iff (by decide) 1 0).mpr (by decide),
    fun h => absurd ((available_thresholdFamily_iff (by decide) 1 1).mp h) (by decide)⟩

/-- Quorums of at least two of three participants may share only a faulty one. -/
theorem two_of_three :
    ¬ HasOverlap (thresholdFamily (Fin 3) 2) (thresholdFamily_nonempty (by decide)) 1 :=
  fun h => absurd ((hasOverlap_thresholdFamily_iff (by decide) 1).mp h) (by decide)

end Mettapedia.GSLT.Coordination.Quorums
