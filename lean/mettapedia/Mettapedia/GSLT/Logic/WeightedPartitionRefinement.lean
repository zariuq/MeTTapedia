module

public import Mettapedia.GSLT.Logic.WeightedAdequacy
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Quot
public import Mathlib.Data.Finset.Card

/-!
# Deciding weight bisimilarity by partition refinement

For a finite weighted system, weight bisimilarity (`WeightBisimilar`) is
decidable, and so, over a positive monoid, is logical equivalence of the
generated threshold logic.

* **Blocks suffice** (`weightInto_eq_of_classes`). For an equivalence relation,
  equal weights into every block give equal weights into every saturated
  predicate: a saturated predicate is a union of blocks, and its weight is the
  sum of theirs. This is the form in which Operational Semantics in Logical Form
  states bisimulation, by classes of an equivalence; here it is proved equal to
  the saturated-predicate form.
* **The refinement** (`refine`). Round `0` relates states with the same
  observations. Round `k + 1` keeps the pairs of round `k` that send, under every
  label, the same total weight into every block of round `k` (`blockWeight`,
  computed by a finite sum).
* **Soundness** (`refine_of_weightBisimilar`): weight bisimilar states survive
  every round.
* **Completeness** (`isWeightBisimulation_of_stable`): once a round adds no
  distinction, its relation is a weight bisimulation.
* **It stabilizes** within `|X × X|` rounds (`refine_stable`): each round that
  is not stable removes a related pair.
* **The decision** (`weightBisimilar_iff_refine`), and over a positive monoid
  the decision of logical equivalence (`logicallyEquivalent_iff_refine`).

**Complexity.** The proof bounds the number of rounds by `|X|²`. Each round
compares, for every pair of states, every label and every block, two sums over
at most `|E|` edges. With unit-cost addition and equality of weights, this
naive checker runs in time polynomial in `|X|`, `|L|` and `|E|`. Running time
is not formalized here, only the round bound. Known results, cited and not
proved: strong bisimilarity of finite systems is P-complete (Balcázar,
Gabarró and Santha, 1992); Paige and Tarjan's refinement decides it in
`O(m log n)`, and the same bound holds for weighted lumping (Valmari and
Franceschinis, 2010). Language equivalence of finite nondeterministic systems,
by contrast, is PSPACE-complete.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.WeightedAdequacy.WeightedSpan

universe uX uK uE uL uA

variable {X : Type uX} {K : Type uK} [AddCommMonoid K] (W : WeightedSpan.{uX, uK, uE, uL, uA} X K)

/-! ## Blocks suffice -/

open Classical in
/-- **Equal weights into every block of an equivalence give equal weights into
every saturated predicate.** -/
theorem weightInto_eq_of_classes [Fintype X] (finite : W.EdgeFinite) {E : X → X → Prop}
    (equivalence : Equivalence E) {ℓ : W.Label} {x y : X}
    (classes : ∀ z, W.weightInto finite ℓ x (E z) = W.weightInto finite ℓ y (E z))
    {U : X → Prop} (saturated : Saturated E U) :
    W.weightInto finite ℓ x U = W.weightInto finite ℓ y U := by
  let setoid : Setoid X := ⟨E, equivalence⟩
  let rep : X → X := fun t => (Quotient.mk setoid t).out
  have rep_rel : ∀ t, E (rep t) t := fun t => Quotient.mk_out (s := setoid) t
  have rep_eq : ∀ {t t' : X}, E t t' → rep t = rep t' := fun related =>
    congrArg Quotient.out (Quotient.sound (s := setoid) related)
  let R : Finset X := (Finset.univ.filter U).image rep
  have split : ∀ w : X, W.weightInto finite ℓ w U = ∑ r ∈ R, W.weightInto finite ℓ w (E r) := by
    intro w
    have maps : ∀ e ∈ (finite ℓ w).toFinset.filter (fun e => U (W.span.target e)),
        rep (W.span.target e) ∈ R := fun e member =>
      Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp member).2⟩, rfl⟩
    unfold weightInto
    rw [← Finset.sum_fiberwise_of_maps_to maps]
    refine Finset.sum_congr rfl fun r member => ?_
    obtain ⟨u, inU, rfl⟩ := Finset.mem_image.mp member
    have uU : U u := (Finset.mem_filter.mp inU).2
    congr 1
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨inEdges, _⟩, same⟩
      refine ⟨inEdges, ?_⟩
      rw [← same]
      exact rep_rel _
    · rintro ⟨inEdges, related⟩
      refine ⟨⟨inEdges, ?_⟩, ?_⟩
      · exact (saturated u (W.span.target e)
          (equivalence.trans (equivalence.symm (rep_rel u)) related)).mp uU
      · exact (rep_eq related).symm.trans (rep_eq (rep_rel u))
  rw [split x, split y]
  exact Finset.sum_congr rfl fun r _ => classes r

/-! ## The refinement -/

omit [AddCommMonoid K] in
theorem edgeFinite_of_fintype [Fintype W.span.Edge] : W.EdgeFinite := fun _ _ => Set.toFinite _

section Finite

variable [Fintype X] [DecidableEq X] [DecidableEq K] [Fintype W.span.Edge] [Fintype W.Label]
  [DecidableEq W.Label] [Fintype W.Atom] [∀ a x, Decidable (W.observes a x)]

/-- The total weight of the `ℓ`-edges from `x` into the block of `z` under
`R`, computed. -/
def blockWeight (R : X → X → Bool) (ℓ : W.Label) (x z : X) : K :=
  ∑ e ∈ Finset.univ.filter
    (fun e => W.label e = ℓ ∧ W.span.source e = x ∧ R z (W.span.target e) = true), W.weight e

/-- **Partition refinement.** -/
def refine : ℕ → X → X → Bool
  | 0, x, y => decide (∀ a, W.observes a x ↔ W.observes a y)
  | k + 1, x, y => refine k x y &&
      decide (∀ ℓ z, W.blockWeight (refine k) ℓ x z = W.blockWeight (refine k) ℓ y z)

theorem refine_zero_iff {x y : X} :
    W.refine 0 x y = true ↔ ∀ a, W.observes a x ↔ W.observes a y := by
  simp [refine]

theorem refine_succ_iff {k : ℕ} {x y : X} :
    W.refine (k + 1) x y = true ↔ W.refine k x y = true ∧
      ∀ ℓ z, W.blockWeight (W.refine k) ℓ x z = W.blockWeight (W.refine k) ℓ y z := by
  simp [refine]

omit [Fintype X] [DecidableEq K] [Fintype W.Label] [Fintype W.Atom]
  [∀ a x, Decidable (W.observes a x)] in
theorem blockWeight_eq (R : X → X → Bool) (ℓ : W.Label) (x z : X) :
    W.blockWeight R ℓ x z = W.weightInto W.edgeFinite_of_fintype ℓ x (fun t => R z t = true) := by
  classical
  rw [W.weightInto_eq_of_edges W.edgeFinite_of_fintype
    (Finset.univ.filter fun e => W.label e = ℓ ∧ W.span.source e = x) (fun e => by simp)]
  unfold blockWeight
  congr 1
  ext e
  simp [and_assoc]

theorem refine_equivalence : ∀ k, Equivalence (fun x y => W.refine k x y = true)
  | 0 => ⟨fun _ => W.refine_zero_iff.mpr fun _ => Iff.rfl,
      fun related => W.refine_zero_iff.mpr fun a => (W.refine_zero_iff.mp related a).symm,
      fun first second => W.refine_zero_iff.mpr fun a =>
        (W.refine_zero_iff.mp first a).trans (W.refine_zero_iff.mp second a)⟩
  | k + 1 => by
      have previous := refine_equivalence k
      refine ⟨fun x => W.refine_succ_iff.mpr ⟨previous.refl x, fun _ _ => rfl⟩, ?_, ?_⟩
      · intro x y related
        obtain ⟨before, weights⟩ := W.refine_succ_iff.mp related
        exact W.refine_succ_iff.mpr ⟨previous.symm before, fun ℓ z => (weights ℓ z).symm⟩
      · intro x y z first second
        obtain ⟨before₁, weights₁⟩ := W.refine_succ_iff.mp first
        obtain ⟨before₂, weights₂⟩ := W.refine_succ_iff.mp second
        exact W.refine_succ_iff.mpr ⟨previous.trans before₁ before₂,
          fun ℓ t => (weights₁ ℓ t).trans (weights₂ ℓ t)⟩

theorem refine_zero_of_refine : ∀ {k : ℕ} {x y : X}, W.refine k x y = true → W.refine 0 x y = true
  | 0, _, _, related => related
  | _ + 1, _, _, related => refine_zero_of_refine (W.refine_succ_iff.mp related).1

/-- **Soundness**: weight bisimilar states survive every round. -/
theorem refine_of_weightBisimilar :
    ∀ (k : ℕ) {x y : X}, W.WeightBisimilar W.edgeFinite_of_fintype x y → W.refine k x y = true
  | 0, _, _, ⟨R, weights, related⟩ => W.refine_zero_iff.mpr (weights.1 _ _ related)
  | k + 1, x, y, bisimilar => by
      refine W.refine_succ_iff.mpr ⟨refine_of_weightBisimilar k bisimilar, fun ℓ z => ?_⟩
      obtain ⟨R, weights, related⟩ := bisimilar
      rw [W.blockWeight_eq, W.blockWeight_eq]
      have equivalence := W.refine_equivalence k
      refine weights.2 x y related ℓ _ fun s t step => ?_
      have survives : W.refine k s t = true :=
        refine_of_weightBisimilar k ⟨R, weights, step⟩
      exact ⟨fun first => equivalence.trans first survives,
        fun second => equivalence.trans second (equivalence.symm survives)⟩

/-- **Completeness**: a round that adds no distinction is a weight
bisimulation. -/
theorem isWeightBisimulation_of_stable {k : ℕ}
    (stable : ∀ x y, W.refine (k + 1) x y = W.refine k x y) :
    W.IsWeightBisimulation W.edgeFinite_of_fintype (fun x y => W.refine k x y = true) := by
  refine ⟨fun x y related => W.refine_zero_iff.mp (W.refine_zero_of_refine related),
    fun x y related ℓ U saturated => ?_⟩
  have related' : W.refine (k + 1) x y = true := by
    rw [stable]
    exact related
  obtain ⟨_, weights⟩ := W.refine_succ_iff.mp related'
  refine W.weightInto_eq_of_classes W.edgeFinite_of_fintype (W.refine_equivalence k)
    (fun z => ?_) saturated
  rw [← W.blockWeight_eq, ← W.blockWeight_eq]
  exact weights ℓ z

/-! ## Stabilization -/

/-- The pairs related at round `k`. -/
def pairs (k : ℕ) : Finset (X × X) := Finset.univ.filter fun p => W.refine k p.1 p.2 = true

theorem pairs_succ_subset (k : ℕ) : W.pairs (k + 1) ⊆ W.pairs k := fun p member => by
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at member ⊢
  exact (W.refine_succ_iff.mp member).1

theorem refine_stable_after {k : ℕ} (stable : ∀ x y, W.refine (k + 1) x y = W.refine k x y) :
    ∀ j x y, W.refine (k + j + 1) x y = W.refine (k + j) x y
  | 0, x, y => stable x y
  | j + 1, x, y => by
      have same : W.refine (k + j + 1) = W.refine (k + j) :=
        funext fun x => funext fun y => refine_stable_after stable j x y
      show (W.refine (k + j + 1) x y && decide (∀ ℓ z,
          W.blockWeight (W.refine (k + j + 1)) ℓ x z = W.blockWeight (W.refine (k + j + 1)) ℓ y z)) =
        (W.refine (k + j) x y && decide (∀ ℓ z,
          W.blockWeight (W.refine (k + j)) ℓ x z = W.blockWeight (W.refine (k + j)) ℓ y z))
      rw [same]

/-- **The refinement stabilizes within `|X × X|` rounds.** -/
theorem exists_stable : ∃ k ≤ Fintype.card (X × X), ∀ x y, W.refine (k + 1) x y = W.refine k x y := by
  by_contra never
  push Not at never
  have shrink : ∀ k ≤ Fintype.card (X × X), W.pairs (k + 1) ⊂ W.pairs k := by
    intro k bounded
    refine Finset.ssubset_iff_subset_ne.mpr ⟨W.pairs_succ_subset k, fun same => ?_⟩
    obtain ⟨x, y, different⟩ := never k bounded
    apply different
    have membership := congrArg (fun s : Finset (X × X) => (x, y) ∈ s) same
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at membership
    cases first : W.refine (k + 1) x y <;> cases second : W.refine k x y <;> simp_all
  have count : ∀ k ≤ Fintype.card (X × X) + 1, (W.pairs k).card + k ≤ (W.pairs 0).card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k previous =>
        intro bounded
        have smaller := Finset.card_lt_card (shrink k (by omega))
        have := previous (by omega)
        omega
  have total := count (Fintype.card (X × X) + 1) le_rfl
  have bounded : (W.pairs 0).card ≤ Fintype.card (X × X) := Finset.card_le_univ _
  omega

theorem refine_stable : ∀ x y,
    W.refine (Fintype.card (X × X) + 1) x y = W.refine (Fintype.card (X × X)) x y := by
  obtain ⟨k, bounded, stable⟩ := W.exists_stable
  intro x y
  have := W.refine_stable_after stable (Fintype.card (X × X) - k) x y
  rwa [Nat.add_sub_cancel' bounded] at this

/-! ## The decision -/

/-- **Weight bisimilarity is decided by `|X × X|` rounds of refinement.** -/
theorem weightBisimilar_iff_refine (x y : X) :
    W.WeightBisimilar W.edgeFinite_of_fintype x y ↔
      W.refine (Fintype.card (X × X)) x y = true :=
  ⟨W.refine_of_weightBisimilar _, fun related =>
    ⟨_, W.isWeightBisimulation_of_stable W.refine_stable, related⟩⟩

instance decidableWeightBisimilar : DecidableRel (W.WeightBisimilar W.edgeFinite_of_fintype) :=
  fun x y => decidable_of_iff _ (W.weightBisimilar_iff_refine x y).symm

/-- **Over a positive monoid, logical equivalence of the threshold logic is
decided by the refinement.** -/
theorem logicallyEquivalent_iff_refine (positive : Positive K) (x y : X) :
    W.LogicallyEquivalent thresholdTest x y ↔ W.refine (Fintype.card (X × X)) x y = true :=
  (W.logicallyEquivalent_iff_weightBisimilar_of_positive positive W.edgeFinite_of_fintype x y).trans
    (W.weightBisimilar_iff_refine x y)

end Finite

end Mettapedia.GSLT.WeightedAdequacy.WeightedSpan
