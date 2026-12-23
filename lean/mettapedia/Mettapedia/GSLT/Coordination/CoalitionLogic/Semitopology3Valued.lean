module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Tactic
public import Mettapedia.PLN.WorldModel.Semitopology.PLNSemitopology
public import Mettapedia.GSLT.Coordination.Quorums

/-!
# Semitopological Three-Valued Coalition Fixpoint Logic

This module formalizes arbitrary-union semitopologies, `n`-twined and
fault-resilient quorum intersection, Gabbay's three-valued propositional and
modal connectives over `3 = (f < b < t)` with Priest LP designated validity
`Valid tv := (tv ≠ f)` (i.e. `tv ∈ {t, b}`), global/quorum/contraquorum/local
modalities, and the pointwise spatial fragment of three-valued semitopological
fixpoint logic (`3μQL`) via Knaster-Tarski fixpoints on the complete truth
lattice `W → ThreeVal`.

## Primary Sources and Readings of `b`
Following M. J. Gabbay and L. Zanolini (*Paxos via logic*, arXiv `2502.00892v2`)
and M. J. Gabbay (*Declarative distributed algorithms*, arXiv `2512.21137v2`), the
truth domain is the three-element chain `f < b < t`, with designated validity
`Valid tv ↔ tv = t ∨ tv = b` (Def. 2.2.1 in both papers). The third value `b`
carries distinct intended readings depending on the protocol model:
- In `2502.00892v2` (Remark 2.1.3), `b` denotes a crashed/broken participant
  returning neither `t` nor `f`.
- In `2512.21137v2` (Def. 2.2.1, Remark 2.5.4), `b` denotes a
  Both/Byzantine/amBivalent participant (e.g. equivocating on a vote), or an
  undecided observation when no quorum has been observed.

## Order Structure and Scope
- **Truth order (`f < b < t`)**: a finite complete lattice, and the order in
  which `3μQL` evaluates Knaster-Tarski `μ` and `ν` fixpoints. Every primitive
  operator of `Formula`, including the crisp modalities `T` (`isTrue`) and `TB`
  (`isValid`), is monotone in this order.
- **Knowledge order (`KnowledgeLe`: `b ⊑ f`, `b ⊑ t`)**: a flat partial order
  with bottom `b` and no upper bound of `f` and `t` (`ThreeVal.knowledge_order_no_join`),
  hence not a lattice. `3μQL` itself uses the truth order for `μ`/`ν`, not the
  knowledge order; `T` and `TB` are not knowledge-monotone
  (`ThreeVal.T_not_knowledge_monotone`), whereas the crisp-modality-free fragment
  (`Formula.HasNoCrispModality`) satisfies `Formula.eval_knowledge_mono`.
- **Prior work in this tree**:
  - `Mettapedia.PLN.WorldModel.Semitopology` provides binary-union semitopologies;
    on finite validator types the two definitions coincide
    (`ArbitrarySemitopology.ofFinitePLNSemitopology` with exact roundtrips), while
    on infinite carriers `ArbitrarySemitopology` is strictly stronger
    (`Controls.plnSemitopology_not_sUnion_closed`).
  - `Mettapedia.GSLT.Coordination.Quorums` provides finite honest-intersection
    and availability lemmas bridged here for threshold semitopologies.
  - `Mettapedia.GSLT.KripkeTruth` (`KripkeFixedPoint.lean`) formalizes Kripke's
    strong Kleene least fixed point in the knowledge order over `(holds, fails)`
    valuations, in contrast to the truth-order `μ`/`ν` semantics with crisp
    modalities `T`/`TB` formalized here.
- **Scope note and source attribution**: `Formula` mechanizes the pointwise
  spatial fragment of `3μQL` (constants, positive/negative literals,
  `and`/`or`, crisp modalities `isTrue` (`T`) and `isValid` (`TB`), global
  `boxAll`/`diaSome` (`2`/`3`), quorum/contraquorum
  `existsQuorum`/`contraQuorum` (`E`/`D`), local interior and closure
  `localBox`/`localDia`, derived `→`/`⇀`/`F`/`TF`/`B`/`FB`/`⊕`/`≡`, and
  arbitrary nested/alternating `μ`/`ν` fixpoints):
  - Global `boxAll`/`diaSome` (`2`/`3`) match `2512.21137v2` Fig. 4 (p. 7),
    whereas `2502.00892v2` Figs. 3, 5, 6 evaluate `2`/`3` relative to a
    context open `O` (with global everywhere/somewhere written `∀Q 2` and
    `∃Q 3`).
  - `Formula` covers the positive/monotone `μ`/`ν` fragment (whereas
    `2502.00892v2` footnote 24 / §6.6.3 also permits non-positive `μ` bodies
    such as `(LdrUniq)`).
  - `localBox`/`localDia` formalize semitopological interior/closure from
    `Certified_Consensus_Proposal.tex` §2.3, not from `2502.00892v2` or
    `2512.21137v2`.
  - Open-set context dependence `O`, temporal `yesterday`/`tomorrow`
    operators, and first-order value quantification `∃ a` are not included
    in `Formula` (`∃ a`, `∃01 a`, `∃1 a` are formalized in
    `DeclarativeBracha.lean`).

## Main Components
1. `ArbitrarySemitopology V`: empty, universe, and arbitrary `sUnion` closure;
   equivalence with `Mettapedia.PLN.WorldModel.Semitopology` on finite carriers
   and strict separation on `ℕ`; quorums, contraquorums, `Intertwined`,
   `IsNTwined`, `Is3Twined`, `SafeIntersect`, and `interiorSet`.
2. `thresholdSemitopology`: finite cardinality threshold semitopologies with
   exact characterizations `thresholdSemitopology_safeIntersect_iff`
   (`|V| + f < 2 * q`), `thresholdSemitopology_isNTwined_iff`
   (`(k - 1) * |V| < k * q`), and `thresholdSemitopology_is3Twined_iff`
   (`2 * |V| < 3 * q`), bridged to `Quorums`.
3. `ThreeVal`: complete truth lattice `f < b < t`, designated validity `Valid`,
   connectives `¬`, `∧`, `∨`, `⊕`, `→`, `⇀`, `≡`, `⇒`, `≤`, unary modalities
   `T`, `TB`, `F`, `TF`, `B`, `FB`, truth-table verifications, weak/strong modus
   ponens, `TB ⊣ T`, commutation of `T`/`TB` with arbitrary joins/meets and all
   modalities, flat knowledge order `KnowledgeLe` (`knowledge_order_no_join`),
   and coherent two-threshold Galois adjoints `ι_b ⊣ π_b ⊣ ρ_b`, `ι_t ⊣ π_t ⊣ ρ_t`.
4. Global (`all`, `some`), quorum/contraquorum (`E`, `D`), and local
   (`localBox`, `localDia`) modalities with De Morgan dualities, Lemmas 2.3.6–2.3.7,
   and exact frame correspondences `E_le_D_iff_intertwined` and
   `is3Twined_iff_E_inf_E_le_D` (`2512.21137v2` Theorem 2.4.5 & Remark 2.4.8).
5. `Formula` semantics with `OrderHom.lfp`/`OrderHom.gfp`, unfolding,
   induction/coinduction, negation duality `eval_dual`, derived implications
   `imp`/`strongImp` on closed formulas, `eval_knowledge_mono` and decoupled
   `Formula2` translation on `HasNoCrispModality`, and the coupled two-valued
   product-lattice translation `PairFormula2` (`pairLeft ⊣ pairEmbed ⊣ pairRight`)
   exact across all `Formula` including `T`, `TB`, and nested/alternating `μ`/`ν`.
6. Positive and negative controls covering finite/infinite semitopologies,
   `3`-twining thresholds, knowledge non-monotonicity of `T`, and coupled
   fixpoints containing `T` and `TB`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.CoalitionLogic

universe u v

/-! ## Arbitrary-Union Semitopologies and Fault-Resilient Twining -/

/-- A semitopology closed under empty set, universe, and arbitrary unions (`sUnion`),
without requiring closure under finite intersections. -/
structure ArbitrarySemitopology (V : Type u) where
  actionable : Set V → Prop
  actionable_empty : actionable ∅
  actionable_univ : actionable Set.univ
  actionable_sUnion : ∀ ℱ : Set (Set V), (∀ U ∈ ℱ, actionable U) → actionable (⋃₀ ℱ)

namespace ArbitrarySemitopology

variable {V : Type u}

/-- Binary union closure derived from arbitrary union closure. -/
theorem actionable_union (T : ArbitrarySemitopology V) {U W : Set V}
    (hU : T.actionable U) (hW : T.actionable W) : T.actionable (U ∪ W) := by
  have hpair : ∀ S ∈ ({U, W} : Set (Set V)), T.actionable S := by
    intro S hS
    rcases Set.mem_insert_iff.mp hS with rfl | hS
    · exact hU
    · rw [Set.mem_singleton_iff.mp hS]; exact hW
  simpa [Set.sUnion_pair] using T.actionable_sUnion {U, W} hpair

/-- Forgetful bridge from an arbitrary-union semitopology to the binary-union
semitopology used in world-model reasoning. -/
def toPLNSemitopology (T : ArbitrarySemitopology V) :
    Mettapedia.PLN.WorldModel.Semitopology V where
  actionable := T.actionable
  actionable_empty := T.actionable_empty
  actionable_univ := T.actionable_univ
  actionable_union := fun _ _ hU hW => T.actionable_union hU hW

/-- On any finite carrier `V`, binary-union closure already implies arbitrary
`sUnion` closure, lifting every `Mettapedia.PLN.WorldModel.Semitopology V` to an
`ArbitrarySemitopology V`. -/
def ofFinitePLNSemitopology [Fintype V]
    (T : Mettapedia.PLN.WorldModel.Semitopology V) : ArbitrarySemitopology V where
  actionable := T.actionable
  actionable_empty := T.actionable_empty
  actionable_univ := T.actionable_univ
  actionable_sUnion := by
    intro ℱ hℱ
    have hFin : ℱ.Finite := Set.toFinite ℱ
    have hEq : ⋃₀ ℱ = ⋃₀ (hFin.toFinset : Set (Set V)) := by simp
    have hSub : ∀ U ∈ hFin.toFinset, T.actionable U := fun U hU => hℱ U (hFin.mem_toFinset.mp hU)
    rw [hEq]
    clear hEq hℱ
    generalize hFin.toFinset = s at hSub ⊢
    induction s using Finset.induction_on with
    | empty => simpa using T.actionable_empty
    | @insert U s _ ih =>
      rw [Finset.coe_insert, Set.sUnion_insert]
      exact T.actionable_union _ _ (hSub U (Finset.mem_insert_self U s))
        (ih fun W hW => hSub W (Finset.mem_insert_of_mem hW))

/-- Exact roundtrip: lifting a finite `PLNSemitopology` and forgetting back
recovers the original semitopology. -/
theorem ofFinitePLNSemitopology_toPLNSemitopology [Fintype V]
    (T : Mettapedia.PLN.WorldModel.Semitopology V) :
    (ofFinitePLNSemitopology T).toPLNSemitopology = T := by
  cases T
  rfl

/-- Exact roundtrip in the reverse direction on finite carriers. -/
theorem toPLNSemitopology_ofFinite [Fintype V] (T : ArbitrarySemitopology V) :
    ofFinitePLNSemitopology T.toPLNSemitopology = T := by
  cases T
  rfl

/-- A quorum is a nonempty actionable set. -/
def Quorum (T : ArbitrarySemitopology V) (Q : Set V) : Prop :=
  Q.Nonempty ∧ T.actionable Q

/-- A contraquorum intersects every quorum. -/
def IsContraquorum (T : ArbitrarySemitopology V) (C : Set V) : Prop :=
  ∀ Q, T.Quorum Q → (C ∩ Q).Nonempty

/-- A semitopology is intertwined when every two quorums intersect. -/
def Intertwined (T : ArbitrarySemitopology V) : Prop :=
  ∀ Q₁ Q₂, T.Quorum Q₁ → T.Quorum Q₂ → (Q₁ ∩ Q₂).Nonempty

/-- A semitopology is `n`-twined (`2512.21137v2`, Def. 2.4.1) when any `n`
quorums have nonempty intersection (with the empty intersection `Set.univ`). -/
def IsNTwined (T : ArbitrarySemitopology V) (n : ℕ) : Prop :=
  ∀ Q : Fin n → Set V, (∀ i, T.Quorum (Q i)) → (⋂ i, Q i).Nonempty

/-- A semitopology is 3-twined (`2512.21137v2`, Def. 2.4.1) when any three
quorums have nonempty intersection. -/
def Is3Twined (T : ArbitrarySemitopology V) : Prop :=
  ∀ Q₁ Q₂ Q₃, T.Quorum Q₁ → T.Quorum Q₂ → T.Quorum Q₃ → (Q₁ ∩ Q₂ ∩ Q₃).Nonempty

theorem isNTwined_zero_iff (T : ArbitrarySemitopology V) :
    T.IsNTwined 0 ↔ Nonempty V := by
  constructor
  · intro h
    rcases h Fin.elim0 (fun i => i.elim0) with ⟨v, _⟩
    exact ⟨v⟩
  · rintro ⟨v⟩ _ _
    exact ⟨v, by simp⟩

theorem isNTwined_one (T : ArbitrarySemitopology V) : T.IsNTwined 1 := by
  intro Q hQ
  rcases (hQ 0).1 with ⟨v, hv⟩
  refine ⟨v, Set.mem_iInter.mpr fun i => ?_⟩
  have hi : i = 0 := Subsingleton.elim i 0
  rwa [hi]

theorem isNTwined_two_iff_intertwined (T : ArbitrarySemitopology V) :
    T.IsNTwined 2 ↔ T.Intertwined := by
  constructor
  · intro h Q₁ Q₂ hQ₁ hQ₂
    let Q : Fin 2 → Set V := ![Q₁, Q₂]
    have hQ : ∀ i, T.Quorum (Q i) := by
      intro i; fin_cases i <;> assumption
    rcases h Q hQ with ⟨v, hv⟩
    exact ⟨v, Set.mem_iInter.mp hv 0, Set.mem_iInter.mp hv 1⟩
  · intro hI Q hQ
    rcases hI (Q 0) (Q 1) (hQ 0) (hQ 1) with ⟨v, hv₀, hv₁⟩
    refine ⟨v, Set.mem_iInter.mpr fun i => ?_⟩
    fin_cases i
    · exact hv₀
    · exact hv₁

theorem isNTwined_three_iff_is3Twined (T : ArbitrarySemitopology V) :
    T.IsNTwined 3 ↔ T.Is3Twined := by
  constructor
  · intro h Q₁ Q₂ Q₃ hQ₁ hQ₂ hQ₃
    let Q : Fin 3 → Set V := ![Q₁, Q₂, Q₃]
    have hQ : ∀ i, T.Quorum (Q i) := by
      intro i; fin_cases i <;> assumption
    rcases h Q hQ with ⟨v, hv⟩
    exact ⟨v, ⟨Set.mem_iInter.mp hv 0, Set.mem_iInter.mp hv 1⟩, Set.mem_iInter.mp hv 2⟩
  · intro h3 Q hQ
    rcases h3 (Q 0) (Q 1) (Q 2) (hQ 0) (hQ 1) (hQ 2) with ⟨v, ⟨hv₀, hv₁⟩, hv₂⟩
    refine ⟨v, Set.mem_iInter.mpr fun i => ?_⟩
    fin_cases i
    · exact hv₀
    · exact hv₁
    · exact hv₂

theorem IsNTwined.mono {T : ArbitrarySemitopology V} {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (hn : T.IsNTwined n) : T.IsNTwined m := by
  intro Q hQ
  let Q' : Fin n → Set V := fun i =>
    if hi : i.1 < m then Q ⟨i.1, hi⟩ else Q ⟨0, hm⟩
  have hQ' : ∀ i, T.Quorum (Q' i) := by
    intro i
    dsimp [Q']
    split_ifs with hi
    · exact hQ ⟨i.1, hi⟩
    · exact hQ ⟨0, hm⟩
  rcases hn Q' hQ' with ⟨v, hv⟩
  refine ⟨v, Set.mem_iInter.mpr fun j => ?_⟩
  have hj := Set.mem_iInter.mp hv ⟨j.1, lt_of_lt_of_le j.2 hmn⟩
  simpa [Q', j.2] using hj

/-- Every 3-twined semitopology is 2-twined (intertwined). -/
theorem Is3Twined.intertwined {T : ArbitrarySemitopology V} (h3 : T.Is3Twined) :
    T.Intertwined := by
  intro Q₁ Q₂ hQ₁ hQ₂
  rcases h3 Q₁ Q₂ Q₂ hQ₁ hQ₂ hQ₂ with ⟨v, ⟨hv₁, hv₂⟩, _⟩
  exact ⟨v, hv₁, hv₂⟩

/-- Byzantine fault-resilient twining: every two quorums intersect in at least
one node outside every admissible fault set `B ∈ Faults`. -/
def SafeIntersect (T : ArbitrarySemitopology V) (Faults : Set (Set V)) : Prop :=
  ∀ Q₁ Q₂, T.Quorum Q₁ → T.Quorum Q₂ → ∀ B ∈ Faults, ((Q₁ ∩ Q₂) \ B).Nonempty

/-- In a 3-twined semitopology, existence of an honest quorum outside each
admissible fault set yields `SafeIntersect`. -/
theorem Is3Twined.safeIntersect_of_honest_quorum {T : ArbitrarySemitopology V}
    {Faults : Set (Set V)} (h3 : T.Is3Twined)
    (hHonest : ∀ B ∈ Faults, ∃ Q_H, T.Quorum Q_H ∧ Disjoint Q_H B) :
    T.SafeIntersect Faults := by
  intro Q₁ Q₂ hQ₁ hQ₂ B hB
  rcases hHonest B hB with ⟨Q_H, hQH, hDisj⟩
  rcases h3 Q₁ Q₂ Q_H hQ₁ hQ₂ hQH with ⟨v, ⟨hv₁, hv₂⟩, hvH⟩
  exact ⟨v, ⟨hv₁, hv₂⟩, Set.disjoint_left.mp hDisj hvH⟩

/-- Actionable neighborhood of a point `p`. -/
def Neighborhood (T : ArbitrarySemitopology V) (p : V) (U : Set V) : Prop :=
  p ∈ U ∧ T.actionable U

/-- Semitopological interior of a subset `A`: the union of all actionable
subsets contained in `A`. -/
def interiorSet (T : ArbitrarySemitopology V) (A : Set V) : Set V :=
  ⋃₀ { U : Set V | T.actionable U ∧ U ⊆ A }

theorem interiorSet_actionable (T : ArbitrarySemitopology V) (A : Set V) :
    T.actionable (T.interiorSet A) :=
  T.actionable_sUnion _ fun _ hU => hU.1

theorem interiorSet_subset (T : ArbitrarySemitopology V) (A : Set V) :
    T.interiorSet A ⊆ A := by
  intro p hp
  rcases Set.mem_sUnion.mp hp with ⟨U, ⟨_, hsub⟩, hpU⟩
  exact hsub hpU

theorem mem_interiorSet_iff (T : ArbitrarySemitopology V) (A : Set V) (p : V) :
    p ∈ T.interiorSet A ↔ ∃ U, T.Neighborhood p U ∧ U ⊆ A := by
  constructor
  · intro hp
    rcases Set.mem_sUnion.mp hp with ⟨U, ⟨hAct, hSub⟩, hpU⟩
    exact ⟨U, ⟨hpU, hAct⟩, hSub⟩
  · rintro ⟨U, ⟨hpU, hAct⟩, hSub⟩
    exact Set.mem_sUnion.mpr ⟨U, ⟨hAct, hSub⟩, hpU⟩

theorem interiorSet_idem (T : ArbitrarySemitopology V) (A : Set V) :
    T.interiorSet (T.interiorSet A) = T.interiorSet A := by
  apply Set.Subset.antisymm
  · exact T.interiorSet_subset (T.interiorSet A)
  · intro p hp
    exact (T.mem_interiorSet_iff _ p).mpr
      ⟨T.interiorSet A, ⟨hp, T.interiorSet_actionable A⟩, Set.Subset.rfl⟩

theorem neighborhood_quorum {T : ArbitrarySemitopology V} {p : V} {U : Set V}
    (hU : T.Neighborhood p U) : T.Quorum U :=
  ⟨⟨p, hU.1⟩, hU.2⟩

theorem isContraquorum_mono {T : ArbitrarySemitopology V} {C₁ C₂ : Set V}
    (hsub : C₁ ⊆ C₂) (hC₁ : T.IsContraquorum C₁) : T.IsContraquorum C₂ := by
  intro Q hQ
  rcases hC₁ Q hQ with ⟨v, hvC₁, hvQ⟩
  exact ⟨v, hsub hvC₁, hvQ⟩

theorem quorum_isContraquorum_of_intertwined {T : ArbitrarySemitopology V}
    (hI : T.Intertwined) {Q : Set V} (hQ : T.Quorum Q) : T.IsContraquorum Q :=
  fun Q' hQ' => hI Q Q' hQ hQ'

theorem SafeIntersect.intertwined {T : ArbitrarySemitopology V} {Faults : Set (Set V)}
    (hS : T.SafeIntersect Faults) (hF : Faults.Nonempty) : T.Intertwined := by
  rcases hF with ⟨B, hB⟩
  intro Q₁ Q₂ hQ₁ hQ₂
  rcases hS Q₁ Q₂ hQ₁ hQ₂ B hB with ⟨v, hv, _⟩
  exact ⟨v, hv⟩

/-- Whenever an honest quorum exists outside a fault set `B`, every contraquorum
contains at least one honest node. -/
theorem contraquorum_has_honest {T : ArbitrarySemitopology V} {B C : Set V}
    (hHonestQ : ∃ Q, T.Quorum Q ∧ Disjoint Q B)
    (hC : T.IsContraquorum C) : (C \ B).Nonempty := by
  rcases hHonestQ with ⟨Q, hQ, hDisj⟩
  rcases hC Q hQ with ⟨v, hvC, hvQ⟩
  exact ⟨v, hvC, Set.disjoint_left.mp hDisj hvQ⟩

end ArbitrarySemitopology

/-! ## Finite Threshold Semitopologies and Bridge to `Quorums.honest_intersection` -/

/-- Cardinality threshold semitopology on a finite validator type: actionable
sets are `∅` and all subsets of cardinality at least `q`. -/
def thresholdSemitopology (V : Type*) [Fintype V] [DecidableEq V]
    (q : ℕ) (_hq : 0 < q) (hq_le : q ≤ Fintype.card V) : ArbitrarySemitopology V where
  actionable U := U = ∅ ∨ q ≤ U.ncard
  actionable_empty := Or.inl rfl
  actionable_univ := Or.inr (by simpa [Set.ncard_univ] using hq_le)
  actionable_sUnion := by
    intro ℱ hℱ
    rcases Set.eq_empty_or_nonempty (⋃₀ ℱ) with hEmpty | ⟨x, hx⟩
    · exact Or.inl hEmpty
    · rcases Set.mem_sUnion.mp hx with ⟨U, hUℱ, hxU⟩
      have hUne : U ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨x, hxU⟩
      rcases hℱ U hUℱ with hEq | hCard
      · exact (hUne hEq).elim
      · exact Or.inr (le_trans hCard (Set.ncard_le_ncard (Set.subset_sUnion_of_mem hUℱ)
          (Set.toFinite _)))

/-- Admissible fault sets of cardinality at most `f`. -/
def boundedFaults (V : Type*) [Fintype V] (f : ℕ) : Set (Set V) :=
  { B : Set V | B.ncard ≤ f }

theorem thresholdSemitopology_quorum_iff {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 0 < q) (hq_le : q ≤ Fintype.card V) (Q : Set V) :
    (thresholdSemitopology V q hq hq_le).Quorum Q ↔ q ≤ Q.ncard := by
  constructor
  · rintro ⟨hNe, hEmpty | hCard⟩
    · exact (Set.nonempty_iff_ne_empty.mp hNe hEmpty).elim
    · exact hCard
  · intro hCard
    have hPos : 0 < Q.ncard := lt_of_lt_of_le hq hCard
    exact ⟨Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hPos), Or.inr hCard⟩

theorem thresholdSemitopology_quorum_finset_iff {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 0 < q) (hq_le : q ≤ Fintype.card V) (Q : Finset V) :
    (thresholdSemitopology V q hq hq_le).Quorum (Q : Set V) ↔ q ≤ Q.card := by
  rw [thresholdSemitopology_quorum_iff, Set.ncard_coe_finset]

/-- Sharp general characterization of Byzantine fault-resilient twining for
cardinality threshold semitopologies: for any `0 < q ≤ |V|` and any fault bound
`f`, `SafeIntersect (boundedFaults V f)` holds if and only if `|V| + f < 2 * q`. -/
theorem thresholdSemitopology_safeIntersect_iff {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 0 < q) (hq_le : q ≤ Fintype.card V) (f : ℕ) :
    (thresholdSemitopology V q hq hq_le).SafeIntersect (boundedFaults V f) ↔
      Fintype.card V + f < 2 * q := by
  constructor
  · intro hSafe
    by_contra hLe
    have hLe' : 2 * q ≤ Fintype.card V + f := Nat.le_of_not_lt hLe
    by_cases hDisjCase : 2 * q ≤ Fintype.card V
    · rcases Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
          (by simpa [Finset.card_univ] using hq_le) with ⟨Q₁, _, hQ₁Card⟩
      have hRestCard : q ≤ (Finset.univ \ Q₁).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ Q₁), Finset.card_univ, hQ₁Card]
        omega
      rcases Finset.exists_subset_card_eq hRestCard with ⟨Q₂, hQ₂Sub, hQ₂Card⟩
      have hQ₁ : (thresholdSemitopology V q hq hq_le).Quorum (Q₁ : Set V) :=
        (thresholdSemitopology_quorum_finset_iff hq hq_le Q₁).mpr (by omega)
      have hQ₂ : (thresholdSemitopology V q hq hq_le).Quorum (Q₂ : Set V) :=
        (thresholdSemitopology_quorum_finset_iff hq hq_le Q₂).mpr (by omega)
      have hEmptyB : (∅ : Set V) ∈ boundedFaults V f := by
        change (∅ : Set V).ncard ≤ f
        simp
      rcases hSafe _ _ hQ₁ hQ₂ ∅ hEmptyB with ⟨v, ⟨hv₁, hv₂⟩, _⟩
      have hvRest : v ∈ Finset.univ \ Q₁ := hQ₂Sub hv₂
      exact (Finset.mem_sdiff.mp hvRest).2 hv₁
    · let r : ℕ := 2 * q - Fintype.card V
      have hrLeCard : r ≤ (Finset.univ : Finset V).card := by
        rw [Finset.card_univ]; omega
      rcases Finset.exists_subset_card_eq hrLeCard with ⟨B, _, hBCard⟩
      have hRestCard : (Finset.univ \ B).card = 2 * (q - r) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, hBCard]
        omega
      have hSubCard : q - r ≤ (Finset.univ \ B).card := by omega
      rcases Finset.exists_subset_card_eq hSubCard with ⟨A₁, hA₁Sub, hA₁Card⟩
      let A₂ : Finset V := (Finset.univ \ B) \ A₁
      have hA₂Card : A₂.card = q - r := by
        rw [Finset.card_sdiff_of_subset hA₁Sub, hRestCard, hA₁Card]
        omega
      let Q₁ : Finset V := B ∪ A₁
      let Q₂ : Finset V := B ∪ A₂
      have hDisjBA₁ : Disjoint B A₁ :=
        Finset.disjoint_left.mpr fun v hvB hvA₁ => (Finset.mem_sdiff.mp (hA₁Sub hvA₁)).2 hvB
      have hDisjBA₂ : Disjoint B A₂ :=
        Finset.disjoint_left.mpr fun v hvB hvA₂ =>
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvA₂).1).2 hvB
      have hQ₁Card : Q₁.card = q := by
        rw [Finset.card_union_of_disjoint hDisjBA₁, hBCard, hA₁Card]
        omega
      have hQ₂Card : Q₂.card = q := by
        rw [Finset.card_union_of_disjoint hDisjBA₂, hBCard, hA₂Card]
        omega
      have hQ₁ : (thresholdSemitopology V q hq hq_le).Quorum (Q₁ : Set V) :=
        (thresholdSemitopology_quorum_finset_iff hq hq_le Q₁).mpr (by omega)
      have hQ₂ : (thresholdSemitopology V q hq hq_le).Quorum (Q₂ : Set V) :=
        (thresholdSemitopology_quorum_finset_iff hq hq_le Q₂).mpr (by omega)
      have hBMem : (B : Set V) ∈ boundedFaults V f := by
        change (B : Set V).ncard ≤ f
        rw [Set.ncard_coe_finset, hBCard]
        omega
      rcases hSafe _ _ hQ₁ hQ₂ _ hBMem with ⟨v, ⟨hv₁, hv₂⟩, hvNotB⟩
      have hv₁' : v ∈ B ∨ v ∈ A₁ := Finset.mem_union.mp hv₁
      have hv₂' : v ∈ B ∨ v ∈ A₂ := Finset.mem_union.mp hv₂
      have hvNotB' : v ∉ B := hvNotB
      rcases hv₁' with hvB | hvA₁
      · exact hvNotB' hvB
      · rcases hv₂' with hvB | hvA₂
        · exact hvNotB' hvB
        · exact (Finset.mem_sdiff.mp hvA₂).2 hvA₁
  · intro hGt Q₁ Q₂ hQ₁ hQ₂ B hB
    have hq₁ : q ≤ Q₁.ncard := (thresholdSemitopology_quorum_iff hq hq_le Q₁).mp hQ₁
    have hq₂ : q ≤ Q₂.ncard := (thresholdSemitopology_quorum_iff hq hq_le Q₂).mp hQ₂
    let s₁ : Finset V := (Set.toFinite Q₁).toFinset
    let s₂ : Finset V := (Set.toFinite Q₂).toFinset
    let bF : Finset V := (Set.toFinite B).toFinset
    have hs₁ : q ≤ s₁.card := by rwa [← Set.ncard_eq_toFinset_card Q₁ (Set.toFinite Q₁)]
    have hs₂ : q ≤ s₂.card := by rwa [← Set.ncard_eq_toFinset_card Q₂ (Set.toFinite Q₂)]
    have hbF : bF.card ≤ f := by rwa [← Set.ncard_eq_toFinset_card B (Set.toFinite B)]
    have hUnion := Finset.card_le_univ (s₁ ∪ s₂)
    have hCount := Finset.card_union_add_card_inter s₁ s₂
    have hOverlap : f < (s₁ ∩ s₂).card := by omega
    by_contra hMissing
    have hSub : s₁ ∩ s₂ ⊆ bF := by
      intro v hv
      by_contra hvHonest
      apply hMissing
      refine ⟨v, ⟨(Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp hv).1,
        (Set.Finite.mem_toFinset _).mp (Finset.mem_inter.mp hv).2⟩, ?_⟩
      intro hvB
      exact hvHonest ((Set.Finite.mem_toFinset _).mpr hvB)
    have := Finset.card_le_card hSub
    omega

/-- When `3f + 1 ≤ |V|`, the threshold semitopology at `q = |V| - f` satisfies
Byzantine fault-resilient twining `SafeIntersect` against all fault sets of
size `≤ f` (direct corollary of `thresholdSemitopology_safeIntersect_iff`). -/
theorem thresholdSemitopology_safeIntersect {V : Type*} [Fintype V] [DecidableEq V]
    (f : ℕ) (resilience : 3 * f + 1 ≤ Fintype.card V) :
    (thresholdSemitopology V (Fintype.card V - f) (by omega) (by omega)).SafeIntersect
      (boundedFaults V f) :=
  (thresholdSemitopology_safeIntersect_iff (by omega) (by omega) f).mpr (by omega)

/-- Direct Finset bridge to `Mettapedia.GSLT.Coordination.Quorums.honest_intersection`. -/
theorem thresholdSemitopology_honest_intersection_bridge {V : Type*} [Fintype V] [DecidableEq V]
    (faulty first second : Finset V) (f : ℕ)
    (resilience : 3 * f + 1 ≤ Fintype.card V) (faultBound : faulty.card ≤ f)
    (firstSize : Fintype.card V - f ≤ first.card)
    (secondSize : Fintype.card V - f ≤ second.card) :
    (((first : Set V) ∩ (second : Set V)) \ (faulty : Set V)).Nonempty := by
  rcases Mettapedia.GSLT.Coordination.Quorums.honest_intersection
      faulty first second f resilience faultBound firstSize secondSize with ⟨v, h₁, h₂, hB⟩
  exact ⟨v, ⟨h₁, h₂⟩, hB⟩

/-- Helper: any `Finset` of size at most `k * c` can be covered by `k` subsets
each of size at most `c`. -/
private theorem exists_fin_cover_card_le {V : Type*} [DecidableEq V] :
    ∀ (k c : ℕ) (S : Finset V), S.card ≤ k * c →
      ∃ C : Fin k → Finset V, (∀ i, (C i).card ≤ c) ∧ ∀ v ∈ S, ∃ i, v ∈ C i
  | 0, c, S, hS => by
    refine ⟨Fin.elim0, fun i => i.elim0, fun v hv => ?_⟩
    have hcard : S.card = 0 := Nat.eq_zero_of_le_zero (by simpa using hS)
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  | k + 1, c, S, hS => by
    rw [Nat.succ_mul] at hS
    rcases Finset.exists_subset_card_eq (Nat.min_le_right c S.card) with ⟨C₀, hC₀Sub, hC₀Card⟩
    have hRestCard : (S \ C₀).card ≤ k * c := by
      rw [Finset.card_sdiff_of_subset hC₀Sub, hC₀Card]
      have hmin : min c S.card = c ∨ min c S.card = S.card := min_choice c S.card
      rcases hmin with h | h <;> rw [h] at * <;> omega
    rcases exists_fin_cover_card_le k c (S \ C₀) hRestCard with ⟨Ctail, hCtailCard, hCtailCov⟩
    refine ⟨Fin.cases C₀ Ctail, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp [hC₀Card]
      · intro j; simpa using hCtailCard j
    · intro v hv
      by_cases hv₀ : v ∈ C₀
      · exact ⟨0, by simpa using hv₀⟩
      · rcases hCtailCov v (Finset.mem_sdiff.mpr ⟨hv, hv₀⟩) with ⟨j, hj⟩
        exact ⟨j.succ, by simpa using hj⟩

/-- Sharp characterization of `k`-twining (`k ≥ 1`) for finite cardinality
threshold semitopologies: `IsNTwined k` holds iff `(k - 1) * |V| < k * q`. -/
theorem thresholdSemitopology_isNTwined_iff {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 0 < q) (hq_le : q ≤ Fintype.card V) {k : ℕ} (hk : 0 < k) :
    (thresholdSemitopology V q hq hq_le).IsNTwined k ↔
      (k - 1) * Fintype.card V < k * q := by
  constructor
  · intro hTw
    by_contra hLe
    have hCovCard : (Finset.univ : Finset V).card ≤ k * (Fintype.card V - q) := by
      rw [Finset.card_univ, Nat.mul_sub_left_distrib]
      have h1 : k * q ≤ (k - 1) * Fintype.card V := Nat.le_of_not_lt hLe
      have h2 : (k - 1) * Fintype.card V + Fintype.card V = k * Fintype.card V := by
        cases k with
        | zero => cases hk
        | succ k' => simp [Nat.add_mul]
      omega
    rcases exists_fin_cover_card_le k (Fintype.card V - q) Finset.univ hCovCard with
      ⟨C, hCCard, hCCov⟩
    let Q : Fin k → Set V := fun i => ((Finset.univ \ C i : Finset V) : Set V)
    have hQ : ∀ i, (thresholdSemitopology V q hq hq_le).Quorum (Q i) := by
      intro i
      refine (thresholdSemitopology_quorum_finset_iff hq hq_le _).mpr ?_
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have hci := hCCard i
      omega
    rcases hTw Q hQ with ⟨v, hv⟩
    rcases hCCov v (Finset.mem_univ v) with ⟨i, hvi⟩
    have hvQi : v ∈ Finset.univ \ C i := Set.mem_iInter.mp hv i
    exact (Finset.mem_sdiff.mp hvQi).2 hvi
  · intro hLt Q hQ
    let cF : Fin k → Finset V := fun i => Finset.univ \ (Set.toFinite (Q i)).toFinset
    have hcCard : ∀ i, (cF i).card ≤ Fintype.card V - q := by
      intro i
      have hqi : q ≤ (Q i).ncard := (thresholdSemitopology_quorum_iff hq hq_le (Q i)).mp (hQ i)
      have hsCard : q ≤ (Set.toFinite (Q i)).toFinset.card := by
        rwa [← Set.ncard_eq_toFinset_card (Q i) (Set.toFinite (Q i))]
      dsimp [cF]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    have hUnionCard : (Finset.univ.biUnion cF).card < (Finset.univ : Finset V).card := by
      have hle1 : (Finset.univ.biUnion cF).card ≤ ∑ i : Fin k, (cF i).card :=
        Finset.card_biUnion_le
      have hle2 : ∑ i : Fin k, (cF i).card ≤ ∑ _i : Fin k, (Fintype.card V - q) :=
        Finset.sum_le_sum fun i _ => hcCard i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle2
      rw [Finset.card_univ]
      have h3 : k * (Fintype.card V - q) = k * Fintype.card V - k * q :=
        Nat.mul_sub_left_distrib k (Fintype.card V) q
      have h4 : (k - 1) * Fintype.card V + Fintype.card V = k * Fintype.card V := by
        cases k with
        | zero => cases hk
        | succ k' => simp [Nat.add_mul]
      omega
    have hNeUniv : Finset.univ.biUnion cF ≠ Finset.univ := by
      intro hEq
      rw [hEq] at hUnionCard
      exact lt_irrefl _ hUnionCard
    have hNotAll : ¬ ∀ v : V, v ∈ Finset.univ.biUnion cF := by
      intro hall
      apply hNeUniv
      ext v
      simp [hall v]
    push Not at hNotAll
    rcases hNotAll with ⟨v, hv⟩
    refine ⟨v, Set.mem_iInter.mpr fun i => ?_⟩
    by_contra hvNot
    apply hv
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hmem => hvNot ?_⟩
    exact (Set.Finite.mem_toFinset _).mp hmem

/-- Sharp characterization of 3-twining for finite cardinality threshold
semitopologies: `Is3Twined` holds if and only if `2 * |V| < 3 * q`. -/
theorem thresholdSemitopology_is3Twined_iff {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 0 < q) (hq_le : q ≤ Fintype.card V) :
    (thresholdSemitopology V q hq hq_le).Is3Twined ↔
      2 * Fintype.card V < 3 * q := by
  rw [← ArbitrarySemitopology.isNTwined_three_iff_is3Twined]
  simpa using thresholdSemitopology_isNTwined_iff (V := V) hq hq_le (k := 3) (by decide)

/-- Under `3f + 1 ≤ |V|`, the threshold semitopology at `q = |V| - f` is 3-twined. -/
theorem thresholdSemitopology_is3Twined_of_card {V : Type*} [Fintype V] [DecidableEq V]
    (f : ℕ) (resilience : 3 * f + 1 ≤ Fintype.card V) :
    (thresholdSemitopology V (Fintype.card V - f) (by omega) (by omega)).Is3Twined :=
  (thresholdSemitopology_is3Twined_iff (by omega) (by omega)).mpr (by omega)

/-- For the classical `|V| = 3f + 1` quorum threshold `q = 2f + 1`, the threshold
semitopology is 3-twined. -/
theorem thresholdSemitopology_is3Twined_exact_3f_plus_1 {V : Type*} [Fintype V] [DecidableEq V]
    (f : ℕ) (hcard : Fintype.card V = 3 * f + 1) :
    (thresholdSemitopology V (2 * f + 1) (by omega) (by omega)).Is3Twined :=
  (thresholdSemitopology_is3Twined_iff (by omega) (by omega)).mpr (by omega)

/-- Existence of an honest quorum for threshold `|V| - f` against any fault set
of size `≤ f`, bridged to `Quorums.honest_available`. -/
theorem thresholdSemitopology_honest_quorum_exists {V : Type*} [Fintype V] [DecidableEq V]
    (f : ℕ) (resilience : 3 * f + 1 ≤ Fintype.card V)
    {B : Set V} (hB : B ∈ boundedFaults V f) :
    ∃ Q, (thresholdSemitopology V (Fintype.card V - f) (by omega) (by omega)).Quorum Q ∧
      Disjoint Q B := by
  let bF : Finset V := (Set.toFinite B).toFinset
  have hbF : bF.card ≤ f := by
    rwa [← Set.ncard_eq_toFinset_card B (Set.toFinite B)]
  have hav := Mettapedia.GSLT.Coordination.Quorums.honest_available bF f hbF
  refine ⟨((Finset.univ \ bF : Finset V) : Set V), ?_, ?_⟩
  · exact (thresholdSemitopology_quorum_finset_iff (by omega) (by omega) _).mpr hav.1
  · refine Set.disjoint_left.mpr fun v hvQ hvB => ?_
    have hvmem : v ∈ Finset.univ \ bF := hvQ
    exact (Finset.mem_sdiff.mp hvmem).2 ((Set.Finite.mem_toFinset _).mpr hvB)

/-- Exact characterization of contraquorums in a cardinality threshold semitopology:
`C` intersects every `q`-quorum iff `|V| - q + 1 ≤ |C|`. -/
theorem thresholdSemitopology_contraquorum_iff {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} (hq : 0 < q) (hq_le : q ≤ Fintype.card V) (C : Set V) :
    (thresholdSemitopology V q hq hq_le).IsContraquorum C ↔
      Fintype.card V - q + 1 ≤ C.ncard := by
  let cF : Finset V := (Set.toFinite C).toFinset
  have hcCard : C.ncard = cF.card := Set.ncard_eq_toFinset_card C (Set.toFinite C)
  have hComplCard : (Finset.univ \ cF).card = Fintype.card V - cF.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ cF), Finset.card_univ]
  have hcLe : cF.card ≤ Fintype.card V := Finset.card_le_univ cF
  rw [hcCard]
  constructor
  · intro hContra
    by_contra hlt
    have hqCompl : q ≤ (Finset.univ \ cF).card := by omega
    have hQ : (thresholdSemitopology V q hq hq_le).Quorum
        ((Finset.univ \ cF : Finset V) : Set V) :=
      (thresholdSemitopology_quorum_finset_iff hq hq_le _).mpr hqCompl
    rcases hContra _ hQ with ⟨v, hvC, hvCompl⟩
    have hvCF : v ∈ cF := (Set.Finite.mem_toFinset _).mpr hvC
    exact (Finset.mem_sdiff.mp hvCompl).2 hvCF
  · intro hGe Q hQ
    have hqQ : q ≤ Q.ncard := (thresholdSemitopology_quorum_iff hq hq_le Q).mp hQ
    let qF : Finset V := (Set.toFinite Q).toFinset
    have hqF : q ≤ qF.card := by
      rwa [← Set.ncard_eq_toFinset_card Q (Set.toFinite Q)]
    by_contra hEmpty
    have hSub : qF ⊆ Finset.univ \ cF := by
      intro v hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvCF => ?_⟩
      apply hEmpty
      exact ⟨v, (Set.Finite.mem_toFinset _).mp hvCF, (Set.Finite.mem_toFinset _).mp hv⟩
    have hLe := Finset.card_le_card hSub
    omega

/-! ## Three-Valued Kleene Algebra: Truth Order, Designated Validity, Connectives, Knowledge Order, Thresholds -/

/-- Three-valued truth values ordered by `f < b < t` (`2502.00892v2` Def. 2.1.1;
`2512.21137v2` Def. 2.2.1):
- `f`: false;
- `b`: crashed/broken participant returning no `t`/`f` value (`2502.00892v2`,
  Remark 2.1.3), or Both/Byzantine/amBivalent participant / undecided observation
  (`2512.21137v2`, Def. 2.2.1 and Remark 2.5.4);
- `t`: true. -/
inductive ThreeVal : Type where
  | f : ThreeVal
  | b : ThreeVal
  | t : ThreeVal
  deriving DecidableEq, Repr

namespace ThreeVal

/-- Numeric rank along the truth order `f < b < t`. -/
def truthRank : ThreeVal → ℕ
  | .f => 0
  | .b => 1
  | .t => 2

theorem truthRank_injective : Function.Injective truthRank := by
  intro x y h
  cases x <;> cases y <;> simp [truthRank] at h ⊢

instance : Fintype ThreeVal where
  elems := {.f, .b, .t}
  complete x := by cases x <;> simp

instance : LinearOrder ThreeVal :=
  LinearOrder.lift' truthRank truthRank_injective

instance : BoundedOrder ThreeVal where
  top := .t
  le_top x := by cases x <;> decide
  bot := .f
  bot_le x := by cases x <;> decide

@[simp] theorem bot_eq : (⊥ : ThreeVal) = .f := rfl
@[simp] theorem top_eq : (⊤ : ThreeVal) = .t := rfl

theorem f_lt_b : (ThreeVal.f : ThreeVal) < .b := by decide
theorem b_lt_t : (ThreeVal.b : ThreeVal) < .t := by decide
theorem f_lt_t : (ThreeVal.f : ThreeVal) < .t := by decide

theorem le_t (x : ThreeVal) : x ≤ .t := le_top
theorem f_le (x : ThreeVal) : .f ≤ x := bot_le

/-- Strong Kleene conjunction (coincides with `⊓` in the truth order). -/
def kAnd : ThreeVal → ThreeVal → ThreeVal
  | .f, _ => .f
  | _, .f => .f
  | .t, .t => .t
  | _, _ => .b

/-- Strong Kleene disjunction (coincides with `⊔` in the truth order). -/
def kOr : ThreeVal → ThreeVal → ThreeVal
  | .t, _ => .t
  | _, .t => .t
  | .f, .f => .f
  | _, _ => .b

/-- Explicit supremum on `ThreeVal` in the truth order. -/
noncomputable def sSupTV (s : Set ThreeVal) : ThreeVal := by
  classical
  exact if ThreeVal.t ∈ s then .t else if ThreeVal.b ∈ s then .b else .f

/-- Explicit infimum on `ThreeVal` in the truth order. -/
noncomputable def sInfTV (s : Set ThreeVal) : ThreeVal := by
  classical
  exact if ThreeVal.f ∈ s then .f else if ThreeVal.b ∈ s then .b else .t

noncomputable instance : CompleteLattice ThreeVal where
  __ := (inferInstance : Lattice ThreeVal)
  __ := (inferInstance : BoundedOrder ThreeVal)
  sSup := sSupTV
  sInf := sInfTV
  isLUB_sSup s := by
    classical
    refine ⟨?_, ?_⟩
    · intro x hx
      unfold sSupTV
      cases x with
      | f => exact f_le _
      | b =>
        by_cases ht : ThreeVal.t ∈ s
        · simp [ht]; exact le_t _
        · simp [ht, hx]
      | t => simp [hx]
    · intro y hy
      unfold sSupTV
      by_cases ht : ThreeVal.t ∈ s
      · simp [ht]; exact hy ht
      · by_cases hb : ThreeVal.b ∈ s
        · simp [ht, hb]; exact hy hb
        · simp [ht, hb]; exact f_le y
  isGLB_sInf s := by
    classical
    refine ⟨?_, ?_⟩
    · intro x hx
      unfold sInfTV
      cases x with
      | f => simp [hx]
      | b =>
        by_cases hf : ThreeVal.f ∈ s
        · simp [hf]; exact f_le _
        · simp [hf, hx]
      | t => exact le_t _
    · intro y hy
      unfold sInfTV
      by_cases hf : ThreeVal.f ∈ s
      · simp [hf]; exact hy hf
      · by_cases hb : ThreeVal.b ∈ s
        · simp [hf, hb]; exact hy hb
        · simp [hf, hb]; exact le_t y

theorem kAnd_eq_inf (x y : ThreeVal) : kAnd x y = x ⊓ y := by
  cases x <;> cases y <;> decide

theorem kOr_eq_sup (x y : ThreeVal) : kOr x y = x ⊔ y := by
  cases x <;> cases y <;> decide

theorem kAnd_mono {x₁ x₂ y₁ y₂ : ThreeVal} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    kAnd x₁ y₁ ≤ kAnd x₂ y₂ := by
  rw [kAnd_eq_inf, kAnd_eq_inf]
  exact inf_le_inf hx hy

theorem kOr_mono {x₁ x₂ y₁ y₂ : ThreeVal} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    kOr x₁ y₁ ≤ kOr x₂ y₂ := by
  rw [kOr_eq_sup, kOr_eq_sup]
  exact sup_le_sup hx hy

/-- Strong Kleene negation (`f ↔ t`, `b ↦ b`). -/
def kNot : ThreeVal → ThreeVal
  | .f => .t
  | .b => .b
  | .t => .f

@[simp] theorem kNot_f : kNot .f = .t := rfl
@[simp] theorem kNot_b : kNot .b = .b := rfl
@[simp] theorem kNot_t : kNot .t = .f := rfl

theorem kNot_involutive : Function.Involutive kNot := by
  intro x; cases x <;> rfl

@[simp] theorem kNot_kNot (x : ThreeVal) : kNot (kNot x) = x :=
  kNot_involutive x

theorem kNot_antitone : Antitone kNot := by
  intro x y h
  cases x <;> cases y <;> first | decide | exact absurd h (by decide)

theorem kNot_le_iff {x y : ThreeVal} : kNot x ≤ kNot y ↔ y ≤ x := by
  constructor
  · intro h
    simpa [kNot_kNot] using kNot_antitone h
  · exact fun h => kNot_antitone h

theorem kNot_kAnd (x y : ThreeVal) : kNot (kAnd x y) = kOr (kNot x) (kNot y) := by
  cases x <;> cases y <;> decide

theorem kNot_kOr (x y : ThreeVal) : kNot (kOr x y) = kAnd (kNot x) (kNot y) := by
  cases x <;> cases y <;> decide

theorem sSup_eq_t_iff (s : Set ThreeVal) : sSup s = .t ↔ ThreeVal.t ∈ s := by
  classical
  change sSupTV s = .t ↔ _
  unfold sSupTV
  by_cases ht : ThreeVal.t ∈ s
  · simp [ht]
  · by_cases hb : ThreeVal.b ∈ s <;> simp [ht, hb]

theorem sSup_ne_f_iff (s : Set ThreeVal) : sSup s ≠ .f ↔ ∃ x ∈ s, x ≠ .f := by
  classical
  change sSupTV s ≠ .f ↔ _
  unfold sSupTV
  constructor
  · intro h
    by_cases ht : ThreeVal.t ∈ s
    · exact ⟨.t, ht, by decide⟩
    · by_cases hb : ThreeVal.b ∈ s
      · exact ⟨.b, hb, by decide⟩
      · simp [ht, hb] at h
  · rintro ⟨x, hx, hne⟩
    cases x with
    | f => exact (hne rfl).elim
    | b =>
      by_cases ht : ThreeVal.t ∈ s <;> simp [ht, hx]
    | t => simp [hx]

theorem sInf_eq_t_iff (s : Set ThreeVal) : sInf s = .t ↔ ∀ x ∈ s, x = .t := by
  classical
  change sInfTV s = .t ↔ _
  unfold sInfTV
  constructor
  · intro h x hx
    cases x with
    | f => simp [hx] at h
    | b =>
      by_cases hf : ThreeVal.f ∈ s <;> simp [hf, hx] at h
    | t => rfl
  · intro hall
    have hf : ThreeVal.f ∉ s := fun h => by cases hall .f h
    have hb : ThreeVal.b ∉ s := fun h => by cases hall .b h
    simp [hf, hb]

theorem sInf_ne_f_iff (s : Set ThreeVal) : sInf s ≠ .f ↔ ∀ x ∈ s, x ≠ .f := by
  classical
  change sInfTV s ≠ .f ↔ _
  unfold sInfTV
  constructor
  · intro h x hx hxf
    subst hxf
    simp [hx] at h
  · intro hall
    have hf : ThreeVal.f ∉ s := fun h => hall .f h rfl
    by_cases hb : ThreeVal.b ∈ s <;> simp [hf, hb]

theorem b_le_iff_ne_f (x : ThreeVal) : (ThreeVal.b : ThreeVal) ≤ x ↔ x ≠ .f := by
  cases x <;> decide

theorem kNot_sSup (s : Set ThreeVal) : kNot (sSup s) = sInf (kNot '' s) := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro y ⟨x, hx, rfl⟩
    exact kNot_antitone (le_sSup hx)
  · rw [← kNot_kNot (sInf (kNot '' s)), kNot_le_iff]
    refine sSup_le fun x hx => ?_
    rw [← kNot_kNot x, kNot_le_iff]
    exact sInf_le ⟨x, hx, rfl⟩

theorem kNot_sInf (s : Set ThreeVal) : kNot (sInf s) = sSup (kNot '' s) := by
  have h := congrArg kNot (kNot_sSup (kNot '' s))
  rw [kNot_kNot, Set.image_image] at h
  have himg : (fun x => kNot (kNot x)) '' s = s := by
    ext x
    simp [kNot_kNot]
  rw [himg] at h
  exact h.symm

theorem kNot_iSup {ι : Sort*} (f : ι → ThreeVal) :
    kNot (⨆ i, f i) = ⨅ i, kNot (f i) := by
  change kNot (sSup (Set.range f)) = sInf (Set.range (kNot ∘ f))
  rw [kNot_sSup, ← Set.range_comp]

theorem kNot_iInf {ι : Sort*} (f : ι → ThreeVal) :
    kNot (⨅ i, f i) = ⨆ i, kNot (f i) := by
  change kNot (sInf (Set.range f)) = sSup (Set.range (kNot ∘ f))
  rw [kNot_sInf, ← Set.range_comp]

/-! ### Designated Validity, Crisp Modalities, and Connectives (`2502.00892v2` & `2512.21137v2`, Figs. 1–2) -/

/-- Priest LP designated validity (`⊨ tv`, Def. 2.2.1 in both `2502.00892v2`
and `2512.21137v2`): `tv` is valid iff `tv ≠ f` (equivalently `tv ∈ {t, b}`). -/
def Valid (x : ThreeVal) : Prop := x ≠ .f

instance instDecidableValid (x : ThreeVal) : Decidable (Valid x) :=
  inferInstanceAs (Decidable (x ≠ .f))

/-- Crisp/correct truth values (`3correct = {t, f}`, `2502.00892v2` Def. 2.2.1). -/
def Correct (x : ThreeVal) : Prop := x = .t ∨ x = .f

instance instDecidableCorrect (x : ThreeVal) : Decidable (Correct x) :=
  inferInstanceAs (Decidable (x = .t ∨ x = .f))

theorem valid_iff_eq_t_or_b (x : ThreeVal) : Valid x ↔ x = .t ∨ x = .b := by
  cases x <;> simp [Valid]

theorem valid_iff_b_le (x : ThreeVal) : Valid x ↔ (ThreeVal.b : ThreeVal) ≤ x :=
  (b_le_iff_ne_f x).symm

theorem valid_t : Valid .t := by decide
theorem valid_b : Valid .b := by decide
theorem not_valid_f : ¬ Valid .f := by decide

theorem valid_mono {x y : ThreeVal} (h : x ≤ y) (hx : Valid x) : Valid y :=
  (valid_iff_b_le y).mpr (le_trans ((valid_iff_b_le x).mp hx) h)

/-- Crisp "exactly true" modality `T`: `t ↦ t`, `b ↦ f`, `f ↦ f`. -/
def T : ThreeVal → ThreeVal
  | .t => .t
  | .b => .f
  | .f => .f

/-- Crisp "valid / not false" modality `TB`: `t ↦ t`, `b ↦ t`, `f ↦ f`. -/
def TB : ThreeVal → ThreeVal
  | .t => .t
  | .b => .t
  | .f => .f

/-- Crisp "exactly false" modality `F x := T (¬ x)`: `f ↦ t`, else `f`. -/
def F (x : ThreeVal) : ThreeVal := T (kNot x)

/-- Crisp "correct / bivalent" modality `TF x := T x ∨ F x`: `t, f ↦ t`, `b ↦ f`. -/
def TF (x : ThreeVal) : ThreeVal := kOr (T x) (F x)

/-- Crisp "broken / both" modality `B x := ¬ TF x`: `b ↦ t`, else `f`. -/
def B (x : ThreeVal) : ThreeVal := kNot (TF x)

/-- Crisp "untrue" modality `FB x := F x ∨ B x`: `t ↦ f`, else `t`. -/
def FB (x : ThreeVal) : ThreeVal := kOr (F x) (B x)

/-- Weak (material) implication `x → y := ¬ x ∨ y`. -/
def kImp (x y : ThreeVal) : ThreeVal := kOr (kNot x) y

/-- Strong implication `x ⇀ y := x → T y` (`2502.00892v2` Def. 2.3.1(2)). -/
def kStrongImp (x y : ThreeVal) : ThreeVal := kImp x (T y)

/-- Exclusive disjunction `x ⊕ y := (x ∧ ¬ y) ∨ (¬ x ∧ y)` (`2512.21137v2` Fig. 2). -/
def kXor (x y : ThreeVal) : ThreeVal := kOr (kAnd x (kNot y)) (kAnd (kNot x) y)

/-- Literal equivalence `x ≡ y := (T x ∧ T y) ∨ (B x ∧ B y) ∨ (F x ∧ F y)`
(`2502.00892v2` Def. 2.3.6). -/
def kEquiv (x y : ThreeVal) : ThreeVal :=
  kOr (kOr (kAnd (T x) (T y)) (kAnd (B x) (B y))) (kAnd (F x) (F y))

/-- Validity implication `x ⇒ y := (TB x) → y` (`2502.00892v2` Remark 2.3.4(1)). -/
def kValidImp (x y : ThreeVal) : ThreeVal := kImp (TB x) y

/-- Internalized lattice-order implication `x ≤ y := (x ⇀ y) ∧ (x ⇒ y)`
(`2502.00892v2` Remark 2.3.4(2)). -/
def kLeImp (x y : ThreeVal) : ThreeVal := kAnd (kStrongImp x y) (kValidImp x y)

/-- Exact verification of every unary truth table in Fig. 1 of `2502.00892v2`
and `2512.21137v2`. -/
theorem unary_truth_tables :
    (kNot .t = .f ∧ kNot .b = .b ∧ kNot .f = .t) ∧
    (T .t = .t ∧ T .b = .f ∧ T .f = .f) ∧
    (F .t = .f ∧ F .b = .f ∧ F .f = .t) ∧
    (B .t = .f ∧ B .b = .t ∧ B .f = .f) ∧
    (TB .t = .t ∧ TB .b = .t ∧ TB .f = .f) ∧
    (TF .t = .t ∧ TF .b = .f ∧ TF .f = .t) ∧
    (FB .t = .f ∧ FB .b = .t ∧ FB .f = .t) := by
  decide

/-- Exact verification of every 3×3 binary truth table in Fig. 1 & Fig. 2 of
`2502.00892v2` and `2512.21137v2`. -/
theorem binary_truth_tables :
    (kAnd .t .t = .t ∧ kAnd .t .b = .b ∧ kAnd .t .f = .f ∧
     kAnd .b .t = .b ∧ kAnd .b .b = .b ∧ kAnd .b .f = .f ∧
     kAnd .f .t = .f ∧ kAnd .f .b = .f ∧ kAnd .f .f = .f) ∧
    (kOr .t .t = .t ∧ kOr .t .b = .t ∧ kOr .t .f = .t ∧
     kOr .b .t = .t ∧ kOr .b .b = .b ∧ kOr .b .f = .b ∧
     kOr .f .t = .t ∧ kOr .f .b = .b ∧ kOr .f .f = .f) ∧
    (kImp .t .t = .t ∧ kImp .t .b = .b ∧ kImp .t .f = .f ∧
     kImp .b .t = .t ∧ kImp .b .b = .b ∧ kImp .b .f = .b ∧
     kImp .f .t = .t ∧ kImp .f .b = .t ∧ kImp .f .f = .t) ∧
    (kStrongImp .t .t = .t ∧ kStrongImp .t .b = .f ∧ kStrongImp .t .f = .f ∧
     kStrongImp .b .t = .t ∧ kStrongImp .b .b = .b ∧ kStrongImp .b .f = .b ∧
     kStrongImp .f .t = .t ∧ kStrongImp .f .b = .t ∧ kStrongImp .f .f = .t) ∧
    (kXor .t .t = .f ∧ kXor .t .b = .b ∧ kXor .t .f = .t ∧
     kXor .b .t = .b ∧ kXor .b .b = .b ∧ kXor .b .f = .b ∧
     kXor .f .t = .t ∧ kXor .f .b = .b ∧ kXor .f .f = .f) ∧
    (kEquiv .t .t = .t ∧ kEquiv .t .b = .f ∧ kEquiv .t .f = .f ∧
     kEquiv .b .t = .f ∧ kEquiv .b .b = .t ∧ kEquiv .b .f = .f ∧
     kEquiv .f .t = .f ∧ kEquiv .f .b = .f ∧ kEquiv .f .f = .t) ∧
    (kValidImp .t .t = .t ∧ kValidImp .t .b = .b ∧ kValidImp .t .f = .f ∧
     kValidImp .b .t = .t ∧ kValidImp .b .b = .b ∧ kValidImp .b .f = .f ∧
     kValidImp .f .t = .t ∧ kValidImp .f .b = .t ∧ kValidImp .f .f = .t) ∧
    (kLeImp .t .t = .t ∧ kLeImp .t .b = .f ∧ kLeImp .t .f = .f ∧
     kLeImp .b .t = .t ∧ kLeImp .b .b = .b ∧ kLeImp .b .f = .f ∧
     kLeImp .f .t = .t ∧ kLeImp .f .b = .t ∧ kLeImp .f .f = .t) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Both `T` and `TB` are monotone in the truth lattice `f < b < t`. -/
theorem T_monotone : Monotone T := by
  intro x y h; cases x <;> cases y <;> first | decide | exact absurd h (by decide)

theorem TB_monotone : Monotone TB := by
  intro x y h; cases x <;> cases y <;> first | decide | exact absurd h (by decide)

/-- Galois connection `TB ⊣ T` on the truth lattice `f < b < t`. -/
theorem gc_TB_T : GaloisConnection TB T := by
  intro x y; cases x <;> cases y <;> decide

/-- Exact negation duality between `T` and `TB` (Lemma 2.3.3(2) of `2512.21137v2`). -/
theorem kNot_T (x : ThreeVal) : kNot (T x) = TB (kNot x) := by
  cases x <;> rfl

theorem kNot_TB (x : ThreeVal) : kNot (TB x) = T (kNot x) := by
  cases x <;> rfl

theorem TB_eq_kNot_F (x : ThreeVal) : TB x = kNot (F x) := by
  cases x <;> rfl

theorem B_eq_kAnd_kNot_T_kNot_F (x : ThreeVal) : B x = kAnd (kNot (T x)) (kNot (F x)) := by
  cases x <;> rfl

theorem B_eq_kAnd_TB_TB_kNot (x : ThreeVal) : B x = kAnd (TB x) (TB (kNot x)) := by
  cases x <;> rfl

theorem FB_eq_kNot_T (x : ThreeVal) : FB x = kNot (T x) := by
  cases x <;> rfl

theorem T_le_self (x : ThreeVal) : T x ≤ x := by cases x <;> decide
theorem self_le_TB (x : ThreeVal) : x ≤ TB x := by cases x <;> decide
theorem T_le_TB (x : ThreeVal) : T x ≤ TB x := by cases x <;> decide

@[simp] theorem T_T (x : ThreeVal) : T (T x) = T x := by cases x <;> rfl
@[simp] theorem TB_TB (x : ThreeVal) : TB (TB x) = TB x := by cases x <;> rfl
@[simp] theorem T_TB (x : ThreeVal) : T (TB x) = TB x := by cases x <;> rfl
@[simp] theorem TB_T (x : ThreeVal) : TB (T x) = T x := by cases x <;> rfl
@[simp] theorem T_B (x : ThreeVal) : T (B x) = B x := by cases x <;> rfl
@[simp] theorem TB_B (x : ThreeVal) : TB (B x) = B x := by cases x <;> rfl
@[simp] theorem TF_kNot (x : ThreeVal) : TF (kNot x) = TF x := by cases x <;> rfl

theorem inf_TF_eq_T (x : ThreeVal) : x ⊓ TF x = T x := by cases x <;> decide

theorem T_eq_t_iff (x : ThreeVal) : T x = .t ↔ x = .t := by cases x <;> decide
theorem T_ne_f_iff (x : ThreeVal) : T x ≠ .f ↔ x = .t := by cases x <;> decide
theorem TB_eq_t_iff (x : ThreeVal) : TB x = .t ↔ x ≠ .f := by cases x <;> decide
theorem TB_ne_f_iff (x : ThreeVal) : TB x ≠ .f ↔ x ≠ .f := by cases x <;> decide

theorem T_inf (x y : ThreeVal) : T (x ⊓ y) = T x ⊓ T y := by cases x <;> cases y <;> decide
theorem T_sup (x y : ThreeVal) : T (x ⊔ y) = T x ⊔ T y := by cases x <;> cases y <;> decide
theorem TB_inf (x y : ThreeVal) : TB (x ⊓ y) = TB x ⊓ TB y := by cases x <;> cases y <;> decide
theorem TB_sup (x y : ThreeVal) : TB (x ⊔ y) = TB x ⊔ TB y := by cases x <;> cases y <;> decide

/-- `T` and `TB` commute with arbitrary joins and meets (Remark 2.3.5 of
`2512.21137v2`). -/
theorem T_sSup (s : Set ThreeVal) : T (sSup s) = sSup (T '' s) := by
  classical
  cases h : sSup s with
  | t =>
    have ht : ThreeVal.t ∈ s := (sSup_eq_t_iff s).mp h
    exact ((sSup_eq_t_iff (T '' s)).mpr ⟨.t, ht, rfl⟩).symm
  | b =>
    have hnt : ThreeVal.t ∉ s := fun ht => by
      have hEq := (sSup_eq_t_iff s).mpr ht
      rw [h] at hEq; cases hEq
    symm
    by_contra hne
    rcases (sSup_ne_f_iff (T '' s)).mp hne with ⟨_, ⟨x, hx, rfl⟩, hTx⟩
    exact hnt (((T_ne_f_iff x).mp hTx) ▸ hx)
  | f =>
    have hnt : ThreeVal.t ∉ s := fun ht => by
      have hEq := (sSup_eq_t_iff s).mpr ht
      rw [h] at hEq; cases hEq
    symm
    by_contra hne
    rcases (sSup_ne_f_iff (T '' s)).mp hne with ⟨_, ⟨x, hx, rfl⟩, hTx⟩
    exact hnt (((T_ne_f_iff x).mp hTx) ▸ hx)

theorem T_sInf (s : Set ThreeVal) : T (sInf s) = sInf (T '' s) := by
  classical
  cases h : sInf s with
  | t =>
    have hall : ∀ x ∈ s, x = .t := (sInf_eq_t_iff s).mp h
    symm
    refine (sInf_eq_t_iff (T '' s)).mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    simp [hall x hx, T]
  | b =>
    have hnotall : ¬ ∀ x ∈ s, x = .t := fun hall => by
      have hEq := (sInf_eq_t_iff s).mpr hall
      rw [h] at hEq; cases hEq
    push Not at hnotall
    rcases hnotall with ⟨x, hx, hxt⟩
    have hTxf : T x = .f := by cases x with | t => exact (hxt rfl).elim | b => rfl | f => rfl
    symm
    by_contra hne
    exact (sInf_ne_f_iff (T '' s)).mp hne (T x) ⟨x, hx, rfl⟩ hTxf
  | f =>
    have hnotall : ¬ ∀ x ∈ s, x = .t := fun hall => by
      have hEq := (sInf_eq_t_iff s).mpr hall
      rw [h] at hEq; cases hEq
    push Not at hnotall
    rcases hnotall with ⟨x, hx, hxt⟩
    have hTxf : T x = .f := by cases x with | t => exact (hxt rfl).elim | b => rfl | f => rfl
    symm
    by_contra hne
    exact (sInf_ne_f_iff (T '' s)).mp hne (T x) ⟨x, hx, rfl⟩ hTxf

theorem TB_sSup (s : Set ThreeVal) : TB (sSup s) = sSup (TB '' s) := by
  have h := congrArg kNot (T_sInf (kNot '' s))
  rw [kNot_T, kNot_sInf, kNot_sInf] at h
  simp only [Set.image_image, kNot_kNot, kNot_T] at h
  have h1 : (fun x => x) '' s = s := Set.image_id s
  rw [h1] at h
  exact h

theorem TB_sInf (s : Set ThreeVal) : TB (sInf s) = sInf (TB '' s) := by
  have h := congrArg kNot (T_sSup (kNot '' s))
  rw [kNot_T, kNot_sSup, kNot_sSup] at h
  simp only [Set.image_image, kNot_kNot, kNot_T] at h
  have h1 : (fun x => x) '' s = s := Set.image_id s
  rw [h1] at h
  exact h

theorem T_iSup {ι : Sort*} (f : ι → ThreeVal) : T (⨆ i, f i) = ⨆ i, T (f i) := by
  change T (sSup (Set.range f)) = sSup (Set.range (T ∘ f))
  rw [T_sSup, ← Set.range_comp]

theorem T_iInf {ι : Sort*} (f : ι → ThreeVal) : T (⨅ i, f i) = ⨅ i, T (f i) := by
  change T (sInf (Set.range f)) = sInf (Set.range (T ∘ f))
  rw [T_sInf, ← Set.range_comp]

theorem TB_iSup {ι : Sort*} (f : ι → ThreeVal) : TB (⨆ i, f i) = ⨆ i, TB (f i) := by
  change TB (sSup (Set.range f)) = sSup (Set.range (TB ∘ f))
  rw [TB_sSup, ← Set.range_comp]

theorem TB_iInf {ι : Sort*} (f : ι → ThreeVal) : TB (⨅ i, f i) = ⨅ i, TB (f i) := by
  change TB (sInf (Set.range f)) = sInf (Set.range (TB ∘ f))
  rw [TB_sInf, ← Set.range_comp]

/-- Proposition 2.2.3 (`2512.21137v2`) and Lemmas 2.2.4–2.2.5 / Proposition 2.3.3
(`2502.00892v2`): validity laws, weak/strong modus ponens, excluded middle,
and paraconsistency. -/
theorem valid_kOr_iff (x y : ThreeVal) : Valid (kOr x y) ↔ Valid x ∨ Valid y := by
  cases x <;> cases y <;> decide

theorem valid_kAnd_iff (x y : ThreeVal) : Valid (kAnd x y) ↔ Valid x ∧ Valid y := by
  cases x <;> cases y <;> decide

/-- Weak modus ponens (`2502.00892v2` Prop. 2.3.3(1), `2512.21137v2` Prop. 2.2.3(4)):
`⊨ x → y` iff `x = t` implies `⊨ y`. -/
theorem valid_kImp_iff (x y : ThreeVal) : Valid (kImp x y) ↔ (x = .t → Valid y) := by
  cases x <;> cases y <;> decide

/-- Strong modus ponens (`2502.00892v2` Prop. 2.3.3(2), `2512.21137v2` Prop. 2.2.3(5)):
`⊨ x ⇀ y` iff `x = t` implies `y = t`. -/
theorem valid_kStrongImp_iff (x y : ThreeVal) : Valid (kStrongImp x y) ↔ (x = .t → y = .t) := by
  cases x <;> cases y <;> decide

theorem valid_kValidImp_iff (x y : ThreeVal) : Valid (kValidImp x y) ↔ (Valid x → Valid y) := by
  cases x <;> cases y <;> decide

theorem valid_kLeImp_iff (x y : ThreeVal) : Valid (kLeImp x y) ↔ x ≤ y := by
  cases x <;> cases y <;> decide

theorem kEquiv_eq_t_iff (x y : ThreeVal) : kEquiv x y = .t ↔ x = y := by
  cases x <;> cases y <;> decide

theorem valid_kEquiv_iff (x y : ThreeVal) : Valid (kEquiv x y) ↔ x = y := by
  cases x <;> cases y <;> decide

/-- Excluded middle for LP validity (`2502.00892v2` Lemma 2.2.5(1), `2512.21137v2`
Prop. 2.2.3(6)). -/
theorem valid_excluded_middle (x : ThreeVal) : Valid (kOr x (kNot x)) := by
  cases x <;> decide

/-- Paraconsistency characterization (`2512.21137v2` Prop. 2.2.3(7)):
`⊨ x ∧ ¬ x` iff `x = b` iff `⊨ B x`. -/
theorem valid_kAnd_kNot_iff (x : ThreeVal) : Valid (kAnd x (kNot x)) ↔ x = .b := by
  cases x <;> decide

theorem valid_B_iff (x : ThreeVal) : Valid (B x) ↔ x = .b := by
  cases x <;> decide

/-- `2512.21137v2` Prop. 2.2.3(8): `⊨ x` iff `TF x = T x`. -/
theorem valid_iff_TF_eq_T (x : ThreeVal) : Valid x ↔ TF x = T x := by
  cases x <;> decide

/-- `2502.00892v2` Lemma 2.2.7: characterizations of `3true`, `3false`, `3valid`,
and `3correct` via `T`, `F`, `TB`, `TF`. -/
theorem correct_and_valid_iff_eq_t (x : ThreeVal) : Correct x ∧ Valid x ↔ x = .t := by
  cases x <;> simp [Correct, Valid]

theorem valid_T_iff (x : ThreeVal) : Valid (T x) ↔ x = .t := by
  cases x <;> decide

theorem valid_F_iff (x : ThreeVal) : Valid (F x) ↔ x = .f := by
  cases x <;> decide

theorem valid_TB_iff (x : ThreeVal) : Valid (TB x) ↔ Valid x := by
  cases x <;> decide

theorem valid_TF_iff (x : ThreeVal) : Valid (TF x) ↔ Correct x := by
  cases x <;> simp [Valid, TF, T, F, kOr, kNot, Correct]

/-- `2502.00892v2` Lemma 2.2.8: equivalent characterizations of crispness `⊨ TF x`. -/
theorem valid_TF_equivalences (x : ThreeVal) :
    (Valid (TF x) ↔ TB x = T x) ∧
    (TB x = T x ↔ T x = x) ∧
    (T x = x ↔ FB x = F x) ∧
    (FB x = F x ↔ F x = kNot x) := by
  cases x <;> decide

/-- `2502.00892v2` Remark 2.3.5: currying laws for `→` and `⇀`, together with
the non-currying witness for `p ⇀ (q ⇀ r)` vs `(p ∧ q) ⇀ r`. -/
theorem imp_currying_laws (p q r : ThreeVal) :
    kImp p (kStrongImp q r) = kStrongImp (kAnd p q) r ∧
    kStrongImp p (kStrongImp q r) = kStrongImp p (kImp q r) ∧
    kStrongImp p (kStrongImp q r) = kStrongImp (kAnd p (TB q)) r ∧
    kImp p (kImp q r) = kImp (kAnd p q) r := by
  cases p <;> cases q <;> cases r <;> decide

theorem strongImp_not_self_currying :
    kStrongImp .t (kStrongImp .b .b) ≠ kStrongImp (kAnd .t .b) .b := by
  decide

/-! ### Knowledge Order (`b ⊑ f`, `b ⊑ t`) -/

/-- Knowledge (information) order on `ThreeVal`: `b` is least informative
(`b ⊑ f` and `b ⊑ t`), while `f` and `t` are incomparable. This is a flat
meet-semilattice with bottom `b` and no top element (`knowledge_order_no_join`). -/
def KnowledgeLe (x y : ThreeVal) : Prop :=
  x = .b ∨ x = y

theorem knowledgeLe_refl (x : ThreeVal) : KnowledgeLe x x :=
  Or.inr rfl

theorem knowledgeLe_trans {x y z : ThreeVal}
    (hxy : KnowledgeLe x y) (hyz : KnowledgeLe y z) : KnowledgeLe x z := by
  rcases hxy with rfl | rfl
  · exact Or.inl rfl
  · exact hyz

theorem knowledgeLe_antisymm {x y : ThreeVal}
    (hxy : KnowledgeLe x y) (hyx : KnowledgeLe y x) : x = y := by
  rcases hxy with rfl | rfl
  · rcases hyx with h | h <;> exact h.symm
  · rfl

theorem knowledgeLe_b_left (x : ThreeVal) : KnowledgeLe .b x :=
  Or.inl rfl

theorem not_knowledgeLe_f_t : ¬ KnowledgeLe .f .t := by
  rintro (h | h) <;> cases h

theorem not_knowledgeLe_t_f : ¬ KnowledgeLe .t .f := by
  rintro (h | h) <;> cases h

/-- `f` and `t` have no common upper bound in `KnowledgeLe`, so `(ThreeVal, KnowledgeLe)`
is a flat meet-semilattice with bottom `b`, not a lattice. -/
theorem knowledge_order_no_join :
    ¬ ∃ u : ThreeVal, KnowledgeLe .f u ∧ KnowledgeLe .t u := by
  rintro ⟨u, hf, ht⟩
  rcases hf with h | rfl
  · cases h
  · rcases ht with h | h <;> cases h

theorem knowledge_order_no_top :
    ¬ ∃ u : ThreeVal, ∀ x : ThreeVal, KnowledgeLe x u := by
  rintro ⟨u, hu⟩
  exact knowledge_order_no_join ⟨u, hu .f, hu .t⟩

/-- `T` is monotone in the truth order (`T_monotone`) but not in `KnowledgeLe`. -/
theorem T_not_knowledge_monotone :
    ¬ ∀ x y, KnowledgeLe x y → KnowledgeLe (T x) (T y) := by
  intro h
  have k := h .b .t (Or.inl rfl)
  simp [T, KnowledgeLe] at k

/-- `TB` is monotone in the truth order (`TB_monotone`) but not in `KnowledgeLe`. -/
theorem TB_not_knowledge_monotone :
    ¬ ∀ x y, KnowledgeLe x y → KnowledgeLe (TB x) (TB y) := by
  intro h
  have k := h .b .f (Or.inl rfl)
  simp [TB, KnowledgeLe] at k

theorem kAnd_knowledge_mono {x₁ x₂ y₁ y₂ : ThreeVal}
    (hx : KnowledgeLe x₁ x₂) (hy : KnowledgeLe y₁ y₂) :
    KnowledgeLe (kAnd x₁ y₁) (kAnd x₂ y₂) := by
  cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;>
    simp [KnowledgeLe, kAnd] at hx hy ⊢

theorem kOr_knowledge_mono {x₁ x₂ y₁ y₂ : ThreeVal}
    (hx : KnowledgeLe x₁ x₂) (hy : KnowledgeLe y₁ y₂) :
    KnowledgeLe (kOr x₁ y₁) (kOr x₂ y₂) := by
  cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;>
    simp [KnowledgeLe, kOr] at hx hy ⊢

theorem kNot_knowledge_mono {x y : ThreeVal} (h : KnowledgeLe x y) :
    KnowledgeLe (kNot x) (kNot y) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem iSup_knowledge_mono {ι : Sort*} {f g : ι → ThreeVal}
    (h : ∀ i, KnowledgeLe (f i) (g i)) :
    KnowledgeLe (⨆ i, f i) (⨆ i, g i) := by
  cases hsup : (⨆ i, f i) with
  | b => exact Or.inl rfl
  | t =>
    right
    symm
    change sSup (Set.range f) = .t at hsup
    change sSup (Set.range g) = .t
    rw [sSup_eq_t_iff] at hsup ⊢
    rcases hsup with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rcases h i with hb | heq
    · rw [hb] at hi; cases hi
    · exact heq.symm.trans hi
  | f =>
    right
    symm
    by_contra hne
    have hne' : sSup (Set.range g) ≠ .f := hne
    rw [sSup_ne_f_iff] at hne'
    rcases hne' with ⟨_, ⟨i, rfl⟩, hgi⟩
    have hfi : f i = .f := by
      have hle : f i ≤ .f := hsup ▸ le_iSup f i
      exact le_antisymm hle (f_le _)
    rcases h i with hb | heq
    · rw [hb] at hfi; cases hfi
    · exact hgi (heq.symm.trans hfi)

theorem iInf_knowledge_mono {ι : Sort*} {f g : ι → ThreeVal}
    (h : ∀ i, KnowledgeLe (f i) (g i)) :
    KnowledgeLe (⨅ i, f i) (⨅ i, g i) := by
  have h' : KnowledgeLe (⨆ i, kNot (f i)) (⨆ i, kNot (g i)) :=
    iSup_knowledge_mono fun i => kNot_knowledge_mono (h i)
  have h'' := kNot_knowledge_mono h'
  simpa [← kNot_iInf, kNot_kNot] using h''

/-! ### Exact Coherent Two-Threshold Encoding `(L_b, L_t)` and Galois Adjoints -/

/-- A coherent pair of propositional thresholds `(L_b, L_t)` satisfying `L_t → L_b`. -/
abbrev CoherentThreshold := { p : Prop × Prop // p.2 → p.1 }

/-- Lower threshold projection `π_b(v) := (v ≠ f)`. -/
def piB (v : ThreeVal) : Prop := v ≠ .f

/-- Upper threshold projection `π_t(v) := (v = t)`. -/
def piT (v : ThreeVal) : Prop := v = .t

/-- Left adjoint `ι_b` of `π_b`: maps `True ↦ b`, `False ↦ f`. -/
noncomputable def iotaB (P : Prop) : ThreeVal := by
  classical exact if P then .b else .f

/-- Right adjoint `ρ_b` of `π_b`: maps `True ↦ t`, `False ↦ f`. -/
noncomputable def rhoB (P : Prop) : ThreeVal := by
  classical exact if P then .t else .f

/-- Left adjoint `ι_t` of `π_t`: maps `True ↦ t`, `False ↦ f`. -/
noncomputable def iotaT (P : Prop) : ThreeVal := by
  classical exact if P then .t else .f

/-- Right adjoint `ρ_t` of `π_t`: maps `True ↦ t`, `False ↦ b`. -/
noncomputable def rhoT (P : Prop) : ThreeVal := by
  classical exact if P then .t else .b

theorem piB_monotone : Monotone piB := by
  intro x y hle hx
  cases x <;> cases y <;> simp [piB] at hx ⊢ <;> exact absurd hle (by decide)

theorem piT_monotone : Monotone piT := by
  intro x y hle hx
  cases x <;> cases y <;> simp [piT] at hx ⊢ <;> exact absurd hle (by decide)

/-- `ι_b ⊣ π_b` (left adjoint of lower threshold). -/
theorem gc_iotaB_piB : GaloisConnection iotaB piB := by
  classical
  intro P v
  unfold iotaB piB
  by_cases hP : P
  · simp [hP, b_le_iff_ne_f]
  · simp [hP, f_le]

/-- `π_b ⊣ ρ_b` (right adjoint of lower threshold). -/
theorem gc_piB_rhoB : GaloisConnection piB rhoB := by
  classical
  intro v P
  unfold piB rhoB
  by_cases hP : P
  · simp [hP, le_t]
  · cases v <;> simp [hP] <;> decide

/-- `ι_t ⊣ π_t` (left adjoint of upper threshold). -/
theorem gc_iotaT_piT : GaloisConnection iotaT piT := by
  classical
  intro P v
  unfold iotaT piT
  by_cases hP : P
  · cases v <;> simp [hP] <;> decide
  · simp [hP, f_le]

/-- `π_t ⊣ ρ_t` (right adjoint of upper threshold). -/
theorem gc_piT_rhoT : GaloisConnection piT rhoT := by
  classical
  intro v P
  unfold piT rhoT
  by_cases hP : P
  · simp [hP, le_t]
  · cases v <;> simp [hP] <;> decide

/-- Encode a three-valued verdict into `(v ≠ f, v = t)`. -/
def encode (v : ThreeVal) : CoherentThreshold :=
  ⟨(v ≠ .f, v = .t), fun ht hf => by rw [ht] at hf; cases hf⟩

/-- Decode a coherent two-threshold pair back into `ThreeVal`. -/
noncomputable def decode (p : CoherentThreshold) : ThreeVal := by
  classical
  exact if p.1.2 then .t else if p.1.1 then .b else .f

theorem decode_encode (v : ThreeVal) : decode (encode v) = v := by
  classical
  cases v <;> simp [decode, encode]

theorem encode_decode (p : CoherentThreshold) : encode (decode p) = p := by
  classical
  rcases p with ⟨⟨Lb, Lt⟩, hcoh⟩
  apply Subtype.ext
  apply Prod.ext
  · change (decode ⟨(Lb, Lt), hcoh⟩ ≠ .f) = Lb
    apply propext
    unfold decode
    by_cases ht : Lt
    · have hlb : Lb := hcoh ht
      simp [ht, hlb]
    · by_cases hb : Lb <;> simp [ht, hb]
  · change (decode ⟨(Lb, Lt), hcoh⟩ = .t) = Lt
    apply propext
    unfold decode
    by_cases ht : Lt
    · simp [ht]
    · by_cases hb : Lb <;> simp [ht, hb]

/-- Exact bijection between `ThreeVal` and coherent two-threshold pairs. -/
noncomputable def equivCoherentThreshold : ThreeVal ≃ CoherentThreshold where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := encode_decode

theorem kAnd_ne_f_iff (x y : ThreeVal) : kAnd x y ≠ .f ↔ x ≠ .f ∧ y ≠ .f := by
  cases x <;> cases y <;> decide

theorem kAnd_eq_t_iff (x y : ThreeVal) : kAnd x y = .t ↔ x = .t ∧ y = .t := by
  cases x <;> cases y <;> decide

theorem kOr_ne_f_iff (x y : ThreeVal) : kOr x y ≠ .f ↔ x ≠ .f ∨ y ≠ .f := by
  cases x <;> cases y <;> decide

theorem kOr_eq_t_iff (x y : ThreeVal) : kOr x y = .t ↔ x = .t ∨ y = .t := by
  cases x <;> cases y <;> decide

/-- Under negation, the two thresholds swap and negate:
`kNot x ≠ f ↔ ¬ (x = t)` and `kNot x = t ↔ ¬ (x ≠ f)`. -/
theorem kNot_ne_f_iff (x : ThreeVal) : kNot x ≠ .f ↔ ¬ (x = .t) := by
  cases x <;> decide

theorem kNot_eq_t_iff (x : ThreeVal) : kNot x = .t ↔ ¬ (x ≠ .f) := by
  cases x <;> decide

/-- Embed a classical proposition as a crisp `{f, t}` value. -/
noncomputable def ofProp (P : Prop) : ThreeVal := by
  classical
  exact if P then .t else .f

@[simp] theorem ofProp_eq_t_iff (P : Prop) : ofProp P = .t ↔ P := by
  classical
  unfold ofProp
  by_cases h : P <;> simp [h]

@[simp] theorem ofProp_ne_f_iff (P : Prop) : ofProp P ≠ .f ↔ P := by
  classical
  unfold ofProp
  by_cases h : P <;> simp [h]

end ThreeVal

/-! ## Global (`all`, `some`), Coalition (`E`), Contraquorum (`D`), and Local Interior/Closure Modalities -/

section Modalities

variable {V : Type u}

/-- Global "everywhere" modality (`2` in `2512.21137v2` Fig. 4): infimum over all
participants. -/
noncomputable def all (φ : V → ThreeVal) : ThreeVal :=
  ⨅ p, φ p

/-- Global "somewhere" modality (`3` in `2512.21137v2` Fig. 4): supremum over
all participants. -/
noncomputable def some (φ : V → ThreeVal) : ThreeVal :=
  ⨆ p, φ p

/-- Coalition modality `E` (`□·` in `2512.21137v2` Fig. 4): supremum over
quorums of the infimum over members. -/
noncomputable def E (T : ArbitrarySemitopology V) (φ : V → ThreeVal) : ThreeVal :=
  ⨆ Q : { Q : Set V // T.Quorum Q }, ⨅ p : Q.1, φ p.1

/-- Contraquorum modality `D` (`♢·` in `2512.21137v2` Fig. 4): infimum over
quorums of the supremum over members. -/
noncomputable def D (T : ArbitrarySemitopology V) (φ : V → ThreeVal) : ThreeVal :=
  ⨅ Q : { Q : Set V // T.Quorum Q }, ⨆ p : Q.1, φ p.1

/-- Local semitopological interior modality: some actionable neighborhood of `p`
unanimously supports `φ`. -/
noncomputable def localBox (T : ArbitrarySemitopology V) (φ : V → ThreeVal) (p : V) : ThreeVal :=
  ⨆ U : { U : Set V // T.Neighborhood p U }, ⨅ q : U.1, φ q.1

/-- Local semitopological closure modality: every actionable neighborhood of `p`
contains a witness for `φ`. -/
noncomputable def localDia (T : ArbitrarySemitopology V) (φ : V → ThreeVal) (p : V) : ThreeVal :=
  ⨅ U : { U : Set V // T.Neighborhood p U }, ⨆ q : U.1, φ q.1

theorem all_eq_t_iff (φ : V → ThreeVal) :
    all φ = .t ↔ ∀ p, φ p = .t := by
  change sInf (Set.range φ) = .t ↔ _
  rw [ThreeVal.sInf_eq_t_iff]
  constructor
  · intro h p; exact h (φ p) ⟨p, rfl⟩
  · rintro h _ ⟨p, rfl⟩; exact h p

theorem all_ne_f_iff (φ : V → ThreeVal) :
    all φ ≠ .f ↔ ∀ p, φ p ≠ .f := by
  change sInf (Set.range φ) ≠ .f ↔ _
  rw [ThreeVal.sInf_ne_f_iff]
  constructor
  · intro h p; exact h (φ p) ⟨p, rfl⟩
  · rintro h _ ⟨p, rfl⟩; exact h p

theorem some_eq_t_iff (φ : V → ThreeVal) :
    some φ = .t ↔ ∃ p, φ p = .t := by
  change sSup (Set.range φ) = .t ↔ _
  rw [ThreeVal.sSup_eq_t_iff]
  rfl

theorem some_ne_f_iff (φ : V → ThreeVal) :
    some φ ≠ .f ↔ ∃ p, φ p ≠ .f := by
  change sSup (Set.range φ) ≠ .f ↔ _
  rw [ThreeVal.sSup_ne_f_iff]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, hp⟩; exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩; exact ⟨φ p, ⟨p, rfl⟩, hp⟩

/-- Exact De Morgan dualities for `all` and `some` (`2512.21137v2` Fig. 5). -/
theorem kNot_all (φ : V → ThreeVal) :
    ThreeVal.kNot (all φ) = some (ThreeVal.kNot ∘ φ) := by
  unfold all some
  rw [ThreeVal.kNot_iInf]
  rfl

theorem kNot_some (φ : V → ThreeVal) :
    ThreeVal.kNot (some φ) = all (ThreeVal.kNot ∘ φ) := by
  unfold all some
  rw [ThreeVal.kNot_iSup]
  rfl

theorem all_mono : Monotone (all (V := V)) :=
  fun _ _ h => iInf_mono fun p => h p

theorem some_mono : Monotone (some (V := V)) :=
  fun _ _ h => iSup_mono fun p => h p

theorem all_knowledge_mono {φ ψ : V → ThreeVal}
    (h : ∀ p, ThreeVal.KnowledgeLe (φ p) (ψ p)) :
    ThreeVal.KnowledgeLe (all φ) (all ψ) :=
  ThreeVal.iInf_knowledge_mono h

theorem some_knowledge_mono {φ ψ : V → ThreeVal}
    (h : ∀ p, ThreeVal.KnowledgeLe (φ p) (ψ p)) :
    ThreeVal.KnowledgeLe (some φ) (some ψ) :=
  ThreeVal.iSup_knowledge_mono h

theorem E_eq_t_iff (T : ArbitrarySemitopology V) (φ : V → ThreeVal) :
    E T φ = .t ↔ ∃ Q, T.Quorum Q ∧ ∀ p ∈ Q, φ p = .t := by
  change sSup (Set.range fun Q : { Q : Set V // T.Quorum Q } =>
      sInf (Set.range fun p : Q.1 => φ p.1)) = .t ↔ _
  rw [ThreeVal.sSup_eq_t_iff]
  constructor
  · rintro ⟨⟨Q, hQ⟩, hinf⟩
    dsimp only at hinf
    rw [ThreeVal.sInf_eq_t_iff] at hinf
    exact ⟨Q, hQ, fun p hp => hinf (φ p) ⟨⟨p, hp⟩, rfl⟩⟩
  · rintro ⟨Q, hQ, hall⟩
    refine ⟨⟨Q, hQ⟩, ?_⟩
    dsimp only
    rw [ThreeVal.sInf_eq_t_iff]
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    exact hall p hp

theorem E_ne_f_iff (T : ArbitrarySemitopology V) (φ : V → ThreeVal) :
    E T φ ≠ .f ↔ ∃ Q, T.Quorum Q ∧ ∀ p ∈ Q, φ p ≠ .f := by
  change sSup (Set.range fun Q : { Q : Set V // T.Quorum Q } =>
      sInf (Set.range fun p : Q.1 => φ p.1)) ≠ .f ↔ _
  rw [ThreeVal.sSup_ne_f_iff]
  constructor
  · rintro ⟨_, ⟨⟨Q, hQ⟩, rfl⟩, hinf⟩
    rw [ThreeVal.sInf_ne_f_iff] at hinf
    exact ⟨Q, hQ, fun p hp => hinf (φ p) ⟨⟨p, hp⟩, rfl⟩⟩
  · rintro ⟨Q, hQ, hall⟩
    refine ⟨_, ⟨⟨Q, hQ⟩, rfl⟩, ?_⟩
    rw [ThreeVal.sInf_ne_f_iff]
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    exact hall p hp

theorem E_ge_b_iff (T : ArbitrarySemitopology V) (φ : V → ThreeVal) :
    (ThreeVal.b : ThreeVal) ≤ E T φ ↔ ∃ Q, T.Quorum Q ∧ ∀ p ∈ Q, (ThreeVal.b : ThreeVal) ≤ φ p := by
  simpa [ThreeVal.b_le_iff_ne_f] using E_ne_f_iff T φ

theorem D_eq_t_iff (T : ArbitrarySemitopology V) (φ : V → ThreeVal) :
    D T φ = .t ↔ ∀ Q, T.Quorum Q → ∃ p ∈ Q, φ p = .t := by
  change sInf (Set.range fun Q : { Q : Set V // T.Quorum Q } =>
      sSup (Set.range fun p : Q.1 => φ p.1)) = .t ↔ _
  rw [ThreeVal.sInf_eq_t_iff]
  constructor
  · intro hall Q hQ
    have hsup := hall _ ⟨⟨Q, hQ⟩, rfl⟩
    rw [ThreeVal.sSup_eq_t_iff] at hsup
    rcases hsup with ⟨⟨p, hp⟩, hpEq⟩
    exact ⟨p, hp, hpEq⟩
  · rintro hall _ ⟨⟨Q, hQ⟩, rfl⟩
    rw [ThreeVal.sSup_eq_t_iff]
    rcases hall Q hQ with ⟨p, hp, hpEq⟩
    exact ⟨⟨p, hp⟩, hpEq⟩

theorem D_eq_t_iff_contraquorum (T : ArbitrarySemitopology V) (φ : V → ThreeVal) :
    D T φ = .t ↔ T.IsContraquorum { p | φ p = .t } := by
  rw [D_eq_t_iff]
  constructor
  · intro h Q hQ
    rcases h Q hQ with ⟨p, hpQ, hpEq⟩
    exact ⟨p, hpEq, hpQ⟩
  · intro h Q hQ
    rcases h Q hQ with ⟨p, hpEq, hpQ⟩
    exact ⟨p, hpQ, hpEq⟩

theorem D_ne_f_iff (T : ArbitrarySemitopology V) (φ : V → ThreeVal) :
    D T φ ≠ .f ↔ ∀ Q, T.Quorum Q → ∃ p ∈ Q, φ p ≠ .f := by
  change sInf (Set.range fun Q : { Q : Set V // T.Quorum Q } =>
      sSup (Set.range fun p : Q.1 => φ p.1)) ≠ .f ↔ _
  rw [ThreeVal.sInf_ne_f_iff]
  constructor
  · intro hall Q hQ
    have hsup := hall _ ⟨⟨Q, hQ⟩, rfl⟩
    rw [ThreeVal.sSup_ne_f_iff] at hsup
    rcases hsup with ⟨_, ⟨⟨p, hp⟩, rfl⟩, hpNe⟩
    exact ⟨p, hp, hpNe⟩
  · rintro hall _ ⟨⟨Q, hQ⟩, rfl⟩
    rw [ThreeVal.sSup_ne_f_iff]
    rcases hall Q hQ with ⟨p, hp, hpNe⟩
    exact ⟨φ p, ⟨⟨p, hp⟩, rfl⟩, hpNe⟩

theorem D_ge_b_iff (T : ArbitrarySemitopology V) (φ : V → ThreeVal) :
    (ThreeVal.b : ThreeVal) ≤ D T φ ↔ ∀ Q, T.Quorum Q → ∃ p ∈ Q, (ThreeVal.b : ThreeVal) ≤ φ p := by
  simpa [ThreeVal.b_le_iff_ne_f] using D_ne_f_iff T φ

theorem D_ne_f_iff_contraquorum (T : ArbitrarySemitopology V) (φ : V → ThreeVal) :
    D T φ ≠ .f ↔ T.IsContraquorum { p | φ p ≠ .f } := by
  rw [D_ne_f_iff]
  constructor
  · intro h Q hQ
    rcases h Q hQ with ⟨p, hpQ, hpNe⟩
    exact ⟨p, hpNe, hpQ⟩
  · intro h Q hQ
    rcases h Q hQ with ⟨p, hpNe, hpQ⟩
    exact ⟨p, hpQ, hpNe⟩

theorem localBox_eq_t_iff (T : ArbitrarySemitopology V) (φ : V → ThreeVal) (p : V) :
    localBox T φ p = .t ↔ ∃ U, T.Neighborhood p U ∧ ∀ q ∈ U, φ q = .t := by
  change sSup (Set.range fun U : { U : Set V // T.Neighborhood p U } =>
      sInf (Set.range fun q : U.1 => φ q.1)) = .t ↔ _
  rw [ThreeVal.sSup_eq_t_iff]
  constructor
  · rintro ⟨⟨U, hU⟩, hinf⟩
    dsimp only at hinf
    rw [ThreeVal.sInf_eq_t_iff] at hinf
    exact ⟨U, hU, fun q hq => hinf (φ q) ⟨⟨q, hq⟩, rfl⟩⟩
  · rintro ⟨U, hU, hall⟩
    refine ⟨⟨U, hU⟩, ?_⟩
    dsimp only
    rw [ThreeVal.sInf_eq_t_iff]
    rintro _ ⟨⟨q, hq⟩, rfl⟩
    exact hall q hq

theorem localBox_ne_f_iff (T : ArbitrarySemitopology V) (φ : V → ThreeVal) (p : V) :
    localBox T φ p ≠ .f ↔ ∃ U, T.Neighborhood p U ∧ ∀ q ∈ U, φ q ≠ .f := by
  change sSup (Set.range fun U : { U : Set V // T.Neighborhood p U } =>
      sInf (Set.range fun q : U.1 => φ q.1)) ≠ .f ↔ _
  rw [ThreeVal.sSup_ne_f_iff]
  constructor
  · rintro ⟨_, ⟨⟨U, hU⟩, rfl⟩, hinf⟩
    rw [ThreeVal.sInf_ne_f_iff] at hinf
    exact ⟨U, hU, fun q hq => hinf (φ q) ⟨⟨q, hq⟩, rfl⟩⟩
  · rintro ⟨U, hU, hall⟩
    refine ⟨_, ⟨⟨U, hU⟩, rfl⟩, ?_⟩
    rw [ThreeVal.sInf_ne_f_iff]
    rintro _ ⟨⟨q, hq⟩, rfl⟩
    exact hall q hq

theorem localDia_eq_t_iff (T : ArbitrarySemitopology V) (φ : V → ThreeVal) (p : V) :
    localDia T φ p = .t ↔ ∀ U, T.Neighborhood p U → ∃ q ∈ U, φ q = .t := by
  change sInf (Set.range fun U : { U : Set V // T.Neighborhood p U } =>
      sSup (Set.range fun q : U.1 => φ q.1)) = .t ↔ _
  rw [ThreeVal.sInf_eq_t_iff]
  constructor
  · intro hall U hU
    have hsup := hall _ ⟨⟨U, hU⟩, rfl⟩
    rw [ThreeVal.sSup_eq_t_iff] at hsup
    rcases hsup with ⟨⟨q, hq⟩, hqEq⟩
    exact ⟨q, hq, hqEq⟩
  · rintro hall _ ⟨⟨U, hU⟩, rfl⟩
    rw [ThreeVal.sSup_eq_t_iff]
    rcases hall U hU with ⟨q, hq, hqEq⟩
    exact ⟨⟨q, hq⟩, hqEq⟩

theorem localDia_ne_f_iff (T : ArbitrarySemitopology V) (φ : V → ThreeVal) (p : V) :
    localDia T φ p ≠ .f ↔ ∀ U, T.Neighborhood p U → ∃ q ∈ U, φ q ≠ .f := by
  change sInf (Set.range fun U : { U : Set V // T.Neighborhood p U } =>
      sSup (Set.range fun q : U.1 => φ q.1)) ≠ .f ↔ _
  rw [ThreeVal.sInf_ne_f_iff]
  constructor
  · intro hall U hU
    have hsup := hall _ ⟨⟨U, hU⟩, rfl⟩
    rw [ThreeVal.sSup_ne_f_iff] at hsup
    rcases hsup with ⟨_, ⟨⟨q, hq⟩, rfl⟩, hqNe⟩
    exact ⟨q, hq, hqNe⟩
  · rintro hall _ ⟨⟨U, hU⟩, rfl⟩
    rw [ThreeVal.sSup_ne_f_iff]
    rcases hall U hU with ⟨q, hq, hqNe⟩
    exact ⟨φ q, ⟨⟨q, hq⟩, rfl⟩, hqNe⟩

theorem localBox_eq_t_iff_mem_interiorSet (T : ArbitrarySemitopology V) (φ : V → ThreeVal) (p : V) :
    localBox T φ p = .t ↔ p ∈ T.interiorSet { q | φ q = .t } := by
  rw [localBox_eq_t_iff, T.mem_interiorSet_iff]
  rfl

theorem localBox_ne_f_iff_mem_interiorSet (T : ArbitrarySemitopology V) (φ : V → ThreeVal) (p : V) :
    localBox T φ p ≠ .f ↔ p ∈ T.interiorSet { q | φ q ≠ .f } := by
  rw [localBox_ne_f_iff, T.mem_interiorSet_iff]
  rfl

/-- Deflationary interior law: `localBox T φ ≤ φ`. -/
theorem localBox_le (T : ArbitrarySemitopology V) (φ : V → ThreeVal) :
    localBox T φ ≤ φ := by
  intro p
  unfold localBox
  refine iSup_le fun U => ?_
  exact iInf_le (fun q : U.1 => φ q.1) ⟨p, U.2.1⟩

/-- Local interior is bounded by global coalition modality `E`. -/
theorem localBox_le_E (T : ArbitrarySemitopology V) (φ : V → ThreeVal) (p : V) :
    localBox T φ p ≤ E T φ := by
  unfold localBox E
  refine iSup_le fun U => ?_
  exact le_iSup (fun Q : { Q : Set V // T.Quorum Q } => ⨅ q : Q.1, φ q.1)
    ⟨U.1, T.neighborhood_quorum U.2⟩

/-- Semitopological interior idempotence: `localBox T (localBox T φ) = localBox T φ`,
witnessed via `interiorSet_actionable` (arbitrary `sUnion` closure). -/
theorem localBox_idem (T : ArbitrarySemitopology V) (φ : V → ThreeVal) :
    localBox T (localBox T φ) = localBox T φ := by
  funext p
  rw [← ThreeVal.decode_encode (localBox T (localBox T φ) p),
      ← ThreeVal.decode_encode (localBox T φ p)]
  congr 1
  apply Subtype.ext
  apply Prod.ext
  · change (localBox T (localBox T φ) p ≠ .f) = (localBox T φ p ≠ .f)
    apply propext
    rw [localBox_ne_f_iff_mem_interiorSet, localBox_ne_f_iff_mem_interiorSet]
    have hSet : { q | localBox T φ q ≠ .f } = T.interiorSet { q | φ q ≠ .f } := by
      ext q; exact localBox_ne_f_iff_mem_interiorSet T φ q
    rw [hSet, T.interiorSet_idem]
  · change (localBox T (localBox T φ) p = .t) = (localBox T φ p = .t)
    apply propext
    rw [localBox_eq_t_iff_mem_interiorSet, localBox_eq_t_iff_mem_interiorSet]
    have hSet : { q | localBox T φ q = .t } = T.interiorSet { q | φ q = .t } := by
      ext q; exact localBox_eq_t_iff_mem_interiorSet T φ q
    rw [hSet, T.interiorSet_idem]

/-- Exact De Morgan duality between coalition modality `E` and contraquorum modality `D`. -/
theorem kNot_E (T : ArbitrarySemitopology V) (φ : V → ThreeVal) :
    ThreeVal.kNot (E T φ) = D T (ThreeVal.kNot ∘ φ) := by
  unfold E D
  rw [ThreeVal.kNot_iSup]
  congr 1
  funext Q
  rw [ThreeVal.kNot_iInf]
  rfl

theorem kNot_D (T : ArbitrarySemitopology V) (φ : V → ThreeVal) :
    ThreeVal.kNot (D T φ) = E T (ThreeVal.kNot ∘ φ) := by
  unfold E D
  rw [ThreeVal.kNot_iInf]
  congr 1
  funext Q
  rw [ThreeVal.kNot_iSup]
  rfl

theorem kNot_localBox (T : ArbitrarySemitopology V) (φ : V → ThreeVal) (p : V) :
    ThreeVal.kNot (localBox T φ p) = localDia T (ThreeVal.kNot ∘ φ) p := by
  unfold localBox localDia
  rw [ThreeVal.kNot_iSup]
  congr 1
  funext U
  rw [ThreeVal.kNot_iInf]
  rfl

theorem kNot_localDia (T : ArbitrarySemitopology V) (φ : V → ThreeVal) (p : V) :
    ThreeVal.kNot (localDia T φ p) = localBox T (ThreeVal.kNot ∘ φ) p := by
  unfold localBox localDia
  rw [ThreeVal.kNot_iInf]
  congr 1
  funext U
  rw [ThreeVal.kNot_iSup]
  rfl

/-- Exact modal frame correspondence for twining: `T` is intertwined if and only
if `E T φ ≤ D T φ` for every three-valued valuation `φ`. -/
theorem E_le_D_iff_intertwined (T : ArbitrarySemitopology V) :
    T.Intertwined ↔ ∀ φ : V → ThreeVal, E T φ ≤ D T φ := by
  constructor
  · intro hI φ
    unfold E D
    refine iSup_le fun Q₁ => le_iInf fun Q₂ => ?_
    rcases hI Q₁.1 Q₂.1 Q₁.2 Q₂.2 with ⟨v, hv₁, hv₂⟩
    exact le_trans (iInf_le (fun p : Q₁.1 => φ p.1) ⟨v, hv₁⟩)
      (le_iSup (fun p : Q₂.1 => φ p.1) ⟨v, hv₂⟩)
  · intro hLE Q₁ Q₂ hQ₁ hQ₂
    let φ : V → ThreeVal := fun p => ThreeVal.ofProp (p ∈ Q₁)
    have hE : E T φ = .t := (E_eq_t_iff T φ).mpr ⟨Q₁, hQ₁, fun p hp => by simp [φ, hp]⟩
    have hD : D T φ = .t := le_antisymm (ThreeVal.le_t _) (hE ▸ hLE φ)
    rcases (D_eq_t_iff T φ).mp hD Q₂ hQ₂ with ⟨v, hv₂, hvEq⟩
    have hv₁ : v ∈ Q₁ := by simpa [φ] using hvEq
    exact ⟨v, hv₁, hv₂⟩

/-- In an intertwined semitopology, coalition agreement implies contraquorum witness. -/
theorem E_le_D_of_intertwined {T : ArbitrarySemitopology V} (hI : T.Intertwined)
    (φ : V → ThreeVal) : E T φ ≤ D T φ :=
  (E_le_D_iff_intertwined T).mp hI φ

/-- Truth-order monotonicity of `E`, `D`, `localBox`, and `localDia`. -/
theorem E_mono (T : ArbitrarySemitopology V) : Monotone (E T) := by
  intro φ ψ h
  unfold E
  exact iSup_mono fun Q => iInf_mono fun p => h p.1

theorem D_mono (T : ArbitrarySemitopology V) : Monotone (D T) := by
  intro φ ψ h
  unfold D
  exact iInf_mono fun Q => iSup_mono fun p => h p.1

theorem localBox_mono (T : ArbitrarySemitopology V) : Monotone (localBox T) := by
  intro φ ψ h p
  unfold localBox
  exact iSup_mono fun U => iInf_mono fun q => h q.1

theorem localDia_mono (T : ArbitrarySemitopology V) : Monotone (localDia T) := by
  intro φ ψ h p
  unfold localDia
  exact iInf_mono fun U => iSup_mono fun q => h q.1

/-- Knowledge-order monotonicity of `E`, `D`, `localBox`, and `localDia`. -/
theorem E_knowledge_mono (T : ArbitrarySemitopology V) {φ ψ : V → ThreeVal}
    (h : ∀ p, ThreeVal.KnowledgeLe (φ p) (ψ p)) :
    ThreeVal.KnowledgeLe (E T φ) (E T ψ) :=
  ThreeVal.iSup_knowledge_mono fun _ => ThreeVal.iInf_knowledge_mono fun p => h p.1

theorem D_knowledge_mono (T : ArbitrarySemitopology V) {φ ψ : V → ThreeVal}
    (h : ∀ p, ThreeVal.KnowledgeLe (φ p) (ψ p)) :
    ThreeVal.KnowledgeLe (D T φ) (D T ψ) :=
  ThreeVal.iInf_knowledge_mono fun _ => ThreeVal.iSup_knowledge_mono fun p => h p.1

theorem localBox_knowledge_mono (T : ArbitrarySemitopology V) {φ ψ : V → ThreeVal}
    (h : ∀ p, ThreeVal.KnowledgeLe (φ p) (ψ p)) (p : V) :
    ThreeVal.KnowledgeLe (localBox T φ p) (localBox T ψ p) :=
  ThreeVal.iSup_knowledge_mono fun _ => ThreeVal.iInf_knowledge_mono fun q => h q.1

theorem localDia_knowledge_mono (T : ArbitrarySemitopology V) {φ ψ : V → ThreeVal}
    (h : ∀ p, ThreeVal.KnowledgeLe (φ p) (ψ p)) (p : V) :
    ThreeVal.KnowledgeLe (localDia T φ p) (localDia T ψ p) :=
  ThreeVal.iInf_knowledge_mono fun _ => ThreeVal.iSup_knowledge_mono fun q => h q.1

/-! ### Commutation of `T` and `TB` with Modalities (`2512.21137v2` Remark 2.3.5) -/

theorem T_all (φ : V → ThreeVal) : ThreeVal.T (all φ) = all (ThreeVal.T ∘ φ) := by
  unfold all; rw [ThreeVal.T_iInf]; rfl

theorem T_some (φ : V → ThreeVal) : ThreeVal.T (some φ) = some (ThreeVal.T ∘ φ) := by
  unfold some; rw [ThreeVal.T_iSup]; rfl

theorem T_E (T : ArbitrarySemitopology V) (φ : V → ThreeVal) :
    ThreeVal.T (E T φ) = E T (ThreeVal.T ∘ φ) := by
  unfold E
  rw [ThreeVal.T_iSup]
  congr 1; funext Q; rw [ThreeVal.T_iInf]; rfl

theorem T_D (T : ArbitrarySemitopology V) (φ : V → ThreeVal) :
    ThreeVal.T (D T φ) = D T (ThreeVal.T ∘ φ) := by
  unfold D
  rw [ThreeVal.T_iInf]
  congr 1; funext Q; rw [ThreeVal.T_iSup]; rfl

theorem T_localBox (T : ArbitrarySemitopology V) (φ : V → ThreeVal) (p : V) :
    ThreeVal.T (localBox T φ p) = localBox T (ThreeVal.T ∘ φ) p := by
  unfold localBox
  rw [ThreeVal.T_iSup]
  congr 1; funext U; rw [ThreeVal.T_iInf]; rfl

theorem T_localDia (T : ArbitrarySemitopology V) (φ : V → ThreeVal) (p : V) :
    ThreeVal.T (localDia T φ p) = localDia T (ThreeVal.T ∘ φ) p := by
  unfold localDia
  rw [ThreeVal.T_iInf]
  congr 1; funext U; rw [ThreeVal.T_iSup]; rfl

theorem TB_all (φ : V → ThreeVal) : ThreeVal.TB (all φ) = all (ThreeVal.TB ∘ φ) := by
  unfold all; rw [ThreeVal.TB_iInf]; rfl

theorem TB_some (φ : V → ThreeVal) : ThreeVal.TB (some φ) = some (ThreeVal.TB ∘ φ) := by
  unfold some; rw [ThreeVal.TB_iSup]; rfl

theorem TB_E (T : ArbitrarySemitopology V) (φ : V → ThreeVal) :
    ThreeVal.TB (E T φ) = E T (ThreeVal.TB ∘ φ) := by
  unfold E
  rw [ThreeVal.TB_iSup]
  congr 1; funext Q; rw [ThreeVal.TB_iInf]; rfl

theorem TB_D (T : ArbitrarySemitopology V) (φ : V → ThreeVal) :
    ThreeVal.TB (D T φ) = D T (ThreeVal.TB ∘ φ) := by
  unfold D
  rw [ThreeVal.TB_iInf]
  congr 1; funext Q; rw [ThreeVal.TB_iSup]; rfl

theorem TB_localBox (T : ArbitrarySemitopology V) (φ : V → ThreeVal) (p : V) :
    ThreeVal.TB (localBox T φ p) = localBox T (ThreeVal.TB ∘ φ) p := by
  unfold localBox
  rw [ThreeVal.TB_iSup]
  congr 1; funext U; rw [ThreeVal.TB_iInf]; rfl

theorem TB_localDia (T : ArbitrarySemitopology V) (φ : V → ThreeVal) (p : V) :
    ThreeVal.TB (localDia T φ p) = localDia T (ThreeVal.TB ∘ φ) p := by
  unfold localDia
  rw [ThreeVal.TB_iInf]
  congr 1; funext U; rw [ThreeVal.TB_iSup]; rfl

/-! ### Modal Lemmas 2.3.6–2.3.7 and 3-Twined Characterization (Theorem 2.4.5, Remark 2.4.8) -/

/-- `2512.21137v2` Lemma 2.3.6: `all f ⊓ E f' ≤ E (f ⊓ f')`. -/
theorem all_inf_E_le_E_inf (T : ArbitrarySemitopology V) (f f' : V → ThreeVal) :
    all f ⊓ E T f' ≤ E T (fun p => f p ⊓ f' p) := by
  cases h : all f ⊓ E T f' with
  | f => exact ThreeVal.f_le _
  | b =>
    have hne : all f ⊓ E T f' ≠ .f := by rw [h]; decide
    rw [← ThreeVal.kAnd_eq_inf, ThreeVal.kAnd_ne_f_iff] at hne
    have hall : ∀ p, f p ≠ .f := (all_ne_f_iff f).mp hne.1
    rcases (E_ne_f_iff T f').mp hne.2 with ⟨Q, hQ, hQ'⟩
    refine (ThreeVal.b_le_iff_ne_f _).mpr ((E_ne_f_iff T _).mpr ⟨Q, hQ, fun p hp => ?_⟩)
    rw [← ThreeVal.kAnd_eq_inf, ThreeVal.kAnd_ne_f_iff]
    exact ⟨hall p, hQ' p hp⟩
  | t =>
    have ht : all f ⊓ E T f' = .t := h
    rw [← ThreeVal.kAnd_eq_inf, ThreeVal.kAnd_eq_t_iff] at ht
    have hall : ∀ p, f p = .t := (all_eq_t_iff f).mp ht.1
    rcases (E_eq_t_iff T f').mp ht.2 with ⟨Q, hQ, hQ'⟩
    have hEt : E T (fun p => f p ⊓ f' p) = .t :=
      (E_eq_t_iff T _).mpr ⟨Q, hQ, fun p hp => by simp [hall p, hQ' p hp]⟩
    rw [hEt]

/-- `2512.21137v2` Lemma 2.3.6(1): validity corollary. -/
theorem valid_E_inf_of_valid_all_and_E (T : ArbitrarySemitopology V) {f f' : V → ThreeVal}
    (hf : ThreeVal.Valid (all f)) (hf' : ThreeVal.Valid (E T f')) :
    ThreeVal.Valid (E T (fun p => f p ⊓ f' p)) :=
  ThreeVal.valid_mono (all_inf_E_le_E_inf T f f')
    (by rw [← ThreeVal.kAnd_eq_inf, ThreeVal.valid_kAnd_iff]; exact ⟨hf, hf'⟩)

/-- `2512.21137v2` Lemma 2.3.6(2): `⊨ all f` and `⊨ E (TF ∘ f)` imply `⊨ T (E f)`. -/
theorem valid_T_E_of_valid_all_and_E_TF (T : ArbitrarySemitopology V) {f : V → ThreeVal}
    (hf : ThreeVal.Valid (all f)) (hTF : ThreeVal.Valid (E T (ThreeVal.TF ∘ f))) :
    ThreeVal.Valid (ThreeVal.T (E T f)) := by
  have h := valid_E_inf_of_valid_all_and_E T hf hTF
  have hEq : (fun p => f p ⊓ (ThreeVal.TF ∘ f) p) = ThreeVal.T ∘ f := by
    funext p
    exact ThreeVal.inf_TF_eq_T (f p)
  rwa [hEq, ← T_E] at h

/-- `2512.21137v2` Lemma 2.3.7: `E f ⊓ D f' ≤ some (f ⊓ f')`. -/
theorem E_inf_D_le_some_inf (T : ArbitrarySemitopology V) (f f' : V → ThreeVal) :
    E T f ⊓ D T f' ≤ some (fun p => f p ⊓ f' p) := by
  cases h : E T f ⊓ D T f' with
  | f => exact ThreeVal.f_le _
  | b =>
    have hne : E T f ⊓ D T f' ≠ .f := by rw [h]; decide
    rw [← ThreeVal.kAnd_eq_inf, ThreeVal.kAnd_ne_f_iff] at hne
    rcases (E_ne_f_iff T f).mp hne.1 with ⟨Q, hQ, hQf⟩
    rcases (D_ne_f_iff T f').mp hne.2 Q hQ with ⟨p, hpQ, hpf'⟩
    refine (ThreeVal.b_le_iff_ne_f _).mpr ((some_ne_f_iff _).mpr ⟨p, ?_⟩)
    rw [← ThreeVal.kAnd_eq_inf, ThreeVal.kAnd_ne_f_iff]
    exact ⟨hQf p hpQ, hpf'⟩
  | t =>
    have ht : E T f ⊓ D T f' = .t := h
    rw [← ThreeVal.kAnd_eq_inf, ThreeVal.kAnd_eq_t_iff] at ht
    rcases (E_eq_t_iff T f).mp ht.1 with ⟨Q, hQ, hQf⟩
    rcases (D_eq_t_iff T f').mp ht.2 Q hQ with ⟨p, hpQ, hpf'⟩
    have hst : some (fun p => f p ⊓ f' p) = .t :=
      (some_eq_t_iff _).mpr ⟨p, by simp [hQf p hpQ, hpf']⟩
    rw [hst]

/-- `2512.21137v2` Lemma 2.3.7(1): validity corollary. -/
theorem valid_some_inf_of_valid_E_and_D (T : ArbitrarySemitopology V) {f f' : V → ThreeVal}
    (hf : ThreeVal.Valid (E T f)) (hf' : ThreeVal.Valid (D T f')) :
    ThreeVal.Valid (some (fun p => f p ⊓ f' p)) :=
  ThreeVal.valid_mono (E_inf_D_le_some_inf T f f')
    (by rw [← ThreeVal.kAnd_eq_inf, ThreeVal.valid_kAnd_iff]; exact ⟨hf, hf'⟩)

/-- `2512.21137v2` Lemma 2.3.7(2) (and Remark 2.3.8(2)): on any nonempty carrier,
`⊨ D f'` implies `⊨ some f'`. -/
theorem valid_some_of_valid_D [Nonempty V] (T : ArbitrarySemitopology V) {f' : V → ThreeVal}
    (hf' : ThreeVal.Valid (D T f')) : ThreeVal.Valid (some f') := by
  have hEtop : ThreeVal.Valid (E T (fun _ => .t)) := by
    have hEq : E T (fun _ => .t) = .t :=
      (E_eq_t_iff T _).mpr ⟨Set.univ, ⟨Set.univ_nonempty, T.actionable_univ⟩, fun _ _ => rfl⟩
    rw [hEq]; exact ThreeVal.valid_t
  have h := valid_some_inf_of_valid_E_and_D T hEtop hf'
  have hEq : (fun p => (ThreeVal.t : ThreeVal) ⊓ f' p) = f' := by
    funext p; exact top_inf_eq (f' p)
  rwa [hEq] at h

/-- `2512.21137v2` Lemma 2.3.7(3): `⊨ E (TF ∘ f')` and `⊨ D f'` imply `⊨ T (some f')`. -/
theorem valid_T_some_of_valid_E_TF_and_D (T : ArbitrarySemitopology V) {f' : V → ThreeVal}
    (hTF : ThreeVal.Valid (E T (ThreeVal.TF ∘ f'))) (hf' : ThreeVal.Valid (D T f')) :
    ThreeVal.Valid (ThreeVal.T (some f')) := by
  have h := valid_some_inf_of_valid_E_and_D T hTF hf'
  have hEq : (fun p => (ThreeVal.TF ∘ f') p ⊓ f' p) = ThreeVal.T ∘ f' := by
    funext p
    rw [inf_comm]
    exact ThreeVal.inf_TF_eq_T (f' p)
  rwa [hEq, ← T_some] at h

/-- Exact modal frame correspondence for 3-twining (`2512.21137v2` Theorem 2.4.5
and Remark 2.4.8): `T` is 3-twined if and only if `E T f ⊓ E T g ≤ D T (f ⊓ g)`
for all valuations `f, g : V → ThreeVal`. -/
theorem is3Twined_iff_E_inf_E_le_D (T : ArbitrarySemitopology V) :
    T.Is3Twined ↔ ∀ f g : V → ThreeVal, E T f ⊓ E T g ≤ D T (fun p => f p ⊓ g p) := by
  constructor
  · intro h3 f g
    cases h : E T f ⊓ E T g with
    | f => exact ThreeVal.f_le _
    | b =>
      have hne : E T f ⊓ E T g ≠ .f := by rw [h]; decide
      rw [← ThreeVal.kAnd_eq_inf, ThreeVal.kAnd_ne_f_iff] at hne
      rcases (E_ne_f_iff T f).mp hne.1 with ⟨Q₁, hQ₁, h₁⟩
      rcases (E_ne_f_iff T g).mp hne.2 with ⟨Q₂, hQ₂, h₂⟩
      refine (ThreeVal.b_le_iff_ne_f _).mpr ((D_ne_f_iff T _).mpr fun Q₃ hQ₃ => ?_)
      rcases h3 Q₁ Q₂ Q₃ hQ₁ hQ₂ hQ₃ with ⟨p, ⟨hp₁, hp₂⟩, hp₃⟩
      refine ⟨p, hp₃, ?_⟩
      rw [← ThreeVal.kAnd_eq_inf, ThreeVal.kAnd_ne_f_iff]
      exact ⟨h₁ p hp₁, h₂ p hp₂⟩
    | t =>
      have ht : E T f ⊓ E T g = .t := h
      rw [← ThreeVal.kAnd_eq_inf, ThreeVal.kAnd_eq_t_iff] at ht
      rcases (E_eq_t_iff T f).mp ht.1 with ⟨Q₁, hQ₁, h₁⟩
      rcases (E_eq_t_iff T g).mp ht.2 with ⟨Q₂, hQ₂, h₂⟩
      have hDt : D T (fun p => f p ⊓ g p) = .t :=
        (D_eq_t_iff T _).mpr fun Q₃ hQ₃ => by
          rcases h3 Q₁ Q₂ Q₃ hQ₁ hQ₂ hQ₃ with ⟨p, ⟨hp₁, hp₂⟩, hp₃⟩
          exact ⟨p, hp₃, by simp [h₁ p hp₁, h₂ p hp₂]⟩
      rw [hDt]
  · intro hModal Q₁ Q₂ Q₃ hQ₁ hQ₂ hQ₃
    let f : V → ThreeVal := fun p => ThreeVal.ofProp (p ∈ Q₁)
    let g : V → ThreeVal := fun p => ThreeVal.ofProp (p ∈ Q₂)
    have hEf : E T f = .t := (E_eq_t_iff T f).mpr ⟨Q₁, hQ₁, fun p hp => by simp [f, hp]⟩
    have hEg : E T g = .t := (E_eq_t_iff T g).mpr ⟨Q₂, hQ₂, fun p hp => by simp [g, hp]⟩
    have hD : D T (fun p => f p ⊓ g p) = .t := by
      have hle := hModal f g
      rw [hEf, hEg, inf_idem] at hle
      exact le_antisymm (ThreeVal.le_t _) hle
    rcases (D_eq_t_iff T _).mp hD Q₃ hQ₃ with ⟨p, hp₃, hfg⟩
    rw [← ThreeVal.kAnd_eq_inf, ThreeVal.kAnd_eq_t_iff] at hfg
    exact ⟨p, ⟨by simpa [f] using hfg.1, by simpa [g] using hfg.2⟩, hp₃⟩

/-- `2512.21137v2` Theorem 2.4.5 (validity corollary). -/
theorem valid_D_inf_of_is3Twined {T : ArbitrarySemitopology V} (h3 : T.Is3Twined)
    {f g : V → ThreeVal} (hf : ThreeVal.Valid (E T f)) (hg : ThreeVal.Valid (E T g)) :
    ThreeVal.Valid (D T (fun p => f p ⊓ g p)) :=
  ThreeVal.valid_mono ((is3Twined_iff_E_inf_E_le_D T).mp h3 f g)
    (by rw [← ThreeVal.kAnd_eq_inf, ThreeVal.valid_kAnd_iff]; exact ⟨hf, hg⟩)

/-- `2512.21137v2` Corollary 2.4.6: dual form of 3-twining,
`E T (f ⊔ g) ≤ D T f ⊔ D T g`. -/
theorem E_sup_le_D_sup_D_of_is3Twined {T : ArbitrarySemitopology V} (h3 : T.Is3Twined)
    (f g : V → ThreeVal) :
    E T (fun p => f p ⊔ g p) ≤ D T f ⊔ D T g := by
  have h := (is3Twined_iff_E_inf_E_le_D T).mp h3 (ThreeVal.kNot ∘ f) (ThreeVal.kNot ∘ g)
  have hnot := ThreeVal.kNot_antitone h
  rw [← ThreeVal.kAnd_eq_inf, ThreeVal.kNot_kAnd, kNot_E, kNot_E, kNot_D] at hnot
  have hL : (ThreeVal.kNot ∘ fun p => (ThreeVal.kNot ∘ f) p ⊓ (ThreeVal.kNot ∘ g) p) =
      fun p => f p ⊔ g p := by
    funext p
    change ThreeVal.kNot (ThreeVal.kNot (f p) ⊓ ThreeVal.kNot (g p)) = f p ⊔ g p
    rw [← ThreeVal.kAnd_eq_inf, ThreeVal.kNot_kAnd, ThreeVal.kNot_kNot, ThreeVal.kNot_kNot,
      ThreeVal.kOr_eq_sup]
  have hR₁ : (ThreeVal.kNot ∘ (ThreeVal.kNot ∘ f)) = f := by
    funext p; exact ThreeVal.kNot_kNot (f p)
  have hR₂ : (ThreeVal.kNot ∘ (ThreeVal.kNot ∘ g)) = g := by
    funext p; exact ThreeVal.kNot_kNot (g p)
  rw [hL, hR₁, hR₂, ThreeVal.kOr_eq_sup] at hnot
  exact hnot

theorem valid_D_sup_D_of_is3Twined {T : ArbitrarySemitopology V} (h3 : T.Is3Twined)
    {f g : V → ThreeVal} (h : ThreeVal.Valid (E T (fun p => f p ⊔ g p))) :
    ThreeVal.Valid (D T f ⊔ D T g) :=
  ThreeVal.valid_mono (E_sup_le_D_sup_D_of_is3Twined h3 f g) h

end Modalities

/-! ## General Adjoint Fixpoint Transfer and Three-Valued Fixpoint Logic (`3μQL`) -/

section Fixpoints

/-- General Galois-adjoint transfer for least fixpoints: if `π ⊣ ρ` and
`π (F x) = G (π x)` for all `x`, then `π (lfp F) = lfp G`. -/
theorem lfp_transfer_of_rightAdjoint {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    {π : α → β} {ρ : β → α} (gc : GaloisConnection π ρ)
    (F : α →o α) (G : β →o β) (hComm : ∀ x, π (F x) = G (π x)) :
    π (OrderHom.lfp F) = OrderHom.lfp G := by
  apply le_antisymm
  · rw [gc]
    apply OrderHom.lfp_le
    rw [← gc, hComm]
    exact le_trans (G.monotone (gc.l_u_le _)) (OrderHom.map_lfp G).le
  · apply OrderHom.lfp_le
    rw [← hComm, OrderHom.map_lfp]

/-- General Galois-adjoint transfer for greatest fixpoints: if `ι ⊣ π` and
`π (F x) = G (π x)` for all `x`, then `π (gfp F) = gfp G`. -/
theorem gfp_transfer_of_leftAdjoint {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    {ι : β → α} {π : α → β} (gc : GaloisConnection ι π)
    (F : α →o α) (G : β →o β) (hComm : ∀ x, π (F x) = G (π x)) :
    π (OrderHom.gfp F) = OrderHom.gfp G := by
  apply le_antisymm
  · apply OrderHom.le_gfp
    rw [← hComm, OrderHom.map_gfp]
  · rw [← gc]
    apply OrderHom.le_gfp
    rw [gc, hComm]
    exact le_trans (OrderHom.map_gfp G).ge (G.monotone (gc.le_u_l _))

variable {V : Type u}

/-- Pointwise strong Kleene negation on `V → ThreeVal`. -/
def kNotVec (φ : V → ThreeVal) : V → ThreeVal :=
  fun p => ThreeVal.kNot (φ p)

@[simp] theorem kNotVec_kNotVec (φ : V → ThreeVal) : kNotVec (kNotVec φ) = φ := by
  funext p
  exact ThreeVal.kNot_kNot (φ p)

theorem kNotVec_antitone {φ ψ : V → ThreeVal} (h : φ ≤ ψ) : kNotVec ψ ≤ kNotVec φ :=
  fun p => ThreeVal.kNot_antitone (h p)

theorem kNotVec_le_iff {φ ψ : V → ThreeVal} : kNotVec φ ≤ kNotVec ψ ↔ ψ ≤ φ := by
  constructor
  · intro h p
    exact (ThreeVal.kNot_le_iff).mp (h p)
  · intro h p
    exact ThreeVal.kNot_antitone (h p)

/-- Negation-dual monotone operator `dualOp F φ = ¬ F (¬ φ)`. -/
def dualOp (F : (V → ThreeVal) →o (V → ThreeVal)) : (V → ThreeVal) →o (V → ThreeVal) where
  toFun φ := kNotVec (F (kNotVec φ))
  monotone' _ _ h := kNotVec_antitone (F.monotone (kNotVec_antitone h))

/-- Unfolding law for least fixpoints (`μ`). -/
theorem lfp_unfold (F : (V → ThreeVal) →o (V → ThreeVal)) :
    F (OrderHom.lfp F) = OrderHom.lfp F :=
  OrderHom.map_lfp F

/-- Unfolding law for greatest fixpoints (`ν`). -/
theorem gfp_unfold (F : (V → ThreeVal) →o (V → ThreeVal)) :
    F (OrderHom.gfp F) = OrderHom.gfp F :=
  OrderHom.map_gfp F

/-- Knaster-Tarski induction principle for `μ`. -/
theorem lfp_induction (F : (V → ThreeVal) →o (V → ThreeVal)) {ψ : V → ThreeVal}
    (h : F ψ ≤ ψ) : OrderHom.lfp F ≤ ψ :=
  OrderHom.lfp_le F h

/-- Knaster-Tarski coinduction principle for `ν`. -/
theorem gfp_coinduction (F : (V → ThreeVal) →o (V → ThreeVal)) {ψ : V → ThreeVal}
    (h : ψ ≤ F ψ) : ψ ≤ OrderHom.gfp F :=
  OrderHom.le_gfp F h

/-- Exact negation duality between least and greatest fixpoints:
`¬ (μ F) = ν (dualOp F)`. -/
theorem kNotVec_lfp_eq_gfp_dual (F : (V → ThreeVal) →o (V → ThreeVal)) :
    kNotVec (OrderHom.lfp F) = OrderHom.gfp (dualOp F) := by
  apply le_antisymm
  · apply OrderHom.le_gfp
    change kNotVec (OrderHom.lfp F) ≤ kNotVec (F (kNotVec (kNotVec (OrderHom.lfp F))))
    rw [kNotVec_kNotVec, OrderHom.map_lfp]
  · rw [← kNotVec_kNotVec (OrderHom.gfp (dualOp F)), kNotVec_le_iff]
    apply OrderHom.lfp_le
    rw [← kNotVec_le_iff, kNotVec_kNotVec]
    exact (OrderHom.map_gfp (dualOp F)).ge

theorem kNotVec_gfp_eq_lfp_dual (F : (V → ThreeVal) →o (V → ThreeVal)) :
    kNotVec (OrderHom.gfp F) = OrderHom.lfp (dualOp F) := by
  have hdual : dualOp (dualOp F) = F := by
    ext φ p
    change ThreeVal.kNot (ThreeVal.kNot (F (kNotVec (kNotVec φ)) p)) = F φ p
    rw [kNotVec_kNotVec, ThreeVal.kNot_kNot]
  have h := congrArg kNotVec (kNotVec_lfp_eq_gfp_dual (dualOp F))
  rw [kNotVec_kNotVec, hdual] at h
  exact h.symm

/-- Knowledge-order monotonicity of least fixpoints (`OrderHom.lfp`):
if `F ⊑ G` in the pointwise knowledge order, then `lfp F ⊑ lfp G`. -/
theorem lfp_knowledge_mono {F G : (V → ThreeVal) →o (V → ThreeVal)}
    (hFG : ∀ φ ψ, (∀ p, ThreeVal.KnowledgeLe (φ p) (ψ p)) →
      ∀ p, ThreeVal.KnowledgeLe (F φ p) (G ψ p)) :
    ∀ p, ThreeVal.KnowledgeLe (OrderHom.lfp F p) (OrderHom.lfp G p) := by
  classical
  let xf := OrderHom.lfp F
  let xg := OrderHom.lfp G
  intro p
  cases hxf : xf p with
  | b => exact Or.inl hxf
  | f =>
    let U : V → ThreeVal := fun q => if xf q = .f then .f else .t
    have hxfU : ∀ q, ThreeVal.KnowledgeLe (xf q) (U q) := by
      intro q
      cases hq : xf q <;> simp [U, hq, ThreeVal.KnowledgeLe]
    have hGU_k : ∀ q, ThreeVal.KnowledgeLe (xf q) (G U q) := by
      intro q
      have hfix : F xf q = xf q := congrFun (OrderHom.map_lfp F) q
      rw [← hfix]
      exact hFG xf U hxfU q
    have hGU_le : G U ≤ U := by
      intro q
      by_cases hq : xf q = .f
      · simp only [U, hq, ↓reduceIte]
        rcases hGU_k q with hbad | heq
        · rw [hq] at hbad; cases hbad
        · rw [← heq, hq]
      · simp only [U, hq, ↓reduceIte]
        exact ThreeVal.le_t _
    have hxgU : xg ≤ U := OrderHom.lfp_le G hGU_le
    have hxg_p : xg p ≤ .f := by simpa [U, hxf] using hxgU p
    have hxg_eq : xg p = .f := le_antisymm hxg_p (ThreeVal.f_le _)
    exact Or.inr (hxf.trans hxg_eq.symm)
  | t =>
    let W : V → ThreeVal := fun q => if xg q = .t then .t else .b
    have hWxg : ∀ q, ThreeVal.KnowledgeLe (W q) (xg q) := by
      intro q
      by_cases hq : xg q = .t
      · simp [W, hq, ThreeVal.KnowledgeLe]
      · simp [W, hq, ThreeVal.KnowledgeLe]
    have hFW_k : ∀ q, ThreeVal.KnowledgeLe (F W q) (xg q) := by
      intro q
      have hfix : G xg q = xg q := congrFun (OrderHom.map_lfp G) q
      rw [← hfix]
      exact hFG W xg hWxg q
    have hFW_le : F W ≤ W := by
      intro q
      by_cases hq : xg q = .t
      · simp only [W, hq, ↓reduceIte]
        exact ThreeVal.le_t _
      · simp only [W, hq, ↓reduceIte]
        cases hFWq : F W q with
        | f => exact ThreeVal.f_lt_b.le
        | b => exact le_rfl
        | t =>
          rcases hFW_k q with hbad | heq
          · rw [hFWq] at hbad; cases hbad
          · exact (hq (heq.symm.trans hFWq)).elim
    have hxfW : xf ≤ W := OrderHom.lfp_le F hFW_le
    have hWp : (ThreeVal.t : ThreeVal) ≤ W p := by simpa [hxf] using hxfW p
    have hxg_eq : xg p = .t := by
      by_contra hne
      simp [W, hne] at hWp
      exact (not_le_of_gt ThreeVal.b_lt_t) hWp
    exact Or.inr (hxf.trans hxg_eq.symm)

/-- Knowledge-order monotonicity of greatest fixpoints (`OrderHom.gfp`),
obtained immediately from `lfp_knowledge_mono` by exact negation duality. -/
theorem gfp_knowledge_mono {F G : (V → ThreeVal) →o (V → ThreeVal)}
    (hFG : ∀ φ ψ, (∀ p, ThreeVal.KnowledgeLe (φ p) (ψ p)) →
      ∀ p, ThreeVal.KnowledgeLe (F φ p) (G ψ p)) :
    ∀ p, ThreeVal.KnowledgeLe (OrderHom.gfp F p) (OrderHom.gfp G p) := by
  have hdual : ∀ φ ψ, (∀ p, ThreeVal.KnowledgeLe (φ p) (ψ p)) →
      ∀ p, ThreeVal.KnowledgeLe (dualOp F φ p) (dualOp G ψ p) := by
    intro φ ψ hφψ p
    exact ThreeVal.kNot_knowledge_mono (hFG (kNotVec φ) (kNotVec ψ)
      (fun q => ThreeVal.kNot_knowledge_mono (hφψ q)) p)
  have hlfp := lfp_knowledge_mono hdual
  intro p
  have hnot := ThreeVal.kNot_knowledge_mono (hlfp p)
  have hF := congrFun (kNotVec_gfp_eq_lfp_dual F) p
  have hG := congrFun (kNotVec_gfp_eq_lfp_dual G) p
  rw [← hF, ← hG] at hnot
  simpa [kNotVec, ThreeVal.kNot_kNot] using hnot

/-- Positive-normal-form syntax for the pointwise spatial fragment of
three-valued semitopological coalition fixpoint logic (`3μQL`), including the
crisp modalities `isTrue` (`T`) and `isValid` (`TB`), global `boxAll`/`diaSome`
(`2`/`3`), quorum/contraquorum `existsQuorum`/`contraQuorum` (`E`/`D`), local
interior/closure `localBox`/`localDia`, and nested `μ`/`ν` fixpoints. -/
inductive Formula (Atom : Type u) (Var : Type v) : Type (max u v) where
  | const (v : ThreeVal) : Formula Atom Var
  | atom (a : Atom) : Formula Atom Var
  | negAtom (a : Atom) : Formula Atom Var
  | var (x : Var) : Formula Atom Var
  | and (φ ψ : Formula Atom Var) : Formula Atom Var
  | or (φ ψ : Formula Atom Var) : Formula Atom Var
  | isTrue (φ : Formula Atom Var) : Formula Atom Var
  | isValid (φ : Formula Atom Var) : Formula Atom Var
  | boxAll (φ : Formula Atom Var) : Formula Atom Var
  | diaSome (φ : Formula Atom Var) : Formula Atom Var
  | existsQuorum (φ : Formula Atom Var) : Formula Atom Var
  | contraQuorum (φ : Formula Atom Var) : Formula Atom Var
  | localBox (φ : Formula Atom Var) : Formula Atom Var
  | localDia (φ : Formula Atom Var) : Formula Atom Var
  | mu (x : Var) (body : Formula Atom Var) : Formula Atom Var
  | nu (x : Var) (body : Formula Atom Var) : Formula Atom Var

namespace Formula

variable {Atom : Type u} {Var : Type v}

/-- Syntactic De Morgan dual of a `3μQL` formula (negates constants and literals,
swaps `and`/`or`, `isTrue`/`isValid`, `boxAll`/`diaSome`, `E`/`D`,
`localBox`/`localDia`, and `μ`/`ν`). Note that `dual (.var x) = .var x` leaves
fixpoint variables unchanged; polarity flips under environment negation
(`eval_dual`), so pointwise correspondence with `ThreeVal.kNot` holds on
closed formulas (`eval_dual_of_closed`), not on open formulas with free
variables. -/
def dual : Formula Atom Var → Formula Atom Var
  | .const v => .const (ThreeVal.kNot v)
  | .atom a => .negAtom a
  | .negAtom a => .atom a
  | .var x => .var x
  | .and φ ψ => .or (dual φ) (dual ψ)
  | .or φ ψ => .and (dual φ) (dual ψ)
  | .isTrue φ => .isValid (dual φ)
  | .isValid φ => .isTrue (dual φ)
  | .boxAll φ => .diaSome (dual φ)
  | .diaSome φ => .boxAll (dual φ)
  | .existsQuorum φ => .contraQuorum (dual φ)
  | .contraQuorum φ => .existsQuorum (dual φ)
  | .localBox φ => .localDia (dual φ)
  | .localDia φ => .localBox (dual φ)
  | .mu x body => .nu x (dual body)
  | .nu x body => .mu x (dual body)

theorem dual_involutive (φ : Formula Atom Var) : dual (dual φ) = φ := by
  induction φ with
  | const v => simp [dual, ThreeVal.kNot_kNot]
  | atom a => rfl
  | negAtom a => rfl
  | var x => rfl
  | and φ ψ ih₁ ih₂ => simp [dual, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [dual, ih₁, ih₂]
  | isTrue φ ih => simp [dual, ih]
  | isValid φ ih => simp [dual, ih]
  | boxAll φ ih => simp [dual, ih]
  | diaSome φ ih => simp [dual, ih]
  | existsQuorum φ ih => simp [dual, ih]
  | contraQuorum φ ih => simp [dual, ih]
  | localBox φ ih => simp [dual, ih]
  | localDia φ ih => simp [dual, ih]
  | mu x body ih => simp [dual, ih]
  | nu x body ih => simp [dual, ih]

/-- Derived weak implication `φ → ψ := (dual φ) ∨ ψ` (semantic match with
`ThreeVal.kImp` holds whenever `φ` is closed; see `eval_imp`). -/
def imp (φ ψ : Formula Atom Var) : Formula Atom Var :=
  .or (dual φ) ψ

/-- Derived strong implication `φ ⇀ ψ := φ → T ψ` (semantic match with
`ThreeVal.kStrongImp` holds whenever `φ` is closed; see `eval_strongImp`). -/
def strongImp (φ ψ : Formula Atom Var) : Formula Atom Var :=
  imp φ (.isTrue ψ)

/-- Derived crisp-false modality `F φ := T (dual φ)`.
Warning: semantic correspondence with `ThreeVal.F` requires `φ.Closed`
(see `eval_isFalse`), because `Formula.dual (.var x) = .var x` only flips
polarity on closed formulas. -/
def isFalse (φ : Formula Atom Var) : Formula Atom Var :=
  .isTrue (dual φ)

/-- Derived crispness modality `TF φ := T φ ∨ F φ`.
Warning: semantic correspondence with `ThreeVal.TF` requires `φ.Closed`
(see `eval_isCrisp`), because `Formula.dual (.var x) = .var x` only flips
polarity on closed formulas. -/
def isCrisp (φ : Formula Atom Var) : Formula Atom Var :=
  .or (.isTrue φ) (isFalse φ)

/-- Derived broken/both modality `B φ := TB φ ∧ TB (dual φ)`.
Warning: semantic correspondence with `ThreeVal.B` requires `φ.Closed`
(see `eval_isBroken`), because `Formula.dual (.var x) = .var x` only flips
polarity on closed formulas. -/
def isBroken (φ : Formula Atom Var) : Formula Atom Var :=
  .and (.isValid φ) (.isValid (dual φ))

/-- Derived untrue modality `FB φ := TB (dual φ)`.
Warning: semantic correspondence with `ThreeVal.FB` requires `φ.Closed`
(see `eval_isNotTrue`), because `Formula.dual (.var x) = .var x` only flips
polarity on closed formulas. -/
def isNotTrue (φ : Formula Atom Var) : Formula Atom Var :=
  .isValid (dual φ)

/-- Derived exclusive disjunction `φ ⊕ ψ := (φ ∧ dual ψ) ∨ (dual φ ∧ ψ)`.
Warning: semantic correspondence with `ThreeVal.kXor` requires both `φ.Closed`
and `ψ.Closed` (see `eval_xor`), because `Formula.dual (.var x) = .var x`
only flips polarity on closed formulas. -/
def xor (φ ψ : Formula Atom Var) : Formula Atom Var :=
  .or (.and φ (dual ψ)) (.and (dual φ) ψ)

/-- Derived literal equivalence `φ ≡ ψ := (T φ ∧ T ψ) ∨ (B φ ∧ B ψ) ∨ (F φ ∧ F ψ)`.
Warning: semantic correspondence with `ThreeVal.kEquiv` requires both `φ.Closed`
and `ψ.Closed` (see `eval_equiv`), because `Formula.dual (.var x) = .var x`
only flips polarity on closed formulas. -/
def equiv (φ ψ : Formula Atom Var) : Formula Atom Var :=
  .or (.or (.and (.isTrue φ) (.isTrue ψ)) (.and (isBroken φ) (isBroken ψ)))
    (.and (isFalse φ) (isFalse ψ))

/-- `x` occurs free in `φ`. -/
def HasFreeVar (x : Var) : Formula Atom Var → Prop
  | .const _ | .atom _ | .negAtom _ => False
  | .var y => y = x
  | .and φ ψ | .or φ ψ => HasFreeVar x φ ∨ HasFreeVar x ψ
  | .isTrue φ | .isValid φ | .boxAll φ | .diaSome φ
  | .existsQuorum φ | .contraQuorum φ | .localBox φ | .localDia φ => HasFreeVar x φ
  | .mu y body | .nu y body => y ≠ x ∧ HasFreeVar x body

/-- A formula with no free fixpoint variables. -/
def Closed (φ : Formula Atom Var) : Prop :=
  ∀ x, ¬ HasFreeVar x φ

theorem hasFreeVar_dual (x : Var) (φ : Formula Atom Var) :
    HasFreeVar x (dual φ) ↔ HasFreeVar x φ := by
  induction φ with
  | const _ | atom _ | negAtom _ | var _ => rfl
  | and φ ψ ih₁ ih₂ => simp [dual, HasFreeVar, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [dual, HasFreeVar, ih₁, ih₂]
  | isTrue φ ih | isValid φ ih | boxAll φ ih | diaSome φ ih
  | existsQuorum φ ih | contraQuorum φ ih | localBox φ ih | localDia φ ih =>
    simpa [dual, HasFreeVar] using ih
  | mu y body ih | nu y body ih =>
    simp [dual, HasFreeVar, ih]

theorem closed_dual {φ : Formula Atom Var} (h : φ.Closed) : (dual φ).Closed :=
  fun x hx => h x ((hasFreeVar_dual x φ).mp hx)

/-- The crisp-modality-free fragment (no `isTrue` / `isValid`), on which
knowledge-order monotonicity and decoupled single-threshold translation hold. -/
def HasNoCrispModality : Formula Atom Var → Prop
  | .const _ | .atom _ | .negAtom _ | .var _ => True
  | .and φ ψ | .or φ ψ => HasNoCrispModality φ ∧ HasNoCrispModality ψ
  | .isTrue _ | .isValid _ => False
  | .boxAll φ | .diaSome φ | .existsQuorum φ | .contraQuorum φ
  | .localBox φ | .localDia φ => HasNoCrispModality φ
  | .mu _ body | .nu _ body => HasNoCrispModality body

theorem update_mono_gen [DecidableEq Var] {α : Type*} [Preorder α]
    {env : Var → α} {x : Var} {X Y : α} (hXY : X ≤ Y) :
    Function.update env x X ≤ Function.update env x Y := by
  intro y
  by_cases hy : y = x
  · subst hy; simp [hXY]
  · simp [Function.update, hy]

theorem update_mono [DecidableEq Var] {W : Type*} {β : Type*} [Preorder β]
    {env : Var → W → β} {x : Var} {X Y : W → β} (hXY : X ≤ Y) :
    Function.update env x X ≤ Function.update env x Y :=
  update_mono_gen hXY

/-- Denotational semantics of `3μQL` as an order homomorphism from variable
environments `(Var → W → ThreeVal)` to spatial truth valuations `(W → ThreeVal)`. -/
noncomputable def evalHom [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom → W → ThreeVal) :
    Formula Atom Var → ((Var → W → ThreeVal) →o (W → ThreeVal))
  | .const v => OrderHom.const _ (fun _ => v)
  | .atom a => OrderHom.const _ (val a)
  | .negAtom a => OrderHom.const _ (kNotVec (val a))
  | .var x =>
    { toFun := fun env => env x
      monotone' := fun _ _ h => h x }
  | .and φ ψ =>
    let f := evalHom T val φ
    let g := evalHom T val ψ
    { toFun := fun env p => ThreeVal.kAnd (f env p) (g env p)
      monotone' := fun _ _ h p => ThreeVal.kAnd_mono (f.monotone h p) (g.monotone h p) }
  | .or φ ψ =>
    let f := evalHom T val φ
    let g := evalHom T val ψ
    { toFun := fun env p => ThreeVal.kOr (f env p) (g env p)
      monotone' := fun _ _ h p => ThreeVal.kOr_mono (f.monotone h p) (g.monotone h p) }
  | .isTrue φ =>
    let f := evalHom T val φ
    { toFun := fun env p => ThreeVal.T (f env p)
      monotone' := fun _ _ h p => ThreeVal.T_monotone (f.monotone h p) }
  | .isValid φ =>
    let f := evalHom T val φ
    { toFun := fun env p => ThreeVal.TB (f env p)
      monotone' := fun _ _ h p => ThreeVal.TB_monotone (f.monotone h p) }
  | .boxAll φ =>
    let f := evalHom T val φ
    { toFun := fun env _ => all (f env)
      monotone' := fun _ _ h _ => all_mono (f.monotone h) }
  | .diaSome φ =>
    let f := evalHom T val φ
    { toFun := fun env _ => some (f env)
      monotone' := fun _ _ h _ => some_mono (f.monotone h) }
  | .existsQuorum φ =>
    let f := evalHom T val φ
    { toFun := fun env _ => E T (f env)
      monotone' := fun _ _ h _ => E_mono T (f.monotone h) }
  | .contraQuorum φ =>
    let f := evalHom T val φ
    { toFun := fun env _ => D T (f env)
      monotone' := fun _ _ h _ => D_mono T (f.monotone h) }
  | .localBox φ =>
    let f := evalHom T val φ
    { toFun := fun env => CoalitionLogic.localBox T (f env)
      monotone' := fun _ _ h => localBox_mono T (f.monotone h) }
  | .localDia φ =>
    let f := evalHom T val φ
    { toFun := fun env => CoalitionLogic.localDia T (f env)
      monotone' := fun _ _ h => localDia_mono T (f.monotone h) }
  | .mu x body =>
    let f := evalHom T val body
    { toFun := fun env =>
        OrderHom.lfp
          { toFun := fun X => f (Function.update env x X)
            monotone' := fun _ _ hX => f.monotone (update_mono hX) }
      monotone' := fun env₁ env₂ h => by
        apply OrderHom.lfp_le
        refine le_trans ?_ (OrderHom.map_lfp _).le
        exact f.monotone fun y => by
          by_cases hy : y = x
          · subst hy; simp
          · simp [Function.update, hy, h y] }
  | .nu x body =>
    let f := evalHom T val body
    { toFun := fun env =>
        OrderHom.gfp
          { toFun := fun X => f (Function.update env x X)
            monotone' := fun _ _ hX => f.monotone (update_mono hX) }
      monotone' := fun env₁ env₂ h => by
        apply OrderHom.le_gfp
        refine le_trans (OrderHom.map_gfp _).ge ?_
        exact f.monotone fun y => by
          by_cases hy : y = x
          · subst hy; simp
          · simp [Function.update, hy, h y] }

/-- Pointwise evaluation of a `3μQL` formula. -/
noncomputable abbrev eval [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom → W → ThreeVal) (env : Var → W → ThreeVal)
    (φ : Formula Atom Var) : W → ThreeVal :=
  evalHom T val φ env

/-- Fixpoint unfolding for `μ` formulas. -/
theorem eval_mu_unfold [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom → W → ThreeVal) (env : Var → W → ThreeVal)
    (x : Var) (body : Formula Atom Var) :
    eval T val (Function.update env x (eval T val env (.mu x body))) body =
      eval T val env (.mu x body) := by
  let F : (W → ThreeVal) →o (W → ThreeVal) :=
    { toFun := fun X => eval T val (Function.update env x X) body
      monotone' := fun _ _ hX => (evalHom T val body).monotone (update_mono hX) }
  exact lfp_unfold F

/-- Fixpoint unfolding for `ν` formulas. -/
theorem eval_nu_unfold [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom → W → ThreeVal) (env : Var → W → ThreeVal)
    (x : Var) (body : Formula Atom Var) :
    eval T val (Function.update env x (eval T val env (.nu x body))) body =
      eval T val env (.nu x body) := by
  let F : (W → ThreeVal) →o (W → ThreeVal) :=
    { toFun := fun X => eval T val (Function.update env x X) body
      monotone' := fun _ _ hX => (evalHom T val body).monotone (update_mono hX) }
  exact gfp_unfold F

/-- Induction rule for `μ` formulas: any pre-fixpoint `ψ` upper-bounds `μ x. body`. -/
theorem eval_mu_induction [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom → W → ThreeVal) (env : Var → W → ThreeVal)
    (x : Var) (body : Formula Atom Var) {ψ : W → ThreeVal}
    (h : eval T val (Function.update env x ψ) body ≤ ψ) :
    eval T val env (.mu x body) ≤ ψ := by
  let F : (W → ThreeVal) →o (W → ThreeVal) :=
    { toFun := fun X => eval T val (Function.update env x X) body
      monotone' := fun _ _ hX => (evalHom T val body).monotone (update_mono hX) }
  exact lfp_induction F h

/-- Coinduction rule for `ν` formulas: any post-fixpoint `ψ` lower-bounds `ν x. body`. -/
theorem eval_nu_coinduction [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom → W → ThreeVal) (env : Var → W → ThreeVal)
    (x : Var) (body : Formula Atom Var) {ψ : W → ThreeVal}
    (h : ψ ≤ eval T val (Function.update env x ψ) body) :
    ψ ≤ eval T val env (.nu x body) := by
  let F : (W → ThreeVal) →o (W → ThreeVal) :=
    { toFun := fun X => eval T val (Function.update env x X) body
      monotone' := fun _ _ hX => (evalHom T val body).monotone (update_mono hX) }
  exact gfp_coinduction F h

/-- Exact semantic duality of syntactic negation `dual` across all connectives,
modalities, and nested fixpoints. -/
theorem eval_dual [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom → W → ThreeVal) (env : Var → W → ThreeVal)
    (φ : Formula Atom Var) :
    eval T val (fun x => kNotVec (env x)) (dual φ) = kNotVec (eval T val env φ) := by
  induction φ generalizing env with
  | const v => rfl
  | atom a => rfl
  | negAtom a =>
    funext p
    change val a p = ThreeVal.kNot (ThreeVal.kNot (val a p))
    exact (ThreeVal.kNot_kNot (val a p)).symm
  | var x => rfl
  | and φ ψ ih₁ ih₂ =>
    funext p
    change ThreeVal.kOr (eval T val (fun x => kNotVec (env x)) (dual φ) p)
        (eval T val (fun x => kNotVec (env x)) (dual ψ) p) =
      ThreeVal.kNot (ThreeVal.kAnd (eval T val env φ p) (eval T val env ψ p))
    rw [ih₁, ih₂, ThreeVal.kNot_kAnd]
    rfl
  | or φ ψ ih₁ ih₂ =>
    funext p
    change ThreeVal.kAnd (eval T val (fun x => kNotVec (env x)) (dual φ) p)
        (eval T val (fun x => kNotVec (env x)) (dual ψ) p) =
      ThreeVal.kNot (ThreeVal.kOr (eval T val env φ p) (eval T val env ψ p))
    rw [ih₁, ih₂, ThreeVal.kNot_kOr]
    rfl
  | isTrue φ ih =>
    funext p
    change ThreeVal.TB (eval T val (fun x => kNotVec (env x)) (dual φ) p) =
      ThreeVal.kNot (ThreeVal.T (eval T val env φ p))
    rw [ih, ThreeVal.kNot_T]
    rfl
  | isValid φ ih =>
    funext p
    change ThreeVal.T (eval T val (fun x => kNotVec (env x)) (dual φ) p) =
      ThreeVal.kNot (ThreeVal.TB (eval T val env φ p))
    rw [ih, ThreeVal.kNot_TB]
    rfl
  | boxAll φ ih =>
    funext p
    change some (eval T val (fun x => kNotVec (env x)) (dual φ)) =
      ThreeVal.kNot (all (eval T val env φ))
    rw [ih, kNot_all]
    rfl
  | diaSome φ ih =>
    funext p
    change all (eval T val (fun x => kNotVec (env x)) (dual φ)) =
      ThreeVal.kNot (some (eval T val env φ))
    rw [ih, kNot_some]
    rfl
  | existsQuorum φ ih =>
    funext p
    change D T (eval T val (fun x => kNotVec (env x)) (dual φ)) =
      ThreeVal.kNot (E T (eval T val env φ))
    rw [ih, kNot_E]
    rfl
  | contraQuorum φ ih =>
    funext p
    change E T (eval T val (fun x => kNotVec (env x)) (dual φ)) =
      ThreeVal.kNot (D T (eval T val env φ))
    rw [ih, kNot_D]
    rfl
  | localBox φ ih =>
    funext p
    change CoalitionLogic.localDia T (eval T val (fun x => kNotVec (env x)) (dual φ)) p =
      ThreeVal.kNot (CoalitionLogic.localBox T (eval T val env φ) p)
    rw [ih, kNot_localBox]
    rfl
  | localDia φ ih =>
    funext p
    change CoalitionLogic.localBox T (eval T val (fun x => kNotVec (env x)) (dual φ)) p =
      ThreeVal.kNot (CoalitionLogic.localDia T (eval T val env φ) p)
    rw [ih, kNot_localDia]
    rfl
  | mu x body ih =>
    let F : (W → ThreeVal) →o (W → ThreeVal) :=
      { toFun := fun X => eval T val (Function.update env x X) body
        monotone' := fun _ _ hX => (evalHom T val body).monotone (update_mono hX) }
    let G : (W → ThreeVal) →o (W → ThreeVal) :=
      { toFun := fun Y => eval T val (Function.update (fun z => kNotVec (env z)) x Y) (dual body)
        monotone' := fun _ _ hY => (evalHom T val (dual body)).monotone (update_mono hY) }
    have hGF : G = dualOp F := by
      ext Y p
      have hupd : Function.update (fun z => kNotVec (env z)) x Y =
          fun z => kNotVec (Function.update env x (kNotVec Y) z) := by
        funext z
        by_cases hz : z = x
        · subst hz; simp [kNotVec_kNotVec]
        · simp [Function.update, hz]
      change eval T val (Function.update (fun z => kNotVec (env z)) x Y) (dual body) p =
        kNotVec (eval T val (Function.update env x (kNotVec Y)) body) p
      rw [hupd, ih]
    change OrderHom.gfp G = kNotVec (OrderHom.lfp F)
    rw [hGF, kNotVec_lfp_eq_gfp_dual]
  | nu x body ih =>
    let F : (W → ThreeVal) →o (W → ThreeVal) :=
      { toFun := fun X => eval T val (Function.update env x X) body
        monotone' := fun _ _ hX => (evalHom T val body).monotone (update_mono hX) }
    let G : (W → ThreeVal) →o (W → ThreeVal) :=
      { toFun := fun Y => eval T val (Function.update (fun z => kNotVec (env z)) x Y) (dual body)
        monotone' := fun _ _ hY => (evalHom T val (dual body)).monotone (update_mono hY) }
    have hGF : G = dualOp F := by
      ext Y p
      have hupd : Function.update (fun z => kNotVec (env z)) x Y =
          fun z => kNotVec (Function.update env x (kNotVec Y) z) := by
        funext z
        by_cases hz : z = x
        · subst hz; simp [kNotVec_kNotVec]
        · simp [Function.update, hz]
      change eval T val (Function.update (fun z => kNotVec (env z)) x Y) (dual body) p =
        kNotVec (eval T val (Function.update env x (kNotVec Y)) body) p
      rw [hupd, ih]
    change OrderHom.lfp G = kNotVec (OrderHom.gfp F)
    rw [hGF, kNotVec_gfp_eq_lfp_dual]

/-- Evaluation depends only on the assignments of free fixpoint variables. -/
theorem eval_congr_env [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom → W → ThreeVal) {env₁ env₂ : Var → W → ThreeVal} (φ : Formula Atom Var)
    (h : ∀ x, HasFreeVar x φ → env₁ x = env₂ x) :
    eval T val env₁ φ = eval T val env₂ φ := by
  induction φ generalizing env₁ env₂ with
  | const _ | atom _ | negAtom _ => rfl
  | var x => exact h x rfl
  | and φ ψ ih₁ ih₂ =>
    funext p
    have h₁ := ih₁ fun x hx => h x (Or.inl hx)
    have h₂ := ih₂ fun x hx => h x (Or.inr hx)
    change ThreeVal.kAnd (eval T val env₁ φ p) (eval T val env₁ ψ p) =
      ThreeVal.kAnd (eval T val env₂ φ p) (eval T val env₂ ψ p)
    rw [h₁, h₂]
  | or φ ψ ih₁ ih₂ =>
    funext p
    have h₁ := ih₁ fun x hx => h x (Or.inl hx)
    have h₂ := ih₂ fun x hx => h x (Or.inr hx)
    change ThreeVal.kOr (eval T val env₁ φ p) (eval T val env₁ ψ p) =
      ThreeVal.kOr (eval T val env₂ φ p) (eval T val env₂ ψ p)
    rw [h₁, h₂]
  | isTrue φ ih =>
    funext p; change ThreeVal.T (eval T val env₁ φ p) = ThreeVal.T (eval T val env₂ φ p)
    rw [ih h]
  | isValid φ ih =>
    funext p; change ThreeVal.TB (eval T val env₁ φ p) = ThreeVal.TB (eval T val env₂ φ p)
    rw [ih h]
  | boxAll φ ih =>
    funext _; change all (eval T val env₁ φ) = all (eval T val env₂ φ); rw [ih h]
  | diaSome φ ih =>
    funext _; change some (eval T val env₁ φ) = some (eval T val env₂ φ); rw [ih h]
  | existsQuorum φ ih =>
    funext _; change E T (eval T val env₁ φ) = E T (eval T val env₂ φ); rw [ih h]
  | contraQuorum φ ih =>
    funext _; change D T (eval T val env₁ φ) = D T (eval T val env₂ φ); rw [ih h]
  | localBox φ ih =>
    change CoalitionLogic.localBox T (eval T val env₁ φ) =
      CoalitionLogic.localBox T (eval T val env₂ φ); rw [ih h]
  | localDia φ ih =>
    change CoalitionLogic.localDia T (eval T val env₁ φ) =
      CoalitionLogic.localDia T (eval T val env₂ φ); rw [ih h]
  | mu y body ih =>
    have hOp :
        ({ toFun := fun X => eval T val (Function.update env₁ y X) body
           monotone' := fun _ _ hX => (evalHom T val body).monotone (update_mono hX) } :
          (W → ThreeVal) →o (W → ThreeVal)) =
        { toFun := fun X => eval T val (Function.update env₂ y X) body
          monotone' := fun _ _ hX => (evalHom T val body).monotone (update_mono hX) } := by
      ext X p
      have hEq : eval T val (Function.update env₁ y X) body =
          eval T val (Function.update env₂ y X) body := by
        refine ih fun z hz => ?_
        by_cases hzy : z = y
        · subst hzy; simp
        · simp [Function.update, hzy, h z ⟨Ne.symm hzy, hz⟩]
      exact congrFun hEq p
    exact congrArg OrderHom.lfp hOp
  | nu y body ih =>
    have hOp :
        ({ toFun := fun X => eval T val (Function.update env₁ y X) body
           monotone' := fun _ _ hX => (evalHom T val body).monotone (update_mono hX) } :
          (W → ThreeVal) →o (W → ThreeVal)) =
        { toFun := fun X => eval T val (Function.update env₂ y X) body
          monotone' := fun _ _ hX => (evalHom T val body).monotone (update_mono hX) } := by
      ext X p
      have hEq : eval T val (Function.update env₁ y X) body =
          eval T val (Function.update env₂ y X) body := by
        refine ih fun z hz => ?_
        by_cases hzy : z = y
        · subst hzy; simp
        · simp [Function.update, hzy, h z ⟨Ne.symm hzy, hz⟩]
      exact congrFun hEq p
    exact congrArg OrderHom.gfp hOp

theorem eval_eq_of_closed [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom → W → ThreeVal) (env₁ env₂ : Var → W → ThreeVal)
    {φ : Formula Atom Var} (h : φ.Closed) :
    eval T val env₁ φ = eval T val env₂ φ :=
  eval_congr_env T val φ fun x hx => (h x hx).elim

theorem eval_dual_of_closed [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom → W → ThreeVal) (env : Var → W → ThreeVal)
    {φ : Formula Atom Var} (h : φ.Closed) :
    eval T val env (dual φ) = kNotVec (eval T val env φ) := by
  rw [eval_eq_of_closed T val env (fun x => kNotVec (env x)) (closed_dual h)]
  exact eval_dual T val env φ

/-- Pointwise designated validity of a `Formula` at `p`. -/
def ValidAt [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom → W → ThreeVal) (env : Var → W → ThreeVal)
    (φ : Formula Atom Var) (p : W) : Prop :=
  ThreeVal.Valid (eval T val env φ p)

/-- Global designated validity of a `Formula` at every participant `p : W`. -/
def ValidEverywhere [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom → W → ThreeVal) (env : Var → W → ThreeVal)
    (φ : Formula Atom Var) : Prop :=
  ∀ p, ValidAt T val env φ p

theorem validEverywhere_iff_valid_boxAll [DecidableEq Var] {W : Type*}
    (T : ArbitrarySemitopology W) (val : Atom → W → ThreeVal)
    (env : Var → W → ThreeVal) (φ : Formula Atom Var) (p : W) :
    ValidEverywhere T val env φ ↔ ThreeVal.Valid (eval T val env (.boxAll φ) p) := by
  change (∀ q, eval T val env φ q ≠ .f) ↔ all (eval T val env φ) ≠ .f
  exact (all_ne_f_iff (eval T val env φ)).symm

/-- Semantic evaluation of derived connectives on closed antecedents/operands. -/
theorem eval_imp [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom → W → ThreeVal) (env : Var → W → ThreeVal)
    {φ : Formula Atom Var} (hφ : φ.Closed) (ψ : Formula Atom Var) (p : W) :
    eval T val env (imp φ ψ) p =
      ThreeVal.kImp (eval T val env φ p) (eval T val env ψ p) := by
  change ThreeVal.kOr (eval T val env (dual φ) p) (eval T val env ψ p) =
    ThreeVal.kOr (ThreeVal.kNot (eval T val env φ p)) (eval T val env ψ p)
  rw [eval_dual_of_closed T val env hφ]
  rfl

theorem eval_strongImp [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom → W → ThreeVal) (env : Var → W → ThreeVal)
    {φ : Formula Atom Var} (hφ : φ.Closed) (ψ : Formula Atom Var) (p : W) :
    eval T val env (strongImp φ ψ) p =
      ThreeVal.kStrongImp (eval T val env φ p) (eval T val env ψ p) :=
  eval_imp T val env hφ (.isTrue ψ) p

theorem eval_isFalse [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom → W → ThreeVal) (env : Var → W → ThreeVal)
    {φ : Formula Atom Var} (hφ : φ.Closed) (p : W) :
    eval T val env (isFalse φ) p = ThreeVal.F (eval T val env φ p) := by
  change ThreeVal.T (eval T val env (dual φ) p) = ThreeVal.T (ThreeVal.kNot (eval T val env φ p))
  rw [eval_dual_of_closed T val env hφ]
  rfl

theorem eval_isCrisp [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom → W → ThreeVal) (env : Var → W → ThreeVal)
    {φ : Formula Atom Var} (hφ : φ.Closed) (p : W) :
    eval T val env (isCrisp φ) p = ThreeVal.TF (eval T val env φ p) := by
  change ThreeVal.kOr (ThreeVal.T (eval T val env φ p)) (eval T val env (isFalse φ) p) =
    ThreeVal.kOr (ThreeVal.T (eval T val env φ p)) (ThreeVal.F (eval T val env φ p))
  rw [eval_isFalse T val env hφ p]

theorem eval_isBroken [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom → W → ThreeVal) (env : Var → W → ThreeVal)
    {φ : Formula Atom Var} (hφ : φ.Closed) (p : W) :
    eval T val env (isBroken φ) p = ThreeVal.B (eval T val env φ p) := by
  change ThreeVal.kAnd (ThreeVal.TB (eval T val env φ p))
      (ThreeVal.TB (eval T val env (dual φ) p)) = ThreeVal.B (eval T val env φ p)
  rw [eval_dual_of_closed T val env hφ]
  exact (ThreeVal.B_eq_kAnd_TB_TB_kNot (eval T val env φ p)).symm

theorem eval_isNotTrue [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom → W → ThreeVal) (env : Var → W → ThreeVal)
    {φ : Formula Atom Var} (hφ : φ.Closed) (p : W) :
    eval T val env (isNotTrue φ) p = ThreeVal.FB (eval T val env φ p) := by
  change ThreeVal.TB (eval T val env (dual φ) p) = ThreeVal.FB (eval T val env φ p)
  rw [eval_dual_of_closed T val env hφ]
  change ThreeVal.TB (ThreeVal.kNot (eval T val env φ p)) = ThreeVal.FB (eval T val env φ p)
  rw [← ThreeVal.kNot_T, ThreeVal.FB_eq_kNot_T]

theorem eval_xor [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom → W → ThreeVal) (env : Var → W → ThreeVal)
    {φ ψ : Formula Atom Var} (hφ : φ.Closed) (hψ : ψ.Closed) (p : W) :
    eval T val env (xor φ ψ) p =
      ThreeVal.kXor (eval T val env φ p) (eval T val env ψ p) := by
  change ThreeVal.kOr
      (ThreeVal.kAnd (eval T val env φ p) (eval T val env (dual ψ) p))
      (ThreeVal.kAnd (eval T val env (dual φ) p) (eval T val env ψ p)) =
    ThreeVal.kXor (eval T val env φ p) (eval T val env ψ p)
  rw [eval_dual_of_closed T val env hφ, eval_dual_of_closed T val env hψ]
  rfl

theorem eval_equiv [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom → W → ThreeVal) (env : Var → W → ThreeVal)
    {φ ψ : Formula Atom Var} (hφ : φ.Closed) (hψ : ψ.Closed) (p : W) :
    eval T val env (equiv φ ψ) p =
      ThreeVal.kEquiv (eval T val env φ p) (eval T val env ψ p) := by
  change ThreeVal.kOr
      (ThreeVal.kOr
        (ThreeVal.kAnd (ThreeVal.T (eval T val env φ p)) (ThreeVal.T (eval T val env ψ p)))
        (ThreeVal.kAnd (eval T val env (isBroken φ) p) (eval T val env (isBroken ψ) p)))
      (ThreeVal.kAnd (eval T val env (isFalse φ) p) (eval T val env (isFalse ψ) p)) =
    ThreeVal.kEquiv (eval T val env φ p) (eval T val env ψ p)
  rw [eval_isBroken T val env hφ p, eval_isBroken T val env hψ p,
      eval_isFalse T val env hφ p, eval_isFalse T val env hψ p]
  rfl

/-- Knowledge-order monotonicity on the crisp-modality-free fragment
(`HasNoCrispModality`): sharpening atomic interpretations and variable
assignments only sharpens the denotation of every formula without `isTrue`/`isValid`,
including nested `μ` and `ν` fixpoints. (Fails for `isTrue`; see
`Controls.isTrue_not_knowledge_mono`.) -/
theorem eval_knowledge_mono [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    {val₁ val₂ : Atom → W → ThreeVal} {env₁ env₂ : Var → W → ThreeVal}
    (hval : ∀ a p, ThreeVal.KnowledgeLe (val₁ a p) (val₂ a p))
    (henv : ∀ x p, ThreeVal.KnowledgeLe (env₁ x p) (env₂ x p))
    (φ : Formula Atom Var) (hnc : φ.HasNoCrispModality) :
    ∀ p, ThreeVal.KnowledgeLe (eval T val₁ env₁ φ p) (eval T val₂ env₂ φ p) := by
  induction φ generalizing env₁ env₂ with
  | const v => intro _; exact ThreeVal.knowledgeLe_refl v
  | atom a => intro p; exact hval a p
  | negAtom a => intro p; exact ThreeVal.kNot_knowledge_mono (hval a p)
  | var x => intro p; exact henv x p
  | and φ ψ ih₁ ih₂ =>
    intro p
    exact ThreeVal.kAnd_knowledge_mono (ih₁ henv hnc.1 p) (ih₂ henv hnc.2 p)
  | or φ ψ ih₁ ih₂ =>
    intro p
    exact ThreeVal.kOr_knowledge_mono (ih₁ henv hnc.1 p) (ih₂ henv hnc.2 p)
  | isTrue _ => cases hnc
  | isValid _ => cases hnc
  | boxAll φ ih =>
    intro _
    exact all_knowledge_mono (ih henv hnc)
  | diaSome φ ih =>
    intro _
    exact some_knowledge_mono (ih henv hnc)
  | existsQuorum φ ih =>
    intro _
    exact E_knowledge_mono T (ih henv hnc)
  | contraQuorum φ ih =>
    intro _
    exact D_knowledge_mono T (ih henv hnc)
  | localBox φ ih =>
    intro p
    exact localBox_knowledge_mono T (ih henv hnc) p
  | localDia φ ih =>
    intro p
    exact localDia_knowledge_mono T (ih henv hnc) p
  | mu x body ih =>
    apply lfp_knowledge_mono
    intro X Y hXY p
    refine ih ?_ hnc p
    intro y q
    by_cases hy : y = x
    · subst hy; simpa using hXY q
    · simpa [Function.update, hy] using henv y q
  | nu x body ih =>
    apply gfp_knowledge_mono
    intro X Y hXY p
    refine ih ?_ hnc p
    intro y q
    by_cases hy : y = x
    · subst hy; simpa using hXY q
    · simpa [Function.update, hy] using henv y q

end Formula

/-! ### Decoupled Two-Threshold Translation on the `T`/`TB`-Free Fragment (`Formula2`) -/

/-- Two-valued positive-normal-form modal fixpoint logic evaluated in the
complete lattice `W → Prop`. -/
inductive Formula2 (Atom2 : Type u) (Var : Type v) : Type (max u v) where
  | const (b : Bool) : Formula2 Atom2 Var
  | atom (a : Atom2) : Formula2 Atom2 Var
  | var (x : Var) : Formula2 Atom2 Var
  | and (φ ψ : Formula2 Atom2 Var) : Formula2 Atom2 Var
  | or (φ ψ : Formula2 Atom2 Var) : Formula2 Atom2 Var
  | boxAll (φ : Formula2 Atom2 Var) : Formula2 Atom2 Var
  | diaSome (φ : Formula2 Atom2 Var) : Formula2 Atom2 Var
  | existsQuorum (φ : Formula2 Atom2 Var) : Formula2 Atom2 Var
  | contraQuorum (φ : Formula2 Atom2 Var) : Formula2 Atom2 Var
  | localBox (φ : Formula2 Atom2 Var) : Formula2 Atom2 Var
  | localDia (φ : Formula2 Atom2 Var) : Formula2 Atom2 Var
  | mu (x : Var) (body : Formula2 Atom2 Var) : Formula2 Atom2 Var
  | nu (x : Var) (body : Formula2 Atom2 Var) : Formula2 Atom2 Var

namespace Formula2

variable {Atom2 : Type u} {Var : Type v}

/-- Denotational semantics of two-valued coalition fixpoint logic in `W → Prop`. -/
noncomputable def eval2Hom [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom2 → W → Prop) :
    Formula2 Atom2 Var → ((Var → W → Prop) →o (W → Prop))
  | .const b => OrderHom.const _ (fun _ => b = true)
  | .atom a => OrderHom.const _ (val a)
  | .var x =>
    { toFun := fun env => env x
      monotone' := fun _ _ h => h x }
  | .and φ ψ =>
    let f := eval2Hom T val φ
    let g := eval2Hom T val ψ
    { toFun := fun env p => f env p ∧ g env p
      monotone' := fun _ _ h p hp => ⟨f.monotone h p hp.1, g.monotone h p hp.2⟩ }
  | .or φ ψ =>
    let f := eval2Hom T val φ
    let g := eval2Hom T val ψ
    { toFun := fun env p => f env p ∨ g env p
      monotone' := fun _ _ h p hp => hp.elim (fun h1 => Or.inl (f.monotone h p h1))
        (fun h2 => Or.inr (g.monotone h p h2)) }
  | .boxAll φ =>
    let f := eval2Hom T val φ
    { toFun := fun env _ => ∀ q, f env q
      monotone' := fun _ _ h _ hall q => f.monotone h q (hall q) }
  | .diaSome φ =>
    let f := eval2Hom T val φ
    { toFun := fun env _ => ∃ q, f env q
      monotone' := fun _ _ h _ ⟨q, hq⟩ => ⟨q, f.monotone h q hq⟩ }
  | .existsQuorum φ =>
    let f := eval2Hom T val φ
    { toFun := fun env _ => ∃ Q, T.Quorum Q ∧ ∀ q ∈ Q, f env q
      monotone' := fun _ _ h _ ⟨Q, hQ, hall⟩ => ⟨Q, hQ, fun q hq => f.monotone h q (hall q hq)⟩ }
  | .contraQuorum φ =>
    let f := eval2Hom T val φ
    { toFun := fun env _ => ∀ Q, T.Quorum Q → ∃ q ∈ Q, f env q
      monotone' := fun _ _ h _ hall Q hQ =>
        let ⟨q, hq, hf⟩ := hall Q hQ
        ⟨q, hq, f.monotone h q hf⟩ }
  | .localBox φ =>
    let f := eval2Hom T val φ
    { toFun := fun env p => ∃ U, T.Neighborhood p U ∧ ∀ q ∈ U, f env q
      monotone' := fun _ _ h p ⟨U, hU, hall⟩ => ⟨U, hU, fun q hq => f.monotone h q (hall q hq)⟩ }
  | .localDia φ =>
    let f := eval2Hom T val φ
    { toFun := fun env p => ∀ U, T.Neighborhood p U → ∃ q ∈ U, f env q
      monotone' := fun _ _ h p hall U hU =>
        let ⟨q, hq, hf⟩ := hall U hU
        ⟨q, hq, f.monotone h q hf⟩ }
  | .mu x body =>
    let f := eval2Hom T val body
    { toFun := fun env =>
        OrderHom.lfp
          { toFun := fun X => f (Function.update env x X)
            monotone' := fun _ _ hX => f.monotone (Formula.update_mono hX) }
      monotone' := fun env₁ env₂ h => by
        apply OrderHom.lfp_le
        refine le_trans ?_ (OrderHom.map_lfp _).le
        exact f.monotone fun y => by
          by_cases hy : y = x
          · subst hy; simp
          · simp [Function.update, hy, h y] }
  | .nu x body =>
    let f := eval2Hom T val body
    { toFun := fun env =>
        OrderHom.gfp
          { toFun := fun X => f (Function.update env x X)
            monotone' := fun _ _ hX => f.monotone (Formula.update_mono hX) }
      monotone' := fun env₁ env₂ h => by
        apply OrderHom.le_gfp
        refine le_trans (OrderHom.map_gfp _).ge ?_
        exact f.monotone fun y => by
          by_cases hy : y = x
          · subst hy; simp
          · simp [Function.update, hy, h y] }

/-- Pointwise evaluation of a two-valued `Formula2` formula. -/
noncomputable abbrev eval2 [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom2 → W → Prop) (env : Var → W → Prop)
    (φ : Formula2 Atom2 Var) : W → Prop :=
  eval2Hom T val φ env

end Formula2

section ThresholdTranslation

variable {Atom : Type u} {Var : Type v}

/-- Lower-threshold (`≠ f`) atomic valuation on signed literals `Atom ⊕ Atom`.
Negated atoms swap to `¬ (val a p = t)`. -/
def valThresholdB {W : Type*} (val : Atom → W → ThreeVal) : Atom ⊕ Atom → W → Prop
  | .inl a, p => val a p ≠ .f
  | .inr a, p => ¬ (val a p = .t)

/-- Upper-threshold (`= t`) atomic valuation on signed literals `Atom ⊕ Atom`.
Negated atoms swap to `¬ (val a p ≠ f)`. -/
def valThresholdT {W : Type*} (val : Atom → W → ThreeVal) : Atom ⊕ Atom → W → Prop
  | .inl a, p => val a p = .t
  | .inr a, p => ¬ (val a p ≠ .f)

/-- Decoupled syntactic lower-threshold (`≥ b`, i.e. `≠ f`) translation from
`HasNoCrispModality` formulas into `Formula2`. (For formulas containing `T` or
`TB`, use the coupled paired translation `translatePair` below.) -/
def translateB : Formula Atom Var → Formula2 (Atom ⊕ Atom) Var
  | .const v => .const (decide (v ≠ .f))
  | .atom a => .atom (.inl a)
  | .negAtom a => .atom (.inr a)
  | .var x => .var x
  | .and φ ψ => .and (translateB φ) (translateB ψ)
  | .or φ ψ => .or (translateB φ) (translateB ψ)
  | .isTrue φ => translateB φ
  | .isValid φ => translateB φ
  | .boxAll φ => .boxAll (translateB φ)
  | .diaSome φ => .diaSome (translateB φ)
  | .existsQuorum φ => .existsQuorum (translateB φ)
  | .contraQuorum φ => .contraQuorum (translateB φ)
  | .localBox φ => .localBox (translateB φ)
  | .localDia φ => .localDia (translateB φ)
  | .mu x body => .mu x (translateB body)
  | .nu x body => .nu x (translateB body)

/-- Decoupled syntactic upper-threshold (`= t`) translation from
`HasNoCrispModality` formulas into `Formula2`. (For formulas containing `T` or
`TB`, use the coupled paired translation `translatePair` below.) -/
def translateT : Formula Atom Var → Formula2 (Atom ⊕ Atom) Var
  | .const v => .const (decide (v = .t))
  | .atom a => .atom (.inl a)
  | .negAtom a => .atom (.inr a)
  | .var x => .var x
  | .and φ ψ => .and (translateT φ) (translateT ψ)
  | .or φ ψ => .or (translateT φ) (translateT ψ)
  | .isTrue φ => translateT φ
  | .isValid φ => translateT φ
  | .boxAll φ => .boxAll (translateT φ)
  | .diaSome φ => .diaSome (translateT φ)
  | .existsQuorum φ => .existsQuorum (translateT φ)
  | .contraQuorum φ => .contraQuorum (translateT φ)
  | .localBox φ => .localBox (translateT φ)
  | .localDia φ => .localDia (translateT φ)
  | .mu x body => .mu x (translateT body)
  | .nu x body => .nu x (translateT body)

/-- Pointwise Galois connections lifting `ι_b ⊣ π_b ⊣ ρ_b` and `ι_t ⊣ π_t ⊣ ρ_t`
to spatial valuations `W → ThreeVal` and `W → Prop`. -/
theorem gc_iotaBVec_piBVec (W : Type*) :
    GaloisConnection (fun (P : W → Prop) p => ThreeVal.iotaB (P p))
      (fun (φ : W → ThreeVal) p => ThreeVal.piB (φ p)) :=
  fun _ _ => ⟨fun h p => (ThreeVal.gc_iotaB_piB _ _).mp (h p),
    fun h p => (ThreeVal.gc_iotaB_piB _ _).mpr (h p)⟩

theorem gc_piBVec_rhoBVec (W : Type*) :
    GaloisConnection (fun (φ : W → ThreeVal) p => ThreeVal.piB (φ p))
      (fun (P : W → Prop) p => ThreeVal.rhoB (P p)) :=
  fun _ _ => ⟨fun h p => (ThreeVal.gc_piB_rhoB _ _).mp (h p),
    fun h p => (ThreeVal.gc_piB_rhoB _ _).mpr (h p)⟩

theorem gc_iotaTVec_piTVec (W : Type*) :
    GaloisConnection (fun (P : W → Prop) p => ThreeVal.iotaT (P p))
      (fun (φ : W → ThreeVal) p => ThreeVal.piT (φ p)) :=
  fun _ _ => ⟨fun h p => (ThreeVal.gc_iotaT_piT _ _).mp (h p),
    fun h p => (ThreeVal.gc_iotaT_piT _ _).mpr (h p)⟩

theorem gc_piTVec_rhoTVec (W : Type*) :
    GaloisConnection (fun (φ : W → ThreeVal) p => ThreeVal.piT (φ p))
      (fun (P : W → Prop) p => ThreeVal.rhoT (P p)) :=
  fun _ _ => ⟨fun h p => (ThreeVal.gc_piT_rhoT _ _).mp (h p),
    fun h p => (ThreeVal.gc_piT_rhoT _ _).mpr (h p)⟩

/-- Exact vector-level lower-threshold faithfulness across arbitrary nested and
alternating `μ`/`ν` formulas in the `T`/`TB`-free fragment. -/
theorem piBVec_eval_eq_eval2_translateB [DecidableEq Var] {W : Type*}
    (T : ArbitrarySemitopology W) (val : Atom → W → ThreeVal)
    (env : Var → W → ThreeVal) (φ : Formula Atom Var) (hnc : φ.HasNoCrispModality) :
    (fun p => ThreeVal.piB (Formula.eval T val env φ p)) =
      Formula2.eval2 T (valThresholdB val) (fun x q => ThreeVal.piB (env x q)) (translateB φ) := by
  induction φ generalizing env with
  | const v =>
    funext _
    exact propext (by simp [ThreeVal.piB, Formula.eval, Formula.evalHom, Formula2.eval2,
      Formula2.eval2Hom, translateB])
  | atom a => rfl
  | negAtom a =>
    funext p
    exact propext (ThreeVal.kNot_ne_f_iff (val a p))
  | var x => rfl
  | and φ ψ ih₁ ih₂ =>
    funext p
    have h₁ := congrFun (ih₁ env hnc.1) p
    have h₂ := congrFun (ih₂ env hnc.2) p
    apply propext
    change ThreeVal.kAnd (Formula.eval T val env φ p) (Formula.eval T val env ψ p) ≠ .f ↔
      Formula2.eval2 T (valThresholdB val) (fun x q => ThreeVal.piB (env x q)) (translateB φ) p ∧
      Formula2.eval2 T (valThresholdB val) (fun x q => ThreeVal.piB (env x q)) (translateB ψ) p
    rw [ThreeVal.kAnd_ne_f_iff, ← h₁, ← h₂]
    rfl
  | or φ ψ ih₁ ih₂ =>
    funext p
    have h₁ := congrFun (ih₁ env hnc.1) p
    have h₂ := congrFun (ih₂ env hnc.2) p
    apply propext
    change ThreeVal.kOr (Formula.eval T val env φ p) (Formula.eval T val env ψ p) ≠ .f ↔
      Formula2.eval2 T (valThresholdB val) (fun x q => ThreeVal.piB (env x q)) (translateB φ) p ∨
      Formula2.eval2 T (valThresholdB val) (fun x q => ThreeVal.piB (env x q)) (translateB ψ) p
    rw [ThreeVal.kOr_ne_f_iff, ← h₁, ← h₂]
    rfl
  | isTrue _ => cases hnc
  | isValid _ => cases hnc
  | boxAll φ ih =>
    funext _
    apply propext
    change all (Formula.eval T val env φ) ≠ .f ↔
      ∀ q, Formula2.eval2 T (valThresholdB val) (fun x r => ThreeVal.piB (env x r))
        (translateB φ) q
    rw [all_ne_f_iff, ← ih env hnc]
    rfl
  | diaSome φ ih =>
    funext _
    apply propext
    change some (Formula.eval T val env φ) ≠ .f ↔
      ∃ q, Formula2.eval2 T (valThresholdB val) (fun x r => ThreeVal.piB (env x r))
        (translateB φ) q
    rw [some_ne_f_iff, ← ih env hnc]
    rfl
  | existsQuorum φ ih =>
    funext _
    apply propext
    change E T (Formula.eval T val env φ) ≠ .f ↔
      ∃ Q, T.Quorum Q ∧
        ∀ q ∈ Q, Formula2.eval2 T (valThresholdB val) (fun x r => ThreeVal.piB (env x r))
          (translateB φ) q
    rw [E_ne_f_iff, ← ih env hnc]
    rfl
  | contraQuorum φ ih =>
    funext _
    apply propext
    change D T (Formula.eval T val env φ) ≠ .f ↔
      ∀ Q, T.Quorum Q →
        ∃ q ∈ Q, Formula2.eval2 T (valThresholdB val) (fun x r => ThreeVal.piB (env x r))
          (translateB φ) q
    rw [D_ne_f_iff, ← ih env hnc]
    rfl
  | localBox φ ih =>
    funext p
    apply propext
    change localBox T (Formula.eval T val env φ) p ≠ .f ↔
      ∃ U, T.Neighborhood p U ∧
        ∀ q ∈ U, Formula2.eval2 T (valThresholdB val) (fun x r => ThreeVal.piB (env x r))
          (translateB φ) q
    rw [localBox_ne_f_iff, ← ih env hnc]
    rfl
  | localDia φ ih =>
    funext p
    apply propext
    change localDia T (Formula.eval T val env φ) p ≠ .f ↔
      ∀ U, T.Neighborhood p U →
        ∃ q ∈ U, Formula2.eval2 T (valThresholdB val) (fun x r => ThreeVal.piB (env x r))
          (translateB φ) q
    rw [localDia_ne_f_iff, ← ih env hnc]
    rfl
  | mu x body ih =>
    let F : (W → ThreeVal) →o (W → ThreeVal) :=
      { toFun := fun X => Formula.eval T val (Function.update env x X) body
        monotone' := fun _ _ hX => (Formula.evalHom T val body).monotone (Formula.update_mono hX) }
    let G : (W → Prop) →o (W → Prop) :=
      { toFun := fun Y =>
          Formula2.eval2 T (valThresholdB val)
            (Function.update (fun z q => ThreeVal.piB (env z q)) x Y) (translateB body)
        monotone' := fun _ _ hY =>
          (Formula2.eval2Hom T (valThresholdB val) (translateB body)).monotone
            (Formula.update_mono hY) }
    have hComm : ∀ X, (fun p => ThreeVal.piB (F X p)) = G (fun p => ThreeVal.piB (X p)) := by
      intro X
      have hupd : (fun z q => ThreeVal.piB (Function.update env x X z q)) =
          Function.update (fun z q => ThreeVal.piB (env z q)) x (fun q => ThreeVal.piB (X q)) := by
        funext z q
        by_cases hz : z = x
        · subst hz; simp
        · simp [Function.update, hz]
      change (fun p => ThreeVal.piB (Formula.eval T val (Function.update env x X) body p)) =
        Formula2.eval2 T (valThresholdB val)
          (Function.update (fun z q => ThreeVal.piB (env z q)) x (fun p => ThreeVal.piB (X p)))
          (translateB body)
      rw [← hupd]
      exact ih (Function.update env x X) hnc
    exact lfp_transfer_of_rightAdjoint (gc_piBVec_rhoBVec W) F G hComm
  | nu x body ih =>
    let F : (W → ThreeVal) →o (W → ThreeVal) :=
      { toFun := fun X => Formula.eval T val (Function.update env x X) body
        monotone' := fun _ _ hX => (Formula.evalHom T val body).monotone (Formula.update_mono hX) }
    let G : (W → Prop) →o (W → Prop) :=
      { toFun := fun Y =>
          Formula2.eval2 T (valThresholdB val)
            (Function.update (fun z q => ThreeVal.piB (env z q)) x Y) (translateB body)
        monotone' := fun _ _ hY =>
          (Formula2.eval2Hom T (valThresholdB val) (translateB body)).monotone
            (Formula.update_mono hY) }
    have hComm : ∀ X, (fun p => ThreeVal.piB (F X p)) = G (fun p => ThreeVal.piB (X p)) := by
      intro X
      have hupd : (fun z q => ThreeVal.piB (Function.update env x X z q)) =
          Function.update (fun z q => ThreeVal.piB (env z q)) x (fun q => ThreeVal.piB (X q)) := by
        funext z q
        by_cases hz : z = x
        · subst hz; simp
        · simp [Function.update, hz]
      change (fun p => ThreeVal.piB (Formula.eval T val (Function.update env x X) body p)) =
        Formula2.eval2 T (valThresholdB val)
          (Function.update (fun z q => ThreeVal.piB (env z q)) x (fun p => ThreeVal.piB (X p)))
          (translateB body)
      rw [← hupd]
      exact ih (Function.update env x X) hnc
    exact gfp_transfer_of_leftAdjoint (gc_iotaBVec_piBVec W) F G hComm

/-- Exact vector-level upper-threshold faithfulness across arbitrary nested and
alternating `μ`/`ν` formulas in the `T`/`TB`-free fragment. -/
theorem piTVec_eval_eq_eval2_translateT [DecidableEq Var] {W : Type*}
    (T : ArbitrarySemitopology W) (val : Atom → W → ThreeVal)
    (env : Var → W → ThreeVal) (φ : Formula Atom Var) (hnc : φ.HasNoCrispModality) :
    (fun p => ThreeVal.piT (Formula.eval T val env φ p)) =
      Formula2.eval2 T (valThresholdT val) (fun x q => ThreeVal.piT (env x q)) (translateT φ) := by
  induction φ generalizing env with
  | const v =>
    funext _
    exact propext (by simp [ThreeVal.piT, Formula.eval, Formula.evalHom, Formula2.eval2,
      Formula2.eval2Hom, translateT])
  | atom a => rfl
  | negAtom a =>
    funext p
    exact propext (ThreeVal.kNot_eq_t_iff (val a p))
  | var x => rfl
  | and φ ψ ih₁ ih₂ =>
    funext p
    have h₁ := congrFun (ih₁ env hnc.1) p
    have h₂ := congrFun (ih₂ env hnc.2) p
    apply propext
    change ThreeVal.kAnd (Formula.eval T val env φ p) (Formula.eval T val env ψ p) = .t ↔
      Formula2.eval2 T (valThresholdT val) (fun x q => ThreeVal.piT (env x q)) (translateT φ) p ∧
      Formula2.eval2 T (valThresholdT val) (fun x q => ThreeVal.piT (env x q)) (translateT ψ) p
    rw [ThreeVal.kAnd_eq_t_iff, ← h₁, ← h₂]
    rfl
  | or φ ψ ih₁ ih₂ =>
    funext p
    have h₁ := congrFun (ih₁ env hnc.1) p
    have h₂ := congrFun (ih₂ env hnc.2) p
    apply propext
    change ThreeVal.kOr (Formula.eval T val env φ p) (Formula.eval T val env ψ p) = .t ↔
      Formula2.eval2 T (valThresholdT val) (fun x q => ThreeVal.piT (env x q)) (translateT φ) p ∨
      Formula2.eval2 T (valThresholdT val) (fun x q => ThreeVal.piT (env x q)) (translateT ψ) p
    rw [ThreeVal.kOr_eq_t_iff, ← h₁, ← h₂]
    rfl
  | isTrue _ => cases hnc
  | isValid _ => cases hnc
  | boxAll φ ih =>
    funext _
    apply propext
    change all (Formula.eval T val env φ) = .t ↔
      ∀ q, Formula2.eval2 T (valThresholdT val) (fun x r => ThreeVal.piT (env x r))
        (translateT φ) q
    rw [all_eq_t_iff, ← ih env hnc]
    rfl
  | diaSome φ ih =>
    funext _
    apply propext
    change some (Formula.eval T val env φ) = .t ↔
      ∃ q, Formula2.eval2 T (valThresholdT val) (fun x r => ThreeVal.piT (env x r))
        (translateT φ) q
    rw [some_eq_t_iff, ← ih env hnc]
    rfl
  | existsQuorum φ ih =>
    funext _
    apply propext
    change E T (Formula.eval T val env φ) = .t ↔
      ∃ Q, T.Quorum Q ∧
        ∀ q ∈ Q, Formula2.eval2 T (valThresholdT val) (fun x r => ThreeVal.piT (env x r))
          (translateT φ) q
    rw [E_eq_t_iff, ← ih env hnc]
    rfl
  | contraQuorum φ ih =>
    funext _
    apply propext
    change D T (Formula.eval T val env φ) = .t ↔
      ∀ Q, T.Quorum Q →
        ∃ q ∈ Q, Formula2.eval2 T (valThresholdT val) (fun x r => ThreeVal.piT (env x r))
          (translateT φ) q
    rw [D_eq_t_iff, ← ih env hnc]
    rfl
  | localBox φ ih =>
    funext p
    apply propext
    change localBox T (Formula.eval T val env φ) p = .t ↔
      ∃ U, T.Neighborhood p U ∧
        ∀ q ∈ U, Formula2.eval2 T (valThresholdT val) (fun x r => ThreeVal.piT (env x r))
          (translateT φ) q
    rw [localBox_eq_t_iff, ← ih env hnc]
    rfl
  | localDia φ ih =>
    funext p
    apply propext
    change localDia T (Formula.eval T val env φ) p = .t ↔
      ∀ U, T.Neighborhood p U →
        ∃ q ∈ U, Formula2.eval2 T (valThresholdT val) (fun x r => ThreeVal.piT (env x r))
          (translateT φ) q
    rw [localDia_eq_t_iff, ← ih env hnc]
    rfl
  | mu x body ih =>
    let F : (W → ThreeVal) →o (W → ThreeVal) :=
      { toFun := fun X => Formula.eval T val (Function.update env x X) body
        monotone' := fun _ _ hX => (Formula.evalHom T val body).monotone (Formula.update_mono hX) }
    let G : (W → Prop) →o (W → Prop) :=
      { toFun := fun Y =>
          Formula2.eval2 T (valThresholdT val)
            (Function.update (fun z q => ThreeVal.piT (env z q)) x Y) (translateT body)
        monotone' := fun _ _ hY =>
          (Formula2.eval2Hom T (valThresholdT val) (translateT body)).monotone
            (Formula.update_mono hY) }
    have hComm : ∀ X, (fun p => ThreeVal.piT (F X p)) = G (fun p => ThreeVal.piT (X p)) := by
      intro X
      have hupd : (fun z q => ThreeVal.piT (Function.update env x X z q)) =
          Function.update (fun z q => ThreeVal.piT (env z q)) x (fun q => ThreeVal.piT (X q)) := by
        funext z q
        by_cases hz : z = x
        · subst hz; simp
        · simp [Function.update, hz]
      change (fun p => ThreeVal.piT (Formula.eval T val (Function.update env x X) body p)) =
        Formula2.eval2 T (valThresholdT val)
          (Function.update (fun z q => ThreeVal.piT (env z q)) x (fun p => ThreeVal.piT (X p)))
          (translateT body)
      rw [← hupd]
      exact ih (Function.update env x X) hnc
    exact lfp_transfer_of_rightAdjoint (gc_piTVec_rhoTVec W) F G hComm
  | nu x body ih =>
    let F : (W → ThreeVal) →o (W → ThreeVal) :=
      { toFun := fun X => Formula.eval T val (Function.update env x X) body
        monotone' := fun _ _ hX => (Formula.evalHom T val body).monotone (Formula.update_mono hX) }
    let G : (W → Prop) →o (W → Prop) :=
      { toFun := fun Y =>
          Formula2.eval2 T (valThresholdT val)
            (Function.update (fun z q => ThreeVal.piT (env z q)) x Y) (translateT body)
        monotone' := fun _ _ hY =>
          (Formula2.eval2Hom T (valThresholdT val) (translateT body)).monotone
            (Formula.update_mono hY) }
    have hComm : ∀ X, (fun p => ThreeVal.piT (F X p)) = G (fun p => ThreeVal.piT (X p)) := by
      intro X
      have hupd : (fun z q => ThreeVal.piT (Function.update env x X z q)) =
          Function.update (fun z q => ThreeVal.piT (env z q)) x (fun q => ThreeVal.piT (X q)) := by
        funext z q
        by_cases hz : z = x
        · subst hz; simp
        · simp [Function.update, hz]
      change (fun p => ThreeVal.piT (Formula.eval T val (Function.update env x X) body p)) =
        Formula2.eval2 T (valThresholdT val)
          (Function.update (fun z q => ThreeVal.piT (env z q)) x (fun p => ThreeVal.piT (X p)))
          (translateT body)
      rw [← hupd]
      exact ih (Function.update env x X) hnc
    exact gfp_transfer_of_leftAdjoint (gc_iotaTVec_piTVec W) F G hComm

/-- Decoupled syntactic lower-threshold faithfulness (`≠ f`) for arbitrary nested
and alternating `μ`/`ν` formulas without `T`/`TB`. -/
theorem eval_ne_f_iff_eval2_translateB [DecidableEq Var] {W : Type*}
    (T : ArbitrarySemitopology W) (val : Atom → W → ThreeVal)
    (env : Var → W → ThreeVal) (φ : Formula Atom Var) (hnc : φ.HasNoCrispModality) (p : W) :
    (Formula.eval T val env φ p ≠ .f) ↔
      Formula2.eval2 T (valThresholdB val) (fun x q => env x q ≠ .f) (translateB φ) p :=
  iff_of_eq (congrFun (piBVec_eval_eq_eval2_translateB T val env φ hnc) p)

/-- Decoupled syntactic upper-threshold faithfulness (`= t`) for arbitrary nested
and alternating `μ`/`ν` formulas without `T`/`TB`. -/
theorem eval_eq_t_iff_eval2_translateT [DecidableEq Var] {W : Type*}
    (T : ArbitrarySemitopology W) (val : Atom → W → ThreeVal)
    (env : Var → W → ThreeVal) (φ : Formula Atom Var) (hnc : φ.HasNoCrispModality) (p : W) :
    (Formula.eval T val env φ p = .t) ↔
      Formula2.eval2 T (valThresholdT val) (fun x q => env x q = .t) (translateT φ) p :=
  iff_of_eq (congrFun (piTVec_eval_eq_eval2_translateT T val env φ hnc) p)

/-- Syntactic coherence of the decoupled two-threshold translation on
`HasNoCrispModality`: upper threshold implies lower threshold. -/
theorem eval2_translateT_imp_translateB [DecidableEq Var] {W : Type*}
    (T : ArbitrarySemitopology W) (val : Atom → W → ThreeVal)
    (env : Var → W → ThreeVal) (φ : Formula Atom Var) (hnc : φ.HasNoCrispModality) (p : W) :
    Formula2.eval2 T (valThresholdT val) (fun x q => env x q = .t) (translateT φ) p →
      Formula2.eval2 T (valThresholdB val) (fun x q => env x q ≠ .f) (translateB φ) p := by
  intro ht
  have hv : Formula.eval T val env φ p = .t :=
    (eval_eq_t_iff_eval2_translateT T val env φ hnc p).mpr ht
  refine (eval_ne_f_iff_eval2_translateB T val env φ hnc p).mp ?_
  simp [hv]

/-- Exact reconstruction of `T`/`TB`-free `3μQL` denotation from its decoupled
pair of two-valued `Formula2` threshold translations. -/
theorem decode_eval2_translate_eq_eval [DecidableEq Var] {W : Type*}
    (T : ArbitrarySemitopology W) (val : Atom → W → ThreeVal)
    (env : Var → W → ThreeVal) (φ : Formula Atom Var) (hnc : φ.HasNoCrispModality) (p : W) :
    ThreeVal.decode
      ⟨(Formula2.eval2 T (valThresholdB val) (fun x q => env x q ≠ .f) (translateB φ) p,
        Formula2.eval2 T (valThresholdT val) (fun x q => env x q = .t) (translateT φ) p),
       eval2_translateT_imp_translateB T val env φ hnc p⟩ =
      Formula.eval T val env φ p := by
  have hPair :
      (⟨(Formula2.eval2 T (valThresholdB val) (fun x q => env x q ≠ .f) (translateB φ) p,
         Formula2.eval2 T (valThresholdT val) (fun x q => env x q = .t) (translateT φ) p),
        eval2_translateT_imp_translateB T val env φ hnc p⟩ : ThreeVal.CoherentThreshold) =
      ThreeVal.encode (Formula.eval T val env φ p) := by
    apply Subtype.ext
    apply Prod.ext
    · exact (congrFun (piBVec_eval_eq_eval2_translateB T val env φ hnc) p).symm
    · exact (congrFun (piTVec_eval_eq_eval2_translateT T val env φ hnc) p).symm
  rw [hPair, ThreeVal.decode_encode]

end ThresholdTranslation

/-! ### Coupled Paired Two-Threshold Translation for ALL `Formula` (Including `T` and `TB`) -/

section CoupledPairTranslation

/-- Embed a three-valued spatial valuation into the two-valued product complete
lattice `(W → Prop) × (W → Prop)` via `(piB, piT)`. -/
def pairEmbed {W : Type*} (f : W → ThreeVal) : (W → Prop) × (W → Prop) :=
  (fun p => ThreeVal.piB (f p), fun p => ThreeVal.piT (f p))

/-- Left adjoint to `pairEmbed` on the full product lattice `(W → Prop) × (W → Prop)`. -/
noncomputable def pairLeft {W : Type*} (P : (W → Prop) × (W → Prop)) : W → ThreeVal := by
  classical
  exact fun p => if P.2 p then .t else if P.1 p then .b else .f

/-- Right adjoint to `pairEmbed` on the full product lattice `(W → Prop) × (W → Prop)`. -/
noncomputable def pairRight {W : Type*} (P : (W → Prop) × (W → Prop)) : W → ThreeVal := by
  classical
  exact fun p => if P.1 p then (if P.2 p then .t else .b) else .f

/-- Exact left-adjoint Galois connection `pairLeft ⊣ pairEmbed` on the entire
two-valued product lattice `(W → Prop) × (W → Prop)`. -/
theorem gc_pairLeft_pairEmbed (W : Type*) :
    GaloisConnection (pairLeft (W := W)) (pairEmbed (W := W)) := by
  classical
  intro P f
  constructor
  · intro h
    refine ⟨fun p hP1 => ?_, fun p hP2 => ?_⟩
    · have hp := h p
      unfold pairLeft at hp
      by_cases h2 : P.2 p
      · simp only [h2, ↓reduceIte] at hp
        have hft : f p = .t := le_antisymm (ThreeVal.le_t _) hp
        simp [pairEmbed, ThreeVal.piB, hft]
      · simp only [h2, hP1, ↓reduceIte] at hp
        exact (ThreeVal.b_le_iff_ne_f (f p)).mp hp
    · have hp := h p
      unfold pairLeft at hp
      simp only [hP2, ↓reduceIte] at hp
      exact le_antisymm (ThreeVal.le_t _) hp
  · rintro ⟨h1, h2⟩ p
    unfold pairLeft
    by_cases hp2 : P.2 p
    · simp only [hp2, ↓reduceIte]
      have hft : f p = .t := h2 p hp2
      rw [hft]
    · by_cases hp1 : P.1 p
      · simp only [hp2, hp1, ↓reduceIte]
        exact (ThreeVal.b_le_iff_ne_f (f p)).mpr (h1 p hp1)
      · simp only [hp2, hp1, ↓reduceIte]
        exact ThreeVal.f_le _

/-- Exact right-adjoint Galois connection `pairEmbed ⊣ pairRight` on the entire
two-valued product lattice `(W → Prop) × (W → Prop)`. -/
theorem gc_pairEmbed_pairRight (W : Type*) :
    GaloisConnection (pairEmbed (W := W)) (pairRight (W := W)) := by
  classical
  intro f P
  constructor
  · rintro ⟨h1, h2⟩ p
    unfold pairRight
    by_cases hp1 : P.1 p
    · by_cases hp2 : P.2 p
      · simp only [hp1, hp2, ↓reduceIte]; exact ThreeVal.le_t _
      · simp only [hp1, hp2, ↓reduceIte]
        cases hfp : f p with
        | f => exact ThreeVal.f_lt_b.le
        | b => exact le_rfl
        | t => exact (hp2 (h2 p hfp)).elim
    · simp only [hp1, ↓reduceIte]
      cases hfp : f p with
      | f => exact le_rfl
      | b => exact (hp1 (h1 p (by simp [pairEmbed, ThreeVal.piB, hfp]))).elim
      | t => exact (hp1 (h1 p (by simp [pairEmbed, ThreeVal.piB, hfp]))).elim
  · intro h
    refine ⟨fun p hne => ?_, fun p hEq => ?_⟩
    · have hp := h p
      unfold pairRight at hp
      by_contra hnp1
      simp only [hnp1, ↓reduceIte] at hp
      exact hne (le_antisymm hp (ThreeVal.f_le _))
    · have hp := h p
      unfold pairRight at hp
      rw [hEq] at hp
      by_cases hp1 : P.1 p
      · by_cases hp2 : P.2 p
        · exact hp2
        · simp only [hp1, hp2, ↓reduceIte] at hp
          exact ((not_le_of_gt ThreeVal.b_lt_t) hp).elim
      · simp only [hp1, ↓reduceIte] at hp
        exact ((not_le_of_gt ThreeVal.f_lt_t) hp).elim

theorem pairLeft_pairEmbed {W : Type*} (f : W → ThreeVal) :
    pairLeft (pairEmbed f) = f := by
  classical
  funext p
  unfold pairLeft pairEmbed ThreeVal.piB ThreeVal.piT
  cases h : f p <;> simp [h]

theorem pairRight_pairEmbed {W : Type*} (f : W → ThreeVal) :
    pairRight (pairEmbed f) = f := by
  classical
  funext p
  unfold pairRight pairEmbed ThreeVal.piB ThreeVal.piT
  cases h : f p <;> simp [h]

/-- Two-valued paired positive-normal-form modal fixpoint logic evaluated in
the product complete lattice `(W → Prop) × (W → Prop)`. `projUpper` (`T`) maps
`(B, T) ↦ (T, T)` and `projLower` (`TB`) maps `(B, T) ↦ (B, B)`, coupling both
threshold components across arbitrary nested and alternating `μ`/`ν` fixpoints. -/
inductive PairFormula2 (Atom2 : Type u) (Var : Type v) : Type (max u v) where
  | const (bL bU : Bool) : PairFormula2 Atom2 Var
  | atom (a : Atom2) : PairFormula2 Atom2 Var
  | var (x : Var) : PairFormula2 Atom2 Var
  | and (φ ψ : PairFormula2 Atom2 Var) : PairFormula2 Atom2 Var
  | or (φ ψ : PairFormula2 Atom2 Var) : PairFormula2 Atom2 Var
  | projUpper (φ : PairFormula2 Atom2 Var) : PairFormula2 Atom2 Var
  | projLower (φ : PairFormula2 Atom2 Var) : PairFormula2 Atom2 Var
  | boxAll (φ : PairFormula2 Atom2 Var) : PairFormula2 Atom2 Var
  | diaSome (φ : PairFormula2 Atom2 Var) : PairFormula2 Atom2 Var
  | existsQuorum (φ : PairFormula2 Atom2 Var) : PairFormula2 Atom2 Var
  | contraQuorum (φ : PairFormula2 Atom2 Var) : PairFormula2 Atom2 Var
  | localBox (φ : PairFormula2 Atom2 Var) : PairFormula2 Atom2 Var
  | localDia (φ : PairFormula2 Atom2 Var) : PairFormula2 Atom2 Var
  | mu (x : Var) (body : PairFormula2 Atom2 Var) : PairFormula2 Atom2 Var
  | nu (x : Var) (body : PairFormula2 Atom2 Var) : PairFormula2 Atom2 Var

namespace PairFormula2

variable {Atom2 : Type u} {Var : Type v}

/-- Denotational semantics of paired two-valued fixpoint logic in the complete
lattice `(W → Prop) × (W → Prop)`. -/
noncomputable def evalPair2Hom [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom2 → (W → Prop) × (W → Prop)) :
    PairFormula2 Atom2 Var → ((Var → (W → Prop) × (W → Prop)) →o (W → Prop) × (W → Prop))
  | .const bL bU => OrderHom.const _ (fun _ => bL = true, fun _ => bU = true)
  | .atom a => OrderHom.const _ (val a)
  | .var x =>
    { toFun := fun env => env x
      monotone' := fun _ _ h => h x }
  | .and φ ψ =>
    let f := evalPair2Hom T val φ
    let g := evalPair2Hom T val ψ
    { toFun := fun env =>
        (fun p => (f env).1 p ∧ (g env).1 p, fun p => (f env).2 p ∧ (g env).2 p)
      monotone' := fun _ _ h =>
        ⟨fun p hp => ⟨(f.monotone h).1 p hp.1, (g.monotone h).1 p hp.2⟩,
         fun p hp => ⟨(f.monotone h).2 p hp.1, (g.monotone h).2 p hp.2⟩⟩ }
  | .or φ ψ =>
    let f := evalPair2Hom T val φ
    let g := evalPair2Hom T val ψ
    { toFun := fun env =>
        (fun p => (f env).1 p ∨ (g env).1 p, fun p => (f env).2 p ∨ (g env).2 p)
      monotone' := fun _ _ h =>
        ⟨fun p hp => hp.elim (fun h1 => Or.inl ((f.monotone h).1 p h1))
            (fun h2 => Or.inr ((g.monotone h).1 p h2)),
         fun p hp => hp.elim (fun h1 => Or.inl ((f.monotone h).2 p h1))
            (fun h2 => Or.inr ((g.monotone h).2 p h2))⟩ }
  | .projUpper φ =>
    let f := evalPair2Hom T val φ
    { toFun := fun env => ((f env).2, (f env).2)
      monotone' := fun _ _ h => ⟨(f.monotone h).2, (f.monotone h).2⟩ }
  | .projLower φ =>
    let f := evalPair2Hom T val φ
    { toFun := fun env => ((f env).1, (f env).1)
      monotone' := fun _ _ h => ⟨(f.monotone h).1, (f.monotone h).1⟩ }
  | .boxAll φ =>
    let f := evalPair2Hom T val φ
    { toFun := fun env => (fun _ => ∀ q, (f env).1 q, fun _ => ∀ q, (f env).2 q)
      monotone' := fun _ _ h =>
        ⟨fun _ hall q => (f.monotone h).1 q (hall q),
         fun _ hall q => (f.monotone h).2 q (hall q)⟩ }
  | .diaSome φ =>
    let f := evalPair2Hom T val φ
    { toFun := fun env => (fun _ => ∃ q, (f env).1 q, fun _ => ∃ q, (f env).2 q)
      monotone' := fun _ _ h =>
        ⟨fun _ ⟨q, hq⟩ => ⟨q, (f.monotone h).1 q hq⟩,
         fun _ ⟨q, hq⟩ => ⟨q, (f.monotone h).2 q hq⟩⟩ }
  | .existsQuorum φ =>
    let f := evalPair2Hom T val φ
    { toFun := fun env =>
        (fun _ => ∃ Q, T.Quorum Q ∧ ∀ q ∈ Q, (f env).1 q,
         fun _ => ∃ Q, T.Quorum Q ∧ ∀ q ∈ Q, (f env).2 q)
      monotone' := fun _ _ h =>
        ⟨fun _ ⟨Q, hQ, hall⟩ => ⟨Q, hQ, fun q hq => (f.monotone h).1 q (hall q hq)⟩,
         fun _ ⟨Q, hQ, hall⟩ => ⟨Q, hQ, fun q hq => (f.monotone h).2 q (hall q hq)⟩⟩ }
  | .contraQuorum φ =>
    let f := evalPair2Hom T val φ
    { toFun := fun env =>
        (fun _ => ∀ Q, T.Quorum Q → ∃ q ∈ Q, (f env).1 q,
         fun _ => ∀ Q, T.Quorum Q → ∃ q ∈ Q, (f env).2 q)
      monotone' := fun _ _ h =>
        ⟨fun _ hall Q hQ =>
            let ⟨q, hq, hf⟩ := hall Q hQ
            ⟨q, hq, (f.monotone h).1 q hf⟩,
         fun _ hall Q hQ =>
            let ⟨q, hq, hf⟩ := hall Q hQ
            ⟨q, hq, (f.monotone h).2 q hf⟩⟩ }
  | .localBox φ =>
    let f := evalPair2Hom T val φ
    { toFun := fun env =>
        (fun p => ∃ U, T.Neighborhood p U ∧ ∀ q ∈ U, (f env).1 q,
         fun p => ∃ U, T.Neighborhood p U ∧ ∀ q ∈ U, (f env).2 q)
      monotone' := fun _ _ h =>
        ⟨fun p ⟨U, hU, hall⟩ => ⟨U, hU, fun q hq => (f.monotone h).1 q (hall q hq)⟩,
         fun p ⟨U, hU, hall⟩ => ⟨U, hU, fun q hq => (f.monotone h).2 q (hall q hq)⟩⟩ }
  | .localDia φ =>
    let f := evalPair2Hom T val φ
    { toFun := fun env =>
        (fun p => ∀ U, T.Neighborhood p U → ∃ q ∈ U, (f env).1 q,
         fun p => ∀ U, T.Neighborhood p U → ∃ q ∈ U, (f env).2 q)
      monotone' := fun _ _ h =>
        ⟨fun p hall U hU =>
            let ⟨q, hq, hf⟩ := hall U hU
            ⟨q, hq, (f.monotone h).1 q hf⟩,
         fun p hall U hU =>
            let ⟨q, hq, hf⟩ := hall U hU
            ⟨q, hq, (f.monotone h).2 q hf⟩⟩ }
  | .mu x body =>
    let f := evalPair2Hom T val body
    { toFun := fun env =>
        OrderHom.lfp
          { toFun := fun X => f (Function.update env x X)
            monotone' := fun _ _ hX => f.monotone (Formula.update_mono_gen hX) }
      monotone' := fun env₁ env₂ h => by
        apply OrderHom.lfp_le
        refine le_trans ?_ (OrderHom.map_lfp _).le
        exact f.monotone fun y => by
          by_cases hy : y = x
          · subst hy; simp
          · simp [Function.update, hy, h y] }
  | .nu x body =>
    let f := evalPair2Hom T val body
    { toFun := fun env =>
        OrderHom.gfp
          { toFun := fun X => f (Function.update env x X)
            monotone' := fun _ _ hX => f.monotone (Formula.update_mono_gen hX) }
      monotone' := fun env₁ env₂ h => by
        apply OrderHom.le_gfp
        refine le_trans (OrderHom.map_gfp _).ge ?_
        exact f.monotone fun y => by
          by_cases hy : y = x
          · subst hy; simp
          · simp [Function.update, hy, h y] }

/-- Pointwise evaluation of paired two-valued fixpoint logic. -/
noncomputable abbrev evalPair2 [DecidableEq Var] {W : Type*} (T : ArbitrarySemitopology W)
    (val : Atom2 → (W → Prop) × (W → Prop)) (env : Var → (W → Prop) × (W → Prop))
    (φ : PairFormula2 Atom2 Var) : (W → Prop) × (W → Prop) :=
  evalPair2Hom T val φ env

end PairFormula2

variable {Atom : Type u} {Var : Type v}

/-- Paired two-threshold atomic valuation on signed literals `Atom ⊕ Atom`. -/
def valPair {W : Type*} (val : Atom → W → ThreeVal) :
    Atom ⊕ Atom → (W → Prop) × (W → Prop)
  | .inl a => (valThresholdB val (.inl a), valThresholdT val (.inl a))
  | .inr a => (valThresholdB val (.inr a), valThresholdT val (.inr a))

/-- Full syntactic coupled two-threshold translation from ALL `Formula`
(including `isTrue` / `T` and `isValid` / `TB` across nested `μ`/`ν`) into
`PairFormula2`. -/
def translatePair : Formula Atom Var → PairFormula2 (Atom ⊕ Atom) Var
  | .const v => .const (decide (v ≠ .f)) (decide (v = .t))
  | .atom a => .atom (.inl a)
  | .negAtom a => .atom (.inr a)
  | .var x => .var x
  | .and φ ψ => .and (translatePair φ) (translatePair ψ)
  | .or φ ψ => .or (translatePair φ) (translatePair ψ)
  | .isTrue φ => .projUpper (translatePair φ)
  | .isValid φ => .projLower (translatePair φ)
  | .boxAll φ => .boxAll (translatePair φ)
  | .diaSome φ => .diaSome (translatePair φ)
  | .existsQuorum φ => .existsQuorum (translatePair φ)
  | .contraQuorum φ => .contraQuorum (translatePair φ)
  | .localBox φ => .localBox (translatePair φ)
  | .localDia φ => .localDia (translatePair φ)
  | .mu x body => .mu x (translatePair body)
  | .nu x body => .nu x (translatePair body)

/-- Exact paired two-threshold faithfulness for EVERY `Formula` — including
`isTrue` (`T`), `isValid` (`TB`), and arbitrary nested/alternating `μ`/`ν`. -/
theorem pairEmbed_eval_eq_evalPair2 [DecidableEq Var] {W : Type*}
    (T : ArbitrarySemitopology W) (val : Atom → W → ThreeVal)
    (env : Var → W → ThreeVal) (φ : Formula Atom Var) :
    pairEmbed (Formula.eval T val env φ) =
      PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ) := by
  induction φ generalizing env with
  | const v =>
    apply Prod.ext <;> funext _ <;>
      exact propext (by simp [pairEmbed, ThreeVal.piB, ThreeVal.piT, Formula.eval,
        Formula.evalHom, PairFormula2.evalPair2, PairFormula2.evalPair2Hom, translatePair])
  | atom a => rfl
  | negAtom a =>
    apply Prod.ext
    · funext p; exact propext (ThreeVal.kNot_ne_f_iff (val a p))
    · funext p; exact propext (ThreeVal.kNot_eq_t_iff (val a p))
  | var x => rfl
  | and φ ψ ih₁ ih₂ =>
    have h₁ := ih₁ env
    have h₂ := ih₂ env
    apply Prod.ext
    · funext p
      have h1 := congrFun (congrArg Prod.fst h₁) p
      have h2 := congrFun (congrArg Prod.fst h₂) p
      apply propext
      change ThreeVal.kAnd (Formula.eval T val env φ p) (Formula.eval T val env ψ p) ≠ .f ↔
        (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).1 p ∧
        (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair ψ)).1 p
      rw [ThreeVal.kAnd_ne_f_iff, ← h1, ← h2]; rfl
    · funext p
      have h1 := congrFun (congrArg Prod.snd h₁) p
      have h2 := congrFun (congrArg Prod.snd h₂) p
      apply propext
      change ThreeVal.kAnd (Formula.eval T val env φ p) (Formula.eval T val env ψ p) = .t ↔
        (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).2 p ∧
        (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair ψ)).2 p
      rw [ThreeVal.kAnd_eq_t_iff, ← h1, ← h2]; rfl
  | or φ ψ ih₁ ih₂ =>
    have h₁ := ih₁ env
    have h₂ := ih₂ env
    apply Prod.ext
    · funext p
      have h1 := congrFun (congrArg Prod.fst h₁) p
      have h2 := congrFun (congrArg Prod.fst h₂) p
      apply propext
      change ThreeVal.kOr (Formula.eval T val env φ p) (Formula.eval T val env ψ p) ≠ .f ↔
        (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).1 p ∨
        (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair ψ)).1 p
      rw [ThreeVal.kOr_ne_f_iff, ← h1, ← h2]; rfl
    · funext p
      have h1 := congrFun (congrArg Prod.snd h₁) p
      have h2 := congrFun (congrArg Prod.snd h₂) p
      apply propext
      change ThreeVal.kOr (Formula.eval T val env φ p) (Formula.eval T val env ψ p) = .t ↔
        (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).2 p ∨
        (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair ψ)).2 p
      rw [ThreeVal.kOr_eq_t_iff, ← h1, ← h2]; rfl
  | isTrue φ ih =>
    have h := ih env
    apply Prod.ext
    · funext p
      have h2 := congrFun (congrArg Prod.snd h) p
      apply propext
      change ThreeVal.T (Formula.eval T val env φ p) ≠ .f ↔
        (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).2 p
      rw [ThreeVal.T_ne_f_iff, ← h2]; rfl
    · funext p
      have h2 := congrFun (congrArg Prod.snd h) p
      apply propext
      change ThreeVal.T (Formula.eval T val env φ p) = .t ↔
        (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).2 p
      rw [ThreeVal.T_eq_t_iff, ← h2]; rfl
  | isValid φ ih =>
    have h := ih env
    apply Prod.ext
    · funext p
      have h1 := congrFun (congrArg Prod.fst h) p
      apply propext
      change ThreeVal.TB (Formula.eval T val env φ p) ≠ .f ↔
        (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).1 p
      rw [ThreeVal.TB_ne_f_iff, ← h1]; rfl
    · funext p
      have h1 := congrFun (congrArg Prod.fst h) p
      apply propext
      change ThreeVal.TB (Formula.eval T val env φ p) = .t ↔
        (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).1 p
      rw [ThreeVal.TB_eq_t_iff, ← h1]; rfl
  | boxAll φ ih =>
    have h := ih env
    apply Prod.ext
    · funext _; apply propext
      change all (Formula.eval T val env φ) ≠ .f ↔
        ∀ q, (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).1 q
      rw [all_ne_f_iff, ← congrArg Prod.fst h]; rfl
    · funext _; apply propext
      change all (Formula.eval T val env φ) = .t ↔
        ∀ q, (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).2 q
      rw [all_eq_t_iff, ← congrArg Prod.snd h]; rfl
  | diaSome φ ih =>
    have h := ih env
    apply Prod.ext
    · funext _; apply propext
      change some (Formula.eval T val env φ) ≠ .f ↔
        ∃ q, (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).1 q
      rw [some_ne_f_iff, ← congrArg Prod.fst h]; rfl
    · funext _; apply propext
      change some (Formula.eval T val env φ) = .t ↔
        ∃ q, (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).2 q
      rw [some_eq_t_iff, ← congrArg Prod.snd h]; rfl
  | existsQuorum φ ih =>
    have h := ih env
    apply Prod.ext
    · funext _; apply propext
      change E T (Formula.eval T val env φ) ≠ .f ↔
        ∃ Q, T.Quorum Q ∧
          ∀ q ∈ Q, (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).1 q
      rw [E_ne_f_iff, ← congrArg Prod.fst h]; rfl
    · funext _; apply propext
      change E T (Formula.eval T val env φ) = .t ↔
        ∃ Q, T.Quorum Q ∧
          ∀ q ∈ Q, (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).2 q
      rw [E_eq_t_iff, ← congrArg Prod.snd h]; rfl
  | contraQuorum φ ih =>
    have h := ih env
    apply Prod.ext
    · funext _; apply propext
      change D T (Formula.eval T val env φ) ≠ .f ↔
        ∀ Q, T.Quorum Q →
          ∃ q ∈ Q, (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).1 q
      rw [D_ne_f_iff, ← congrArg Prod.fst h]; rfl
    · funext _; apply propext
      change D T (Formula.eval T val env φ) = .t ↔
        ∀ Q, T.Quorum Q →
          ∃ q ∈ Q, (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).2 q
      rw [D_eq_t_iff, ← congrArg Prod.snd h]; rfl
  | localBox φ ih =>
    have h := ih env
    apply Prod.ext
    · funext p; apply propext
      change localBox T (Formula.eval T val env φ) p ≠ .f ↔
        ∃ U, T.Neighborhood p U ∧
          ∀ q ∈ U, (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).1 q
      rw [localBox_ne_f_iff, ← congrArg Prod.fst h]; rfl
    · funext p; apply propext
      change localBox T (Formula.eval T val env φ) p = .t ↔
        ∃ U, T.Neighborhood p U ∧
          ∀ q ∈ U, (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).2 q
      rw [localBox_eq_t_iff, ← congrArg Prod.snd h]; rfl
  | localDia φ ih =>
    have h := ih env
    apply Prod.ext
    · funext p; apply propext
      change localDia T (Formula.eval T val env φ) p ≠ .f ↔
        ∀ U, T.Neighborhood p U →
          ∃ q ∈ U, (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).1 q
      rw [localDia_ne_f_iff, ← congrArg Prod.fst h]; rfl
    · funext p; apply propext
      change localDia T (Formula.eval T val env φ) p = .t ↔
        ∀ U, T.Neighborhood p U →
          ∃ q ∈ U, (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).2 q
      rw [localDia_eq_t_iff, ← congrArg Prod.snd h]; rfl
  | mu x body ih =>
    let F : (W → ThreeVal) →o (W → ThreeVal) :=
      { toFun := fun X => Formula.eval T val (Function.update env x X) body
        monotone' := fun _ _ hX => (Formula.evalHom T val body).monotone (Formula.update_mono hX) }
    let G : ((W → Prop) × (W → Prop)) →o ((W → Prop) × (W → Prop)) :=
      { toFun := fun Y =>
          PairFormula2.evalPair2 T (valPair val)
            (Function.update (fun z => pairEmbed (env z)) x Y) (translatePair body)
        monotone' := fun _ _ hY =>
          (PairFormula2.evalPair2Hom T (valPair val) (translatePair body)).monotone
            (Formula.update_mono_gen hY) }
    have hComm : ∀ X, pairEmbed (F X) = G (pairEmbed X) := by
      intro X
      have hupd : (fun z => pairEmbed (Function.update env x X z)) =
          Function.update (fun z => pairEmbed (env z)) x (pairEmbed X) := by
        funext z
        by_cases hz : z = x
        · subst hz; simp
        · simp [Function.update, hz]
      change pairEmbed (Formula.eval T val (Function.update env x X) body) =
        PairFormula2.evalPair2 T (valPair val)
          (Function.update (fun z => pairEmbed (env z)) x (pairEmbed X)) (translatePair body)
      rw [← hupd]
      exact ih (Function.update env x X)
    exact lfp_transfer_of_rightAdjoint (gc_pairEmbed_pairRight W) F G hComm
  | nu x body ih =>
    let F : (W → ThreeVal) →o (W → ThreeVal) :=
      { toFun := fun X => Formula.eval T val (Function.update env x X) body
        monotone' := fun _ _ hX => (Formula.evalHom T val body).monotone (Formula.update_mono hX) }
    let G : ((W → Prop) × (W → Prop)) →o ((W → Prop) × (W → Prop)) :=
      { toFun := fun Y =>
          PairFormula2.evalPair2 T (valPair val)
            (Function.update (fun z => pairEmbed (env z)) x Y) (translatePair body)
        monotone' := fun _ _ hY =>
          (PairFormula2.evalPair2Hom T (valPair val) (translatePair body)).monotone
            (Formula.update_mono_gen hY) }
    have hComm : ∀ X, pairEmbed (F X) = G (pairEmbed X) := by
      intro X
      have hupd : (fun z => pairEmbed (Function.update env x X z)) =
          Function.update (fun z => pairEmbed (env z)) x (pairEmbed X) := by
        funext z
        by_cases hz : z = x
        · subst hz; simp
        · simp [Function.update, hz]
      change pairEmbed (Formula.eval T val (Function.update env x X) body) =
        PairFormula2.evalPair2 T (valPair val)
          (Function.update (fun z => pairEmbed (env z)) x (pairEmbed X)) (translatePair body)
      rw [← hupd]
      exact ih (Function.update env x X)
    exact gfp_transfer_of_leftAdjoint (gc_pairLeft_pairEmbed W) F G hComm

/-- Coherence of the coupled paired two-valued translation for every `Formula`:
the upper component implies the lower component at every participant `p`. -/
theorem evalPair2_translatePair_coherent [DecidableEq Var] {W : Type*}
    (T : ArbitrarySemitopology W) (val : Atom → W → ThreeVal)
    (env : Var → W → ThreeVal) (φ : Formula Atom Var) :
    (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).2 ≤
      (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).1 := by
  rw [← pairEmbed_eval_eq_evalPair2 T val env φ]
  intro p hpt hpf
  change Formula.eval T val env φ p = .t at hpt
  rw [hpt] at hpf
  cases hpf

/-- Exact reconstruction of ANY `3μQL` formula (including `T`, `TB`, and nested
`μ`/`ν`) from its coupled two-valued `PairFormula2` translation. -/
theorem decode_evalPair2_eq_eval [DecidableEq Var] {W : Type*}
    (T : ArbitrarySemitopology W) (val : Atom → W → ThreeVal)
    (env : Var → W → ThreeVal) (φ : Formula Atom Var) (p : W) :
    ThreeVal.decode
      ⟨((PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).1 p,
        (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).2 p),
       evalPair2_translatePair_coherent T val env φ p⟩ =
      Formula.eval T val env φ p := by
  have hEq := pairEmbed_eval_eq_evalPair2 T val env φ
  have hPair :
      (⟨((PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).1 p,
         (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)).2 p),
        evalPair2_translatePair_coherent T val env φ p⟩ : ThreeVal.CoherentThreshold) =
      ThreeVal.encode (Formula.eval T val env φ p) := by
    apply Subtype.ext
    apply Prod.ext
    · exact (congrFun (congrArg Prod.fst hEq) p).symm
    · exact (congrFun (congrArg Prod.snd hEq) p).symm
  rw [hPair, ThreeVal.decode_encode]

theorem pairLeft_evalPair2_eq_eval [DecidableEq Var] {W : Type*}
    (T : ArbitrarySemitopology W) (val : Atom → W → ThreeVal)
    (env : Var → W → ThreeVal) (φ : Formula Atom Var) :
    pairLeft (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)) =
      Formula.eval T val env φ := by
  rw [← pairEmbed_eval_eq_evalPair2, pairLeft_pairEmbed]

theorem pairRight_evalPair2_eq_eval [DecidableEq Var] {W : Type*}
    (T : ArbitrarySemitopology W) (val : Atom → W → ThreeVal)
    (env : Var → W → ThreeVal) (φ : Formula Atom Var) :
    pairRight (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x)) (translatePair φ)) =
      Formula.eval T val env φ := by
  rw [← pairEmbed_eval_eq_evalPair2, pairRight_pairEmbed]

end CoupledPairTranslation

end Fixpoints

/-! ## Positive and Negative Controls -/

namespace Controls

/-- Positive control: for `n = 4, f = 1, q = 3`, `SafeIntersect` holds against
all fault sets of size `≤ 1`, and every 2-element subset is a contraquorum. -/
theorem four_one_three_safe_and_contraquorum :
    let T := thresholdSemitopology (Fin 4) 3 (by decide) (by decide)
    T.SafeIntersect (boundedFaults (Fin 4) 1) ∧
      ∀ C : Finset (Fin 4), C.card = 2 → T.IsContraquorum (C : Set (Fin 4)) := by
  constructor
  · simpa using thresholdSemitopology_safeIntersect (V := Fin 4) 1 (by decide)
  · intro C hC
    rw [thresholdSemitopology_contraquorum_iff, Set.ncard_coe_finset, hC]
    decide

/-- Negative control 1: for `n = 4, f = 1, q = 2`, `SafeIntersect` fails,
witnessed explicitly by quorums `{0, 1}` and `{0, 2}` meeting only at faulty node `0`. -/
theorem four_one_two_fails_safeIntersect :
    ¬ (thresholdSemitopology (Fin 4) 2 (by decide) (by decide)).SafeIntersect
        (boundedFaults (Fin 4) 1) := by
  intro hSafe
  let Q₁ : Finset (Fin 4) := {0, 1}
  let Q₂ : Finset (Fin 4) := {0, 2}
  let B : Finset (Fin 4) := {0}
  have hQ₁ : (thresholdSemitopology (Fin 4) 2 (by decide) (by decide)).Quorum (Q₁ : Set (Fin 4)) :=
    (thresholdSemitopology_quorum_finset_iff (by decide) (by decide) Q₁).mpr (by decide)
  have hQ₂ : (thresholdSemitopology (Fin 4) 2 (by decide) (by decide)).Quorum (Q₂ : Set (Fin 4)) :=
    (thresholdSemitopology_quorum_finset_iff (by decide) (by decide) Q₂).mpr (by decide)
  have hB : (B : Set (Fin 4)) ∈ boundedFaults (Fin 4) 1 := by
    change ((B : Set (Fin 4))).ncard ≤ 1
    rw [Set.ncard_coe_finset]
    decide
  rcases hSafe _ _ hQ₁ hQ₂ _ hB with ⟨v, ⟨hv₁, hv₂⟩, hvB⟩
  fin_cases v <;> simp [Q₁, Q₂, B] at hv₁ hv₂ hvB

/-- Negative control 2: an incoherent two-threshold pair `(L_b = False, L_t = True)`
has no representing `ThreeVal` element, showing coherence `L_t → L_b` is strictly necessary. -/
theorem incoherent_threshold_unrealizable :
    ¬ ∃ v : ThreeVal, (v ≠ .f ↔ False) ∧ (v = .t ↔ True) := by
  rintro ⟨v, hLb, hLt⟩
  have hvt : v = .t := hLt.mpr trivial
  have hvf : v ≠ .f := by simp [hvt]
  exact hLb.mp hvf

/-- Negative control 3: the 2-of-3 threshold semitopology on `Fin 3` is an
`ArbitrarySemitopology` in which the intersection of two quorums is not actionable,
witnessing that semitopologies strictly generalize topologies. -/
theorem threshold_three_two_not_intersection_closed :
    let T := thresholdSemitopology (Fin 3) 2 (by decide) (by decide)
    let Q₁ : Set (Fin 3) := ({0, 1} : Finset (Fin 3))
    let Q₂ : Set (Fin 3) := ({0, 2} : Finset (Fin 3))
    T.Quorum Q₁ ∧ T.Quorum Q₂ ∧ ¬ T.actionable (Q₁ ∩ Q₂) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (thresholdSemitopology_quorum_finset_iff (by decide) (by decide) {0, 1}).mpr (by decide)
  · exact (thresholdSemitopology_quorum_finset_iff (by decide) (by decide) {0, 2}).mpr (by decide)
  · intro hAct
    have hEq : (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) ∩
        (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) = (({0} : Finset (Fin 3)) : Set (Fin 3)) := by
      ext i
      fin_cases i <;> simp
    rw [hEq] at hAct
    rcases hAct with hEmpty | hCard
    · have : (0 : Fin 3) ∈ (({0} : Finset (Fin 3)) : Set (Fin 3)) := by simp
      rw [hEmpty] at this
      exact this
    · rw [Set.ncard_coe_finset] at hCard
      exact absurd hCard (by decide)

/-- Fixpoint separation control: on the 2-of-3 semitopology over `Fin 3`,
`μ x. E x` evaluates to `.f` whereas `ν x. E x` evaluates to `.t`. -/
theorem mu_ne_nu_coalition_fixpoint :
    let T := thresholdSemitopology (Fin 3) 2 (by decide) (by decide)
    let val : Unit → Fin 3 → ThreeVal := fun _ _ => .f
    let env : Unit → Fin 3 → ThreeVal := fun _ _ => .b
    let φMu : Formula Unit Unit := .mu () (.existsQuorum (.var ()))
    let φNu : Formula Unit Unit := .nu () (.existsQuorum (.var ()))
    Formula.eval T val env φMu 0 = ThreeVal.f ∧
      Formula.eval T val env φNu 0 = ThreeVal.t ∧
      Formula.eval T val env φMu ≠ Formula.eval T val env φNu := by
  intro T val env φMu φNu
  have hMuLe : Formula.eval T val env φMu ≤ fun _ => ThreeVal.f := by
    apply Formula.eval_mu_induction
    intro p
    change E T (fun _ => ThreeVal.f) ≤ ThreeVal.f
    by_contra hNotLe
    have hNe : E T (fun _ => ThreeVal.f) ≠ .f := by
      intro hEq; rw [hEq] at hNotLe; exact hNotLe le_rfl
    rcases (E_ne_f_iff T (fun _ => ThreeVal.f)).mp hNe with ⟨Q, ⟨⟨q, hqQ⟩, _⟩, hall⟩
    exact hall q hqQ rfl
  have hMuEq : Formula.eval T val env φMu 0 = ThreeVal.f :=
    le_antisymm (hMuLe 0) (ThreeVal.f_le _)
  have hNuGe : (fun _ => ThreeVal.t) ≤ Formula.eval T val env φNu := by
    apply Formula.eval_nu_coinduction
    intro p
    change ThreeVal.t ≤ E T (fun _ => ThreeVal.t)
    have hEt : E T (fun _ => ThreeVal.t) = .t :=
      (E_eq_t_iff T (fun _ => ThreeVal.t)).mpr
        ⟨Set.univ, ⟨⟨0, Set.mem_univ 0⟩, T.actionable_univ⟩, fun _ _ => rfl⟩
    rw [hEt]
  have hNuEq : Formula.eval T val env φNu 0 = ThreeVal.t :=
    le_antisymm (ThreeVal.le_t _) (hNuGe 0)
  refine ⟨hMuEq, hNuEq, ?_⟩
  intro hEq
  have h0 := congrFun hEq 0
  rw [hMuEq, hNuEq] at h0
  cases h0

/-- Fixpoint knowledge-refinement control: for `φ := μ x. a ∨ E x` on the 2-of-3
semitopology over `Fin 3`, refining `a` from `{0 ↦ t, 1 ↦ b, 2 ↦ b}` to constant `t`
sharpens the fixpoint value at node `1` from `b` to `t` along `KnowledgeLe`. -/
theorem fixpoint_knowledge_refinement_control :
    let T := thresholdSemitopology (Fin 3) 2 (by decide) (by decide)
    let val₁ : Unit → Fin 3 → ThreeVal := fun _ p => if p = 0 then .t else .b
    let val₂ : Unit → Fin 3 → ThreeVal := fun _ _ => .t
    let env : Unit → Fin 3 → ThreeVal := fun _ _ => .b
    let φ : Formula Unit Unit := .mu () (.or (.atom ()) (.existsQuorum (.var ())))
    Formula.eval T val₁ env φ 1 = ThreeVal.b ∧
      Formula.eval T val₂ env φ 1 = ThreeVal.t ∧
      ThreeVal.KnowledgeLe (Formula.eval T val₁ env φ 1) (Formula.eval T val₂ env φ 1) := by
  intro T val₁ val₂ env φ
  have hRef : ∀ a p, ThreeVal.KnowledgeLe (val₁ a p) (val₂ a p) := by
    intro _ p
    by_cases hp : p = 0 <;> simp [val₁, val₂, hp, ThreeVal.KnowledgeLe]
  -- Upper bound on eval₁: `val₁ ()` is itself a pre-fixpoint because no 2-of-3 quorum is all `.t`.
  have h₁Le : Formula.eval T val₁ env φ ≤ val₁ () := by
    apply Formula.eval_mu_induction
    intro p
    change ThreeVal.kOr (val₁ () p) (E T (val₁ ())) ≤ val₁ () p
    have hENotT : E T (val₁ ()) ≠ .t := by
      intro hEt
      rcases (E_eq_t_iff T (val₁ ())).mp hEt with ⟨Q, hQ, hall⟩
      have hcard : 2 ≤ Q.ncard := (thresholdSemitopology_quorum_iff (by decide) (by decide) Q).mp hQ
      have hSub : Q ⊆ ({0} : Set (Fin 3)) := by
        intro q hq
        have hqt := hall q hq
        simp only [Set.mem_singleton_iff]
        by_contra hne
        simp [val₁, hne] at hqt
      have hLe := Set.ncard_le_ncard hSub (Set.toFinite _)
      rw [Set.ncard_singleton] at hLe
      omega
    have hEleB : E T (val₁ ()) ≤ .b := by
      cases hE : E T (val₁ ()) with
      | f => exact ThreeVal.f_lt_b.le
      | b => exact le_rfl
      | t => exact (hENotT hE).elim
    by_cases hp : p = 0
    · simp [val₁, hp, ThreeVal.le_t]
    · simp only [val₁, hp, ↓reduceIte]
      rw [ThreeVal.kOr_eq_sup]
      exact sup_le le_rfl hEleB
  -- Lower bound on eval₁: unfolding gives `val₁ () 1 ≤ eval₁ 1`, so `b ≤ eval₁ 1`.
  have h₁Ge : val₁ () 1 ≤ Formula.eval T val₁ env φ 1 := by
    have hunf := congrFun (Formula.eval_mu_unfold T val₁ env () (.or (.atom ()) (.existsQuorum (.var ())))) 1
    rw [← hunf]
    change val₁ () 1 ≤ ThreeVal.kOr (val₁ () 1) (E T (Formula.eval T val₁ env φ))
    rw [ThreeVal.kOr_eq_sup]
    exact le_sup_left
  have h₁Eq : Formula.eval T val₁ env φ 1 = ThreeVal.b :=
    le_antisymm (by simpa [val₁] using h₁Le 1) (by simpa [val₁] using h₁Ge)
  -- Value under sharpened valuation `val₂`: unfolding gives `t ≤ eval₂ 1`.
  have h₂Ge : ThreeVal.t ≤ Formula.eval T val₂ env φ 1 := by
    have hunf := congrFun (Formula.eval_mu_unfold T val₂ env () (.or (.atom ()) (.existsQuorum (.var ())))) 1
    rw [← hunf]
    change ThreeVal.t ≤ ThreeVal.kOr (val₂ () 1) (E T (Formula.eval T val₂ env φ))
    simp [val₂, ThreeVal.kOr]
  have h₂Eq : Formula.eval T val₂ env φ 1 = ThreeVal.t :=
    le_antisymm (ThreeVal.le_t _) h₂Ge
  exact ⟨h₁Eq, h₂Eq,
    Formula.eval_knowledge_mono T hRef (fun _ _ => ThreeVal.knowledgeLe_refl _) φ
      ⟨trivial, trivial⟩ 1⟩

/-- Separation control on an infinite carrier (`ℕ`): the co-finite-or-finite
style binary-union semitopology `U.Finite ∨ U = Set.univ` is a valid
`Mettapedia.PLN.WorldModel.Semitopology ℕ`, yet its actionable sets are NOT
closed under arbitrary `sUnion` (the union of even singletons `{2n}` is infinite
and omits `1`). Thus `ArbitrarySemitopology` strictly strengthens
`PLNSemitopology` on infinite carriers while coinciding on finite ones. -/
theorem plnSemitopology_not_sUnion_closed :
    ∃ (T : Mettapedia.PLN.WorldModel.Semitopology ℕ) (ℱ : Set (Set ℕ)),
      (∀ U ∈ ℱ, T.actionable U) ∧ ¬ T.actionable (⋃₀ ℱ) := by
  let T : Mettapedia.PLN.WorldModel.Semitopology ℕ :=
    { actionable := fun U => U.Finite ∨ U = Set.univ
      actionable_empty := Or.inl Set.finite_empty
      actionable_univ := Or.inr rfl
      actionable_union := by
        intro U W hU hW
        rcases hU with hU | rfl
        · rcases hW with hW | rfl
          · exact Or.inl (hU.union hW)
          · exact Or.inr (Set.union_univ U)
        · exact Or.inr (Set.univ_union W) }
  let ℱ : Set (Set ℕ) := { U : Set ℕ | ∃ n : ℕ, U = ({2 * n} : Set ℕ) }
  refine ⟨T, ℱ, ?_, ?_⟩
  · rintro U ⟨n, rfl⟩
    exact Or.inl (Set.finite_singleton (2 * n))
  · rintro (hFin | hUniv)
    · let s : Finset ℕ := hFin.toFinset
      let m : ℕ := s.sup id
      have hMem : 2 * (m + 1) ∈ ⋃₀ ℱ :=
        Set.mem_sUnion.mpr ⟨{2 * (m + 1)}, ⟨m + 1, rfl⟩, Set.mem_singleton _⟩
      have hInS : 2 * (m + 1) ∈ s := hFin.mem_toFinset.mpr hMem
      have hLe : 2 * (m + 1) ≤ m := Finset.le_sup (f := id) hInS
      omega
    · have h1 : (1 : ℕ) ∈ ⋃₀ ℱ := by rw [hUniv]; exact Set.mem_univ 1
      rcases Set.mem_sUnion.mp h1 with ⟨U, ⟨n, rfl⟩, h1U⟩
      have hEq : (1 : ℕ) = 2 * n := Set.mem_singleton_iff.mp h1U
      omega

/-- Positive and negative 3-twining control: `3`-of-`4` is 3-twined whereas
`2`-of-`3` is intertwined (2-twined) but NOT 3-twined. -/
theorem three_twined_separation_control :
    (thresholdSemitopology (Fin 4) 3 (by decide) (by decide)).Is3Twined ∧
    (thresholdSemitopology (Fin 3) 2 (by decide) (by decide)).Intertwined ∧
    ¬ (thresholdSemitopology (Fin 3) 2 (by decide) (by decide)).Is3Twined := by
  refine ⟨?_, ?_, ?_⟩
  · exact (thresholdSemitopology_is3Twined_iff (by decide) (by decide)).mpr (by decide)
  · rw [← ArbitrarySemitopology.isNTwined_two_iff_intertwined]
    exact (thresholdSemitopology_isNTwined_iff (by decide) (by decide) (k := 2) (by decide)).mpr
      (by decide)
  · rw [thresholdSemitopology_is3Twined_iff (by decide) (by decide)]
    decide

/-- Negative control for `2512.21137v2` Remark 2.3.8(2): on the empty carrier,
`D T (fun _ => .f) = .t` is valid whereas `some (fun _ => .f) = .f` is invalid,
explaining why `valid_some_of_valid_D` requires `[Nonempty V]`. -/
theorem empty_carrier_D_valid_some_invalid :
    let T : ArbitrarySemitopology Empty :=
      { actionable := fun _ => True
        actionable_empty := trivial
        actionable_univ := trivial
        actionable_sUnion := fun _ _ => trivial }
    ThreeVal.Valid (D T (fun _ => .f)) ∧ ¬ ThreeVal.Valid (some (fun _ : Empty => .f)) := by
  intro T
  constructor
  · have hD : D T (fun _ => .f) = .t :=
      (D_eq_t_iff T _).mpr fun Q hQ => hQ.1.elim fun e _ => e.elim
    rw [hD]; exact ThreeVal.valid_t
  · intro hS
    rcases (some_ne_f_iff (fun _ : Empty => .f)).mp hS with ⟨e, _⟩
    exact e.elim

/-- Negative control: `eval_knowledge_mono` fails once `isTrue` (`T`) is allowed
in `Formula`. -/
theorem isTrue_not_knowledge_mono :
    let T := thresholdSemitopology (Fin 3) 2 (by decide) (by decide)
    let val₁ : Unit → Fin 3 → ThreeVal := fun _ _ => .b
    let val₂ : Unit → Fin 3 → ThreeVal := fun _ _ => .t
    let env : Unit → Fin 3 → ThreeVal := fun _ _ => .b
    let φ : Formula Unit Unit := .isTrue (.atom ())
    (∀ a p, ThreeVal.KnowledgeLe (val₁ a p) (val₂ a p)) ∧
      ¬ ThreeVal.KnowledgeLe (Formula.eval T val₁ env φ 0) (Formula.eval T val₂ env φ 0) := by
  intro T val₁ val₂ env φ
  refine ⟨fun _ _ => ThreeVal.knowledgeLe_b_left _, ?_⟩
  change ¬ ThreeVal.KnowledgeLe (ThreeVal.T .b) (ThreeVal.T .t)
  simp [ThreeVal.T, ThreeVal.KnowledgeLe]

/-- Coupled two-threshold fixpoint control WITH `isTrue` (`T`) and `isValid` (`TB`),
including nested alternating `ν`/`μ`:
on the 2-of-3 semitopology with `a = (t, b, b)`:
- `φT := μ x. T (a ∨ E x)` drops node `1` to `f` (threshold crossing `piT → piB`);
- `φTB := μ x. a ∨ TB (E x)` lifts node `1` to `t` (threshold crossing `piB → piT`);
- `φNest := ν y. y ∧ T (a ∨ μ x. a ∨ E x)` evaluates to `(t, f, f)`;
and `decode_evalPair2_eq_eval` recovers every evaluation exactly from the
two-valued product lattice `PairFormula2`. -/
theorem coupled_fixpoint_with_isTrue_and_isValid_control :
    let T := thresholdSemitopology (Fin 3) 2 (by decide) (by decide)
    let val : Unit → Fin 3 → ThreeVal := fun _ p => if p = 0 then .t else .b
    let env : Fin 2 → Fin 3 → ThreeVal := fun _ _ => .b
    let φT : Formula Unit (Fin 2) :=
      .mu 0 (.isTrue (.or (.atom ()) (.existsQuorum (.var 0))))
    let φTB : Formula Unit (Fin 2) :=
      .mu 0 (.or (.atom ()) (.isValid (.existsQuorum (.var 0))))
    let φNest : Formula Unit (Fin 2) :=
      .nu 0 (.and (.var 0)
        (.isTrue (.or (.atom ()) (.mu 1 (.or (.atom ()) (.existsQuorum (.var 1)))))))
    Formula.eval T val env φT 0 = .t ∧
    Formula.eval T val env φT 1 = .f ∧
    Formula.eval T val env φTB 1 = .t ∧
    Formula.eval T val env φNest 0 = .t ∧
    Formula.eval T val env φNest 1 = .f ∧
    pairLeft (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x))
      (translatePair φNest)) 0 = .t ∧
    pairLeft (PairFormula2.evalPair2 T (valPair val) (fun x => pairEmbed (env x))
      (translatePair φNest)) 1 = .f := by
  intro T val env φT φTB φNest
  -- 1. `φT`: `X₀ = (t, f, f)` is a pre-fixpoint.
  let X₀ : Fin 3 → ThreeVal := fun p => if p = 0 then .t else .f
  have hEX₀ : E T X₀ = .f := by
    by_contra hne
    rcases (E_ne_f_iff T X₀).mp hne with ⟨Q, hQ, hall⟩
    have hcard : 2 ≤ Q.ncard := (thresholdSemitopology_quorum_iff (by decide) (by decide) Q).mp hQ
    have hSub : Q ⊆ ({0} : Set (Fin 3)) := by
      intro q hq
      have hqne := hall q hq
      simp only [Set.mem_singleton_iff]
      by_contra hne0
      simp [X₀, hne0] at hqne
    have hLe := Set.ncard_le_ncard hSub (Set.toFinite _)
    rw [Set.ncard_singleton] at hLe
    omega
  have hφTLe : Formula.eval T val env φT ≤ X₀ := by
    apply Formula.eval_mu_induction
    intro p
    change ThreeVal.T (ThreeVal.kOr (val () p) (E T X₀)) ≤ X₀ p
    rw [hEX₀]
    fin_cases p <;> decide
  have hφT0 : Formula.eval T val env φT 0 = .t := by
    apply le_antisymm (ThreeVal.le_t _)
    have hunf := congrFun (Formula.eval_mu_unfold T val env 0
      (.isTrue (.or (.atom ()) (.existsQuorum (.var 0))))) 0
    rw [← hunf]
    change ThreeVal.t ≤ ThreeVal.T (ThreeVal.kOr (val () 0) (E T (Formula.eval T val env φT)))
    simp [val, ThreeVal.kOr, ThreeVal.T]
  have hφT1 : Formula.eval T val env φT 1 = .f :=
    le_antisymm (by simpa [X₀] using hφTLe 1) (ThreeVal.f_le _)
  -- 2. `φTB`: unfolding gives `val () ≤ φTB`, hence `E φTB ≠ f`, hence `TB (E φTB) = t`.
  have hφTB_ge_val : val () ≤ Formula.eval T val env φTB := by
    intro p
    have hunf := congrFun (Formula.eval_mu_unfold T val env 0
      (.or (.atom ()) (.isValid (.existsQuorum (.var 0))))) p
    rw [← hunf]
    change val () p ≤ ThreeVal.kOr (val () p) (ThreeVal.TB (E T (Formula.eval T val env φTB)))
    rw [ThreeVal.kOr_eq_sup]
    exact le_sup_left
  have hEφTB_ne_f : E T (Formula.eval T val env φTB) ≠ .f := by
    refine (E_ne_f_iff T _).mpr ⟨Set.univ, ⟨⟨0, Set.mem_univ 0⟩, T.actionable_univ⟩, fun p _ => ?_⟩
    have hp := hφTB_ge_val p
    have hvp : (ThreeVal.b : ThreeVal) ≤ val () p := by fin_cases p <;> decide
    exact (ThreeVal.b_le_iff_ne_f _).mp (le_trans hvp hp)
  have hTB_eq_t : ThreeVal.TB (E T (Formula.eval T val env φTB)) = .t :=
    (ThreeVal.TB_eq_t_iff _).mpr hEφTB_ne_f
  have hφTB1 : Formula.eval T val env φTB 1 = .t := by
    apply le_antisymm (ThreeVal.le_t _)
    have hunf := congrFun (Formula.eval_mu_unfold T val env 0
      (.or (.atom ()) (.isValid (.existsQuorum (.var 0))))) 1
    rw [← hunf]
    change ThreeVal.t ≤ ThreeVal.kOr (val () 1) (ThreeVal.TB (E T (Formula.eval T val env φTB)))
    rw [hTB_eq_t, ThreeVal.kOr_eq_sup]
    exact le_sup_right
  -- 3. `φNest`: nested alternating `ν`/`μ` with `isTrue`.
  let innerBody : Formula Unit (Fin 2) := .or (.atom ()) (.existsQuorum (.var 1))
  let inner : Formula Unit (Fin 2) := .mu 1 innerBody
  have hInnerLe : ∀ (e : Fin 2 → Fin 3 → ThreeVal), Formula.eval T val e inner ≤ val () := by
    intro e
    apply Formula.eval_mu_induction
    intro p
    change ThreeVal.kOr (val () p) (E T (val ())) ≤ val () p
    have hENotT : E T (val ()) ≠ .t := by
      intro hEt
      rcases (E_eq_t_iff T (val ())).mp hEt with ⟨Q, hQ, hall⟩
      have hcard : 2 ≤ Q.ncard := (thresholdSemitopology_quorum_iff (by decide) (by decide) Q).mp hQ
      have hSub : Q ⊆ ({0} : Set (Fin 3)) := by
        intro q hq
        have hqt := hall q hq
        simp only [Set.mem_singleton_iff]
        by_contra hne0
        simp [val, hne0] at hqt
      have hLe := Set.ncard_le_ncard hSub (Set.toFinite _)
      rw [Set.ncard_singleton] at hLe
      omega
    have hEleB : E T (val ()) ≤ .b := by
      cases hE : E T (val ()) with
      | f => exact ThreeVal.f_lt_b.le
      | b => exact le_rfl
      | t => exact (hENotT hE).elim
    by_cases hp : p = 0
    · simp [val, hp, ThreeVal.le_t]
    · simp only [val, hp, ↓reduceIte]
      rw [ThreeVal.kOr_eq_sup]
      exact sup_le le_rfl hEleB
  have hNestGe : X₀ ≤ Formula.eval T val env φNest := by
    apply Formula.eval_nu_coinduction
    intro p
    change X₀ p ≤ ThreeVal.kAnd (X₀ p)
      (ThreeVal.T (ThreeVal.kOr (val () p) (Formula.eval T val (Function.update env 0 X₀) inner p)))
    by_cases hp : p = 0
    · subst hp
      simp [X₀, val, ThreeVal.kOr, ThreeVal.T, ThreeVal.kAnd]
    · simp [X₀, hp, ThreeVal.kAnd]
  have hNest0 : Formula.eval T val env φNest 0 = .t :=
    le_antisymm (ThreeVal.le_t _) (by simpa [X₀] using hNestGe 0)
  have hNest1 : Formula.eval T val env φNest 1 = .f := by
    apply le_antisymm _ (ThreeVal.f_le _)
    have hunf := congrFun (Formula.eval_nu_unfold T val env 0
      (.and (.var 0) (.isTrue (.or (.atom ()) inner)))) 1
    rw [← hunf]
    change ThreeVal.kAnd (Formula.eval T val env φNest 1)
      (ThreeVal.T (ThreeVal.kOr (val () 1)
        (Formula.eval T val (Function.update env 0 (Formula.eval T val env φNest)) inner 1))) ≤ .f
    have hIn1 : Formula.eval T val (Function.update env 0 (Formula.eval T val env φNest)) inner 1 ≤ .b := by
      simpa [val] using hInnerLe (Function.update env 0 (Formula.eval T val env φNest)) 1
    have hOrLeB : ThreeVal.kOr (val () 1)
        (Formula.eval T val (Function.update env 0 (Formula.eval T val env φNest)) inner 1) ≤ .b := by
      rw [ThreeVal.kOr_eq_sup]
      exact sup_le (by simp [val]) hIn1
    have hTLeF : ThreeVal.T (ThreeVal.kOr (val () 1)
        (Formula.eval T val (Function.update env 0 (Formula.eval T val env φNest)) inner 1)) ≤ .f :=
      ThreeVal.T_monotone hOrLeB
    rw [ThreeVal.kAnd_eq_inf]
    exact le_trans inf_le_right hTLeF
  have hRec := pairLeft_evalPair2_eq_eval T val env φNest
  exact ⟨hφT0, hφT1, hφTB1, hNest0, hNest1,
    by rw [congrFun hRec 0]; exact hNest0,
    by rw [congrFun hRec 1]; exact hNest1⟩

end Controls

end Mettapedia.GSLT.Coordination.CoalitionLogic
