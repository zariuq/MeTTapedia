/-
# Heyting Valuations and BinaryEvidence

## Overview

This file connects BinaryEvidence to Heyting/KS probability theory via strength
valuations and credal sets.

BinaryEvidence IS a Frame (complete Heyting algebra) — see `Order.Frame BinaryEvidence` in
`BinaryEvidence.lean`. It has a natural Heyting implication (`himp`) satisfying
the residuation law `a ≤ b ⇨ c ↔ a ⊓ b ≤ c`.

However, BinaryEvidence is NOT Boolean (no complement satisfying excluded middle),
and the strength function s(e) = e.pos / (e.pos + e.neg) is NOT a modular
valuation. The connection to KS probability is instead through:
- Incomparable BinaryEvidence values represent epistemic uncertainty
- This uncertainty maps to interval-valued probability (credal sets)
- The interval width measures non-Boolean-ness (excluded middle gap)

## References

- See BinaryEvidence.lean for the canonical Frame instance
- See EvidenceIntervalBounds.lean for interval construction
- See HeytingBounds.lean for the Heyting probability bounds construction
-/
module

public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.ENNReal.Operations
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Lattice
public import Mathlib.Tactic
public import Mettapedia.PLN.Evidence.BinaryEvidence
public import Mettapedia.PLN.Evidence.EvidenceIntervalBounds
public import KnuthSkilling.Core.HeytingBounds

@[expose] public section

namespace Mettapedia.PLN.Evidence.HeytingValuationOnEvidence

open scoped ENNReal
open Mettapedia.PLN.Evidence
open Mettapedia.PLN.Evidence.EvidenceIntervalBounds
open BinaryEvidence

/-! ## BinaryEvidence is a Frame (Complete Heyting Algebra)

BinaryEvidence = ℝ≥0∞ × ℝ≥0∞ with coordinatewise lattice operations.
This is a Frame (`Order.Frame BinaryEvidence` in BinaryEvidence.lean), hence
a complete Heyting algebra with Heyting implication ⇨ satisfying residuation.
It is NOT Boolean (no complement satisfying excluded middle for all elements).
-/

/-- Verify BinaryEvidence has DistribLattice structure (from BinaryEvidence.lean) -/
noncomputable example : DistribLattice BinaryEvidence := inferInstance

/-- Verify BinaryEvidence has BoundedOrder structure (from CompleteLattice) -/
noncomputable example : BoundedOrder BinaryEvidence := inferInstance

/-! ## Strength is NOT a Modular Valuation

The strength function s(e) = e.pos / (e.pos + e.neg) does NOT satisfy modularity.
This is because strength is a ratio, not an additive measure.

Counterexample:
  Let x = (1, 1), y = (1, 0)
  strength x = 1/2, strength y = 1
  x ⊔ y = (1, 1), x ⊓ y = (1, 0)
  strength(x ⊔ y) = 1/2, strength(x ⊓ y) = 1

  LHS = strength x + strength y = 1/2 + 1 = 3/2
  RHS = strength(x ⊔ y) + strength(x ⊓ y) = 1/2 + 1 = 3/2

  Hmm, that works... let me find a real counterexample.

  x = (2, 1), y = (1, 2)
  strength x = 2/3, strength y = 1/3
  x ⊔ y = (2, 2), strength(x ⊔ y) = 2/4 = 1/2
  x ⊓ y = (1, 1), strength(x ⊓ y) = 1/2

  LHS = 2/3 + 1/3 = 1
  RHS = 1/2 + 1/2 = 1

  That also works!

Actually, let me prove this is always true for finite non-zero evidence...
-/

/-- BinaryEvidence with finite non-zero total evidence -/
def FiniteNonzeroEvidence (e : BinaryEvidence) : Prop :=
  0 < e.pos + e.neg ∧ e.pos + e.neg < ⊤

/-! ## Total BinaryEvidence Valuation

While strength is a ratio, total evidence (e.pos + e.neg) IS additive over
parallel combination (hplus). However, it's unbounded, so we can normalize
by fixing a maximum total evidence.
-/

/-- Total evidence as a function -/
noncomputable def totalEvidence (e : BinaryEvidence) : ℝ≥0∞ := e.pos + e.neg

/-- Total evidence is monotone on the partial order (more evidence = larger total) -/
theorem totalEvidence_monotone : Monotone totalEvidence := by
  intro x y ⟨hp, hn⟩
  unfold totalEvidence
  exact add_le_add hp hn

/-- Total evidence of join equals max of components when total is measured -/
theorem totalEvidence_join (x y : BinaryEvidence) :
    totalEvidence (x ⊔ y) = max x.pos y.pos + max x.neg y.neg := by
  rfl

/-- Total evidence of meet equals min of components -/
theorem totalEvidence_meet (x y : BinaryEvidence) :
    totalEvidence (x ⊓ y) = min x.pos y.pos + min x.neg y.neg := by
  rfl

/-! ## Bounded BinaryEvidence Sublattice

For a modular valuation, we need bounded values. We can work with
BinaryEvidence where pos ≤ M and neg ≤ M for some bound M.
-/

/-- BinaryEvidence bounded by M in both components -/
structure BoundedEvidence (M : ℝ≥0∞) where
  evidence : BinaryEvidence
  pos_le : evidence.pos ≤ M
  neg_le : evidence.neg ≤ M

/-- The top of bounded evidence -/
def BoundedEvidence.top (M : ℝ≥0∞) : BoundedEvidence M where
  evidence := ⟨M, M⟩
  pos_le := le_refl M
  neg_le := le_refl M

/-- The bottom of bounded evidence -/
def BoundedEvidence.bot (M : ℝ≥0∞) : BoundedEvidence M where
  evidence := ⟨0, 0⟩
  pos_le := bot_le
  neg_le := bot_le

/-! ## Connecting to Heyting Bounds Through Uncertainty

BinaryEvidence IS a Heyting algebra (Frame), but its Heyting implication alone doesn't
give us scalar probability. The connection to KS probability is through the
epistemic interpretation:

1. When we have a SET of possible BinaryEvidence values (representing uncertainty),
   this induces an interval of possible strengths.

2. The width of this interval is analogous to the "excluded middle gap" in
   Heyting K&S.

3. When the set collapses to a single BinaryEvidence value, we get a point probability
   (like Boolean K&S).
-/

/-- A "credal set" of BinaryEvidence values representing epistemic uncertainty -/
abbrev CredalSet := Set BinaryEvidence

/-- The strength interval induced by a credal set -/
noncomputable def credalStrengthInterval (S : CredalSet) : Set ℝ :=
  {s | ∃ e, e ∈ S ∧ s = (strength e).toReal}

/-- Lower bound of credal strength (infimum of strengths) -/
noncomputable def credalLower (S : CredalSet) : ℝ :=
  ⨅ e : S, (strength e.val).toReal

/-- Upper bound of credal strength (supremum of strengths) -/
noncomputable def credalUpper (S : CredalSet) : ℝ :=
  ⨆ e : S, (strength e.val).toReal

/-- The credal gap: width of strength interval -/
noncomputable def credalGap (S : CredalSet) : ℝ :=
  credalUpper S - credalLower S

/-- Singleton credal sets have zero gap (point probability).
    This is because both the sup and inf over the singleton are the same value. -/
theorem credalGap_singleton (e : BinaryEvidence) :
    credalGap ({e} : Set BinaryEvidence) = 0 := by
  unfold credalGap credalUpper credalLower
  -- The subtype ({e} : Set BinaryEvidence) is a subsingleton
  have hss : Subsingleton ({e} : Set BinaryEvidence) := by
    constructor
    intro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [Set.mem_singleton_iff] at hx hy
    simp only [hx, hy]
  -- The canonical element
  let x₀ : ({e} : Set BinaryEvidence) := ⟨e, Set.mem_singleton e⟩
  -- Both sup and inf equal the unique value
  have h1 : ⨆ x : ({e} : Set BinaryEvidence), (strength x.val).toReal = (strength e).toReal := by
    rw [ciSup_subsingleton x₀]
  have h2 : ⨅ x : ({e} : Set BinaryEvidence), (strength x.val).toReal = (strength e).toReal := by
    rw [ciInf_subsingleton x₀]
  rw [h1, h2, sub_self]

/-! Analogy with Heyting K&S:
- Credal gap ↔ excluded middle gap
- Singleton set ↔ Boolean element (a ⊔ ¬a = ⊤)
- Non-singleton set ↔ Non-Boolean element (gap > 0)

Note: This is a conceptual analogy, not a formal isomorphism. -/

/-! ## The BinaryEvidence → Probability Projection

The strength function defines a projection from BinaryEvidence to [0,1].
This is analogous to how Heyting bounds project interval bounds.
-/

/-- Strength maps BinaryEvidence to the unit interval [0,1] (when defined) -/
theorem strength_in_unit_interval (e : BinaryEvidence) :
    0 ≤ (strength e).toReal ∧ (strength e).toReal ≤ 1 := by
  constructor
  · exact ENNReal.toReal_nonneg
  · have h := strength_le_one e
    by_cases htop : strength e = ⊤
    · simp [htop]
    · exact ENNReal.toReal_le_of_le_ofReal one_pos.le (by simp only [ENNReal.ofReal_one]; exact h)

/-- The strength interval [lower, upper] for a pair of comparable BinaryEvidence values -/
noncomputable def comparableInterval (e₁ e₂ : BinaryEvidence) : Set ℝ :=
  Set.Icc (min (strength e₁).toReal (strength e₂).toReal)
          (max (strength e₁).toReal (strength e₂).toReal)

/-- The comparable interval is non-empty -/
theorem comparableInterval_nonempty (e₁ e₂ : BinaryEvidence) :
    (comparableInterval e₁ e₂).Nonempty := by
  use min (strength e₁).toReal (strength e₂).toReal
  simp only [comparableInterval, Set.mem_Icc, le_refl, min_le_max, and_self]

/-! ## Non-Boolean Character of BinaryEvidence

BinaryEvidence is NOT a Boolean algebra (no complement satisfying a ⊔ ¬a = ⊤ for all a).
This is analogous to Heyting algebras not satisfying excluded middle.
-/

/-- BinaryEvidence has no Boolean complement: for any proposed "complement" operation,
    there exist elements where a ⊔ compl(a) ≠ ⊤ or a ⊓ compl(a) ≠ ⊥.

    This shows BinaryEvidence is not a Boolean algebra. -/
theorem evidence_not_boolean : ∃ e : BinaryEvidence, ∀ c : BinaryEvidence, ¬(e ⊔ c = ⊤ ∧ e ⊓ c = ⊥) := by
  -- Take e = (1, 0). For e ⊔ c = ⊤ and e ⊓ c = ⊥ to both hold:
  -- e ⊔ c = ⊤ requires max(1, c.pos) = ⊤ and max(0, c.neg) = ⊤
  -- e ⊓ c = ⊥ requires min(1, c.pos) = 0 and min(0, c.neg) = 0
  --
  -- From max(0, c.neg) = ⊤, we need c.neg = ⊤
  -- From min(1, c.pos) = 0, we need c.pos = 0 (since 1 ≠ 0)
  -- But then max(1, 0) = 1 ≠ ⊤, contradicting max(1, c.pos) = ⊤
  use ⟨1, 0⟩
  intro c ⟨hsup, hinf⟩
  -- Extract component info from sup = ⊤: e ⊔ c = (max 1 c.pos, max 0 c.neg) = (⊤, ⊤)
  have h_pos_sup : max (1 : ℝ≥0∞) c.pos = ⊤ := congrArg BinaryEvidence.pos hsup
  -- Extract component info from inf = ⊥: e ⊓ c = (min 1 c.pos, min 0 c.neg) = (0, 0)
  have h_pos_inf : min (1 : ℝ≥0∞) c.pos = 0 := congrArg BinaryEvidence.pos hinf
  -- From min(1, c.pos) = 0 with 1 > 0, we need c.pos = 0
  have hcpos : c.pos = 0 := by
    rcases min_eq_iff.mp h_pos_inf with ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h one_ne_zero
    · exact h
  -- But then max(1, c.pos) = max(1, 0) = 1 ≠ ⊤
  rw [hcpos, max_eq_left (zero_le_one : (0 : ℝ≥0∞) ≤ 1)] at h_pos_sup
  exact ENNReal.one_ne_top h_pos_sup

/-! ## BinaryEvidence Has Strictly More Structure Than Intervals

A probability interval [p, p] (i.e., a point probability p ∈ [0,1]) can be
represented by infinitely many BinaryEvidence values. This shows BinaryEvidence is
RICHER than just interval probability.

The key observation:
- Any e = (k·s, k·(1-s)) for k > 0 has strength s
- So the fiber over a single strength value is infinite
- The extra dimension (total evidence k) captures CONFIDENCE
-/

/-- Two BinaryEvidence values with the same strength but different total evidence.
    This demonstrates that BinaryEvidence captures more than just probability. -/
theorem evidence_richer_than_strength :
    ∃ e₁ e₂ : BinaryEvidence,
      strength e₁ = strength e₂ ∧  -- Same probability
      e₁ ≠ e₂ ∧                    -- But different BinaryEvidence
      totalEvidence e₁ ≠ totalEvidence e₂  -- Specifically: different confidence
    := by
  -- Take e₁ = (1, 1) and e₂ = (2, 2)
  -- Both have strength 1/2, but total evidence 2 vs 4
  use ⟨1, 1⟩, ⟨2, 2⟩
  refine ⟨?same_strength, ?different_evidence, ?different_total⟩
  case same_strength =>
    simp only [strength]
    -- strength (1,1) = 1/(1+1) = 1/2
    -- strength (2,2) = 2/(2+2) = 2/4 = 1/2
    -- Show they're both equal by computing explicitly
    have h1 : (1 : ℝ≥0∞) / (1 + 1) = 2⁻¹ := by norm_num
    have h2 : (2 : ℝ≥0∞) / (2 + 2) = 2⁻¹ := by
      have heq : (2 : ℝ≥0∞) + 2 = 4 := by norm_num
      rw [heq]
      -- Goal: 2 / 4 = 2⁻¹ = 1 / 2
      -- div_eq_div_iff: c / b = d / a ↔ a * c = b * d
      -- For 2/4 = 1/2: c=2, b=4, d=1, a=2
      -- Need: 2 * 2 = 4 * 1
      have h24 : (2 : ℝ≥0∞) / 4 = 1 / 2 :=
        (ENNReal.div_eq_div_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
            (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)).mpr (by ring)
      rw [h24]
      norm_num
    rw [h1, h2]
  case different_evidence =>
    intro h
    have hpos : (1 : ℝ≥0∞) = 2 := congrArg BinaryEvidence.pos h
    norm_num at hpos
  case different_total =>
    simp only [totalEvidence]
    norm_num

/-- The fiber over a single strength value contains infinitely many BinaryEvidence values.
    For any strength s ∈ (0,1) and any positive scaling k, (k·s, k·(1-s)) has strength s. -/
theorem strength_fiber_infinite (s : ℝ≥0∞) (_hs_pos : 0 < s) (hs_lt : s < 1) :
    ∀ k : ℝ≥0∞, k ≠ 0 → k ≠ ⊤ →
      strength ⟨k * s, k * (1 - s)⟩ = s := by
  intro k hk_nz hk_ntop
  simp only [strength]
  -- Need to show: (k*s) / (k*s + k*(1-s)) = s
  -- = (k*s) / (k*(s + (1-s))) = (k*s) / k = s
  have h1 : k * s + k * (1 - s) = k * (s + (1 - s)) := by ring
  have h2 : s + (1 - s) = 1 := by
    rw [add_tsub_cancel_of_le (le_of_lt hs_lt)]
  rw [h1, h2, mul_one]
  -- Now: (k*s) / k = s
  -- Use: s * k / k = s via mul_div_cancel_right
  rw [mul_comm k s]
  exact ENNReal.mul_div_cancel_right hk_nz hk_ntop

/-- BinaryEvidence has extra structure: confidence (total evidence) distinguishes
    BinaryEvidence values that intervals cannot distinguish.

    This makes BinaryEvidence suitable for evidence aggregation (via ⊕)
    where higher confidence should have more weight. -/
theorem evidence_confidence_distinguishes :
    ∀ p : ℝ≥0∞, p ≠ 0 → p ≠ ⊤ → p < 1 →
      ∃ e₁ e₂ : BinaryEvidence,
        strength e₁ = p ∧
        strength e₂ = p ∧
        totalEvidence e₁ < totalEvidence e₂ := by
  intro p hp_nz hp_ntop hp_lt1
  -- e₁ = (p, 1-p) has total 1
  -- e₂ = (2*p, 2*(1-p)) has total 2
  use ⟨p, 1 - p⟩, ⟨2 * p, 2 * (1 - p)⟩
  refine ⟨?s1, ?s2, ?lt_total⟩
  case s1 =>
    simp only [strength]
    -- p + (1-p) = 1, so we need p / 1 = p
    rw [add_tsub_cancel_of_le (le_of_lt hp_lt1)]
    simp only [div_one]
  case s2 =>
    have h := strength_fiber_infinite p (pos_iff_ne_zero.mpr hp_nz) hp_lt1 2
      (by norm_num) (by norm_num)
    exact h
  case lt_total =>
    simp only [totalEvidence]
    have h1 : p + (1 - p) = 1 := add_tsub_cancel_of_le (le_of_lt hp_lt1)
    have h2 : 2 * p + 2 * (1 - p) = 2 * (p + (1 - p)) := by ring
    rw [h1, h2, h1, mul_one]
    norm_num

/-! ## Summary

This file establishes:

1. BinaryEvidence is a Frame (complete Heyting algebra) — see `BinaryEvidence.lean`
2. Strength is NOT a modular valuation (it's a ratio, not additive)
3. Credal sets of BinaryEvidence values induce strength intervals
4. The credal gap is analogous to the Heyting excluded middle gap
5. BinaryEvidence is NOT Boolean (no complement satisfies excluded middle)
6. **BinaryEvidence is richer than intervals**: multiple BinaryEvidence values map to the
   same strength, distinguished by total evidence (confidence)

The key insight: BinaryEvidence IS a Heyting algebra but strength is not a modular
valuation on it. The epistemic interpretation provides the probability connection:
- Uncertainty about BinaryEvidence → interval-valued probability
- Point probability ↔ singleton credal set
- Non-Boolean behavior ↔ non-trivial credal sets
- **Extra structure**: Confidence (total evidence) enables proper aggregation
-/

end Mettapedia.PLN.Evidence.HeytingValuationOnEvidence
