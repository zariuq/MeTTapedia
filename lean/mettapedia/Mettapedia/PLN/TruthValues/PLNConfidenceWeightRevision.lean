module

public import Mettapedia.PLN.TruthValues.PLNConfidenceWeight
public import KnuthSkilling.Counterexamples.RegradeCounterexample
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Topology.Piecewise

/-!
# Confidence-Weight Revision Charts

This file records the algebraic revision laws for confidence displays viewed
as charts over latent evidence weight.

The key boundary is:

* any valid confidence chart can transport additive evidence revision through
  decode-add-reencode;
* the PLN/NARS chart is distinguished here by the extra law that
  confidence odds `c / (1 - c)` are additive for evidence-weight revision.

The full rigidity theorem in this file has explicit regularity/domain gates on
the nonnegative evidence-weight axis: continuous or monotone additive
confidence odds, normalization at one unit, and exclusion of the
totalized-division singularity `c = 1`.

## References

- Cauchy, *Cours d'Analyse* (1821), Ch. 5; Darboux (1875); Aczél,
  *Lectures on Functional Equations and Their Applications* (1966), §2.1;
  Kuczma, *An Introduction to the Theory of Functional Equations and
  Inequalities* (2nd ed., 2009), Ch. 5 & Ch. 13 (Cauchy functional equation
  under continuity or monotonicity on `[0, ∞)`).
- Goertzel, Iklé, Goertzel & Heljakka, *Probabilistic Logic Networks* (2008),
  Ch. 4; Wang, *Rigid Flexibility: The Logic of Intelligence* (2006)
  (PLN/NARS confidence chart `c = w / (w + k)` and Möbius revision law).
- Walley, *Statistical Reasoning with Imprecise Probabilities* (1991);
  "Inferences from Multinomial Data", *JRSS B* 58(1):3–57 (1996)
  (IDM predictive width complement `1 - s / (n + s) = n / (n + s)`).
- Pearl, *Probabilistic Reasoning in Intelligent Systems* (1988) (noisy-OR /
  exponential hazard chart); Ungar, *Analytic Hyperbolic Geometry and Albert
  Einstein's Special Theory of Relativity* (2008) (tanh / Einstein addition).
-/

@[expose] public section

namespace Mettapedia.PLN.TruthValues.PLNConfidenceWeight
namespace EvidenceWeightCoordinate

/-! ## Display-level revision laws -/

/-- Ordinary odds of a displayed confidence value. This is the odds chart on
the evidence-weight/concentration axis, distinct from support odds `n+ / n-`
on the strength/direction axis. -/
noncomputable def confidenceOdds (c : ℝ) : ℝ := c / (1 - c)

/-- PLN/Möbius transported revision law for displayed confidence values. -/
noncomputable def plnConfidenceRevision (c1 c2 : ℝ) : ℝ :=
  (c1 + c2 - 2 * c1 * c2) / (1 - c1 * c2)

/-- Exponential/hazard transported revision law, also known as noisy-OR or
probabilistic-sum composition. -/
noncomputable def expConfidenceRevision (c1 c2 : ℝ) : ℝ :=
  c1 + c2 - c1 * c2

/-- Tanh/Einstein-style transported revision law. -/
noncomputable def tanhConfidenceRevision (c1 c2 : ℝ) : ℝ :=
  (c1 + c2) / (1 + c1 * c2)

/-! ## Generic transported revision -/

/-- The generic displayed revision law transported through an evidence-weight
coordinate: decode both displays to latent weights, add, then re-encode. -/
noncomputable def transportedConfidenceRevision
    (χ : EvidenceWeightCoordinate) (c1 c2 : ℝ) : ℝ :=
  χ.encode (χ.decode c1 + χ.decode c2)

/-- Transported revision of two encoded nonnegative weights re-encodes their
sum. -/
theorem transportedConfidenceRevision_of_encoded_weights
    (χ : EvidenceWeightCoordinate) {w1 w2 : ℝ} (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) :
    transportedConfidenceRevision χ (χ.encode w1) (χ.encode w2) =
      χ.encode (w1 + w2) := by
  simp [transportedConfidenceRevision, χ.decode_encode_of_nonneg hw1,
    χ.decode_encode_of_nonneg hw2]

/-- Transported revision really adds decoded weights when those decoded
weights are admissible nonnegative evidence weights. -/
theorem decode_transportedConfidenceRevision
    (χ : EvidenceWeightCoordinate) {c1 c2 : ℝ}
    (h1 : 0 ≤ χ.decode c1) (h2 : 0 ≤ χ.decode c2) :
    χ.decode (transportedConfidenceRevision χ c1 c2) =
      χ.decode c1 + χ.decode c2 :=
  χ.decode_encode_of_nonneg (add_nonneg h1 h2)

/-- Transported revision is commutative at the displayed level. -/
theorem transportedConfidenceRevision_comm
    (χ : EvidenceWeightCoordinate) (c1 c2 : ℝ) :
    transportedConfidenceRevision χ c1 c2 =
      transportedConfidenceRevision χ c2 c1 := by
  simp [transportedConfidenceRevision, add_comm]

/-- Transported revision is associative on displays whose decoded weights are
nonnegative. -/
theorem transportedConfidenceRevision_assoc_of_nonneg
    (χ : EvidenceWeightCoordinate) {c1 c2 c3 : ℝ}
    (h1 : 0 ≤ χ.decode c1) (h2 : 0 ≤ χ.decode c2) (h3 : 0 ≤ χ.decode c3) :
    transportedConfidenceRevision χ
        (transportedConfidenceRevision χ c1 c2) c3 =
      transportedConfidenceRevision χ c1
        (transportedConfidenceRevision χ c2 c3) := by
  unfold transportedConfidenceRevision
  rw [χ.decode_encode_of_nonneg (add_nonneg h1 h2),
    χ.decode_encode_of_nonneg (add_nonneg h2 h3), add_assoc]

/-! ## Abstract chart torsor -/

/-- The nonnegative evidence-weight axis. -/
abbrev NonnegativeEvidenceWeight := {w : ℝ // 0 ≤ w}

/-- A fully lossless confidence chart with a fixed display type.

This is stronger than `EvidenceWeightCoordinate`: it is an equivalence, so it
is the honest abstraction for torsor-style statements about all charts with
one display type. -/
abbrev EvidenceWeightChartIso (Display : Type*) :=
  NonnegativeEvidenceWeight ≃ Display

/-- Reparametrize a chart by a display-space automorphism. -/
def reparametrizeChart {Display : Type*}
    (σ : Equiv.Perm Display) (χ : EvidenceWeightChartIso Display) :
    EvidenceWeightChartIso Display :=
  χ.trans σ

/-- The unique display reparametrization carrying one chart to another. -/
def chartDifference {Display : Type*}
    (χ ψ : EvidenceWeightChartIso Display) : Equiv.Perm Display :=
  χ.symm.trans ψ

/-- Any chart can be carried to any other chart by its chart difference:
the action is transitive. -/
theorem reparametrizeChart_chartDifference {Display : Type*}
    (χ ψ : EvidenceWeightChartIso Display) :
    reparametrizeChart (chartDifference χ ψ) χ = ψ := by
  ext w; simp [reparametrizeChart, chartDifference]

/-- A display reparametrization is determined by its action on one chart:
the action is free. -/
theorem reparametrizeChart_free {Display : Type*}
    (χ : EvidenceWeightChartIso Display) {σ τ : Equiv.Perm Display}
    (h : reparametrizeChart σ χ = reparametrizeChart τ χ) :
    σ = τ := by
  ext d
  simpa [reparametrizeChart] using
    congrArg (fun e : EvidenceWeightChartIso Display => e (χ.symm d)) h

/-- The chart difference is the unique display reparametrization carrying
`χ` to `ψ`. This is the concrete torsor law: differences between charts are
canonical, but no chart is distinguished without an extra law. -/
theorem chartDifference_unique {Display : Type*}
    (χ ψ : EvidenceWeightChartIso Display) (σ : Equiv.Perm Display) :
    reparametrizeChart σ χ = ψ ↔ σ = chartDifference χ ψ :=
  ⟨fun h => reparametrizeChart_free χ (h.trans (reparametrizeChart_chartDifference χ ψ).symm),
   fun h => h ▸ reparametrizeChart_chartDifference χ ψ⟩

/-- The self-difference of a chart is the identity reparametrization. -/
theorem chartDifference_self {Display : Type*}
    (χ : EvidenceWeightChartIso Display) :
    chartDifference χ χ = Equiv.refl Display := by
  ext d; simp [chartDifference]

/-! ## Order-enriched chart torsor -/

/-- A fully lossless confidence chart whose display type also preserves the
order on nonnegative evidence weight.

This is the monotone/order-enriched refinement of `EvidenceWeightChartIso`: it
is the right abstraction when a confidence display is meant to preserve
"more evidence means no less confidence", not merely reconstruct latent weight. -/
abbrev OrderedEvidenceWeightChartIso (Display : Type*) [LE Display] :=
  NonnegativeEvidenceWeight ≃o Display

/-- Forget an order-preserving chart down to its equivalence-level chart. -/
abbrev OrderedEvidenceWeightChartIso.toChartIso
    {Display : Type*} [LE Display]
    (χ : OrderedEvidenceWeightChartIso Display) :
    EvidenceWeightChartIso Display :=
  χ.toEquiv

/-- Reparametrize an ordered chart by an order automorphism of the display. -/
def reparametrizeOrderedChart {Display : Type*} [LE Display]
    (σ : Display ≃o Display) (χ : OrderedEvidenceWeightChartIso Display) :
    OrderedEvidenceWeightChartIso Display :=
  χ.trans σ

/-- The unique order-preserving display reparametrization carrying one ordered
chart to another. -/
def orderedChartDifference {Display : Type*} [LE Display]
    (χ ψ : OrderedEvidenceWeightChartIso Display) : Display ≃o Display :=
  χ.symm.trans ψ

/-- Ordered charts are transitive under order-preserving display
reparametrizations. -/
theorem reparametrizeOrderedChart_orderedChartDifference
    {Display : Type*} [LE Display]
    (χ ψ : OrderedEvidenceWeightChartIso Display) :
    reparametrizeOrderedChart (orderedChartDifference χ ψ) χ = ψ := by
  ext w; simp [reparametrizeOrderedChart, orderedChartDifference]

/-- Ordered display reparametrizations are determined by their action on one
ordered chart. -/
theorem reparametrizeOrderedChart_free
    {Display : Type*} [LE Display]
    (χ : OrderedEvidenceWeightChartIso Display) {σ τ : Display ≃o Display}
    (h : reparametrizeOrderedChart σ χ = reparametrizeOrderedChart τ χ) :
    σ = τ := by
  ext d
  simpa [reparametrizeOrderedChart] using
    congrArg (fun e : OrderedEvidenceWeightChartIso Display => e (χ.symm d)) h

/-- The ordered chart difference is the unique order-preserving display
reparametrization carrying `χ` to `ψ`. -/
theorem orderedChartDifference_unique
    {Display : Type*} [LE Display]
    (χ ψ : OrderedEvidenceWeightChartIso Display) (σ : Display ≃o Display) :
    reparametrizeOrderedChart σ χ = ψ ↔ σ = orderedChartDifference χ ψ :=
  ⟨fun h => reparametrizeOrderedChart_free χ
      (h.trans (reparametrizeOrderedChart_orderedChartDifference χ ψ).symm),
   fun h => h ▸ reparametrizeOrderedChart_orderedChartDifference χ ψ⟩

/-- The self-difference of an ordered chart is the identity order
reparametrization. -/
theorem orderedChartDifference_self
    {Display : Type*} [LE Display]
    (χ : OrderedEvidenceWeightChartIso Display) :
    orderedChartDifference χ χ = OrderIso.refl Display := by
  ext d; simp [orderedChartDifference]

/-- Forgetting the ordered chart action recovers the equivalence-level chart
action. -/
theorem reparametrizeOrderedChart_toChartIso
    {Display : Type*} [LE Display]
    (σ : Display ≃o Display) (χ : OrderedEvidenceWeightChartIso Display) :
    (reparametrizeOrderedChart σ χ).toChartIso =
      reparametrizeChart σ.toEquiv χ.toChartIso := by
  ext w; rfl

/-- Forgetting ordered chart differences recovers the equivalence-level chart
difference. -/
theorem orderedChartDifference_toEquiv
    {Display : Type*} [LE Display]
    (χ ψ : OrderedEvidenceWeightChartIso Display) :
    (orderedChartDifference χ ψ).toEquiv =
      chartDifference χ.toChartIso ψ.toChartIso := by
  ext d; rfl

/-- Negative canary: not every display permutation is order-preserving.

The order-enriched torsor is therefore a genuine refinement of the raw
equivalence torsor. -/
theorem boolSwap_not_monotone :
    ¬ Monotone (Equiv.swap false true : Equiv.Perm Bool) := by
  intro h
  have hbad : true ≤ false := by simpa using h (by decide : false ≤ true)
  exact (by decide : ¬ true ≤ false) hbad

/-! ## Non-Möbius reconstructive coordinates -/

/-- Exponential confidence chart: `c = 1 - exp(-w/k)`.

Appropriate for hazard/opportunity-style evidence accumulation. -/
noncomputable def expCoordinate (k : ℝ) (hk : 0 < k) :
    EvidenceWeightCoordinate where
  encode w := 1 - Real.exp (-w / k)
  decode c := -k * Real.log (1 - c)
  decode_encode_of_nonneg := by
    intro w _
    have hk_ne : k ≠ 0 := ne_of_gt hk
    simp [Real.log_exp]; field_simp [hk_ne]

/-- One-sided tanh confidence chart: `c = tanh(w/k)`.

A bounded signed/log-margin display restricted to nonnegative evidence weights. -/
noncomputable def tanhCoordinate (k : ℝ) (hk : 0 < k) :
    EvidenceWeightCoordinate where
  encode w := Real.tanh (w / k)
  decode c := k * Real.artanh c
  decode_encode_of_nonneg := by
    intro w _
    rw [Real.artanh_tanh]; field_simp [ne_of_gt hk]

/-- Arctan confidence chart: `c = (2/pi) * atan(w/k)`.

Gives a bounded, heavy-tailed display coordinate for evidence weight. -/
noncomputable def arctanCoordinate (k : ℝ) (hk : 0 < k) :
    EvidenceWeightCoordinate where
  encode w := (2 / Real.pi) * Real.arctan (w / k)
  decode c := k * Real.tan ((Real.pi / 2) * c)
  decode_encode_of_nonneg := by
    intro w _
    have hangle : (Real.pi / 2) * ((2 / Real.pi) * Real.arctan (w / k)) = Real.arctan (w / k) := by
      field_simp [Real.pi_ne_zero]
    rw [hangle, Real.tan_arctan]; field_simp [ne_of_gt hk]

theorem expCoordinate_decode_encode
    (k : ℝ) (hk : 0 < k) {w : ℝ} (hw : 0 ≤ w) :
    (expCoordinate k hk).decode ((expCoordinate k hk).encode w) = w :=
  (expCoordinate k hk).decode_encode_of_nonneg hw

theorem tanhCoordinate_decode_encode
    (k : ℝ) (hk : 0 < k) {w : ℝ} (hw : 0 ≤ w) :
    (tanhCoordinate k hk).decode ((tanhCoordinate k hk).encode w) = w :=
  (tanhCoordinate k hk).decode_encode_of_nonneg hw

theorem arctanCoordinate_decode_encode
    (k : ℝ) (hk : 0 < k) {w : ℝ} (hw : 0 ≤ w) :
    (arctanCoordinate k hk).decode ((arctanCoordinate k hk).encode w) = w :=
  (arctanCoordinate k hk).decode_encode_of_nonneg hw

/-! ## PLN ordinary-odds additivity & Cauchy rigidity on `[0, ∞)` -/

/-- PLN confidence odds are evidence weight measured in units of `k`. -/
theorem confidenceOdds_plnOddsCoordinate_encode_eq_weight_div
    {k n : ℝ} (hk : 0 < k) (hn : 0 ≤ n) :
    confidenceOdds ((plnOddsCoordinate k hk).encode n) = n / k := by
  unfold confidenceOdds plnOddsCoordinate
  have hden_ne : n + k ≠ 0 := by linarith
  field_simp [hden_ne, ne_of_gt hk]
  ring

/-- The PLN chart is additive in ordinary confidence odds under additive
evidence-weight revision. -/
theorem confidenceOdds_pln_revision_additive
    {k n1 n2 : ℝ} (hk : 0 < k) (h1 : 0 ≤ n1) (h2 : 0 ≤ n2) :
    confidenceOdds ((plnOddsCoordinate k hk).encode (n1 + n2)) =
      confidenceOdds ((plnOddsCoordinate k hk).encode n1) +
        confidenceOdds ((plnOddsCoordinate k hk).encode n2) := by
  rw [confidenceOdds_plnOddsCoordinate_encode_eq_weight_div hk (add_nonneg h1 h2),
    confidenceOdds_plnOddsCoordinate_encode_eq_weight_div hk h1,
    confidenceOdds_plnOddsCoordinate_encode_eq_weight_div hk h2, add_div]

/-- Walley's width-complement bridge and the canonical PLN odds chart use the
same horizon: with IDM strength `s`, `1 - width = n / (n + s)`. -/
theorem walley_width_complement_eq_plnOddsCoordinate_encode
    {s n : ℝ} (hs : 0 < s) (hn : 0 ≤ n) :
    1 - walleyPredictiveWidth n s =
      (plnOddsCoordinate s hs).encode n := by
  linarith [walley_width_add_plnOdds s hs hn]

/-- The Walley width complement has additive confidence odds with the same
scale `s` as canonical evidence-weight revision. -/
theorem confidenceOdds_walley_width_complement_eq_weight_div
    {s n : ℝ} (hs : 0 < s) (hn : 0 ≤ n) :
    confidenceOdds (1 - walleyPredictiveWidth n s) = n / s := by
  rw [walley_width_complement_eq_plnOddsCoordinate_encode hs hn]
  exact confidenceOdds_plnOddsCoordinate_encode_eq_weight_div hs hn

/-- Algebraic endpoint for the rigidity theorems: if a reconstructive chart has
confidence odds equal to evidence weight in units of `k`, then its display
value is the PLN/NARS display value. The nonsingularity hypothesis excludes
the totalized-division artifact at `c = 1`. -/
theorem confidenceOdds_weight_identity_forces_pln_encode
    {χ : EvidenceWeightCoordinate} {k n : ℝ} (hk : 0 < k) (hn : 0 ≤ n)
    (hnot : χ.encode n ≠ 1)
    (hχ : confidenceOdds (χ.encode n) = n / k) :
    χ.encode n = (plnOddsCoordinate k hk).encode n := by
  unfold confidenceOdds at hχ
  dsimp [plnOddsCoordinate]
  have hden_c : 1 - χ.encode n ≠ 0 := sub_ne_zero.mpr hnot.symm
  field_simp [hden_c, ne_of_gt hk] at hχ ⊢
  nlinarith

private theorem nonneg_additive_map_zero {f : ℝ → ℝ}
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y) : f 0 = 0 := by
  have h := hadd 0 0 le_rfl le_rfl
  simp at h
  linarith

/-- Odd additive extension of a nonnegative-axis additive map `f : ℝ → ℝ` to all
of `ℝ`: the Grothendieck-group extension from `(ℝ≥0, +)` to `(ℝ, +)`
(Aczél 1966, §2.1). -/
noncomputable def oddAdditiveExtension (f : ℝ → ℝ)
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y) : ℝ →+ ℝ := by
  classical
  let g : ℝ → ℝ := (Set.Ici (0 : ℝ)).piecewise f (fun x => -f (-x))
  have hg_nonneg : ∀ {x : ℝ}, 0 ≤ x → g x = f x := fun hx => by simp [g, hx]
  have hg_neg : ∀ {x : ℝ}, x < 0 → g x = -f (-x) := fun hx => by simp [g, not_le.mpr hx]
  have hg_sub : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → g (a - b) = f a - f b := by
    intro a b ha hb
    by_cases hba : b ≤ a
    · rw [hg_nonneg (sub_nonneg.mpr hba)]
      have h := hadd (a - b) b (sub_nonneg.mpr hba) hb
      rw [sub_add_cancel] at h; linarith
    · have hab : a < b := not_le.mp hba
      rw [hg_neg (sub_neg.mpr hab)]
      have h := hadd (b - a) a (sub_nonneg.mpr hab.le) ha
      rw [sub_add_cancel] at h
      rw [show -(a - b) = b - a by ring]; linarith
  have hdecomp : ∀ x : ℝ, x = max x 0 - max (-x) 0 := fun x => by
    rcases le_total 0 x with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  refine
    { toFun := g
      map_zero' := by rw [hg_nonneg le_rfl, nonneg_additive_map_zero hadd]
      map_add' := fun x y => ?_ }
  have hx := hdecomp x
  have hy := hdecomp y
  have hxy : x + y = (max x 0 + max y 0) - (max (-x) 0 + max (-y) 0) := by linarith
  rw [hxy, hg_sub (add_nonneg (le_max_right _ _) (le_max_right _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _)),
    hadd _ _ (le_max_right _ _) (le_max_right _ _),
    hadd _ _ (le_max_right _ _) (le_max_right _ _)]
  conv_rhs => rw [hx, hy]
  rw [hg_sub (le_max_right _ _) (le_max_right _ _),
    hg_sub (le_max_right _ _) (le_max_right _ _)]
  ring

theorem oddAdditiveExtension_of_nonneg (f : ℝ → ℝ)
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y) {x : ℝ} (hx : 0 ≤ x) :
    oddAdditiveExtension f hadd x = f x := by
  classical
  simp [oddAdditiveExtension, hx]

/-- A domain-restricted Cauchy lemma for evidence weights (Cauchy 1821;
Aczél 1966, §2.1): a continuous additive function on `[0, ∞)` is linear. -/
theorem nonnegative_additive_continuous_linear
    (f : ℝ → ℝ)
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y)
    (hcont : ContinuousOn f (Set.Ici (0 : ℝ)))
    {n : ℝ} (hn : 0 ≤ n) :
    f n = n * f 1 := by
  classical
  let fAdd := oddAdditiveExtension f hadd
  have hf0 : f 0 = 0 := nonneg_additive_map_zero hadd
  have hnegCont : ContinuousOn (fun x : ℝ => -f (-x)) (Set.Iic (0 : ℝ)) :=
    continuous_neg.comp_continuousOn'
      (hcont.comp' (by fun_prop) (fun x hx => by simp at hx ⊢; linarith))
  have hcontExt : Continuous fAdd := by
    have hfront : ∀ a ∈ frontier (Set.Ici (0 : ℝ)), f a = -f (-a) := by
      intro a ha
      have ha0 : a = 0 := by simpa [frontier_Ici] using ha
      subst ha0; simp [hf0]
    simpa [fAdd, oddAdditiveExtension] using
      continuous_piecewise (s := Set.Ici (0 : ℝ)) (f := f) (g := fun x => -f (-x)) hfront
        (by simpa [closure_Ici] using hcont)
        (by simpa [Set.compl_Ici, closure_Iio] using hnegCont)
  have hlin := map_real_smul fAdd hcontExt n (1 : ℝ)
  simpa [fAdd, oddAdditiveExtension_of_nonneg f hadd hn,
    oddAdditiveExtension_of_nonneg f hadd (zero_le_one : (0 : ℝ) ≤ 1), smul_eq_mul] using hlin

/-- A domain-restricted monotone Cauchy lemma for evidence weights (Darboux
1875; Aczél 1966, §2.1; Kuczma 2009, Ch. 5): a monotone additive function on
`[0, ∞)` is linear. -/
theorem nonnegative_additive_monotone_linear
    (f : ℝ → ℝ)
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y)
    (hmono : MonotoneOn f (Set.Ici (0 : ℝ)))
    {n : ℝ} (hn : 0 ≤ n) :
    f n = n * f 1 := by
  let fAdd := oddAdditiveExtension f hadd
  have hf0 : f 0 = 0 := nonneg_additive_map_zero hadd
  have hExtMono : Monotone fAdd := fun x y hxy => by
    have hdiff : 0 ≤ y - x := sub_nonneg.mpr hxy
    have hnonneg : 0 ≤ fAdd (y - x) := by
      rw [oddAdditiveExtension_of_nonneg f hadd hdiff]
      linarith [hmono (by norm_num : (0 : ℝ) ∈ Set.Ici 0) hdiff hdiff]
    have hsum := fAdd.map_add x (y - x)
    rw [add_sub_cancel] at hsum
    linarith
  have hlin := KnuthSkilling.Counterexamples.monotone_additive_is_linear fAdd.map_add hExtMono n
  rw [oddAdditiveExtension_of_nonneg f hadd hn,
    oddAdditiveExtension_of_nonneg f hadd (zero_le_one : (0 : ℝ) ≤ 1)] at hlin
  linarith

private theorem canonical_odds_linear_forces_pln
    {χ : EvidenceWeightCoordinate} {k n : ℝ} (hk : 0 < k) (hn : 0 ≤ n)
    (hlin : confidenceOdds (χ.encode n) = n * confidenceOdds (χ.encode 1))
    (hnorm : confidenceOdds (χ.encode 1) = 1 / k)
    (hnot : χ.encode n ≠ 1) :
    χ.encode n = (plnOddsCoordinate k hk).encode n :=
  confidenceOdds_weight_identity_forces_pln_encode hk hn hnot
    (by rw [hlin, hnorm]; ring)

/-- Canonical confidence-odds rigidity for the PLN/NARS display family.

If displayed confidence odds are additive and continuous on the nonnegative
latent evidence-weight axis, normalized so one unit has odds `1 / k`, and
avoid the totalized-division singularity `c = 1` there, then the display itself
is the PLN/NARS odds coordinate `n / (n + k)`.

This is intentionally narrower than "all reconstructive confidence charts are
PLN": reconstructive charts remain free until this operational/regularity law
is added. -/
theorem canonical_odds_additive_forces_pln
    {χ : EvidenceWeightCoordinate} {k : ℝ} (hk : 0 < k)
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      confidenceOdds (χ.encode (x + y)) =
        confidenceOdds (χ.encode x) + confidenceOdds (χ.encode y))
    (hcont : ContinuousOn (fun w : ℝ => confidenceOdds (χ.encode w)) (Set.Ici (0 : ℝ)))
    (hnorm : confidenceOdds (χ.encode 1) = 1 / k)
    (hnot : ∀ {n : ℝ}, 0 ≤ n → χ.encode n ≠ 1)
    {n : ℝ} (hn : 0 ≤ n) :
    χ.encode n = (plnOddsCoordinate k hk).encode n :=
  canonical_odds_linear_forces_pln hk hn
    (nonnegative_additive_continuous_linear _ hadd hcont hn) hnorm (hnot hn)

/-- Monotone-gate variant of canonical confidence-odds rigidity.

Replaces continuity in `canonical_odds_additive_forces_pln` by monotonicity on
the nonnegative evidence-weight axis: additivity plus order-preservation fixes
the confidence-odds scale up to the normalization constant `k`. -/
theorem canonical_odds_monotone_additive_forces_pln
    {χ : EvidenceWeightCoordinate} {k : ℝ} (hk : 0 < k)
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      confidenceOdds (χ.encode (x + y)) =
        confidenceOdds (χ.encode x) + confidenceOdds (χ.encode y))
    (hmono : MonotoneOn (fun w : ℝ => confidenceOdds (χ.encode w)) (Set.Ici (0 : ℝ)))
    (hnorm : confidenceOdds (χ.encode 1) = 1 / k)
    (hnot : ∀ {n : ℝ}, 0 ≤ n → χ.encode n ≠ 1)
    {n : ℝ} (hn : 0 ≤ n) :
    χ.encode n = (plnOddsCoordinate k hk).encode n :=
  canonical_odds_linear_forces_pln hk hn
    (nonnegative_additive_monotone_linear _ hadd hmono hn) hnorm (hnot hn)

private theorem plnOddsCoordinate_encode_ne_one {k n : ℝ} (hk : 0 < k) (hn : 0 ≤ n) :
    (plnOddsCoordinate k hk).encode n ≠ 1 := by
  intro h
  dsimp [plnOddsCoordinate] at h
  have hden : n + k ≠ 0 := by linarith
  field_simp [hden] at h
  linarith

/-- Non-vacuity witness for the canonical gates: the PLN/NARS chart actually
satisfies the nonnegative-domain additivity, continuity, normalization, and
nonsingularity assumptions used by `canonical_odds_additive_forces_pln`. -/
theorem plnOddsCoordinate_satisfies_canonical_gates {k : ℝ} (hk : 0 < k) :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      confidenceOdds ((plnOddsCoordinate k hk).encode (x + y)) =
        confidenceOdds ((plnOddsCoordinate k hk).encode x) +
          confidenceOdds ((plnOddsCoordinate k hk).encode y)) ∧
    ContinuousOn
      (fun w : ℝ => confidenceOdds ((plnOddsCoordinate k hk).encode w))
      (Set.Ici (0 : ℝ)) ∧
    confidenceOdds ((plnOddsCoordinate k hk).encode 1) = 1 / k ∧
    (∀ {n : ℝ}, 0 ≤ n → (plnOddsCoordinate k hk).encode n ≠ 1) :=
  ⟨fun _ _ hx hy => confidenceOdds_pln_revision_additive hk hx hy,
   (by fun_prop : ContinuousOn (fun w : ℝ => w / k) (Set.Ici (0 : ℝ))).congr
     (fun _ hw => confidenceOdds_plnOddsCoordinate_encode_eq_weight_div hk hw),
   confidenceOdds_plnOddsCoordinate_encode_eq_weight_div hk zero_le_one,
   fun hn => plnOddsCoordinate_encode_ne_one hk hn⟩

/-- Non-vacuity witness for the monotone canonical gates. -/
theorem plnOddsCoordinate_satisfies_monotone_canonical_gates {k : ℝ} (hk : 0 < k) :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      confidenceOdds ((plnOddsCoordinate k hk).encode (x + y)) =
        confidenceOdds ((plnOddsCoordinate k hk).encode x) +
          confidenceOdds ((plnOddsCoordinate k hk).encode y)) ∧
    MonotoneOn
      (fun w : ℝ => confidenceOdds ((plnOddsCoordinate k hk).encode w))
      (Set.Ici (0 : ℝ)) ∧
    confidenceOdds ((plnOddsCoordinate k hk).encode 1) = 1 / k ∧
    (∀ {n : ℝ}, 0 ≤ n → (plnOddsCoordinate k hk).encode n ≠ 1) :=
  ⟨fun _ _ hx hy => confidenceOdds_pln_revision_additive hk hx hy,
   fun _ hx _ hy hxy => by
     change confidenceOdds ((plnOddsCoordinate k hk).encode _) ≤
       confidenceOdds ((plnOddsCoordinate k hk).encode _)
     rw [confidenceOdds_plnOddsCoordinate_encode_eq_weight_div hk hx,
       confidenceOdds_plnOddsCoordinate_encode_eq_weight_div hk hy]
     exact div_le_div_of_nonneg_right hxy hk.le,
   confidenceOdds_plnOddsCoordinate_encode_eq_weight_div hk zero_le_one,
   fun hn => plnOddsCoordinate_encode_ne_one hk hn⟩

/-! ## Closed-form transported revision laws -/

/-- Unit-scale helper for the PLN confidence chart. -/
noncomputable def unitPLNConfidence (u : ℝ) : ℝ := u / (u + 1)

/-- The unit-scale PLN chart transports addition to the Möbius confidence
revision law. -/
theorem unitPLNConfidence_revision_closedForm
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    unitPLNConfidence (u + v) =
      plnConfidenceRevision (unitPLNConfidence u) (unitPLNConfidence v) := by
  unfold unitPLNConfidence plnConfidenceRevision
  have hdu : u + 1 ≠ 0 := by linarith
  have hdv : v + 1 ≠ 0 := by linarith
  have hduv : u + v + 1 ≠ 0 := by linarith
  have hnum : u / (u + 1) + v / (v + 1) - 2 * (u / (u + 1)) * (v / (v + 1)) =
      (u + v) / ((u + 1) * (v + 1)) := by field_simp [hdu, hdv]; ring
  have hden : 1 - u / (u + 1) * (v / (v + 1)) = (u + v + 1) / ((u + 1) * (v + 1)) := by
    field_simp [hdu, hdv]; ring
  rw [hnum, hden]
  field_simp [mul_ne_zero hdu hdv, hduv]

/-- Closed-form PLN confidence revision for additive evidence weights. -/
theorem plnConfidence_revision_closedForm
    {k n1 n2 : ℝ} (hk : 0 < k) (h1 : 0 ≤ n1) (h2 : 0 ≤ n2) :
    (plnOddsCoordinate k hk).encode (n1 + n2) =
      plnConfidenceRevision
        ((plnOddsCoordinate k hk).encode n1)
        ((plnOddsCoordinate k hk).encode n2) := by
  have henc : ∀ n : ℝ, (plnOddsCoordinate k hk).encode n = unitPLNConfidence (n / k) := fun n => by
    dsimp [plnOddsCoordinate, unitPLNConfidence]; field_simp [ne_of_gt hk]
  rw [henc, henc, henc, add_div]
  exact unitPLNConfidence_revision_closedForm (div_nonneg h1 hk.le) (div_nonneg h2 hk.le)

/-- The exponential chart transports additive evidence revision to noisy-OR. -/
theorem expCoordinate_revision_closedForm
    {k n1 n2 : ℝ} (hk : 0 < k) :
    (expCoordinate k hk).encode (n1 + n2) =
      expConfidenceRevision ((expCoordinate k hk).encode n1)
        ((expCoordinate k hk).encode n2) := by
  dsimp [expCoordinate, expConfidenceRevision]
  rw [show -(n1 + n2) / k = -n1 / k + -n2 / k by field_simp [ne_of_gt hk]; ring, Real.exp_add]
  ring

/-- Hyperbolic tangent addition, stated locally in the display-law form used by
the tanh confidence chart. -/
theorem tanh_add_formula (x y : ℝ) :
    Real.tanh (x + y) =
      (Real.tanh x + Real.tanh y) / (1 + Real.tanh x * Real.tanh y) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_add, Real.cosh_add,
    Real.tanh_eq_sinh_div_cosh x, Real.tanh_eq_sinh_div_cosh y]
  field_simp [ne_of_gt (Real.cosh_pos x), ne_of_gt (Real.cosh_pos y),
    ne_of_gt (Real.cosh_pos (x + y))]

/-- The tanh chart transports additive evidence revision to the
Einstein-style displayed revision law. -/
theorem tanhCoordinate_revision_closedForm
    {k n1 n2 : ℝ} (hk : 0 < k) :
    (tanhCoordinate k hk).encode (n1 + n2) =
      tanhConfidenceRevision ((tanhCoordinate k hk).encode n1)
        ((tanhCoordinate k hk).encode n2) := by
  dsimp [tanhCoordinate, tanhConfidenceRevision]
  rw [add_div, tanh_add_formula]

/-! ## Law-difference canaries -/

theorem expRevision_differs_from_plnRevision_at_half :
    expConfidenceRevision (1 / 2) (1 / 2) ≠
      plnConfidenceRevision (1 / 2) (1 / 2) := by
  norm_num [expConfidenceRevision, plnConfidenceRevision]

theorem plnRevision_confidenceOdds_additive_at_half :
    confidenceOdds (plnConfidenceRevision (1 / 2) (1 / 2)) =
      confidenceOdds (1 / 2) + confidenceOdds (1 / 2) := by
  norm_num [confidenceOdds, plnConfidenceRevision]

theorem expRevision_not_confidenceOdds_additive_at_half :
    confidenceOdds (expConfidenceRevision (1 / 2) (1 / 2)) ≠
      confidenceOdds (1 / 2) + confidenceOdds (1 / 2) := by
  norm_num [confidenceOdds, expConfidenceRevision]

theorem tanhRevision_differs_from_plnRevision_at_half :
    tanhConfidenceRevision (1 / 2) (1 / 2) ≠
      plnConfidenceRevision (1 / 2) (1 / 2) := by
  norm_num [tanhConfidenceRevision, plnConfidenceRevision]

end EvidenceWeightCoordinate
end Mettapedia.PLN.TruthValues.PLNConfidenceWeight
