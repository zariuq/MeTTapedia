module

public import Mettapedia.GSLT.Causality.WeightedObservers
public import Mettapedia.GSLT.Logic.WeightedAdequacy
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Probabilistic GSLTs, their support erasure, and Larsen–Skou bisimulation

A **probabilistic system** over a GSLT (`ProbabilisticSystem`) gives each
labelled step a finite sub-distribution over successor terms
(`SubDistribution`): finitely many draws with nonnegative weights of total at
most one, the defect being the probability that the step is refused.  The
weights are read modulo the equations: equated sources give every
equation-closed set of successors the same mass (`kernel_resp`), so the mass of
each equation class is well defined.

**Support erasure** (`support`).  Forgetting the weights leaves the
possibilistic system whose steps are the positively weighted successors, up to
the equations: a `HennessyMilner.System`.
* The diamond of the erasure holds exactly when the step gives its body
  positive probability (`support_sat_dia_iff`).  For an enabled step the
  normalised draws are a `WeightedObservers.Weighting` of the erased step
  (`toWeighting`), whose weighted observer is the mass divided by the total
  (`chance_toWeighting`), so `WeightedObservers.Weighting.erasure` is the same
  statement (`support_sat_dia_iff_of_enabled`).
* Every Hennessy–Milner formula of the erasure is a Larsen–Skou formula with
  threshold `0` (`support_sat_iff`).

**Larsen–Skou bisimulation** (`IsLSBisimulation`): an equivalence relation
containing the equations, preserving the atoms, under which related terms
give every closed set of successors the same mass under every label
(K. G. Larsen and A. Skou, *Bisimulation through probabilistic testing*,
Inf. Comput. 94, 1991).
* **The logical characterisation** (`lsBisimilar_iff_logicallyEquivalent`):
  bisimilarity is agreement on every formula of the logic with truth, atoms,
  negation, conjunction and the modality `⟨a⟩_{>q} φ` ("an `a`-step reaches `φ`
  with probability more than `q`", `q` rational).  Each step has finite
  support, so the systems are finitely branching and no further hypothesis is
  needed.
* **An instance of the weighted theorem.**  A probabilistic system is a
  weighted span over `ℝ≥0` with one edge per draw (`weighted`); the Larsen–Skou
  formulas are the formulas of the strict rational thresholds (`moreTest`,
  `sat_toWeighted`), which are upward closed and separate weights.  Soundness
  and completeness are read off `WeightedAdequacy`.
* **Erasure of bisimulations** (`IsLSBisimulation.isBisimulation_support`): a
  Larsen–Skou bisimulation is a bisimulation of the support.  The converse
  fails (`Controls`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Distinction.Probabilistic

open Mettapedia.GSLT
open Mettapedia.GSLT.HennessyMilner
open Mettapedia.GSLT.Causality.WeightedObservers
open Mettapedia.InformationTheory

universe uS uAtom uLabel uα

/-! ## Finite sub-distributions -/

/-- **A finite sub-distribution**: finitely supported nonnegative weights of
total at most one. -/
structure SubDistribution (α : Type uα) where
  /-- The weights. -/
  weight : α →₀ ℝ
  nonneg : ∀ x, 0 ≤ weight x
  /-- The total weight is at most one; the defect is refusal. -/
  total_le_one : ∑ x ∈ weight.support, weight x ≤ 1

namespace SubDistribution

variable {α : Type uα} (μ : SubDistribution α)

open Classical in
/-- The mass of a predicate. -/
noncomputable def mass (C : α → Prop) : ℝ :=
  ∑ x ∈ μ.weight.support, if C x then μ.weight x else 0

/-- The total mass. -/
noncomputable def total : ℝ := ∑ x ∈ μ.weight.support, μ.weight x

theorem weight_pos {x : α} (member : x ∈ μ.weight.support) : 0 < μ.weight x :=
  lt_of_le_of_ne (μ.nonneg x) (Finsupp.mem_support_iff.mp member).symm

theorem mass_nonneg (C : α → Prop) : 0 ≤ μ.mass C := by
  classical
  unfold mass
  exact Finset.sum_nonneg fun x _ => by split_ifs <;> first | exact μ.nonneg x | exact le_rfl

/-- **The mass depends only on the predicate on the support.** -/
theorem mass_congr {C D : α → Prop} (same : ∀ x ∈ μ.weight.support, C x ↔ D x) :
    μ.mass C = μ.mass D := by
  classical
  unfold mass
  refine Finset.sum_congr rfl fun x member => ?_
  by_cases holds : C x
  · rw [ite_eq_left holds, ite_eq_left ((same x member).mp holds)]
  · rw [ite_eq_right holds, ite_eq_right fun other => holds ((same x member).mpr other)]

/-- **Positive mass is a supported witness.** -/
theorem mass_pos_iff (C : α → Prop) : 0 < μ.mass C ↔ ∃ x ∈ μ.weight.support, C x := by
  classical
  unfold mass
  constructor
  · intro positive
    obtain ⟨x, member, nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero positive.ne'
    by_cases holds : C x
    · exact ⟨x, member, holds⟩
    · rw [ite_eq_right holds] at nonzero
      exact absurd rfl nonzero
  · rintro ⟨x, member, holds⟩
    refine Finset.sum_pos' (fun y _ => by
      split_ifs <;> first | exact μ.nonneg y | exact le_rfl) ⟨x, member, ?_⟩
    rw [ite_eq_left holds]
    exact μ.weight_pos member

theorem mass_le_total (C : α → Prop) : μ.mass C ≤ μ.total := by
  classical
  unfold mass total
  exact Finset.sum_le_sum fun x _ => by
    split_ifs
    · exact le_rfl
    · exact μ.nonneg x

theorem mass_true : μ.mass (fun _ => True) = μ.total := by
  classical
  simp [mass, total]

theorem total_nonneg : 0 ≤ μ.total :=
  Finset.sum_nonneg fun x _ => μ.nonneg x

theorem total_le_one' : μ.total ≤ 1 :=
  μ.total_le_one

open Classical in
/-- On a finite type the mass is a sum over every point. -/
theorem mass_eq_sum [Fintype α] (C : α → Prop) :
    μ.mass C = ∑ x, if C x then μ.weight x else 0 := by
  unfold mass
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ outside => ?_
  rw [Finsupp.notMem_support_iff.mp outside]
  simp

/-- On a finite type the total is a sum over every point. -/
theorem total_eq_sum [Fintype α] : μ.total = ∑ x, μ.weight x := by
  unfold total
  exact Finset.sum_subset (Finset.subset_univ _) fun x _ outside =>
    Finsupp.notMem_support_iff.mp outside

/-- A finitely supported family of nonnegative weights on a finite type with
total at most one. -/
noncomputable def ofFunction [Fintype α] (w : α → ℝ) (nonneg : ∀ x, 0 ≤ w x)
    (total : ∑ x, w x ≤ 1) : SubDistribution α where
  weight := Finsupp.equivFunOnFinite.symm w
  nonneg x := by simpa using nonneg x
  total_le_one := by
    have := Finset.sum_subset (Finset.subset_univ (Finsupp.equivFunOnFinite.symm w).support)
      fun x _ outside => Finsupp.notMem_support_iff.mp outside
    rw [this]
    simpa using total

@[simp] theorem ofFunction_weight [Fintype α] (w : α → ℝ) (nonneg : ∀ x, 0 ≤ w x)
    (total : ∑ x, w x ≤ 1) (x : α) : (ofFunction w nonneg total).weight x = w x := by
  simp [ofFunction]

end SubDistribution

/-! ## Probabilistic systems over a GSLT -/

set_option linter.checkUnivs false in
/-- **A probabilistic system over a GSLT**: atomic observations and labelled
steps, each a finite sub-distribution over successor terms, read modulo the
equations. -/
structure ProbabilisticSystem (S : GSLT.{uS}) where
  /-- The observation set. -/
  Atom : Type uAtom
  /-- Atomic observations. -/
  observes : Atom → S.Term → Prop
  /-- Observations cannot separate equated terms. -/
  observes_resp : ∀ (atom : Atom) {left right : S.Term},
    S.Equiv left right → (observes atom left ↔ observes atom right)
  /-- The labels. -/
  Label : Type uLabel
  /-- The labelled steps: a sub-distribution over successor terms. -/
  kernel : Label → S.Term → SubDistribution S.Term
  /-- **The weights are read modulo the equations**: equated sources give
  every equation-closed set of successors the same mass. -/
  kernel_resp : ∀ (label : Label) {left right : S.Term}, S.Equiv left right →
    ∀ C : S.Term → Prop, (∀ x y, S.Equiv x y → (C x ↔ C y)) →
      (kernel label left).mass C = (kernel label right).mass C

namespace ProbabilisticSystem

variable {S : GSLT.{uS}} (M : ProbabilisticSystem.{uS, uAtom, uLabel} S)

/-- The probability that an `label`-step from `term` lands in `C`. -/
noncomputable def prob (label : M.Label) (term : S.Term) (C : S.Term → Prop) : ℝ :=
  (M.kernel label term).mass C

/-- The mass of the equation class of `target`. -/
noncomputable def classMass (label : M.Label) (term target : S.Term) : ℝ :=
  M.prob label term (S.Equiv · target)

theorem equiv_closed (target : S.Term) :
    ∀ x y, S.Equiv x y → (S.Equiv x target ↔ S.Equiv y target) := fun _ _ equivalent =>
  ⟨fun first => S.equations.iseqv.trans (S.equations.iseqv.symm equivalent) first,
    fun second => S.equations.iseqv.trans equivalent second⟩

/-- **Class masses are a property of classes.** -/
theorem classMass_resp (label : M.Label) {term term' : S.Term} (equivalent : S.Equiv term term')
    (target : S.Term) : M.classMass label term target = M.classMass label term' target :=
  M.kernel_resp label equivalent _ (equiv_closed target)

/-! ## Support erasure -/

/-- **The support erasure**: a step goes to every term equated to a positively
weighted draw. -/
def support : System.{uAtom, uLabel} S where
  Atom := M.Atom
  observes := M.observes
  observes_resp := M.observes_resp
  Label := M.Label
  act label source target := ∃ x ∈ (M.kernel label source).weight.support, S.Equiv x target
  act_resp_left := by
    intro label left right target equivalent ⟨x, member, close⟩
    have positive : 0 < M.classMass label left target :=
      ((M.kernel label left).mass_pos_iff _).mpr ⟨x, member, close⟩
    rw [M.classMass_resp label equivalent] at positive
    obtain ⟨x', member', close'⟩ := ((M.kernel label right).mass_pos_iff _).mp positive
    exact ⟨target, ⟨x', member', close'⟩, S.equations.iseqv.refl target⟩
  act_resp_right := by
    intro label source target target' ⟨x, member, close⟩ equivalent
    exact ⟨x, member, S.equations.iseqv.trans close equivalent⟩

/-- **Erasure.**  The diamond of the support erasure holds exactly when the
step gives its body positive probability. -/
theorem support_sat_dia_iff (label : M.Label) (formula : Formula M.Atom M.Label)
    (source : S.Term) :
    M.support.sat (.dia label formula) source ↔
      0 < M.prob label source (M.support.sat formula) := by
  unfold prob
  rw [SubDistribution.mass_pos_iff]
  constructor
  · rintro ⟨target, ⟨x, member, close⟩, holds⟩
    exact ⟨x, member, (M.support.sat_resp formula close).mpr holds⟩
  · rintro ⟨x, member, holds⟩
    exact ⟨x, ⟨x, member, S.equations.iseqv.refl x⟩, holds⟩

/-! ### The normalised draws are a `Weighting` of the erased step -/

section Weighting

variable (label : M.Label) (source : S.Term)

/-- The draws of an enabled step, normalised. -/
noncomputable def normalisedLaw (enabled : 0 < (M.kernel label source).total) :
    Prob (M.kernel label source).weight.support :=
  ⟨fun x => (M.kernel label source).weight x.1 / (M.kernel label source).total,
    fun x => div_nonneg ((M.kernel label source).nonneg x.1) enabled.le, by
      rw [Finset.sum_coe_sort (M.kernel label source).weight.support
        (fun x => (M.kernel label source).weight x / (M.kernel label source).total),
        ← Finset.sum_div]
      exact div_self enabled.ne'⟩

/-- **An enabled step, normalised, is a `Weighting` of its support erasure.** -/
noncomputable def toWeighting (enabled : 0 < (M.kernel label source).total) :
    Weighting M.support label source (M.kernel label source).weight.support where
  law := M.normalisedLaw label source enabled
  draw x := x.1
  sound x _ := ⟨x.1, x.2, S.equations.iseqv.refl _⟩
  complete target := by
    rintro ⟨x, member, close⟩
    exact ⟨⟨x, member⟩, div_pos ((M.kernel label source).weight_pos member) enabled, close⟩

/-- **The weighted observer of the normalised draws is the mass over the
total.** -/
theorem chance_toWeighting (enabled : 0 < (M.kernel label source).total)
    (formula : Formula M.Atom M.Label) :
    chance M.support (M.toWeighting label source enabled).law
        (M.toWeighting label source enabled).draw formula =
      M.prob label source (M.support.sat formula) / (M.kernel label source).total := by
  classical
  unfold chance
  rw [mass_eq_sum]
  unfold prob SubDistribution.mass
  rw [Finset.sum_div]
  rw [← Finset.sum_coe_sort (M.kernel label source).weight.support]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (M.kernel label source).weight x.1 / (M.kernel label source).total *
      Set.indicator {ω | M.support.sat formula ω.1} 1 x = _
  by_cases holds : M.support.sat formula x.1
  · rw [Set.indicator_of_mem (show x ∈ {ω : (M.kernel label source).weight.support |
      M.support.sat formula ω.1} from holds), ite_eq_left holds]
    simp
  · rw [Set.indicator_of_notMem (show x ∉ {ω : (M.kernel label source).weight.support |
      M.support.sat formula ω.1} from holds), ite_eq_right holds]
    simp

/-- **Erasure through `Weighting.erasure`**: for an enabled step the support
diamond holds exactly when the normalised weighted observer is positive. -/
theorem support_sat_dia_iff_of_enabled (enabled : 0 < (M.kernel label source).total)
    (formula : Formula M.Atom M.Label) :
    M.support.sat (.dia label formula) source ↔
      0 < chance M.support (M.toWeighting label source enabled).law
        (M.toWeighting label source enabled).draw formula :=
  (M.toWeighting label source enabled).erasure formula

end Weighting

/-! ## The logic of Larsen and Skou -/

/-- **Larsen–Skou formulas**: truth, atoms, negation, conjunction, and
`more a q φ`, "an `a`-step reaches `φ` with probability more than `q`". -/
inductive LSFormula (Atom : Type uAtom) (Label : Type uLabel) : Type (max uAtom uLabel) where
  | top : LSFormula Atom Label
  | atom (atom : Atom) : LSFormula Atom Label
  | neg (inner : LSFormula Atom Label) : LSFormula Atom Label
  | conj (left right : LSFormula Atom Label) : LSFormula Atom Label
  | more (label : Label) (threshold : ℚ) (inner : LSFormula Atom Label) : LSFormula Atom Label

instance {Atom : Type uAtom} {Label : Type uLabel} : Inhabited (LSFormula Atom Label) :=
  ⟨.top⟩

/-- Finite conjunction. -/
def LSFormula.conjList {Atom : Type uAtom} {Label : Type uLabel} :
    List (LSFormula Atom Label) → LSFormula Atom Label
  | [] => .top
  | formula :: formulas => .conj formula (LSFormula.conjList formulas)

/-- Satisfaction. -/
def sat : LSFormula M.Atom M.Label → S.Term → Prop
  | .top, _ => True
  | .atom atom, term => M.observes atom term
  | .neg inner, term => ¬ sat inner term
  | .conj left right, term => sat left term ∧ sat right term
  | .more label threshold inner, term => (threshold : ℝ) < M.prob label term (sat inner)

theorem sat_conjList (formulas : List (LSFormula M.Atom M.Label)) (term : S.Term) :
    M.sat (LSFormula.conjList formulas) term ↔ ∀ formula ∈ formulas, M.sat formula term := by
  induction formulas with
  | nil => simp [LSFormula.conjList, sat]
  | cons formula formulas inductionHypothesis =>
      simp [LSFormula.conjList, sat, inductionHypothesis]

/-- **Satisfaction respects the equations.** -/
theorem sat_resp : ∀ (formula : LSFormula M.Atom M.Label) {left right : S.Term},
    S.Equiv left right → (M.sat formula left ↔ M.sat formula right)
  | .top, _, _, _ => Iff.rfl
  | .atom atom, _, _, equivalent => M.observes_resp atom equivalent
  | .neg inner, _, _, equivalent => not_congr (sat_resp inner equivalent)
  | .conj first second, _, _, equivalent =>
      and_congr (sat_resp first equivalent) (sat_resp second equivalent)
  | .more label threshold inner, _, _, equivalent => by
      simp only [sat, prob]
      rw [M.kernel_resp label equivalent _ fun x y close => sat_resp inner close]

/-- Two terms satisfy the same Larsen–Skou formulas. -/
def LogicallyEquivalent (left right : S.Term) : Prop :=
  ∀ formula : LSFormula M.Atom M.Label, M.sat formula left ↔ M.sat formula right

/-- Hennessy–Milner formulas of the erasure, read as Larsen–Skou formulas: the
diamond is the modality with threshold `0`. -/
def ofHM : Formula M.Atom M.Label → LSFormula M.Atom M.Label
  | .top => .top
  | .atom atom => .atom atom
  | .conj left right => .conj (ofHM left) (ofHM right)
  | .neg inner => .neg (ofHM inner)
  | .dia label inner => .more label 0 (ofHM inner)

/-- **The support erasure is the threshold-`0` fragment.** -/
theorem support_sat_iff : ∀ (formula : Formula M.Atom M.Label) (term : S.Term),
    M.support.sat formula term ↔ M.sat (M.ofHM formula) term
  | .top, _ => Iff.rfl
  | .atom _, _ => Iff.rfl
  | .conj left right, term => and_congr (support_sat_iff left term) (support_sat_iff right term)
  | .neg inner, term => not_congr (support_sat_iff inner term)
  | .dia label inner, term => by
      refine (M.support_sat_dia_iff label inner term).trans ?_
      simp only [ofHM, sat, Rat.cast_zero, prob]
      rw [(M.kernel label term).mass_congr fun x _ => support_sat_iff inner x]

/-! ## The weighted form -/

open Mettapedia.GSLT.WeightedAdequacy (WeightedSpan UpwardClosed Separating)
open scoped NNReal

/-- Reals agreeing on every rational lower bound are equal. -/
theorem eq_of_forall_rat_lt_iff {a b : ℝ} (same : ∀ q : ℚ, (q : ℝ) < a ↔ (q : ℝ) < b) :
    a = b := by
  by_contra different
  rcases lt_or_gt_of_ne different with less | greater
  · obtain ⟨q, above, below⟩ := exists_rat_btwn less
    exact absurd ((same q).mpr below) (not_lt.mpr above.le)
  · obtain ⟨q, above, below⟩ := exists_rat_btwn greater
    exact absurd ((same q).mp below) (not_lt.mpr above.le)

/-- **The strict rational thresholds**: weight more than `q`. -/
def moreTest (q : ℚ) (w : ℝ≥0) : Prop := (q : ℝ) < w

theorem upwardClosed_moreTest : UpwardClosed moreTest := by
  rintro q a b above ⟨c, rfl⟩
  show (q : ℝ) < ((a + c : ℝ≥0) : ℝ)
  rw [NNReal.coe_add]
  exact lt_of_lt_of_le above (le_add_of_nonneg_right c.coe_nonneg)

theorem separating_moreTest : Separating moreTest :=
  fun _ _ same => NNReal.coe_injective (eq_of_forall_rat_lt_iff same)

/-- The draws of the steps, as edges. -/
abbrev Draw : Type _ :=
  {draw : M.Label × S.Term × S.Term // draw.2.2 ∈ (M.kernel draw.1 draw.2.1).weight.support}

/-- **A probabilistic system as a weighted span**: one edge per draw, weighted
by its probability. -/
noncomputable abbrev weighted : WeightedSpan S.Term ℝ≥0 where
  span := ⟨M.Draw, fun draw => draw.1.2.1, fun draw => draw.1.2.2⟩
  Label := M.Label
  label draw := draw.1.1
  weight draw := ⟨(M.kernel draw.1.1 draw.1.2.1).weight draw.1.2.2, (M.kernel _ _).nonneg _⟩
  Atom := M.Atom
  observes := M.observes

/-- The draws of one step, listed. -/
noncomputable def drawsOf (label : M.Label) (term : S.Term) : Finset M.weighted.span.Edge :=
  (M.kernel label term).weight.support.attach.map
    ⟨fun target => (⟨(label, term, target.1), target.2⟩ : M.Draw), by
      intro first second same
      apply Subtype.ext
      simpa using congrArg (fun draw : M.Draw => draw.1.2.2) same⟩

theorem mem_drawsOf (label : M.Label) (term : S.Term) (draw : M.weighted.span.Edge) :
    draw ∈ M.drawsOf label term ↔
      M.weighted.label draw = label ∧ M.weighted.span.source draw = term := by
  obtain ⟨⟨label', term', target⟩, member⟩ := draw
  constructor
  · intro inside
    obtain ⟨⟨target', member'⟩, _, same⟩ := Finset.mem_map.mp inside
    have first := congrArg (fun draw : M.Draw => draw.1.1) same
    have second := congrArg (fun draw : M.Draw => draw.1.2.1) same
    exact ⟨first.symm, second.symm⟩
  · rintro ⟨labelled, from_⟩
    obtain rfl : label' = label := labelled
    obtain rfl : term' = term := from_
    exact Finset.mem_map.mpr ⟨⟨target, member⟩, Finset.mem_attach _ _, rfl⟩

theorem weighted_edgeFinite : M.weighted.EdgeFinite := fun label term =>
  (M.drawsOf label term).finite_toSet.subset fun draw inside =>
    (M.mem_drawsOf label term draw).mpr inside

open Classical in
theorem coe_sum_drawsOf (label : M.Label) (term : S.Term) (C : S.Term → Prop) :
    ((∑ draw ∈ (M.drawsOf label term).filter (fun draw => C (M.weighted.span.target draw)),
        M.weighted.weight draw : ℝ≥0) : ℝ) = M.prob label term C := by
  rw [NNReal.coe_sum, Finset.sum_filter]
  unfold prob SubDistribution.mass drawsOf
  rw [Finset.sum_map, ← Finset.sum_attach (M.kernel label term).weight.support]
  rfl

/-- **The threshold modality of the weighted form is the Larsen–Skou
modality.** -/
theorem weighted_reaches_iff (label : M.Label) (term : S.Term) (C : S.Term → Prop) (q : ℚ) :
    M.weighted.Reaches moreTest label term C q ↔ (q : ℝ) < M.prob label term C := by
  classical
  rw [M.weighted.reaches_iff_of_edges moreTest upwardClosed_moreTest (M.drawsOf label term)
    (M.mem_drawsOf label term) C q]
  show (q : ℝ) < ((∑ draw ∈ (M.drawsOf label term).filter
      (fun draw => C (M.weighted.span.target draw)), M.weighted.weight draw : ℝ≥0) : ℝ) ↔ _
  rw [M.coe_sum_drawsOf]

/-- A Larsen–Skou formula as a formula of the strict rational thresholds. -/
def LSFormula.toWeighted {Atom : Type uAtom} {Label : Type uLabel} :
    LSFormula Atom Label → WeightedAdequacy.Formula Atom Label ℚ
  | .top => .top
  | .atom a => .atom a
  | .neg inner => .neg inner.toWeighted
  | .conj left right => .conj left.toWeighted right.toWeighted
  | .more label threshold inner => .test label threshold inner.toWeighted

/-- A formula of the strict rational thresholds as a Larsen–Skou formula. -/
def LSFormula.ofWeighted {Atom : Type uAtom} {Label : Type uLabel} :
    WeightedAdequacy.Formula Atom Label ℚ → LSFormula Atom Label
  | .top => .top
  | .atom a => .atom a
  | .neg inner => .neg (LSFormula.ofWeighted inner)
  | .conj left right => .conj (LSFormula.ofWeighted left) (LSFormula.ofWeighted right)
  | .test label threshold inner => .more label threshold (LSFormula.ofWeighted inner)

theorem sat_toWeighted : ∀ (formula : LSFormula M.Atom M.Label) (term : S.Term),
    M.weighted.sat moreTest formula.toWeighted term ↔ M.sat formula term
  | .top, _ => Iff.rfl
  | .atom _, _ => Iff.rfl
  | .neg inner, term => not_congr (sat_toWeighted inner term)
  | .conj left right, term => and_congr (sat_toWeighted left term) (sat_toWeighted right term)
  | .more label threshold inner, term => by
      show M.weighted.Reaches moreTest label term (M.weighted.sat moreTest inner.toWeighted)
          threshold ↔ (threshold : ℝ) < M.prob label term (M.sat inner)
      rw [M.weighted_reaches_iff, prob, prob,
        (M.kernel label term).mass_congr fun x _ => sat_toWeighted inner x]

theorem sat_ofWeighted :
    ∀ (formula : WeightedAdequacy.Formula M.Atom M.Label ℚ) (term : S.Term),
      M.sat (LSFormula.ofWeighted formula) term ↔ M.weighted.sat moreTest formula term
  | .top, _ => Iff.rfl
  | .atom _, _ => Iff.rfl
  | .neg inner, term => not_congr (sat_ofWeighted inner term)
  | .conj left right, term => and_congr (sat_ofWeighted left term) (sat_ofWeighted right term)
  | .test label threshold inner, term => by
      show (threshold : ℝ) < M.prob label term (M.sat (LSFormula.ofWeighted inner)) ↔
        M.weighted.Reaches moreTest label term (M.weighted.sat moreTest inner) threshold
      rw [M.weighted_reaches_iff, prob, prob,
        (M.kernel label term).mass_congr fun x _ => sat_ofWeighted inner x]

/-- Logical equivalence is logical equivalence of the weighted form. -/
theorem logicallyEquivalent_iff_weighted {left right : S.Term} :
    M.LogicallyEquivalent left right ↔ M.weighted.LogicallyEquivalent moreTest left right := by
  constructor
  · intro equivalent formula
    rw [← M.sat_ofWeighted, ← M.sat_ofWeighted]
    exact equivalent (LSFormula.ofWeighted formula)
  · intro equivalent formula
    rw [← M.sat_toWeighted, ← M.sat_toWeighted]
    exact equivalent formula.toWeighted

/-! ## Larsen–Skou bisimulation -/

/-- A predicate closed under a relation. -/
def ClosedUnder (relation : S.Term → S.Term → Prop) (C : S.Term → Prop) : Prop :=
  ∀ x y, relation x y → (C x ↔ C y)

/-- **A Larsen–Skou bisimulation**: an equivalence containing the equations,
preserving atoms, under which related terms give every closed set the same
mass under every label. -/
structure IsLSBisimulation (relation : S.Term → S.Term → Prop) : Prop where
  equivalence : Equivalence relation
  equations : ∀ {left right}, S.Equiv left right → relation left right
  observes : ∀ {left right}, relation left right → ∀ atom,
    (M.observes atom left ↔ M.observes atom right)
  masses : ∀ {left right}, relation left right → ∀ (label : M.Label) (C : S.Term → Prop),
    ClosedUnder relation C → M.prob label left C = M.prob label right C

/-- **Larsen–Skou bisimilarity.** -/
def LSBisimilar (left right : S.Term) : Prop :=
  ∃ relation, M.IsLSBisimulation relation ∧ relation left right

variable {M} in
/-- **A Larsen–Skou bisimulation is a bisimulation of the weighted form.** -/
theorem IsLSBisimulation.isBisimulation_weighted {relation : S.Term → S.Term → Prop}
    (bisimulation : M.IsLSBisimulation relation) :
    M.weighted.IsBisimulation moreTest relation :=
  ⟨fun _ _ related atom => bisimulation.observes related atom,
    fun left right related label C closed threshold => by
      rw [M.weighted_reaches_iff, M.weighted_reaches_iff,
        bisimulation.masses related label C closed]⟩

variable {M} in
/-- **Soundness**, read off the weighted theorem. -/
theorem IsLSBisimulation.sat_iff {relation : S.Term → S.Term → Prop}
    (bisimulation : M.IsLSBisimulation relation) :
    ∀ (formula : LSFormula M.Atom M.Label) {left right : S.Term},
      relation left right → (M.sat formula left ↔ M.sat formula right) := by
  intro formula left right related
  rw [← M.sat_toWeighted, ← M.sat_toWeighted]
  exact M.weighted.sat_iff_of_isBisimulation moreTest bisimulation.isBisimulation_weighted
    formula.toWeighted related

variable {M} in
theorem LSBisimilar.logicallyEquivalent {left right : S.Term}
    (bisimilar : M.LSBisimilar left right) : M.LogicallyEquivalent left right := by
  obtain ⟨relation, bisimulation, related⟩ := bisimilar
  exact fun formula => bisimulation.sat_iff formula related

/-- **Logical equivalence is a Larsen–Skou bisimulation**, read off the weighted
theorem: the supports are finite, so logical equivalence of the weighted form
is a bisimulation there, and the rational thresholds separate the masses. -/
theorem isLSBisimulation_logicallyEquivalent : M.IsLSBisimulation M.LogicallyEquivalent where
  equivalence := ⟨fun _ _ => Iff.rfl, fun same formula => (same formula).symm,
    fun first second formula => (first formula).trans (second formula)⟩
  equations equivalent formula := M.sat_resp formula equivalent
  observes related atom := related (.atom atom)
  masses := by
    intro left right equivalent label C closed
    have whole := M.weighted.isBisimulation_logicallyEquivalent moreTest
      (M.weighted.imageFiniteUpTo_of_edgeFinite M.weighted_edgeFinite
        (M.weighted.logicallyEquivalent_refl moreTest))
    refine eq_of_forall_rat_lt_iff fun q => ?_
    rw [← M.weighted_reaches_iff, ← M.weighted_reaches_iff]
    exact whole.2 left right (M.logicallyEquivalent_iff_weighted.mp equivalent) label C
      (fun a b related => closed a b (M.logicallyEquivalent_iff_weighted.mpr related)) q

/-- **The logical characterisation of Larsen–Skou bisimilarity.** -/
theorem lsBisimilar_iff_logicallyEquivalent {left right : S.Term} :
    M.LSBisimilar left right ↔ M.LogicallyEquivalent left right :=
  ⟨fun bisimilar => bisimilar.logicallyEquivalent,
    fun equivalent => ⟨_, M.isLSBisimulation_logicallyEquivalent, equivalent⟩⟩

variable {M} in
/-- Logical equivalence is the largest Larsen–Skou bisimulation. -/
theorem IsLSBisimulation.le_logicallyEquivalent {relation : S.Term → S.Term → Prop}
    (bisimulation : M.IsLSBisimulation relation) {left right : S.Term}
    (related : relation left right) : M.LogicallyEquivalent left right :=
  fun formula => bisimulation.sat_iff formula related

/-! ## Erasure of bisimulations -/

variable {M} in
/-- **A Larsen–Skou bisimulation is a bisimulation of the support erasure.** -/
theorem IsLSBisimulation.isBisimulation_support {relation : S.Term → S.Term → Prop}
    (bisimulation : M.IsLSBisimulation relation) : M.support.IsBisimulation relation := by
  have transfer : ∀ {left right}, relation left right → ∀ (label : M.Label) {left'},
      M.support.act label left left' → ∃ right', M.support.act label right right' ∧
        relation left' right' := by
    intro left right related label left' ⟨x, member, close⟩
    have closedSet : ClosedUnder relation (relation left') := fun y z yz =>
      ⟨fun first => bisimulation.equivalence.trans first yz,
        fun second => bisimulation.equivalence.trans second (bisimulation.equivalence.symm yz)⟩
    have positive : 0 < M.prob label left (relation left') :=
      ((M.kernel label left).mass_pos_iff _).mpr ⟨x, member,
        bisimulation.equivalence.symm (bisimulation.equations close)⟩
    rw [bisimulation.masses related label _ closedSet] at positive
    obtain ⟨y, member', related'⟩ := ((M.kernel label right).mass_pos_iff _).mp positive
    exact ⟨y, ⟨y, member', S.equations.iseqv.refl y⟩, related'⟩
  refine ⟨?_, ?_, ?_⟩
  · intro left right related label left' step
    exact transfer related label step
  · intro left right related label right' step
    obtain ⟨left', step', related'⟩ :=
      transfer (bisimulation.equivalence.symm related) label step
    exact ⟨left', step', bisimulation.equivalence.symm related'⟩
  · intro left right related atom
    exact bisimulation.observes related atom

variable {M} in
/-- **Larsen–Skou bisimilar terms are bisimilar in the support erasure.** -/
theorem LSBisimilar.support_bisimilar {left right : S.Term} (bisimilar : M.LSBisimilar left right) :
    M.support.Bisimilar left right := by
  obtain ⟨relation, bisimulation, related⟩ := bisimilar
  exact ⟨relation, bisimulation.isBisimulation_support, related⟩

end ProbabilisticSystem

end Mettapedia.GSLT.Distinction.Probabilistic
