module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Probability.Distributions.Uniform
public import Mettapedia.PLN.Bridges.HOL.ProbHOLWorldModelBridge
public import Mettapedia.PLN.Bridges.HOL.PLNWorldModelHOLCore

/-!
# Empirical Special Case of Probabilistic HOL

This module proves that the existing multiset-counting HOL↔WM semantics is a
genuine special case of the new infinitary-first `ProbHOL` semantics.

The construction preserves multiplicity exactly by using the uniform `PMF`
induced by a nonempty multiset of pointed Henkin models. Duplicate models
contribute repeated mass, matching the current empirical PLN interpretation.

This semantic probability layer stays distinct from the dynamic belief-process
layer motivated by Garrabrant, Benson-Tilsen, Critch, Soares, and Taylor,
*Logical Induction*, arXiv:1609.03543v5 (2020).
-/

@[expose] public section

namespace Mettapedia.PLN.Bridges.HOL.Probabilistic

open Mettapedia.Logic.HOL.Probabilistic

open Mettapedia.Logic.HOL
open Mettapedia.PLN.Bridges.HOL.ProbHOLWorldModelBridge
open Mettapedia.PLN.Bridges.HOL.PLNWorldModelHOLCore
open Mettapedia.PLN.Evidence
open Mettapedia.PLN.WorldModel
open Mettapedia.PLN.WorldModel.PLNWorldModelCrispSpecialization
open scoped ENNReal

universe u v w

variable {Base : Type u} {Const : Ty Base → Type v}

noncomputable section

local instance instEmpiricalMeasurableSpace :
    MeasurableSpace (HenkinModel.{u, v, w} Base Const) := ⊤

local instance instEmpiricalDecidableHolSatisfies (φ : ClosedFormula Const) :
    DecidablePred (fun M : HenkinModel.{u, v, w} Base Const => holSatisfies M φ) :=
  Classical.decPred _

/-- Empirical `ProbHOL` model space induced by the raw model type itself, equipped
with the discrete measurable structure in which every set is measurable. -/
noncomputable abbrev empiricalModelSpace
    (_W : Multiset (HenkinModel.{u, v, w} Base Const)) :
    ModelSpace Base Const where
  Idx := HenkinModel.{u, v, w} Base Const
  instMeasurableSpace := inferInstance
  model := id
  measurable_sentence_event := by
    intro φ
    trivial

private theorem staticQueryStrength_eq_count_ratio
    (W : Multiset (HenkinModel.{u, v, w} Base Const))
    (hW : W ≠ 0)
    (φ : ClosedFormula Const) :
    BinaryWorldModel.queryStrength
        (State := Multiset (HenkinModel.{u, v, w} Base Const))
        (Query := HOLQuery Const)
        W φ =
      (Multiset.countP
          (fun M : HenkinModel.{u, v, w} Base Const => holSatisfies M φ) W : ℝ≥0∞) /
        (W.card : ℝ≥0∞) := by
  let p : HenkinModel.{u, v, w} Base Const → Prop := fun M => holSatisfies M φ
  letI : DecidablePred p := Classical.decPred p
  have hcardNat : W.card ≠ 0 := by
    intro hcard
    exact hW (Multiset.card_eq_zero.mp hcard)
  have hcardENN : (W.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hcardNat
  unfold BinaryWorldModel.queryStrength BinaryEvidence.toStrength
  change
    (if (crispEvidence holSatisfies W φ).total = 0 then 0
      else (crispEvidence holSatisfies W φ).pos /
        (crispEvidence holSatisfies W φ).total) =
      (Multiset.countP p W : ℝ≥0∞) / (W.card : ℝ≥0∞)
  rw [crispEvidence_total holSatisfies W _, ite_eq_right hcardENN]
  simp [crispEvidence, p]

/-- The uniform empirical measure induced by a nonempty multiset is a probability measure. -/
theorem isProbabilityMeasure_ofMultiset
    {α : Type*} [MeasurableSpace α]
    (W : Multiset α) (hW : W ≠ 0) :
    MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.ofMultiset W) := by
  classical
  refine ⟨?_⟩
  rw [MeasureTheory.Measure.ofMultiset]
  simp [MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, Multiset.toFinset_sum_count_eq, ← div_eq_mul_inv]
  have hcard : (W.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Multiset.card_eq_zero.not.mpr hW)
  exact ENNReal.div_self hcard (ENNReal.natCast_ne_top W.card)

/-- Semantic `ProbHOL` sentence probability of the empirical multiset sample. -/
theorem empiricalSentenceProb_eq_count_ratio
    (W : Multiset (HenkinModel.{u, v, w} Base Const))
    (_hW : W ≠ 0)
    (φ : ClosedFormula Const) :
    sentenceProb
        (empiricalModelSpace (Base := Base) (Const := Const) W)
        (MeasureTheory.Measure.ofMultiset W)
        φ =
      (Multiset.countP
          (fun M : HenkinModel.{u, v, w} Base Const => holSatisfies M φ) W : ℝ≥0∞) /
        (W.card : ℝ≥0∞) := by
  classical
  let p : HenkinModel.{u, v, w} Base Const → Prop := fun M => holSatisfies M φ
  letI : DecidablePred p := Classical.decPred p
  have hmeas :
      MeasurableSet
        ((empiricalModelSpace (Base := Base) (Const := Const) W).sentenceEvent φ) := by
    change MeasurableSet {i : HenkinModel.{u, v, w} Base Const | holSatisfies i φ}
    trivial
  change MeasureTheory.Measure.ofMultiset W
      ((empiricalModelSpace (Base := Base) (Const := Const) W).sentenceEvent φ) = _
  rw [MeasureTheory.Measure.ofMultiset]
  simp [MeasureTheory.Measure.dirac_apply' _ hmeas, Set.indicator_apply]
  rw [← Finset.sum_filter]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← div_eq_mul_inv]
  have hfilter :
      ∑ x ∈ W.toFinset.filter
          (fun x => x ∈ (empiricalModelSpace (Base := Base) (Const := Const) W).sentenceEvent φ),
          W.count x =
        (W.filter p).card := by
    rw [← Multiset.toFinset_sum_count_eq (W.filter p)]
    refine Finset.sum_congr ?_ ?_
    · ext x
      rw [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_toFinset, Multiset.mem_filter]
      rfl
    · intro x hx
      have hpx : p x := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hx)).2
      exact (Multiset.count_filter_of_pos hpx).symm
  rw [hfilter, Multiset.countP_eq_card_filter]
  rfl

/-- The old static HOL-WM strength is the empirical special case of semantic
sentence probability over multisets of pointed Henkin models. -/
theorem empiricalSentenceProb_eq_staticQueryStrength
    (W : Multiset (HenkinModel.{u, v, w} Base Const))
    (hW : W ≠ 0)
    (φ : ClosedFormula Const) :
    sentenceProb
        (empiricalModelSpace (Base := Base) (Const := Const) W)
        (MeasureTheory.Measure.ofMultiset W)
        φ =
      BinaryWorldModel.queryStrength
        (State := Multiset (HenkinModel.{u, v, w} Base Const))
        (Query := HOLQuery Const)
        W φ := by
  rw [empiricalSentenceProb_eq_count_ratio (Base := Base) (Const := Const) W hW φ,
    staticQueryStrength_eq_count_ratio (Base := Base) (Const := Const) W hW φ]

/-- The probabilistic WM-facing strength induced by the empirical measure agrees
with the existing static HOL-WM query strength. -/
theorem empiricalProbQueryStrength_eq_staticQueryStrength
    (W : Multiset (HenkinModel.{u, v, w} Base Const))
    (hW : W ≠ 0)
    (φ : ClosedFormula Const) :
    probQueryStrength
        (empiricalModelSpace (Base := Base) (Const := Const) W)
        (MeasureTheory.Measure.ofMultiset W)
        φ =
      BinaryWorldModel.queryStrength
        (State := Multiset (HenkinModel.{u, v, w} Base Const))
        (Query := HOLQuery Const)
        W φ := by
  rw [probQueryStrength_eq_sentenceProb
      (S := empiricalModelSpace (Base := Base) (Const := Const) W)
      (μ := MeasureTheory.Measure.ofMultiset W)
      (hμ := isProbabilityMeasure_ofMultiset W hW)]
  exact empiricalSentenceProb_eq_staticQueryStrength (Base := Base) (Const := Const) W hW φ

/-- Singleton empirical semantic probability agrees with the old singleton
adequacy theorem on satisfying queries. -/
theorem empiricalSentenceProb_singleton_of_satisfies
    (M : HenkinModel.{u, v, w} Base Const)
    (φ : ClosedFormula Const)
    (hφ : holSatisfies M φ) :
    sentenceProb
        (empiricalModelSpace (Base := Base) (Const := Const)
          ({M} : Multiset (HenkinModel.{u, v, w} Base Const)))
        (MeasureTheory.Measure.ofMultiset
          ({M} : Multiset (HenkinModel.{u, v, w} Base Const)))
        φ = 1 := by
  rw [empiricalSentenceProb_eq_staticQueryStrength
      (Base := Base) (Const := Const)
      ({M} : Multiset (HenkinModel.{u, v, w} Base Const))
      (by simp) φ]
  exact queryStrength_singleton_of_satisfies holSatisfies M φ hφ

/-- Singleton empirical semantic probability agrees with the old singleton
adequacy theorem on non-satisfying queries. -/
theorem empiricalSentenceProb_singleton_of_not_satisfies
    (M : HenkinModel.{u, v, w} Base Const)
    (φ : ClosedFormula Const)
    (hφ : ¬ holSatisfies M φ) :
    sentenceProb
        (empiricalModelSpace (Base := Base) (Const := Const)
          ({M} : Multiset (HenkinModel.{u, v, w} Base Const)))
        (MeasureTheory.Measure.ofMultiset
          ({M} : Multiset (HenkinModel.{u, v, w} Base Const)))
        φ = 0 := by
  rw [empiricalSentenceProb_eq_staticQueryStrength
      (Base := Base) (Const := Const)
      ({M} : Multiset (HenkinModel.{u, v, w} Base Const))
      (by simp) φ]
  exact queryStrength_singleton_of_not_satisfies holSatisfies M φ hφ

end

end Mettapedia.PLN.Bridges.HOL.Probabilistic
