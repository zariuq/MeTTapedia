module

public import Mettapedia.TypeTheory.BubbleWeakness
public import Mettapedia.Logic.WorldModel.SatisfactionCredal

/-!
# Bubbles are states of the world model of their strict models

A bubble declares the steps it treats as definitional, and its strict models are the congruences
of the core that satisfy them (`BubbleWeakness`).  Read through the world model of that
satisfaction relation (`Logic.WorldModel.Satisfaction`), a bubble is a state: widening a bubble is
revision (`equations_or`), and an equation is answered by the strict models that identify its two
sides and those that separate them.

* **Definitional equality is the absence of a separating strict model**
  (`convertible_iff_refuting_eq_empty`), by completeness of conversion.
* **One model turns evidence into proof.**  Every catalog of strict models supports a bubble's
  conversions (`catalog_supports_convertible`), and a catalog holding the bubble's own conversion
  model supports nothing else (`catalog_with_conversionModel`).
* **Counts.**  Over a finite catalog holding the conversion model, no catalogued model separates an
  equation exactly when the bubble converts it (`refutations_zero_iff`).  For every finite catalog,
  the supporting and separating counts of any equation add up to the bubble's Bennett weakness over
  the catalog (`Satisfaction.counts_add_up`).
* **Definitional equality is robust credal certainty** (`convertible_iff_robustly_certain`): over a
  finite catalog holding the conversion model, indexed as in `BubbleSelection`, a bubble converts an
  equation exactly when every nonempty credal state it admits gives the equation lower probability one;
  converted equations have credal width zero (`width_eq_zero_of_convertible`).
* **Proof and openness agree under the vacuous credal state** (`vacuous_interval`): a definitional
  equation has lower and upper score one; any other has lower score zero and is open, with width one,
  exactly when some catalogued strict model of the bubble identifies its sides.  A catalog holding the
  degenerate model leaves every non-definitional equation open (`vacuous_open_of_total`).
* **Control: confirmations without a separating model mislead** (`degenerate_catalog_misleads`).
  The catalog holding only the congruence that identifies everything supports `𝒰 ≡ Prop` for the
  global judgment, which does not convert it.
* **Forgetting.**  Removing a declared step restores the answers of the bubble that did not declare
  it (`forget_step_exact`), while removing one equation from a closed conversion changes no
  conversion at all (`closed_forgetting_noop`).  Unlearning needs the declared steps, not their
  consequences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.BubbleWorldModel

open Set
open Mettapedia.Logic.TheoryModel
open Mettapedia.Logic.WorldModel.Satisfaction
open Mettapedia.TypeTheory.BubbleConversion
open Mettapedia.TypeTheory.BubbleWeakness
open Mettapedia.Logic.HOL
open Mettapedia.Logic.HOL.Embedding.SimpleSliceOfDependent

universe u v

variable {Base : Type u} {Const : Ty Base → Type v}

/-- **The world model of the core's strict models**: bubbles, read as their declared equations, are
its states. -/
abbrev bubbleWorld :
    MonoidalWorldModel (Set (Expr Base Const × Expr Base Const)) (Expr Base Const × Expr Base Const)
      (Possibilities (Congruence Base Const)) :=
  world strictSat

/-- **Widening a bubble is revision**: declaring the steps of either of two bubbles revises the one by
the other. -/
theorem equations_or (small large : Expr Base Const → Expr Base Const → Prop) :
    equations (fun e e' => small e e' ∨ large e e') =
      bubbleWorld.revise (equations small) (equations large) :=
  Set.ext fun _ => Iff.rfl

/-- **Definitional equality is the absence of a separating strict model.** -/
theorem convertible_iff_refuting_eq_empty {rules : Expr Base Const → Expr Base Const → Prop}
    {e e' : Expr Base Const} :
    Convertible rules e e' ↔ (answer strictSat (equations rules) (e, e')).refuting = ∅ :=
  convertible_iff_entails.trans (entails_iff_refuting_eq_empty strictSat)

/-- The conversion model identifies only conversions. -/
theorem conversionModel_generic (rules : Expr Base Const → Expr Base Const → Prop)
    (φ : Expr Base Const × Expr Base Const) (holds : strictSat (conversionModel rules) φ) :
    Entails strictSat (equations rules) φ :=
  convertible_iff_entails.mp holds

/-- Every catalog supports a bubble's conversions. -/
theorem catalog_supports_convertible (catalog : Set (Congruence Base Const))
    {rules : Expr Base Const → Expr Base Const → Prop} {e e' : Expr Base Const}
    (converted : Convertible rules e e') : CatalogSupports strictSat catalog (equations rules) (e, e') :=
  catalog_sound strictSat catalog (convertible_iff_entails.mp converted)

/-- **One model turns evidence into proof**: a catalog holding the bubble's own conversion model
supports exactly the bubble's conversions. -/
theorem catalog_with_conversionModel {catalog : Set (Congruence Base Const)}
    {rules : Expr Base Const → Expr Base Const → Prop} (mem : conversionModel rules ∈ catalog)
    (e e' : Expr Base Const) :
    CatalogSupports strictSat catalog (equations rules) (e, e') ↔ Convertible rules e e' :=
  (catalog_decides_of_generic strictSat mem (conversionModel_mem rules) (conversionModel_generic rules)
    (e, e')).trans convertible_iff_entails.symm

/-! ## Counts over a catalog -/

/-- **No catalogued model separates an equation exactly when the bubble converts it**, for a finite
catalog holding the conversion model. -/
theorem refutations_zero_iff {catalog : Set (Congruence Base Const)} (finite : catalog.Finite)
    {rules : Expr Base Const → Expr Base Const → Prop} (mem : conversionModel rules ∈ catalog)
    (e e' : Expr Base Const) :
    (counts strictSat catalog (equations rules) (e, e')).2 = 0 ↔ Convertible rules e e' := by
  rw [← catalog_with_conversionModel mem, catalogSupports_iff]
  exact Set.ncard_eq_zero (finite.subset inter_subset_right)

/-! ## Credal certainty -/

section Credal

open Mettapedia.Logic.WorldModel.SatisfactionCredal
open Mettapedia.Enactive.CredalWeakness
open Mettapedia.ProbabilityTheory.ImpreciseProbability.DesirableGambles

variable {n : ℕ}

/-- **Definitional equality is robust credal certainty**: over a finite catalog holding the
conversion model, a bubble converts an equation exactly when every nonempty credal state it admits
gives the equation lower probability one. -/
theorem convertible_iff_robustly_certain (catalog : Fin n → Congruence Base Const)
    {rules : Expr Base Const → Expr Base Const → Prop} {i : Fin n} (conversion : catalog i = conversionModel rules)
    (e e' : Expr Base Const) :
    Convertible rules e e' ↔
      ∀ credal : CredalSetFinite (Fin n), credal.Nonempty → Admitted strictSat catalog (equations rules) credal →
        (querySystem strictSat catalog).lowerScore credal (e, e') = 1 := by
  rw [lowerScore_one_iff_supports]
  exact (catalog_with_conversionModel (catalog := range catalog) ⟨i, conversion⟩ e e').symm

/-- **A converted equation has credal width zero** under every nonempty credal state the bubble
admits. -/
theorem width_eq_zero_of_convertible (catalog : Fin n → Congruence Base Const)
    {rules : Expr Base Const → Expr Base Const → Prop} {e e' : Expr Base Const}
    (converted : Convertible rules e e') {credal : CredalSetFinite (Fin n)} (nonempty : credal.Nonempty)
    (admitted : Admitted strictSat catalog (equations rules) credal) :
    (querySystem strictSat catalog).upperScore credal (e, e') -
        (querySystem strictSat catalog).lowerScore credal (e, e') = 0 :=
  width_eq_zero_of_supports strictSat catalog nonempty admitted
    (catalog_supports_convertible (range catalog) converted)

/-- **Proof and openness agree**: under the vacuous credal state of a bubble, over a finite catalog
holding its conversion model, a definitional equation has lower and upper score one; any other
equation has lower score zero, and is open, with width one, exactly when some catalogued strict model
of the bubble identifies its sides. -/
theorem vacuous_interval (catalog : Fin n → Congruence Base Const)
    {rules : Expr Base Const → Expr Base Const → Prop} {i : Fin n}
    (conversion : catalog i = conversionModel rules) (e e' : Expr Base Const) :
    (Convertible rules e e' →
        (querySystem strictSat catalog).lowerScore (vacuous strictSat catalog (equations rules)) (e, e') = 1 ∧
          (querySystem strictSat catalog).upperScore (vacuous strictSat catalog (equations rules)) (e, e') = 1) ∧
      (¬ Convertible rules e e' →
        (querySystem strictSat catalog).lowerScore (vacuous strictSat catalog (equations rules)) (e, e') = 0 ∧
          ((querySystem strictSat catalog).upperScore (vacuous strictSat catalog (equations rules)) (e, e') -
              (querySystem strictSat catalog).lowerScore (vacuous strictSat catalog (equations rules)) (e, e') =
                1 ↔
            ∃ j, catalog j ∈ models strictSat (equations rules) ∧ (catalog j).rel e e')) := by
  have model : catalog i ∈ models strictSat (equations rules) := conversion ▸ conversionModel_mem rules
  have nonempty := vacuous_nonempty strictSat catalog model
  have admitted := vacuous_admitted strictSat catalog (equations rules)
  refine ⟨fun converted => ?_, fun separated => ?_⟩
  · have supports := catalog_supports_convertible (range catalog) converted
    exact ⟨lowerScore_eq_one_of_supports strictSat catalog nonempty admitted supports,
      upperScore_eq_one_of_supports strictSat catalog nonempty admitted supports⟩
  · have refutes : ¬ strictSat (catalog i) (e, e') := by
      rw [conversion]
      exact separated
    refine ⟨vacuous_lowerScore_eq_zero strictSat catalog model refutes, ?_⟩
    rw [vacuous_width_eq_one_iff strictSat catalog model]
    exact ⟨fun opened => opened.1, fun supporter => ⟨supporter, i, model, refutes⟩⟩

/-- **A catalog holding the degenerate model leaves every non-definitional equation open.** -/
theorem vacuous_open_of_total (catalog : Fin n → Congruence Base Const)
    {rules : Expr Base Const → Expr Base Const → Prop} {i j : Fin n}
    (conversion : catalog i = conversionModel rules) (degenerate : catalog j = total)
    {e e' : Expr Base Const} (separated : ¬ Convertible rules e e') :
    (querySystem strictSat catalog).upperScore (vacuous strictSat catalog (equations rules)) (e, e') -
        (querySystem strictSat catalog).lowerScore (vacuous strictSat catalog (equations rules)) (e, e') = 1 :=
  ((vacuous_interval catalog conversion e e').2 separated).2.mpr
    ⟨j, degenerate ▸ total_mem_models rules, by rw [degenerate]; trivial⟩

end Credal

/-- **Control: confirmations without a separating model mislead.** The catalog holding only the
congruence that identifies everything supports `𝒰 ≡ Prop` for the global judgment, which does not
convert it. -/
theorem degenerate_catalog_misleads :
    CatalogSupports strictSat {total} (equations (noSteps : Expr Base Const → Expr Base Const → Prop))
        (Expr.univ, Expr.prop) ∧
      ¬ Convertible (noSteps : Expr Base Const → Expr Base Const → Prop) Expr.univ Expr.prop := by
  refine ⟨catalog_of_everything strictSat total_strictSat _ _, fun converted => ?_⟩
  have model : syntactic ∈ models strictSat
      (equations (noSteps : Expr Base Const → Expr Base Const → Prop)) := by
    rw [models_noSteps]
    exact mem_univ _
  have same : (Expr.univ : Expr Base Const) = Expr.prop := rel_of_convertible model converted
  cases same

/-! ## Forgetting -/

/-- **Forgetting a declared step restores the bubble that did not declare it.** -/
theorem forget_step_exact {rules : Expr Base Const → Expr Base Const → Prop} {e e' : Expr Base Const}
    (fresh : ¬ rules e e') (φ : Expr Base Const × Expr Base Const) :
    answer strictSat (forget (e, e') (bubbleWorld.revise (equations rules) {(e, e')})) φ =
      answer strictSat (equations rules) φ :=
  answer_forget_revise strictSat fresh φ

/-- Declared steps that a bubble converts convert nothing new. -/
theorem convertible_of_steps_convertible {small large : Expr Base Const → Expr Base Const → Prop}
    (contained : ∀ e e', small e e' → Convertible large e e') {e e' : Expr Base Const}
    (converted : Convertible small e e') : Convertible large e e' := by
  induction converted with
  | rel _ _ step => exact convertible_of_rewrite_convertible (rewrite_mono contained step)
  | refl e => exact Relation.EqvGen.refl e
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ first second => exact Relation.EqvGen.trans _ _ _ first second

/-- **A closed conversion cannot forget one of its equations**: declaring every conversion of a
bubble except one converts exactly what the bubble converts. -/
theorem closed_forgetting_noop (rules : Expr Base Const → Expr Base Const → Prop)
    (e e' : Expr Base Const) :
    Convertible (fun x y => Convertible rules x y ∧ (x, y) ≠ (e, e')) = Convertible rules := by
  funext x y
  apply propext
  constructor
  · exact convertible_of_steps_convertible fun _ _ step => step.1
  · apply convertible_of_steps_convertible
    intro a b step
    have converted : Convertible rules a b := Relation.EqvGen.rel _ _ (Rewrite.root step)
    by_cases same : (a, b) = (e, e')
    · by_cases loop : a = b
      · subst loop
        exact Relation.EqvGen.refl a
      · have flipped : (b, a) ≠ (e, e') := fun flip => loop (Prod.mk.inj (flip.trans same.symm)).2
        exact Relation.EqvGen.symm _ _
          (Relation.EqvGen.rel _ _ (Rewrite.root ⟨Relation.EqvGen.symm _ _ converted, flipped⟩))
    · exact Relation.EqvGen.rel _ _ (Rewrite.root ⟨converted, same⟩)

end Mettapedia.TypeTheory.BubbleWorldModel
