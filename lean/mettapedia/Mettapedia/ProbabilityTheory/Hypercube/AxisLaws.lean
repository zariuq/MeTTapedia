module

public import Mettapedia.ProbabilityTheory.Hypercube.KnuthSkilling.Theory
public import Mettapedia.ProbabilityTheory.Hypercube.MeasurableModels

/-!
# Laws recorded by the probability hypercube

The lattice of events, the combination of plausibilities, and the measurable
space of outcomes are separate carriers. A profile specifies laws on those
carriers. A strict separation between profiles also requires a countermodel to
the stronger law.
-/


@[expose] public section

namespace Mettapedia.ProbabilityTheory.Hypercube

open MeasureTheory

section EventLaws

variable {E : Type*} [Lattice E] [BoundedOrder E]

def DistributiveEvents (E : Type*) [Lattice E] : Prop :=
  ∀ a b c : E, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)

def OrthomodularEvents (neg : E → E) : Prop :=
  Function.Involutive neg ∧ Antitone neg ∧
    (∀ a, a ⊓ neg a = ⊥ ∧ a ⊔ neg a = ⊤) ∧
    ∀ a b, a ≤ b → b = a ⊔ (neg a ⊓ b)

def DistributivityAxis.holds (axis : DistributivityAxis) (neg : E → E) : Prop :=
  ((axis = .boolean ∨ axis = .distributive) → DistributiveEvents E) ∧
    ((axis = .boolean ∨ axis = .orthomodular) → OrthomodularEvents neg)

theorem booleanEvents_orthomodular {E : Type*} [BooleanAlgebra E] :
    OrthomodularEvents (fun a : E => aᶜ) := by
  refine ⟨compl_compl, compl_anti, fun a => ⟨inf_compl_eq_bot, sup_compl_eq_top⟩, ?_⟩
  intro a b below
  rw [sup_inf_left, sup_compl_eq_top, top_inf_eq, sup_eq_right.mpr below]

theorem booleanEvents_laws {E : Type*} [BooleanAlgebra E] :
    DistributivityAxis.holds .boolean (fun a : E => aᶜ) :=
  ⟨fun _ => inf_sup_left, fun _ => booleanEvents_orthomodular⟩

/-- The operations on a probability valuation may include disjoint or
orthogonal joins. The caller supplies the corresponding event relation. -/
def AdditivityAxis.holds (axis : AdditivityAxis) (compatible : E → E → Prop)
    (lower upper : E → ℝ) : Prop :=
  match axis with
  | .subadditive => ∀ a b, compatible a b →
    lower a + lower b ≤ lower (a ⊔ b) ∧ upper (a ⊔ b) ≤ upper a + upper b
  | .additive | .derived => ∀ a b, compatible a b →
    lower (a ⊔ b) = lower a + lower b ∧ upper (a ⊔ b) = upper a + upper b

omit [BoundedOrder E] in
theorem additive_implies_subadditive {compatible : E → E → Prop} {lower upper : E → ℝ}
    (law : AdditivityAxis.holds .additive compatible lower upper) :
    AdditivityAxis.holds .subadditive compatible lower upper :=
  fun a b h => ⟨(law a b h).1.ge, (law a b h).2.le⟩

end EventLaws

def PrecisionAxis.holds {E V : Type*} [Preorder V] (axis : PrecisionAxis)
    (lower upper : E → V) : Prop :=
  (∀ a, lower a ≤ upper a) ∧ (axis = .precise → lower = upper)

def DeterminismAxis.holds {E : Type*} (axis : DeterminismAxis)
    (valuation : E → ℝ) (conjunction : ℝ → ℝ → ℝ) : Prop :=
  (∀ a, 0 ≤ valuation a ∧ valuation a ≤ 1) ∧
    (axis = .deterministic → ∀ a, valuation a = 0 ∨ valuation a = 1) ∧
    (axis = .fuzzy →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        conjunction x y ∈ Set.Icc (0 : ℝ) 1 ∧ conjunction x 1 = x ∧ conjunction x y = conjunction y x) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
        conjunction (conjunction x y) z = conjunction x (conjunction y z)) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
        x ≤ y → conjunction x z ≤ conjunction y z)

theorem godelConjunction_laws {E : Type*} (valuation : E → ℝ)
    (bounded : ∀ a, 0 ≤ valuation a ∧ valuation a ≤ 1) :
    DeterminismAxis.holds .fuzzy valuation min := by
  refine ⟨bounded, ?_, fun _ => ⟨?_, ?_, ?_⟩⟩
  · intro impossible
    cases impossible
  · intro x hx y hy
    exact ⟨⟨le_min hx.1 hy.1, min_le_of_left_le hx.2⟩, min_eq_left hx.2, min_comm _ _⟩
  · exact fun x _ y _ z _ => min_assoc x y z
  · exact fun _ _ _ _ _ _ xy => min_le_min_right _ xy

def CommutativityAxis.holds {V : Type*} (axis : CommutativityAxis) (op : V → V → V) : Prop :=
  axis = .commutative → ∀ a b, op a b = op b a

def InvertibilityAxis.holds {V : Type*} (axis : InvertibilityAxis)
    (op : V → V → V) (unit : V) : Prop :=
  (∀ a b c, op (op a b) c = op a (op b c)) ∧
    (axis ≠ .semigroup → ∀ a, op unit a = a ∧ op a unit = a) ∧
    (axis = .group → ∀ a, ∃ inv, op a inv = unit ∧ op inv a = unit)

def OrderAxis.holds (axis : OrderAxis) (V : Type*) [PartialOrder V] : Prop :=
  axis = .totalOrder → ∀ a b : V, a ≤ b ∨ b ≤ a

def DensityAxis.holds (axis : DensityAxis) (V : Type*) [PartialOrder V] : Prop :=
  axis = .dense → ∀ a b : V, a < b → ∃ c, a < c ∧ c < b

def CompletenessAxis.holds (axis : CompletenessAxis) (V : Type*) [PartialOrder V] : Prop :=
  axis = .conditionallyComplete →
    (∀ s : Set V, s.Nonempty → BddAbove s → ∃ v, IsLUB s v) ∧
      (∀ s : Set V, s.Nonempty → BddBelow s → ∃ v, IsGLB s v)

theorem real_scale_dense_and_complete :
    DensityAxis.holds .dense ℝ ∧ CompletenessAxis.holds .conditionallyComplete ℝ := by
  exact ⟨fun _ _ _ h => exists_between h, fun _ =>
    ⟨fun s nonempty bounded => ⟨sSup s, isLUB_csSup nonempty bounded⟩,
     fun s nonempty bounded => ⟨sInf s, isGLB_csInf nonempty bounded⟩⟩⟩

theorem integer_scale_not_dense : ¬ DensityAxis.holds .dense ℤ := by
  intro dense
  obtain ⟨c, left, right⟩ := dense rfl 0 1 (by decide)
  omega

open _root_.KnuthSkilling in
def SeparationAxis.holds (axis : SeparationAxis) (V : Type*) [KnuthSkillingAlgebra V] : Prop :=
  (axis = .ksSeparation → Nonempty (KSSeparation V)) ∧
    (axis = .ksSeparationStrict → Nonempty (KSSeparationStrict V))

def SupportAxis.holds {X : Type*} [MeasurableSpace X] (axis : SupportAxis) (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧
    (axis = .finite → ∃ s : Set X, s.Finite ∧ MeasurableSet s ∧ μ sᶜ = 0) ∧
    (axis = .countable → ∃ s : Set X, s.Countable ∧ MeasurableSet s ∧ μ sᶜ = 0)

/-- Finite additivity is a law on the declared events. At a Borel vertex
the same valuation must extend to a probability measure on those events. -/
def RegularityAxis.holds {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    (axis : RegularityAxis) (mass : Set X → ℝ) : Prop :=
  mass ∅ = 0 ∧ mass Set.univ = 1 ∧
    (∀ s, MeasurableSet s → 0 ≤ mass s) ∧
    (∀ s t, MeasurableSet s → MeasurableSet t → Disjoint s t → mass (s ∪ t) = mass s + mass t) ∧
    (axis ≠ .finitelyAdditive →
      ∃ μ : Measure X, IsProbabilityMeasure μ ∧
        (∀ s : Set X, MeasurableSet s → μ.real s = mass s) ∧
        (axis = .radon → μ.InnerRegular ∧ IsLocallyFiniteMeasure μ))

theorem measure_regularity {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    (axis : RegularityAxis) (μ : Measure X) [IsProbabilityMeasure μ]
    (regular : axis = .radon → μ.InnerRegular ∧ IsLocallyFiniteMeasure μ) :
    RegularityAxis.holds axis μ.real := by
  refine ⟨by simp, by simp, fun _ _ => ENNReal.toReal_nonneg,
    fun _ _ _ ht sep => measureReal_union sep ht, ?_⟩
  exact fun _ => ⟨μ, inferInstance, fun _ _ => rfl, regular⟩

theorem uniformInterval_radon :
    RegularityAxis.holds .radon MeasurableModels.uniformInterval.real :=
  measure_regularity _ _ fun _ => ⟨MeasurableModels.uniformInterval_innerRegular, inferInstance⟩

theorem uniformInterval_continuous :
    SupportAxis.holds .continuous MeasurableModels.uniformInterval :=
  ⟨inferInstance, by simp, by simp⟩

theorem uniformInterval_not_countably_supported :
    ¬ SupportAxis.holds .countable MeasurableModels.uniformInterval := by
  intro h
  obtain ⟨s, countable, measurable, complement_zero⟩ := h.2.2 rfl
  have parts := measure_add_measure_compl (μ := MeasurableModels.uniformInterval) measurable
  rw [MeasurableModels.uniformInterval_atomless s countable, complement_zero,
    zero_add, measure_univ] at parts
  exact zero_ne_one parts

end Mettapedia.ProbabilityTheory.Hypercube
