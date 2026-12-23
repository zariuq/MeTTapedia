module

public import Mettapedia.Logic.LP.EquationalInterpretations

/-!
# Compressing an equational term model

A target need only validate the final presentation. No orientation,
termination or search history is needed for the factor map. Surjectivity
requires generation, and preservation of negative answers requires separation.
-/

@[expose] public section

namespace Mettapedia.Logic.SaturatedModels.Compression

open Mettapedia.Logic.LP FirstOrderBridge FirstOrderRewriting

universe u v
variable {σ : LPSignature.{u, u, v, u}} {E : Set (Equation σ)}
variable {D : Type*} [(language σ).Structure D]

/-- Evaluation descended along the ground congruence. -/
def factor (h : ∀ e ∈ E, e.Valid D) : TermModel E → D :=
  Quotient.lift (evaluateGround D) fun _ _ he => GroundCongruent.evaluateGround_eq h he

theorem factor_unique (h : ∀ e ∈ E, e.Valid D) (q : TermModel E → D)
    (commutes : ∀ t : GroundTerm σ, q ⟦t⟧ = evaluateGround D t) :
    q = factor h := by
  funext x
  exact Quotient.inductionOn x commutes

theorem factor_surjective_iff (h : ∀ e ∈ E, e.Valid D) :
    Function.Surjective (factor h) ↔ Function.Surjective (evaluateGround (σ := σ) D) := by
  constructor
  · intro hs d
    obtain ⟨q, hq⟩ := hs d
    obtain ⟨t, rfl⟩ := Quotient.exists_rep q
    exact ⟨t, hq⟩
  · intro hs d
    obtain ⟨t, ht⟩ := hs d
    exact ⟨⟦t⟧, ht⟩

/-- In a generated algebra the test on the final presentation is also
necessary: every valuation is represented by a ground substitution. -/
theorem valid_iff_factor (gen : Function.Surjective (evaluateGround (σ := σ) D)) :
    (∀ e ∈ E, e.Valid D) ↔
      ∃ q : TermModel E → D, ∀ t : GroundTerm σ, q ⟦t⟧ = evaluateGround D t := by
  constructor
  · exact fun h => ⟨factor h, fun _ => rfl⟩
  · rintro ⟨q, hq⟩ e he v
    choose g hg using fun i => gen (v i)
    have hv : v = fun i => evaluateGround D (g i) := (funext hg).symm
    rw [hv, realizeTerm_evaluateGround (Model := D) g e.left,
      realizeTerm_evaluateGround (Model := D) g e.right, ← hq, ← hq]
    exact congrArg q (Quotient.sound (GroundCongruent.rule e he g))

/-- All positive equations descend. A chosen list of negative observations
survives precisely when the kernel avoids the listed pairs. -/
theorem separates_iff (h : ∀ e ∈ E, e.Valid D)
    (goals : Set (GroundTerm σ × GroundTerm σ)) :
    (∀ p ∈ goals, evaluateGround D p.1 ≠ evaluateGround D p.2) ↔
    Disjoint goals {p | Setoid.ker (factor h) ⟦p.1⟧ ⟦p.2⟧} := by
  rw [Set.disjoint_left]
  exact ⟨fun ht p hp => ht p hp, fun ht p hp => ht hp⟩

/-- Equality in the image is in general a weaker test. -/
theorem loses_distinction (h : ∀ e ∈ E, e.Valid D) [Finite D] [Infinite (TermModel E)] :
    ∃ a b : GroundTerm σ, ¬ GroundCongruent E a b ∧ evaluateGround D a = evaluateGround D b := by
  have hn : ¬ Function.Injective (factor h) := by
    intro hi
    let _ := Finite.of_injective _ hi
    exact not_finite (TermModel E)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨x, y, he, hne⟩ := hn
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep y
  exact ⟨a, b, fun hg => hne (Quotient.sound hg), he⟩

#print axioms valid_iff_factor
#print axioms factor_surjective_iff
#print axioms separates_iff
#print axioms loses_distinction

end Mettapedia.Logic.SaturatedModels.Compression
