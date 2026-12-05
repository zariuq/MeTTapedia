module

public import Mettapedia.PLN.RuleFamilies.QuantaleSemantics.PBit

/-!
# CD (Constructible Duality) Logic Operations

This file formalizes Goertzel's CD logic operations from the paper
"Paraconsistent Foundations for Probabilistic Reasoning, Programming and
Concept Learning" (arXiv:2012.14474).

## Key Operations

1. **CD Negation** (cdNeg): Swaps positive and negative evidence
2. **CD Tensor** (cdTensor): Multiplicative conjunction (coordinatewise ×)
3. **CD Par** (cdPar): Additive disjunction (coordinatewise +)

## References

- Goertzel et al., "Paraconsistent Foundations..." (arXiv:2012.14474)
- Girard, "Linear Logic" (1987)
-/

@[expose] public section

namespace Mettapedia.PLN.RuleFamilies.QuantaleSemantics.CDLogic

open Mettapedia.PLN.Evidence
open Mettapedia.PLN.RuleFamilies.QuantaleSemantics.PBit
open scoped ENNReal

/-! ## CD Negation

The fundamental duality operation: swap positive and negative evidence.
-/

/-- CD Negation: swap positive and negative evidence -/
def cdNeg (e : BinaryEvidence) : BinaryEvidence := ⟨e.neg, e.pos⟩

/-- CD negation notation -/
prefix:100 "∼" => cdNeg

/-- CD negation is an involution: ∼∼e = e -/
theorem cdNeg_involution (e : BinaryEvidence) : ∼(∼e) = e := by
  simp only [cdNeg]

/-- CD negation swaps true and false corners -/
theorem cdNeg_pTrue : ∼pTrue = pFalse := by
  simp only [cdNeg, pTrue, pFalse]

theorem cdNeg_pFalse : ∼pFalse = pTrue := by
  simp only [cdNeg, pTrue, pFalse]

/-- CD negation preserves neither -/
theorem cdNeg_pNeither : ∼pNeither = pNeither := by
  simp only [cdNeg, pNeither]

/-- CD negation preserves both -/
theorem cdNeg_pBoth : ∼pBoth = pBoth := by
  simp only [cdNeg, pBoth]

/-- CD negation reverses the truth quadrant -/
theorem cdNeg_isTrue_iff_isFalse (e : BinaryEvidence) : PBit.isTrue (∼e) ↔ PBit.isFalse e := by
  simp only [cdNeg, PBit.isTrue, PBit.isFalse]
  constructor <;> (intro ⟨h1, h2⟩; exact ⟨h2, h1⟩)

theorem cdNeg_isFalse_iff_isTrue (e : BinaryEvidence) : PBit.isFalse (∼e) ↔ PBit.isTrue e := by
  simp only [cdNeg, PBit.isTrue, PBit.isFalse]
  constructor <;> (intro ⟨h1, h2⟩; exact ⟨h2, h1⟩)

/-- CD negation preserves the "neither" status -/
theorem cdNeg_isNeither_iff (e : BinaryEvidence) : PBit.isNeither (∼e) ↔ PBit.isNeither e := by
  simp only [cdNeg, PBit.isNeither]
  constructor <;> (intro ⟨h1, h2⟩; exact ⟨h2, h1⟩)

/-- CD negation preserves the "both" status -/
theorem cdNeg_isBoth_iff (e : BinaryEvidence) : PBit.isBoth (∼e) ↔ PBit.isBoth e := by
  simp only [cdNeg, PBit.isBoth]
  constructor <;> (intro ⟨h1, h2⟩; exact ⟨h2, h1⟩)

/-! ## CD Tensor (Multiplicative Conjunction)

The tensor product ⊗ is coordinatewise multiplication.
-/

/-- CD Tensor: coordinatewise multiplication -/
noncomputable def cdTensor (a b : BinaryEvidence) : BinaryEvidence := a * b

/-- CD tensor notation -/
infixl:70 " ⊙ " => cdTensor

/-- CD tensor is commutative -/
theorem cdTensor_comm (a b : BinaryEvidence) : a ⊙ b = b ⊙ a :=
  BinaryEvidence.tensor_comm a b

/-- CD tensor is associative -/
theorem cdTensor_assoc (a b c : BinaryEvidence) : (a ⊙ b) ⊙ c = a ⊙ (b ⊙ c) :=
  BinaryEvidence.tensor_assoc a b c

/-- BinaryEvidence.one is the tensor unit -/
theorem cdTensor_one (a : BinaryEvidence) : a ⊙ BinaryEvidence.one = a :=
  BinaryEvidence.tensor_one a

theorem one_cdTensor (a : BinaryEvidence) : BinaryEvidence.one ⊙ a = a :=
  BinaryEvidence.one_tensor a

/-! ## CD Par (Additive Disjunction)

The par operation ⅋ is coordinatewise addition.
This corresponds to combining evidence from disjoint observations.
-/

/-- CD Par: coordinatewise addition (combining evidence from disjoint observations) -/
noncomputable def cdPar (a b : BinaryEvidence) : BinaryEvidence := a + b

/-- CD par notation -/
infixl:65 " ⅋ " => cdPar

/-- CD par is commutative -/
theorem cdPar_comm (a b : BinaryEvidence) : a ⅋ b = b ⅋ a :=
  BinaryEvidence.hplus_comm a b

/-- CD par is associative -/
theorem cdPar_assoc (a b c : BinaryEvidence) : (a ⅋ b) ⅋ c = a ⅋ (b ⅋ c) :=
  BinaryEvidence.hplus_assoc a b c

/-- BinaryEvidence.zero is the par unit -/
theorem cdPar_zero (a : BinaryEvidence) : a ⅋ BinaryEvidence.zero = a :=
  BinaryEvidence.hplus_zero a

theorem zero_cdPar (a : BinaryEvidence) : BinaryEvidence.zero ⅋ a = a :=
  BinaryEvidence.zero_hplus a

/-! ## CD Negation and Lattice Operations -/

/-- CD negation swaps inf components -/
theorem cdNeg_inf (a b : BinaryEvidence) : ∼(a ⊓ b) = (∼a) ⊓ (∼b) := rfl

/-- CD negation swaps sup components -/
theorem cdNeg_sup (a b : BinaryEvidence) : ∼(a ⊔ b) = (∼a) ⊔ (∼b) := rfl

/-! ## Tensor Distributes over Join (Quantale Law)

This is the key quantale property: ⊗ distributes over ⊔.
-/

/-- Helper: multiplication distributes over max for ENNReal -/
theorem ENNReal_mul_max (a b c : ℝ≥0∞) : a * max b c = max (a * b) (a * c) := by
  rcases le_total b c with hbc | hcb
  · simp only [max_eq_right hbc, max_eq_right (mul_le_mul_right hbc a)]
  · simp only [max_eq_left hcb, max_eq_left (mul_le_mul_right hcb a)]

/-- Tensor distributes over binary join -/
theorem cdTensor_sup_left (a b c : BinaryEvidence) :
    a ⊙ (b ⊔ c) = (a ⊙ b) ⊔ (a ⊙ c) := by
  simp only [cdTensor, BinaryEvidence.tensor_def]
  ext
  · -- pos component: a.pos * max b.pos c.pos = max (a.pos * b.pos) (a.pos * c.pos)
    exact ENNReal_mul_max a.pos b.pos c.pos
  · -- neg component
    exact ENNReal_mul_max a.neg b.neg c.neg

theorem cdTensor_sup_right (a b c : BinaryEvidence) :
    (a ⊔ b) ⊙ c = (a ⊙ c) ⊔ (b ⊙ c) := by
  rw [cdTensor_comm, cdTensor_sup_left, cdTensor_comm a c, cdTensor_comm b c]

/-! ## Summary

This file establishes:

1. **CD Negation** (∼): Involutive swap of pos/neg
   - ∼∼e = e (involution)
   - Swaps true/false, preserves neither/both

2. **CD Tensor** (⊙): Multiplicative conjunction (coordinatewise ×)
   - Commutative, associative
   - Unit is BinaryEvidence.one = ⟨1, 1⟩
   - Distributes over join (quantale law)

3. **CD Par** (⅋): Additive disjunction (coordinatewise +)
   - Commutative, associative
   - Unit is BinaryEvidence.zero = ⟨0, 0⟩
   - Corresponds to aggregating evidence from disjoint observations

4. **Lattice preservation**: CD negation preserves meet/join structure
-/

end Mettapedia.PLN.RuleFamilies.QuantaleSemantics.CDLogic
