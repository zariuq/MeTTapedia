module

public import Mettapedia.Logic.TierZero.Certification.Derived
public import Mettapedia.Logic.TierZero.ComputedConversionControls

/-!
# The computation axis: tier 0 and tier 1

The **tier** of a certificate format is how much computation its checker may do on one node.

* **Tier 0**: a certificate spells out every inference. The checker's work is one local test per
  node, bounded by the certificate. For conversion by a declared computation `C`
  (`ComputedConversion.conversion`: reflexivity, symmetry, transitivity, one firing), a tier-0
  certificate has a node for every firing.
* **Tier 1**: a certificate may cite a computation, "follow this strategy for this much fuel on both
  sides". The checker computes (`DeclaredComputation.convCheck`) and answers `yes` or `unknown`,
  never `no`. This is the Poincaré principle of Barendregt and Barendsen.

## Results

* Tier 0 is the judgment signature of the conversion presentation (`tier0`, the signature of
  `ofPresentation`); its provability is the equivalence closure of the steps
  (`tier0_provable_iff`).
* **Tier 1 is tier 0 extended by computed axioms** (`tier1`, through `Signature.axioms`): one
  premise-free rule at `a ≡ b` for every strategy and fuel at which the checker answers `yes`.
* **Tier 1 proves exactly what tier 0 proves** (`tier1_conservative`): every computed instance is
  derivable at tier 0 (`computed_provable`), so the extension is conservative
  (`Signature.axioms_conservative_iff`). Computing adds no theorems; fuel bears on completeness,
  never on soundness.
* **Every computed instance elaborates to tier 0**, within a bound set by its fuel
  (`tier1_elaborates`): the computation recorded as firings is a de Bruijn certificate. At the
  level of derivations, elaboration is a derived-rule morphism from tier 1 to tier 0 that retracts
  the inclusion of tier 0 (`tier1_retract`, from `Signature.elaborate`).
* **The gain is the size of certificates** (`size_separation`): for the predecessor computation,
  `2 ^ n ≡ 0` is one computed instance at fuel `2 ^ n + 1`, while every tier-0 certificate of it
  has at least `2 ^ n` nodes.
* **The axis is orthogonal to formation** (`typed_conversion_not_computed`): conversion that depends
  on typing, as proof irrelevance does, is the provability of neither tier for any declared
  computation on raw terms. It is fibred over formation, a typed judgment, not a computed
  instance.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Computation

open _root_.Relation
open Mettapedia.TypeTheory Mettapedia.TypeTheory.JudgmentDerivation
open Mettapedia.Logic.TierZero
open Mettapedia.Logic.TierZero.ComputedConversion
open Mettapedia.Logic.TierZero.ComputedConversion.DeclaredComputation

universe u

variable (C : DeclaredComputation.{u}) [DecidableEq C.T]

/-- **Tier 0**: conversion with every firing spelled out, the judgment signature of the
conversion presentation. -/
abbrev tier0 : JudgmentDerivation.Signature.{u} := (ofPresentation (conversion C) []).signature

omit [DecidableEq C.T] in
theorem tier0_provable_iff (a b : C.T) : (tier0 C).Provable (a, b) ↔ EqvGen C.Step a b :=
  (derivable_iff_provable (conversion C) [] (a, b)).symm.trans (derivable_iff_eqvGen a b)

/-- The conversions a computation answers: a strategy and fuel at which the checker says `yes`. -/
def Computed (p : C.T × C.T) : Type u :=
  {x : C.Strategy × ℕ // C.convCheck x.1 x.2 p.1 p.2 = .yes}

/-- **Tier 1**: tier 0 with every computed conversion as an axiom. -/
abbrev tier1 : JudgmentDerivation.Signature.{u} := ((tier0 C).axioms (Computed C)).signature

variable {C}

/-- A computed conversion is derivable at tier 0. -/
theorem computed_provable {p : C.T × C.T} (x : Computed C p) : (tier0 C).Provable p :=
  (derivable_iff_provable (conversion C) [] p).mp (convCheck_sound x.1.1 x.2)

variable (C)

/-- **Tier 1 proves exactly what tier 0 proves.** -/
theorem tier1_conservative (p : C.T × C.T) : (tier1 C).Provable p ↔ (tier0 C).Provable p :=
  ⟨Signature.axioms_cut fun _ x => computed_provable x,
    ((tier0 C).axioms (Computed C)).provable_mono⟩

variable {C}

/-- **Every computed instance elaborates to tier 0**, within a bound set by its fuel. -/
theorem tier1_elaborates {p : C.T × C.T} (x : Computed C p) :
    ∃ (proof : List (Node (conversion C))) (root : Kid),
      check [] proof root p = true ∧ proof.length ≤ 4 * x.1.2 + 4 :=
  convCheck_proof x.1.1 x.2

variable (C) in
/-- **Elaboration at the level of derivations**: tier 1 maps back to tier 0 by a derived-rule
morphism that replaces each computed instance by a tier-0 derivation of it, and that morphism
retracts the inclusion of tier 0. -/
theorem tier1_retract :
    ∃ φ : Signature.DerivedMorphism (tier1 C) (tier0 C) id,
      ∀ {p : C.T × C.T} (d : JudgmentDerivation.Derivation (tier0 C) p),
        φ.map (((tier0 C).axioms (Computed C)).original d) = d :=
  ⟨Signature.elaborate fun x => Classical.choice (computed_provable x),
    fun d => Signature.elaborate_inclusion _ d⟩

/-- **The gain of computing is the size of certificates.** -/
theorem size_separation (n : ℕ) :
    (∀ (proof : List (Node (conversion predecessor))) (root : Kid),
      check [] proof root (2 ^ n, 0) = true → 2 ^ n ≤ proof.length) ∧
    Nonempty (Computed predecessor (2 ^ n, 0)) :=
  ⟨(predecessor_separation n).1, ⟨⟨(onlyRule, 2 ^ n + 1), (predecessor_separation n).2⟩⟩⟩

/-- **Typing-dependent conversion is computed at no tier on raw terms**: for every declared
computation and every reading of variables as its terms, neither tier's provability is
conversion with proof irrelevance. -/
theorem typed_conversion_not_computed (C : DeclaredComputation.{u}) [DecidableEq C.T]
    (embed : ℕ → C.T) :
    ¬ (∀ Γ x y, ProofIrrelevance.Conv Γ x y ↔ (tier0 C).Provable (embed x, embed y)) ∧
    ¬ (∀ Γ x y, ProofIrrelevance.Conv Γ x y ↔ (tier1 C).Provable (embed x, embed y)) := by
  refine ⟨fun same => ?_, fun same => ?_⟩
  · exact ProofIrrelevance.not_computed C embed fun Γ x y =>
      (same Γ x y).trans (tier0_provable_iff C _ _)
  · exact ProofIrrelevance.not_computed C embed fun Γ x y =>
      ((same Γ x y).trans (tier1_conservative C _)).trans (tier0_provable_iff C _ _)

end Mettapedia.Logic.TierZero.Certification.Computation
