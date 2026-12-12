module

public import Mettapedia.GSLT.Distinction.Probabilistic.Semiring
public import Mettapedia.GSLT.Logic.WeightedAdequacy
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Provenance: the free commutative semiring is universal, and support is the map to Booleans

A **polynomial system** gives each atom's next annotation as a polynomial with natural coefficients in parameters
`V` (base facts, weights) and the current annotations (`PolySystem`). It runs in every commutative semiring
(`PolySystem.step`, `PolySystem.stage`). Datalog-style immediate consequence is of this kind (Green, Karvounarakis and
Tannen, *Provenance semirings*, PODS 2007).

* **Naturality** (`map_stage`): a semiring homomorphism commutes with every stage.
* **Universality** (`stage_eq_aeval`, `factor_unique`): the stages over `ℕ[V]` with the parameters as variables are the
  **provenance** (`provenance`), and the stages over any commutative semiring are its evaluation at the parameters,
  through the unique homomorphism `ℕ[V] → K` sending each variable to its parameter.
* **Support is the map to Booleans** (`zeroTest_hom_iff`): "is nonzero" is a semiring homomorphism into the Boolean
  semiring `OrBool` exactly when the semiring cannot cancel (`GradedSupport.NoCancellation`). A positive monoid in the
  sense of `WeightedAdequacy` with no zero divisors and `1 ≠ 0` cannot cancel (`noCancellation_of_positive`).
* **Every positive semiring's support factors through the provenance** (`support_stage`,
  `stage_ne_zero_iff_provenance`): the support of a stage is the Boolean stage on the supported parameters, the Boolean
  evaluation of the provenance polynomial; with every parameter nonzero it is the support of the provenance polynomial
  itself (`stage_ne_zero_iff_provenance_ne_zero`), the same for every positive semiring.

Controls: over `ℤ` an annotation can be zero while its provenance is not (`Controls.int_cancels`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Provenance

open MvPolynomial
open Mettapedia.GSLT.GradedSupport (NoCancellation OrBool)

universe uA uV uK uL

/-! ## Polynomial systems -/

/-- **A polynomial system**: each atom's next annotation is a polynomial with natural coefficients in the parameters
`V` and the current annotations. -/
structure PolySystem (A : Type uA) (V : Type uV) where
  next : A → MvPolynomial (V ⊕ A) ℕ

namespace PolySystem

variable {A : Type uA} {V : Type uV} (P : PolySystem A V)
variable {K : Type uK} [CommSemiring K] {L : Type uL} [CommSemiring L]

/-- One step over `K`, with parameters `v`. -/
noncomputable def step (v : V → K) (current : A → K) (atom : A) : K := aeval (Sum.elim v current) (P.next atom)

/-- The stages from nothing. -/
noncomputable def stage (v : V → K) (n : ℕ) : A → K := (P.step v)^[n] 0

theorem stage_succ (v : V → K) (n : ℕ) : P.stage v (n + 1) = P.step v (P.stage v n) :=
  Function.iterate_succ_apply' _ _ _

/-- **A semiring homomorphism commutes with one step.** -/
theorem map_step (φ : K →+* L) (v : V → K) (current : A → K) (atom : A) :
    φ (P.step v current atom) = P.step (φ ∘ v) (φ ∘ current) atom := by
  unfold step
  rw [← φ.toNatAlgHom_apply, comp_aeval_apply]
  have same : (fun i => φ.toNatAlgHom (Sum.elim v current i)) = Sum.elim (φ ∘ v) (φ ∘ current) := by
    funext i
    cases i <;> rfl
  rw [same]

/-- **A semiring homomorphism commutes with every stage.** -/
theorem map_stage (φ : K →+* L) (v : V → K) (n : ℕ) : φ ∘ P.stage v n = P.stage (φ ∘ v) n := by
  induction n with
  | zero => funext atom; simp [stage]
  | succ n ih =>
      funext atom
      rw [Function.comp_apply, stage_succ, stage_succ, map_step, ih]

/-- **The provenance**: the stages over `ℕ[V]` with the parameters as variables. -/
noncomputable def provenance (n : ℕ) : A → MvPolynomial V ℕ := P.stage X n

/-- **Universality**: every stage is the evaluation of the provenance at the parameters. -/
theorem stage_eq_aeval (v : V → K) (n : ℕ) (atom : A) : P.stage v n atom = aeval v (P.provenance n atom) := by
  have natural := congrFun (P.map_stage (aeval v : MvPolynomial V ℕ →ₐ[ℕ] K).toRingHom X n) atom
  have params : ((aeval v : MvPolynomial V ℕ →ₐ[ℕ] K).toRingHom ∘ X) = v := funext fun i => aeval_X v i
  rw [params] at natural
  exact natural.symm

/-- **The factoring homomorphism is unique**: any homomorphism `ℕ[V] → K` sending each variable to its parameter
sends the provenance to the stage. -/
theorem factor_unique (v : V → K) (ψ : MvPolynomial V ℕ →+* K) (params : ∀ i, ψ (X i) = v i) (n : ℕ) (atom : A) :
    ψ (P.provenance n atom) = P.stage v n atom := by
  have same : ψ = (aeval v : MvPolynomial V ℕ →ₐ[ℕ] K).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · exact (eq_natCast (ψ.comp C) r).trans
        (eq_natCast ((aeval v : MvPolynomial V ℕ →ₐ[ℕ] K).toRingHom.comp C) r).symm
    · rw [params]
      exact (aeval_X v i).symm
  rw [same, P.stage_eq_aeval v]
  rfl

end PolySystem

/-! ## Support is the map to Booleans -/

section Support

variable {K : Type uK} [CommSemiring K]

/-- **"Is nonzero" is a semiring homomorphism into the Booleans exactly when the semiring cannot cancel.** -/
theorem zeroTest_hom_iff :
    (∃ φ : K →+* OrBool, ∀ x, φ x = 0 ↔ x = 0) ↔ NoCancellation K := by
  constructor
  · rintro ⟨φ, zero⟩
    have val_zero (x : K) : (φ x).val = false ↔ x = 0 := by
      rw [← zero x]
      constructor
      · intro h; exact OrBool.ext' h
      · intro h; rw [h]; rfl
    refine ⟨fun a b sum => ?_, fun a b product => ?_, fun one => ?_⟩
    · have := (val_zero (a + b)).mpr sum
      rw [map_add] at this
      change ((φ a).val || (φ b).val) = false at this
      exact (val_zero a).mp (Bool.or_eq_false_iff.mp this).1
    · have := (val_zero (a * b)).mpr product
      rw [map_mul] at this
      change ((φ a).val && (φ b).val) = false at this
      rcases Bool.and_eq_false_iff.mp this with h | h
      · exact .inl ((val_zero a).mp h)
      · exact .inr ((val_zero b).mp h)
    · have := (val_zero 1).mpr one
      rw [map_one] at this
      exact absurd this (by decide)
  · intro noCancel
    exact ⟨Mettapedia.GSLT.Distinction.Probabilistic.WeightedSystem.supportHom K noCancel,
      Mettapedia.GSLT.Distinction.Probabilistic.WeightedSystem.supportHom_eq_zero_iff K noCancel⟩

/-- A positive monoid (an antisymmetric natural preorder, `WeightedAdequacy.Positive`) with no zero divisors and
`1 ≠ 0` cannot cancel. -/
theorem noCancellation_of_positive (positive : Mettapedia.GSLT.WeightedAdequacy.Positive K)
    (domain : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0) (nontrivial : (1 : K) ≠ 0) : NoCancellation K :=
  ⟨fun _ _ sum => positive.eq_zero_of_add_eq_zero sum, domain, nontrivial⟩

/-- The natural numbers' polynomials cannot cancel. -/
theorem mvPolynomial_noCancellation (V : Type uV) : NoCancellation (MvPolynomial V ℕ) := by
  refine ⟨fun a b sum => ?_, fun a b product => mul_eq_zero.mp product, one_ne_zero⟩
  refine MvPolynomial.ext _ _ fun m => ?_
  have := congrArg (fun p : MvPolynomial V ℕ => p.coeff m) sum
  simp at this ⊢
  omega

end Support

namespace PolySystem

variable {A : Type uA} {V : Type uV} (P : PolySystem A V) {K : Type uK} [CommSemiring K]

/-- The support of a positive semiring's annotation. -/
noncomputable def supp (noCancel : NoCancellation K) : K →+* OrBool :=
  Mettapedia.GSLT.Distinction.Probabilistic.WeightedSystem.supportHom K noCancel

theorem supp_eq_zero_iff (noCancel : NoCancellation K) (x : K) : supp noCancel x = 0 ↔ x = 0 :=
  Mettapedia.GSLT.Distinction.Probabilistic.WeightedSystem.supportHom_eq_zero_iff K noCancel x

/-- **The support of a stage is the Boolean stage on the supported parameters.** -/
theorem support_stage (noCancel : NoCancellation K) (v : V → K) (n : ℕ) (atom : A) :
    P.stage v n atom ≠ 0 ↔ P.stage (supp noCancel ∘ v) n atom ≠ 0 := by
  rw [← P.map_stage, Function.comp_apply, Ne, Ne, supp_eq_zero_iff]

/-- **Every positive semiring's support factors through the provenance**: it is the Boolean evaluation of the
provenance polynomial at the supported parameters. -/
theorem stage_ne_zero_iff_provenance (noCancel : NoCancellation K) (v : V → K) (n : ℕ) (atom : A) :
    P.stage v n atom ≠ 0 ↔ aeval (supp noCancel ∘ v) (P.provenance n atom) ≠ 0 := by
  rw [P.support_stage noCancel, P.stage_eq_aeval]

/-- **With every parameter nonzero, the support is the provenance polynomial's support**, the same for every positive
semiring. -/
theorem stage_ne_zero_iff_provenance_ne_zero (noCancel : NoCancellation K) (v : V → K) (nonzero : ∀ i, v i ≠ 0)
    (n : ℕ) (atom : A) : P.stage v n atom ≠ 0 ↔ P.provenance n atom ≠ 0 := by
  have polys := mvPolynomial_noCancellation V
  have same : supp noCancel ∘ v = supp polys ∘ (X : V → MvPolynomial V ℕ) := by
    funext i
    simp only [Function.comp_apply]
    have left : supp noCancel (v i) ≠ 0 := fun h => nonzero i ((supp_eq_zero_iff noCancel _).mp h)
    have right : supp polys (X i : MvPolynomial V ℕ) ≠ 0 := fun h => X_ne_zero i ((supp_eq_zero_iff polys _).mp h)
    have truth (b : OrBool) (h : b ≠ 0) : b = 1 := by
      obtain ⟨b⟩ := b
      cases b
      · exact absurd rfl h
      · rfl
    rw [truth _ left, truth _ right]
  rw [P.stage_ne_zero_iff_provenance noCancel, same, ← P.stage_eq_aeval, ← P.map_stage, Function.comp_apply, Ne, Ne,
    supp_eq_zero_iff]
  rfl

end PolySystem

/-! ## Controls -/

namespace Controls

/-- One atom whose next annotation is `p - q` would cancel; over `ℕ[V]` the system `a ↦ x + y` keeps both. -/
noncomputable def sum : PolySystem Unit (Fin 2) := ⟨fun _ => X (.inl 0) + X (.inl 1)⟩

/-- **Over `ℤ` an annotation can vanish while its provenance does not**: `1 + (-1) = 0`, yet `x + y ≠ 0`. -/
theorem int_cancels :
    sum.stage (K := ℤ) ![1, -1] 1 () = 0 ∧ sum.provenance 1 () ≠ 0 := by
  constructor
  · simp [PolySystem.stage, PolySystem.step, sum]
  · intro zero
    have := congrArg (aeval (fun _ => (1 : ℕ))) zero
    rw [← PolySystem.stage_eq_aeval] at this
    simp [PolySystem.stage, PolySystem.step, sum] at this

end Controls

end Mettapedia.Logic.Provenance
