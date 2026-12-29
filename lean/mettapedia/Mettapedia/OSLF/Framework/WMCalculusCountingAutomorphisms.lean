module

public import Mettapedia.OSLF.Framework.WMCalculusCountingScaling

/-!
# Natural automorphisms of counting environments

The units among natural constructor endomorphisms are exactly query
permutations. The multiplier must be one. If query names are also held
fixed the identity is the only remaining automorphism.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.WMCalculusProducts

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.OSLF.Binding Mettapedia.OSLF.Binding.Syntactic
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.WMCalculusSupportedContextCategory
open Mettapedia.OSLF.Framework.WMCalculusCombinedIntrinsicTransport (CombinedSignature)
open Mettapedia.OSLF.Framework.WMCalculusCombinedConcreteReading
open Mettapedia.OSLF.Framework.WMCalculusCombinedFirstOrderSemantics

variable {State Query Ev Ov Scope State' Query' Ev' Ov' Scope' : Type}
  {Γ : Ctx CombinedSignature} {s : TypeExpr} {t : Term CombinedSignature Γ s}

namespace Counting

noncomputable abbrev environments := environmentFunctor countingCombined

noncomputable def natural : Endomorphism ≃ (environments ⟶ environments) :=
  ConstructorMap.natural _ _

/-- Two natural maps compose to the identity exactly when each typed
carrier component of the second is a left inverse of the first. -/
theorem inverse_iff (f g : Endomorphism) :
    natural f ≫ natural g = 𝟙 environments ↔
      ∀ s x, g.app s (f.app s x) = x := by
  constructor
  · intro h s x
    let env : environments.obj (context [s]) :=
      (Pointwise.singleValues (S := CombinedSignature) Value s).symm x
    exact congrArg (fun η : environments ⟶ environments =>
      η.app (context [s]) env s .zero) h
  · intro h
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro x
    funext s i
    exact h s (x s i)

theorem undo (e : Equiv.Perm String) :
    ∀ s x, (scale e.symm 1).app s ((scale e 1).app s x) = x := by
  have eq : (fun s x => (scale e.symm 1).app s ((scale e 1).app s x)) =
      (fun s (x : Value s) => x) := by
    apply ext_app
    · funext x q
      change 1 * (1 * x (e.symm (e q))) = x q
      simp
    · exact funext e.symm_apply_apply
    · funext n
      change ℕ at n
      change 1 * (1 * n) = n
      simp
    · funext n
      change ℕ at n
      change 1 * (1 * n) = n
      simp
    · funext k q
      exact congrArg k (e.symm_apply_apply q)
  exact fun s x => congrFun (congrFun eq s) x

noncomputable def relabel (e : Equiv.Perm String) : environments ≅ environments where
  hom := natural (scale e 1)
  inv := natural (scale e.symm 1)
  hom_inv_id := (inverse_iff _ _).mpr (undo e)
  inv_hom_id := (inverse_iff _ _).mpr (undo e.symm)

noncomputable def values (η : environments ≅ environments) := natural.symm η.hom

theorem undo_values (η : environments ≅ environments) :
    ∀ s x, (values η.symm).app s ((values η).app s x) = x := by
  apply (inverse_iff _ _).mp
  rw [values, values, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact η.hom_inv_id

noncomputable def names (η : environments ≅ environments) : Equiv.Perm String where
  toFun := (values η).app QuerySort
  invFun := (values η.symm).app QuerySort
  left_inv := undo_values η QuerySort
  right_inv := undo_values η.symm QuerySort

theorem unit_multiplier (η : environments ≅ environments) :
    multiplier (values η) = 1 := by
  have h := undo_values η EvidenceSort (1 : ℕ)
  change (values η.symm).app EvidenceSort (multiplier (values η)) = (1 : ℕ) at h
  rw [evidence] at h
  have one (a b : ℕ) (e : a * b = 1) : b = 1 := by
    cases a <;> cases b <;> simp only [Nat.zero_mul, Nat.mul_zero, Nat.succ_mul] at e <;> omega
  exact one _ _ h

theorem values_eq (η : environments ≅ environments) :
    values η = scale (names η) 1 :=
  (classified _ (by rw [unit_multiplier]; decide) (names η) rfl).trans
    (congrArg (scale (names η)) (unit_multiplier η))

noncomputable def automorphisms : (environments ≅ environments) ≃ Equiv.Perm String where
  toFun := names
  invFun := relabel
  left_inv η := by
    apply Iso.ext
    change natural (scale (names η) 1) = η.hom
    rw [← values_eq, values, Equiv.apply_symm_apply]
  right_inv e := by
    apply Equiv.ext
    intro q
    change (natural.symm (natural (scale e 1))).app QuerySort q = e q
    rw [Equiv.symm_apply_apply]
    rfl

theorem rigid_with_names (η : environments ≅ environments)
    (fixed : ∀ q : String, (values η).app QuerySort q = q) :
    η = Iso.refl environments := by
  apply automorphisms.injective
  apply Equiv.ext
  intro q
  exact (fixed q).trans (show (values (Iso.refl environments)).app QuerySort q = q from by
    let env : environments.obj (context [QuerySort]) :=
      (Pointwise.singleValues (S := CombinedSignature) Value QuerySort).symm q
    exact congrArg (fun f : environments ⟶ environments =>
      f.app (context [QuerySort]) env QuerySort .zero)
      (natural.apply_symm_apply (𝟙 environments))).symm

end Counting

end Mettapedia.OSLF.Framework.WMCalculusProducts

