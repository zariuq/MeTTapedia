module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortComparisons

/-!
# Semantic inversion of a product

One observation of a domain and one observation of its open
codomain define a singleton graph. Testing the product with this
graph recovers both observations on the other side. The body can
also be requested at a genuine supplied argument, even before
any typed conversion between the two domains is known.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice
open Lean4Lean (VLevel)

namespace SortObservation

open ProjectionShapes (Constant)
open NatWeakHead
open LE_InterpWith (InterpTypedWith)
open Revision (Theory)

variable {C : Constant} {t : Theory}
  {ρ : Valuation} {σ τ : Subst} {m i d : TShape} {x y z A B A' B' : Expr}

variable (model : Sound C t)
include model

theorem Examines.request (products : Examines C ρ (.forallE A B) (.forallE A' B'))
    (domain : LE_InterpWith C ρ d A) (input : i.HasType d)
    (result : LE_InterpWith C (ρ.push i) m B) :
    LE_InterpWith C ρ d A' ∧ LE_InterpWith C (ρ.push i) m B' ∧
      ∀ ⦃σ τ⦄, Paired ρ σ τ → Related d (esubst σ A) (esubst τ A') ∧
        ∀ ⦃a b⦄, Related i a b → Related m (esubst (σ.cons a) B) (esubst (τ.cons b) B') := by
  let L := max d.1 (max i.1 m.1)
  have hd : d.1 ≤ L := Nat.le_max_left _ _
  have hi : i.1 ≤ L := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hm : m.1 ≤ L := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have ed := TShape.lift_eqv (x := d.2) hd
  have ei := TShape.lift_eqv (x := i.2) hi
  have em := TShape.lift_eqv (x := m.2) hm
  have lifted := (TShape.HasType.def hi hd).mp input
  have arg := domain.mono model.lower ed.2
  have ret := (result.mono_l ((Valuation.LE.refl ρ).push ei.1)).mono model.lower em.2
  obtain ⟨seen,tests⟩ := products (LE_InterpWith.forallE_single arg lifted ret)
  obtain ⟨front,instances⟩ := seen.forallE_inv' model.lower
  have back := instances (i.2.lift L hi)
  rw [WShapeFun.app_single_ge (WShape.le_refl _)] at back
  refine ⟨front.mono model.lower ed.1,
    (back.mono_l ((Valuation.LE.refl ρ).push ei.2)).mono model.lower em.1,?_⟩
  intro σ τ pair
  have test := tests pair
  rw [esubst,esubst] at test
  obtain ⟨first,second⟩ := test.components
  refine ⟨Related.lower ed.1 first,?_⟩
  intro a b rel
  have out := second (i.2.lift L hi) (Related.lower ei.2 rel)
  rw [WShapeFun.app_single_ge (WShape.le_refl _),inst_lift_cons,inst_lift_cons] at out
  exact Related.lower em.1 out

theorem Examines.domain {l : VLevel} (products : Examines C ρ (.forallE A B) (.forallE A' B'))
    (formed : ∀ {m}, LE_InterpWith C ρ m A → InterpTypedWith C ρ m A (.sort l)) :
    Examines C ρ A A' := by
  intro m seen
  obtain ⟨d,larger,read,valid⟩ := InterpTypedWith.hsort formed seen
  obtain ⟨hit,_,test⟩ := products.request model read (TShape.HasType.bot_iff.mpr valid)
    (.bot (TShape.le_refl _))
  exact ⟨hit.mono model.lower larger,fun _ _ pair => Related.lower larger (test pair).1⟩

theorem Examines.body (products : Examines C ρ (.forallE A B) (.forallE A' B'))
    (domain : LE_InterpWith C ρ d A) (input : i.HasType d) :
    Examines C (ρ.push i) B B' := by
  intro m seen
  obtain ⟨_,hit,test⟩ := products.request model domain input seen
  refine ⟨hit,?_⟩
  intro σ τ pair
  let tail : Subst → Subst := fun s n => s (n+1)
  have uncons (s : Subst) : (tail s).cons (s 0) = s := by
    funext j
    cases j <;> rfl
  have rest : Paired ρ (tail σ) (tail τ) := fun j => pair (j+1)
  have out := (test rest).2 (pair 0)
  rwa [uncons,uncons] at out

theorem Examines.instantiate (products : Examines C ρ (.forallE A B) (.forallE A' B'))
    (typed : ∀ {i}, LE_InterpWith C ρ i x → InterpTypedWith C ρ i x A) :
    Examines C ρ (B.inst x) (B'.inst x) := by
  intro m seen
  obtain ⟨r,out,use⟩ := (LE_InterpWith.inst_iff model.lower model.joined).mp seen
  obtain ⟨i,d,above,read,kind,valid⟩ := typed use
  obtain ⟨_,found,test⟩ := products.request model kind valid
    (out.mono_l ((Valuation.LE.refl ρ).push above))
  refine ⟨found.inst_of model.lower read,?_⟩
  intro σ τ pair
  rw [esubst_inst,esubst_inst,inst_lift_cons,inst_lift_cons]
  exact (test pair).2 (model.constants_ok.substitution read pair)

end SortObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
