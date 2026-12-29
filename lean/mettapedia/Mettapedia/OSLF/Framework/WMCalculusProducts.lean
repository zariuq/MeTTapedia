module

public import Mettapedia.OSLF.Framework.WMCalculusSupportedContextCategory
public import Mettapedia.OSLF.Syntax.SupportedContextClassification

/-!
# Finite products for the combined world-model constructor language

The combined vertex is interpreted on its actual supported substitution
category. A telescope is a product of its slots, with all dependencies on
the chosen substitution carried together. Every constructor expression
has a categorical action. Model environments preserve these products.

The general classification here concerns terms built from the eight
constructors. A combined reading also satisfies operational laws and
supplies a scope predicate, neither of which follows just from product
preservation.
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

def fragment : Pointwise supportedMaps where
  allowed t := Nonempty (FirstOrder t)
  variable_mem v := ⟨.variable v⟩
  maps _ := Iff.rfl

theorem finite_products : HasFiniteProducts SupportedContext := fragment.cartesian

noncomputable def classification :
    Pointwise.Realization fragment ≌ CartesianContextModels.Models SupportedContext :=
  Pointwise.Realization.classification fragment

/-- An operation with every formal parameter available at its own sort. -/
def action (h : FirstOrder t) : context Γ ⟶ context [s] :=
  fragment.operation (t := t) ⟨h⟩

theorem action_substitute (h : FirstOrder t)
    {X : SupportedContext} (σ : X ⟶ context Γ) :
    (σ ≫ action h).hom s .zero = bind σ.hom t :=
  fragment.operation_apply _ σ

variable (M : CombinedReading State Query Ev Ov Scope)

/-- Values of the semantic functor are genuine cartesian coordinates.
Different choices of first-order certificates have the same denotation. -/
noncomputable def coordinates :
    Pointwise.Coordinates fragment (environmentFunctor M) (Carrier State Query Ev Ov Scope) where
  read _ := Equiv.refl _
  project X s i v := by
    let π := fragment.projection X i
    change FirstOrder.denote M v (certificates π s .zero) = v s i
    exact (denote_heq_of_erase_eq M v (certificates π s .zero) (.variable i) rfl).eq

theorem preserves (M : CombinedReading State Query Ev Ov Scope) :
    PreservesFiniteProducts (environmentFunctor M) :=
  (coordinates M).preserves

noncomputable def model : CartesianContextModels.Models SupportedContext :=
  ⟨environmentFunctor M, preserves M⟩

abbrev Env (State Query Ev Ov Scope : Type) (Γ : Ctx CombinedSignature) :=
  Environment (State := State) (Query := Query) (Ev := Ev) (Ov := Ov) (Scope := Scope) Γ

/-- Interpreting an arbitrary n-ary operation agrees with the independent
structural fold on the interpreted WM constructor fragment. -/
theorem action_denotes (h : FirstOrder t) (v : Env State Query Ev Ov Scope Γ) :
    (environmentFunctor M).map (action h) v s .zero = FirstOrder.denote M v h :=
  (denote_heq_of_erase_eq M v (certificates (action h) s .zero) h rfl).eq

theorem eval_eq (h : FirstOrder t) (v : Env State Query Ev Ov Scope Γ) :
    (coordinates M).eval (t := t) ⟨h⟩ v = FirstOrder.denote M v h :=
  action_denotes M h v

theorem compound_action (h : FirstOrder t) {X : SupportedContext}
    (σ : X ⟶ context Γ) (v : Env State Query Ev Ov Scope X.obj.vars) :
    (environmentFunctor M).map (σ ≫ action h) v s .zero =
      FirstOrder.denote M v (FirstOrder.substitute σ.hom (certificates σ) h) := by
  rw [Functor.map_comp]
  exact (action_denotes M h _).trans (denote_substitute M σ.hom (certificates σ) v h).symm

end Mettapedia.OSLF.Framework.WMCalculusProducts

