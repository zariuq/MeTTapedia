module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductPrepared
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EqualityArguments
public import Mettapedia.Languages.Lean.Spec.EqualityModel

/-!
# Universe parameters of the equality telescope

Type arguments on the two sides can differ syntactically.
The installed types of Eq and Eq.refl authorize comparison
at equivalent levels. Neither of these two symbols has a
computational role in the product observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Lean4Lean (VLevel)

namespace ProductObservation

open ProjectionShapes (Constant)
open Revision (Grows)
open EqualityModel (base)
open EqualityRecursion (relation)
open Lean4Lean (VLevel)

namespace Equality

variable {w : Target} {C : Interpretation} {c : Constant} {Γ : List LocalDecl}
    {u u' v v' : VLevel} {A a b : Expr}

structure Basis (w : Target) (c : Constant) (C : Interpretation) : Prop where
  model : w.model c
  stable : Stable w C
  installed : Grows base w.theory
  former : ∀ ls, C eqName ls = silent
  constructor : ∀ ls, C eqReflName ls = silent

structure Levels (w : Target) (v u v' u' : VLevel) : Prop where
  result : v.WF w.levels
  carrier : u.WF w.levels
  otherResult : v'.WF w.levels
  otherCarrier : u'.WF w.levels
  results : v ≈ v'
  carriers : u ≈ u'

theorem Levels.refl (hv : v.WF w.levels) (hu : u.WF w.levels) : Levels w v u v u :=
  ⟨hv,hu,hv,hu,rfl,rfl⟩

theorem Levels.left (h : Levels w v u v' u') : Levels w v u v u := .refl h.result h.carrier

variable (basis : Basis w c C) (levels : Levels w v u v' u')
include basis levels

theorem former : Prepared w C Γ (.const eqName [u]) (.const eqName [u'])
    (.forallE (.sort u) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) := by
  have scope : EqualityRecursion.formerInfo.type.LevelWF EqualityRecursion.formerInfo.uvars :=
    by decide +kernel
  exact .silent (.constDF (basis.installed.visible.lookup EqualityRecursion.former_present)
    ⟨by nofun,by nofun⟩ scope (List.forall_mem_singleton.mpr levels.carrier)
    (List.forall_mem_singleton.mpr levels.otherCarrier) rfl (.cons levels.carriers .nil)) basis.former

theorem reflexivity : Prepared w C Γ (.const eqReflName [u]) (.const eqReflName [u'])
    (.forallE (.sort u) (.forallE (.bvar 0) (relation u (.bvar 1) (.bvar 0) (.bvar 0)))) := by
  have scope : EqualityRecursion.reflInfo.type.LevelWF EqualityRecursion.reflInfo.uvars :=
    by decide +kernel
  exact .silent (.constDF (basis.installed.visible.lookup EqualityRecursion.refl_present)
    ⟨by nofun,by nofun⟩ scope (List.forall_mem_singleton.mpr levels.carrier)
    (List.forall_mem_singleton.mpr levels.otherCarrier) rfl (.cons levels.carriers .nil)) basis.constructor

variable (kind : Prepared w C Γ A A (.sort u)) (index : Prepared w C Γ a a A)
include kind index

theorem at_indices (other : Prepared w C Γ b b A) :
    Prepared w C Γ (relation u A a b) (relation u' A a b) (.sort .zero) := by
  have first := (former basis levels).app basis.stable kind
  change Prepared _ _ _ _ _ (.forallE (A.liftN 0) (.forallE (A.liftN 1) (.sort .zero))) at first
  rw [Expr.liftN_zero] at first
  have second := first.app basis.stable index
  change Prepared _ _ _ _ _ (.forallE ((A.liftN 1).inst a) (.sort .zero)) at second
  rw [Expr.inst_lift_self] at second
  exact second.app basis.stable other

theorem at_loop :
    Prepared w C Γ (EqualityRecursion.reflexive u A a) (EqualityRecursion.reflexive u' A a) (relation u A a a) := by
  have first := (reflexivity basis levels).app basis.stable kind
  change Prepared _ _ _ _ _ (.forallE (A.liftN 0) (relation u (A.liftN 1) (.bvar 0) (.bvar 0))) at first
  rw [Expr.liftN_zero] at first
  have second := first.app basis.stable index
  change Prepared _ _ _ _ _ (relation u ((A.liftN 1).inst a) (a.liftN 0) (a.liftN 0)) at second
  rw [Expr.inst_lift_self,Expr.liftN_zero] at second
  exact second

end Equality

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
