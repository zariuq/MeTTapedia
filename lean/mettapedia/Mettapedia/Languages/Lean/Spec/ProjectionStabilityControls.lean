module

public import Mettapedia.Languages.Lean.Spec.ProjectionInstances
public import Mettapedia.Languages.Lean.Spec.CheckControls

/-!
# Polymorphic projection controls

The sole field of Wrap has the universe of its record. Its projection
survives every substitution, even if the record specializes to Prop.
A constant data field hidden in a proposition fails the guard.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.FieldGuard.Controls

open Lean4Lean
open CheckControls (wrapEnv wCtx)

theorem equal_levels (u : VLevel) : Pointwise u u := fun _ h => h

theorem varying : Pointwise (.param 0) (.param 0) ∧
    ¬ projFieldAllowed .strictNeverZero (.param 0) (.param 0) := by
  refine ⟨equal_levels _, ?_⟩
  rintro (data | proof)
  · exact data [] rfl
  · have := VLevel.equiv_def.mp proof [1]
    cases this

theorem hidden : ¬ Pointwise .zero (.succ .zero) := by
  intro allowed
  cases allowed [] rfl

theorem unconstrained_level :
    projFieldAllowed .semEqZero (.param 0) (.succ .zero) ∧
    ¬ Pointwise (.param 0) (.succ .zero) ∧
    ¬ projFieldAllowed .semEqZero ((VLevel.param 0).inst [.zero]) (.succ .zero) := by
  refine ⟨.inl ?_, ?_, ?_⟩
  · intro eq
    cases VLevel.equiv_def.mp eq [1]
  · intro h
    cases h [] rfl
  · rintro (data | proof)
    · exact data rfl
    · cases VLevel.equiv_def.mp proof []

def universe0 := VLevel.param 0
def wrap (x : Expr) := Expr.app (.const `Wrap [universe0]) x
def body := Expr.forallE (.bvar 0) (wrap (.bvar 1))
def specialized := Expr.forallE (.bvar 1) (wrap (.bvar 2))
def levels := [universe0]

theorem record :
    wrapEnv.lookup `Wrap = some (.inductInfo `Wrap 1
      (.forallE (.sort universe0) (.sort universe0)) 1 0 0 [`Wrap] [`Wrap.mk] false false false) := by
  rw [CheckControls.wrapEnv, Env.foldl_extend_empty]
  rfl

theorem constructor :
    wrapEnv.lookup `Wrap.mk = some (.ctorInfo `Wrap.mk 1
      (.forallE (.sort universe0) body) `Wrap 0 1 1 false) := by
  rw [CheckControls.wrapEnv, Env.foldl_extend_empty]
  rfl

variable (eqs : Equation → Prop)

theorem parameter :
    Instances wrapEnv eqs .safe wCtx (.bvar 1) (.bvar 1) (.sort universe0) := by
  intro U us _
  exact .bvar (LocalTyLookup.instL us (show LocalTyLookup wCtx 1 (.sort universe0) from .succ .zeroC))

theorem record_sort :
    Instances wrapEnv eqs .safe wCtx (wrap (.bvar 1)) (wrap (.bvar 1)) (.sort universe0) := by
  intro U us valid
  let l := universe0.inst us
  have scope : ∀ a ∈ [l], a.WF U := by
    intro a h
    obtain rfl := List.mem_singleton.mp h
    exact VLevel.WF.inst valid
  have full : TypedDefEq true .semEqZero wrapEnv eqs U .safe
      (wCtx.map (LocalDecl.instL us)) (.const `Wrap [l]) (.const `Wrap [l])
      (.forallE (.sort l) (.sort l)) :=
    .constDF record (by decide) (by decide) scope scope rfl (.cons rfl .nil)
  exact .appDF (A := .sort l) (B := .sort l) full (parameter eqs U us valid)

/-- A derivation with the actual record and constructor from the checked block. -/
theorem projection :
    Instances wrapEnv eqs .safe wCtx (.proj `Wrap 0 (.bvar 0))
      (.proj `Wrap 0 (.bvar 0)) (.bvar 1) := by
  have obj : Instances wrapEnv eqs .safe wCtx (.bvar 0) (.bvar 0) (wrap (.bvar 1)) := by
    intro U us _
    exact .bvar (LocalTyLookup.instL us
      (show LocalTyLookup wCtx 0 (wrap (.bvar 1)) from .zeroC))
  refine Instances.project (ΓT := [.sort universe0]) (lT := universe0) (vT := .zero)
    (ΔC := [.sort universe0, .bvar 0]) (BC := wrap (.bvar 1))
    (ls := levels) (params := [.bvar 1]) (indices := [])
    (rTys := [.forallE (.sort universe0) body,specialized])
    (stepDoms := [.sort universe0]) (stepBodies := [body]) (finalBody := wrap (.bvar 2))
    (fieldLvl := universe0)
    record constructor (.literal (Δ := [.sort universe0]) (l := universe0) rfl)
    (fun h => nomatch (Expr.arity?_literal (Δ := [.sort universe0]) (l := universe0) rfl).symm.trans h)
    rfl (by decide) rfl rfl rfl rfl (by decide)
    (record_sort eqs) obj rfl rfl rfl rfl ?_ ?_ ?_ rfl (parameter eqs) (equal_levels universe0)
  · intro k
    have e : k = ⟨0, by decide⟩ := by omega
    subst k
    rfl
  · intro k
    have e : k = ⟨0, by decide⟩ := by omega
    subst k
    rfl
  · intro k hk
    omega

end Mettapedia.Languages.Lean.Spec.FieldGuard.Controls
