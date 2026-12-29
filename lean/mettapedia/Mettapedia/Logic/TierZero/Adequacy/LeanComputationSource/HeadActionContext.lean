module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadActionTerms

/-!
# Comparing contexts without changing the open terms

The destination must supply each source variable at its type.
For a local definition it must also supply the prescribed equality
with its value. This suffices even under additional binders and
for the dependency tests in projection typing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Derives)
open Lean4Lean (VLevel)

namespace HeadAction

structure Supports (t : Theory) (U : Nat) (Γ Δ : List LocalDecl) : Prop where
  variableAt : ∀ ⦃i A⦄, LocalTyLookup Γ i A → Derives t U .safe Δ (.bvar i) (.bvar i) A
  valueAt : ∀ ⦃i v A⦄, LocalValLookup Γ i v A → Derives t U .safe Δ (.bvar i) v A

variable {t : Theory} {U : Nat} {Γ Δ : List LocalDecl} {A B v w x y T : Expr} {l : VLevel}

theorem Supports.initial : Supports t U [] [] where
  variableAt _ _ hit := by cases hit
  valueAt _ _ _ hit := by cases hit

variable (prior : Supports t U Γ Δ) (closed : EnvClosed t.visible t.equations)
include prior closed

theorem Supports.extend {source target : LocalDecl}
    (variableAt : ∀ ⦃T⦄, LocalTyLookup (source :: Γ) 0 T →
      Derives t U .safe (target :: Δ) (.bvar 0) (.bvar 0) T)
    (valueAt : ∀ ⦃v T⦄, LocalValLookup (source :: Γ) 0 v T →
      Derives t U .safe (target :: Δ) (.bvar 0) v T) :
    Supports t U (source :: Γ) (target :: Δ) where
  variableAt i _ hit := by
    cases i with
    | zero => exact variableAt hit
    | succ i =>
      cases hit with
      | succ earlier =>
        simpa only [Expr.lift,Expr.lift_bvar] using (prior.variableAt earlier).weak closed target
  valueAt i _ _ hit := by
    cases i with
    | zero => exact valueAt hit
    | succ i =>
      cases hit with
      | succ earlier =>
        simpa only [Expr.lift,Expr.lift_bvar] using (prior.valueAt earlier).weak closed target

theorem Supports.binder (dom : Derives t U .safe Δ A B (.sort l)) :
    Supports t U (.cdecl B :: Γ) (.cdecl A :: Δ) := by
  refine prior.extend closed ?_ ?_
  · intro _ lookup
    cases lookup
    exact .defeqDF (dom.weak closed _) (.bvar .zeroC)
  · intro _ _ lookup
    cases lookup

theorem Supports.definition (dom : Derives t U .safe Δ A B (.sort l))
    (value : Derives t U .safe Δ v w A) :
    Supports t U (.ldecl B w :: Γ) (.ldecl A v :: Δ) := by
  refine prior.extend closed ?_ ?_
  · intro _ lookup
    cases lookup
    exact .defeqDF (dom.weak closed _) (.bvar .zeroL)
  · intro _ _ lookup
    cases lookup
    exact .defeqDF (dom.weak closed _) ((Derives.bvarZeta .zero).trans (value.weak closed _))

theorem Supports.under (d : LocalDecl) : Supports t U (d :: Γ) (d :: Δ) := by
  refine prior.extend closed ?_ ?_
  · intro _ lookup
    cases lookup
    · exact .bvar .zeroC
    · exact .bvar .zeroL
  · intro _ _ lookup
    cases lookup
    exact .bvarZeta .zero

theorem Supports.transfer (typed : Derives t U .safe Γ x y T) : Derives t U .safe Δ x y T := by
  have preserve : (Revision.ContextAction.insert 0).Supports t U .safe
      (fun _ Γ Δ => Supports t U Γ Δ) := by
    constructor
    · intro k Γ Δ d h
      have same : (Revision.ContextAction.insert 0).localDecl k d = d := by
        cases d <;> simp only [Revision.ContextAction.localDecl,Revision.ContextAction.term,Expr.liftN_zero]
      rw [same]
      exact h.under closed d
    · intro k Γ Δ i A h hit
      simpa only [Revision.ContextAction.term,Expr.liftN_zero] using h.variableAt hit
    · intro k Γ Δ i x A h hit
      simpa only [Revision.ContextAction.term,Expr.liftN_zero] using h.valueAt hit
  simpa only [Revision.ContextAction.term,Expr.liftN_zero] using typed.transport closed preserve (k := 0) prior

end HeadAction
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
