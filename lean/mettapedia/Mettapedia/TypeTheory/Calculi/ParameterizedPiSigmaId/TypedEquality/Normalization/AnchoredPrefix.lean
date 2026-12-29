module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.AppliedSpine
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Ascription

/-!
# Keeping the domain where an argument is used

Contracting an application can leave two bare lambdas facing one
another. The substitution remains well typed, but rechecking the
residual need no longer succeed. A second reading passes the operand
with an ascription at the function's written domain.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.AnchoredPrefix

open Mettapedia.TypeTheory.UniverseLevel
open WrittenPrefix (spine)

variable {H L : Type} [LevelOrder L] {n : Nat}
    {f g x u : ATm H n} {early later : List (ATm H n)}

inductive Supply : ATm H n → ATm H n → ATm H n → Prop where
  | bare (b a) : Supply (.lamBare b) a (ATm.inst0 a b)
  | written (A b a) : Supply (.lamTyped A b) a (ATm.inst0 (ATm.ascribe A a) b)
  | resume {h a v} (A) : Supply h a v → Supply (ATm.ascribe A h) a v

inductive Keep : ATm H n → List (ATm H n) → ATm H n → Prop where
  | done (h) : Keep h [] h
  | more {h a v xs w} : Supply h a v → Keep v xs w → Keep h (a :: xs) w

variable {S : Setting H L} {Γ : Ctx H n} {T : Tm H n}
  (facts : FormFacts S.R S.roles) (wf : CtxFormed S.R Γ)
include facts wf

theorem insert {A : ATm H n} {b : ATm H (n+1)}
    (call : ATyped S.R Γ (.app (.lamTyped A b) x) T) :
    AEqual S.R Γ (.app (.lamTyped A b) x)
      (.app (.lamTyped A b) (ATm.ascribe A x)) T := by
  obtain ⟨D,B,fn,arg,le⟩ := call.generation
  obtain ⟨⟨a,ha,dom⟩,eq,_⟩ := ATyped.lamTyped_inv facts fn wf
  have bound := ATm.ascribe_typed S ha dom (ATyped.convTypeEq arg eq.symm)
  have annotated := ATyped.convTypeEq bound eq
  have same := (Typed.beta_preserve facts wf annotated.erase).2
  obtain ⟨w,hw,tPi⟩ := Typed.isType fn.erase wf
  obtain ⟨_,v,hv,family⟩ := IsType.pi_parts ⟨w,hw,tPi⟩
  have change := TypeEq.of_instantiateEq family hv annotated.erase same
  exact ⟨call, ATyped.subsume (ATyped.convTypeEq (.appElim fn annotated) change) le,
    Equal.subsume (.appCong (.refl fn.erase) (.symm same)) le⟩

omit facts wf in
theorem apply_right (act : ∀ {D}, ATyped S.R Γ f D → AEqual S.R Γ f g D)
    (call : ATyped S.R Γ (.app f x) T) : AEqual S.R Γ (.app f x) (.app g x) T := by
  obtain ⟨A,B,fn,arg,le⟩ := call.generation
  obtain ⟨_,result,same⟩ := act fn
  exact ⟨call,ATyped.subsume (.appElim result arg) le,
    Equal.subsume (.appCong same (.refl arg.erase)) le⟩

theorem Supply.correct (step : Supply f x u) (call : ATyped S.R Γ (.app f x) T) :
    AEqual S.R Γ (.app f x) u T := by
  induction step with
  | bare => exact WrittenPrefix.one facts wf call
  | written =>
    have guarded := insert facts wf call
    exact guarded.trans (WrittenPrefix.one facts wf guarded.2.1)
  | resume A _ ih =>
    have removed := apply_right (fun h => WrittenPrefix.one facts wf h) call
    exact removed.trans (ih removed.2.1)

omit facts wf in
theorem lift_suffix (act : ∀ {D}, ATyped S.R Γ f D → AEqual S.R Γ f g D)
    (call : ATyped S.R Γ (spine f later) T) :
    AEqual S.R Γ (spine f later) (spine g later) T := by
  induction later generalizing f g with
  | nil => exact act call
  | cons a xs ih => exact ih (f := .app f a) (g := .app g a) (apply_right act) call

theorem Keep.correct (kept : Keep f early u)
    (call : ATyped S.R Γ (spine f (early ++ later)) T) :
    AEqual S.R Γ (spine f (early ++ later)) (spine u later) T := by
  induction kept with
  | done => exact .refl call
  | @more h a v xs w step _ ih =>
    have first : AEqual S.R Γ (spine (.app h a) (xs ++ later)) (spine v (xs ++ later)) T :=
      lift_suffix (step.correct facts wf) call
    exact first.trans (ih first.2.1)

/-- The retained annotations can be observable in syntax. At the
caller's actual type they agree with the exact written substitution. -/
theorem readings (roots : RootPreserving S.R) (heads : HeadPreserving S.R)
    (call : ATyped S.R Γ (spine f (early ++ later)) T) (kept : Keep f early u) :
    AEqual S.R Γ (AppliedSpine.cut f early later) (spine u later) T :=
  (AppliedSpine.preserves facts roots heads wf call).symm.trans (kept.correct facts wf call)

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.AnchoredPrefix
