module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Cumulative

/-!
# Constructor formation after parameters

A parameter describes a collection of types; it is not itself stored
in every inhabitant. Keep two counts. This makes the boundary stable
even when an instantiation turns the target into a product.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ConstructorFormation

open TypedEquality TypedEquality.Normalization

variable {H : Type}

/-- The first count is for parameters. The second counts fields,
including those that do not mention the family. -/
inductive Sized (R : Rules H) (u : H) :
    Nat → Nat → {n : Nat} → Ctx H n → Tm H n → Prop where
  | target {n : Nat} {Γ : Ctx H n} {t : Tm H n} :
      Typed R Γ t (.head u) → Sized R u 0 0 Γ t
  | field {n d : Nat} {Γ : Ctx H n} {a : Tm H n} {b : Tm H (n+1)} :
      Typed R Γ a (.head u) → Sized R u 0 d (.snoc Γ a) b →
      Sized R u 0 (d+1) Γ (.pi a b)
  | parameter {n p d : Nat} {Γ : Ctx H n} {a : Tm H n} {b : Tm H (n+1)} :
      IsType R Γ a → Sized R u p d (.snoc Γ a) b →
      Sized R u (p+1) d Γ (.pi a b)

variable {R : Rules H} {u : H} {p d n m : Nat}
    {Γ : Ctx H n} {Δ : Ctx H m} {t : Tm H n}

theorem Sized.substitute {σ : Sub H n m} (ok : Sized R u p d Γ t) (env : SubstMor R Γ Δ σ) :
    Sized R u p d Δ (subst σ t) := by
  induction ok generalizing m with
  | target h => exact .target (h.substitute env)
  | field h _ ih => exact .field (h.substitute env) (ih (env.lift _))
  | parameter h _ ih => exact .parameter (h.substitute env) (ih (env.lift _))

variable {L : Type} [UniverseLevel.LevelOrder L]

/-- Formation of the entire constructor, without claiming that the
product including the parameters lives in the family's universe. -/
theorem Sized.formed (levels : LevelModel R L) (hu : R.isUniverse u)
    (ok : Sized R u p d Γ t) : IsType R Γ t := by
  induction ok with
  | target h => exact ⟨_,hu,h⟩
  | field a _ ih =>
    obtain ⟨_,hv,b⟩ := ih
    obtain ⟨_,join⟩ := levels.join_exists hu hv
    exact ⟨_,(levels.join_level join).1,.piForm a hu b hv join⟩
  | parameter a _ ih =>
    obtain ⟨_,ha,dom⟩ := a
    obtain ⟨_,hb,cod⟩ := ih
    obtain ⟨_,join⟩ := levels.join_exists ha hb
    exact ⟨_,(levels.join_level join).1,.piForm dom ha cod hb join⟩

theorem Sized.open_parameter {A : Tm H n} {B : Tm H (n+1)} {v : Tm H n}
    (ok : Sized R u (p+1) d Γ (.pi A B)) (arg : Typed R Γ v A) :
    Sized R u p d Γ (inst0 v B) := by
  cases ok with
  | parameter _ tail => exact tail.substitute (SubstMor.single arg)

theorem Sized.open_field {A : Tm H n} {B : Tm H (n+1)} {v : Tm H n}
    (ok : Sized R u 0 (d+1) Γ (.pi A B)) (arg : Typed R Γ v A) :
    Typed R Γ A (.head u) ∧ Sized R u 0 d Γ (inst0 v B) := by
  cases ok with
  | field small tail => exact ⟨small,tail.substitute (SubstMor.single arg)⟩

theorem Sized.rename {ρ : Ren n m} (ok : Sized R u p d Γ t) (env : CtxRen Γ Δ ρ) :
    Sized R u p d Δ (Presentation.rename ρ t) := by
  have morphism : SubstMor R Γ Δ (renSub ρ) := by
    intro i
    rw [subst_renSub,← env i]
    exact .var _
  simpa only [subst_renSub] using ok.substitute morphism

/-- A witness that the first stored field cannot inhabit the family's
universe refutes this declaration, even if its whole type is formed. -/
theorem oversized {A : Tm H n} {B : Tm H (n+1)}
    (large : ¬ Typed R Γ A (.head u)) : ¬ Sized R u 0 (d+1) Γ (.pi A B) := by
  intro ok
  cases ok with
  | field small _ => exact large small

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ConstructorFormation
