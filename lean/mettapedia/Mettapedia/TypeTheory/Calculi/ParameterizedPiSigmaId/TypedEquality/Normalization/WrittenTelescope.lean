module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ExecutableWrittenComparison
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.WrittenSubstitution
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TelescopeAbstraction

/-!
# Closing an interface of written declarations

A family kind and its constructors can serve as successive assumptions.
Close the program with typed lambdas, its result type with products.
Equality of the closed clients must reflect equality in the open
context, even for an interface without any closed implementation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.WrittenTelescope

open Mettapedia.TypeTheory.UniverseLevel
open ExecutableWrittenChecking (SourceContext Agreement)

variable {H L : Type} [LevelOrder L] {S : Setting H L} {n m : Nat}

def abstractValue : {n : Nat} → SourceContext H n → ATm H n → ATm H 0
  | _, .nil, t => t
  | _, .snoc Γ A, t => abstractValue Γ (.lamTyped A t)

def abstractType : {n : Nat} → SourceContext H n → ATm H n → ATm H 0
  | _, .nil, B => B
  | _, .snoc Γ A, B => abstractType Γ (.pi A B)

theorem erase_value (Γ : SourceContext H n) (t : ATm H n) :
    (abstractValue Γ t).erase = TelescopeAbstraction.closeTerm Γ.erase t.erase := by
  induction Γ with
  | nil => rfl
  | snoc _ _ ih => exact ih _

theorem erase_type (Γ : SourceContext H n) (B : ATm H n) :
    (abstractType Γ B).erase = TelescopeAbstraction.closeType Γ.erase B.erase := by
  induction Γ with
  | nil => rfl
  | snoc _ _ ih => exact ih _

variable {Γ : SourceContext H n} {A : ATm H n} {x y B : ATm H (n+1)}

private theorem bodies (facts : FormFacts S.R S.roles)
    (formed : CtxFormed S.R (.snoc Γ.erase A.erase))
    (l : Typed S.R Γ.erase (.lam x.erase) (.pi A.erase B.erase))
    (r : Typed S.R Γ.erase (.lam y.erase) (.pi A.erase B.erase))
    (same : Equal S.R Γ.erase (.lam x.erase) (.lam y.erase) (.pi A.erase B.erase)) :
    Equal S.R (.snoc Γ.erase A.erase) x.erase y.erase B.erase := by
  let Δ := Ctx.snoc Γ.erase A.erase
  have one : Typed S.R Δ (.var 0) (rename wk A.erase) := .var 0
  have beta {t : Tm H (n+1)} (typed : Typed S.R Γ.erase (.lam t) (.pi A.erase B.erase)) :
      Equal S.R Δ (.app (rename wk (.lam t)) (.var 0)) t B.erase := by
    have fn : Typed S.R Δ (.lam (rename (liftRen wk) t))
        (.pi (rename wk A.erase) (rename (liftRen wk) B.erase)) := typed.weaken
    have e := (Typed.beta_preserve facts formed (.appElim fn one)).2
    rw [inst0_var_rename_liftRen_wk, inst0_var_rename_liftRen_wk] at e
    exact e
  have fn : Equal S.R Δ (rename wk (.lam x.erase)) (rename wk (.lam y.erase))
      (.pi (rename wk A.erase) (rename (liftRen wk) B.erase)) := same.weaken
  have e := Derivable.appCong fn (.refl one)
  rw [inst0_var_rename_liftRen_wk] at e
  exact .trans (.symm (beta l)) (.trans e (beta r))

theorem bind_iff (facts : FormFacts S.R S.roles) :
    Agreement S.R Γ (.lamTyped A x) (.lamTyped A y) (.pi A B) ↔
      Agreement S.R (.snoc Γ A) x y B := by
  constructor
  · rintro ⟨ctx, ⟨_, _, pi⟩, l, r, same⟩
    obtain ⟨_, v, _, dom, hu, cod, hv, _, _⟩ := pi.generation
    have ext := SourceContext.Formed.snoc ctx dom hu
    exact ⟨ext, ⟨v, hv, cod⟩,
      (ATyped.lamTyped_inv facts l ctx.erase).2.2,
      (ATyped.lamTyped_inv facts r ctx.erase).2.2,
      bodies facts ext.erase l.erase r.erase same⟩
  · rintro ⟨ctx, ⟨_, hv, cod⟩, l, r, same⟩
    cases ctx with
    | snoc earlier dom hu =>
      obtain ⟨w, join⟩ := S.levels.join_exists hu hv
      have hw := (S.levels.join_level join).1
      have pi := ATyped.piForm dom hu cod hv join
      exact ⟨earlier, ⟨w, hw, pi⟩,
        .lamTyped dom hu (.refl dom.erase) pi.erase hw l,
        .lamTyped dom hu (.refl dom.erase) pi.erase hw r,
        .lamCong pi.erase hw same⟩

/-- Full abstraction for the typed equality observer at a fixed
written interface. No closed arguments are needed to open the binders. -/
theorem agreement_iff (facts : FormFacts S.R S.roles) {s t T : ATm H n} :
    Agreement S.R .nil (abstractValue Γ s) (abstractValue Γ t) (abstractType Γ T) ↔
      Agreement S.R Γ s t T := by
  induction Γ with
  | nil => rfl
  | snoc Γ A ih =>
    rw [abstractValue, abstractValue, abstractType]
    exact ih.trans (bind_iff facts)

def applyArgs : {n : Nat} → SourceContext H n → ATm.ASub H n m → ATm H m → ATm H m
  | _, .nil, _, f => f
  | _, .snoc Γ _, σ, f => .app (applyArgs Γ (fun i => σ i.succ) f) (σ 0)

def bring (t : ATm H 0) : ATm H m := ATm.subst Fin.elim0 t

theorem beta (Γ : SourceContext H n) (σ : ATm.ASub H n m) (t : ATm H n)
    (root : RootComputation H) (headEq : H → H → Prop) :
    ATm.Steps root headEq (applyArgs Γ σ (bring (abstractValue Γ t))) (ATm.subst σ t) := by
  induction Γ with
  | nil =>
    have zero : σ = Fin.elim0 := funext (fun i => Fin.elim0 i)
    subst σ
    exact .refl
  | snoc prior A ih =>
    let tail := fun i => σ (Fin.succ i)
    have earlier := ih tail (.lamTyped A t)
    unfold ATm.Steps at earlier
    have under := earlier.lift (fun f => ATm.app f (σ 0)) (fun _ _ h => ATm.Step.congAppFun h)
    refine Relation.ReflTransGen.tail under ?_
    have last : ATm.inst0 (σ 0) (ATm.subst (ATm.liftSub tail) t) = ATm.subst σ t := by
      rw [ATm.inst0, ATm.subst_comp]
      congr 1
      funext i
      exact Fin.cases rfl (fun j => ATm.inst0_rename_wk (σ 0) (σ j.succ)) i
    rw [← last]
    exact .betaTyped _ _ _

/-- An accepted closed comparison can be used after supplying any
typed implementation of the slots. No equality of implementations
or global unfolding of opaque symbols is assumed. -/
theorem supply (facts : FormFacts S.R S.roles) {s t T : ATm H n}
    (checked : Agreement S.R .nil (abstractValue Γ s) (abstractValue Γ t) (abstractType Γ T))
    {Δ : Ctx H m} {σ : ATm.ASub H n m} (args : ASubstMor S.R Γ.erase Δ σ) :
    AEqual S.R Δ (ATm.subst σ s) (ATm.subst σ t) (ATm.subst σ T).erase := by
  obtain ⟨_, _, l, r, eq⟩ := (agreement_iff facts).mp checked
  rw [ATm.erase_subst]
  refine ⟨l.substitute args, r.substitute args, ?_⟩
  rw [ATm.erase_subst, ATm.erase_subst]
  exact eq.substitute args.erase

theorem value_injective (Γ : SourceContext H n) : Function.Injective (abstractValue Γ) := by
  induction Γ with
  | nil => exact fun _ _ h => h
  | snoc _ _ ih => exact fun _ _ h => (ATm.lamTyped.inj (ih h)).2

theorem type_injective (Γ : SourceContext H n) : Function.Injective (abstractType Γ) := by
  induction Γ with
  | nil => exact fun _ _ h => h
  | snoc _ _ ih => exact fun _ _ h => (ATm.pi.inj (ih h)).2

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.WrittenTelescope
