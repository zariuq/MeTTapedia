module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveTelescopeSpine

/-! # Dependent binding arguments over an open ambient context

A local telescope specifies exactly which binders a contextual argument
abstracts. Earlier ambient variables remain free in its closure. In a
presentation with dependent products, evaluation of the closure on a typed
spine computes the supplied simultaneous substitution by directed beta steps.
-/

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.RelativeBindingTelescope

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TelescopeAbstraction (BetaSteps subst_open)
variable {H : Type} {n k m : Nat}

inductive Locals (H : Type) (n : Nat) : Nat → Type where
  | empty : Locals H n n
  | snoc {k : Nat} (earlier : Locals H n k) (domain : Tm H k) : Locals H n (k+1)

namespace Locals

def context : {k : Nat} → Locals H n k → Ctx H n → Ctx H k
  | _, .empty, Γ => Γ
  | _, .snoc t A, Γ => .snoc (t.context Γ) A

def closeBody : {k : Nat} → Locals H n k → Tm H k → Tm H n
  | _, .empty, b => b
  | _, .snoc t _, b => t.closeBody (.lam b)

def closeSort : {k : Nat} → Locals H n k → Tm H k → Tm H n
  | _, .empty, B => B
  | _, .snoc t A, B => t.closeSort (.pi A B)

def ambient : {k : Nat} → Locals H n k → Sub H k m → Sub H n m
  | _, .empty, σ => σ
  | _, .snoc t _, σ => t.ambient (fun i => σ i.succ)

def applyArgs : {k : Nat} → Locals H n k → Sub H k m → Tm H m → Tm H m
  | _, .empty, _, f => f
  | _, .snoc t _, σ, f => .app (t.applyArgs (fun i => σ i.succ) f) (σ 0)

/-- Apply a local closure while independently instantiating its ambient
variables. Every reduction in the certificate is a pure computation. -/
theorem apply_beta (t : Locals H n k) (σ : Sub H k m) (b : Tm H k) :
    BetaSteps (t.applyArgs σ (subst (t.ambient σ) (t.closeBody b))) (subst σ b) := by
  induction t with
  | empty => exact .refl
  | snoc t A ih =>
    have earlier := ih (fun i => σ i.succ) (.lam b)
    apply (earlier.lift (fun f => Tm.app f (σ 0)) (fun _ _ move => StepCore.congAppFun move)).tail
    simpa only [subst, subst_open] using
      (StepCore.betaPi (root := (RootComputation.empty : RootComputation H)) (headEq := fun _ _ => False)
        (subst (liftSub (fun i => σ i.succ)) b) (σ 0))

def newLength (m : Nat) : {k : Nat} → Locals H n k → Nat
  | _, .empty => m
  | _, .snoc t _ => t.newLength m + 1

def liftAmbient (σ : Sub H n m) : {k : Nat} → (t : Locals H n k) → Sub H k (t.newLength m)
  | _, .empty => σ
  | _, .snoc t _ => liftSub (liftAmbient σ t)

def reindex (σ : Sub H n m) : {k : Nat} → (t : Locals H n k) → Locals H m (t.newLength m)
  | _, .empty => .empty
  | _, .snoc t A => .snoc (reindex σ t) (subst (liftAmbient σ t) A)

theorem subst_closeBody (t : Locals H n k) (σ : Sub H n m) (b : Tm H k) :
    (t.reindex σ).closeBody (subst (t.liftAmbient σ) b) = subst σ (t.closeBody b) := by
  induction t with
  | empty => rfl
  | snoc t A ih => exact ih (.lam b)

theorem subst_closeSort (t : Locals H n k) (σ : Sub H n m) (B : Tm H k) :
    (t.reindex σ).closeSort (subst (t.liftAmbient σ) B) = subst σ (t.closeSort B) := by
  induction t with
  | empty => rfl
  | snoc t A ih => exact ih (.pi A B)

/-- Formation of the result family at each level of local abstraction. -/
inductive Formed (R : Rules H) (Γ : Ctx H n) :
    {k : Nat} → Locals H n k → Tm H k → Prop where
  | empty {B : Tm H n} {u : H} : FormationSensitive.Typing R Γ B (.head u) → R.isUniverse u → Formed R Γ .empty B
  | snoc {k : Nat} {t : Locals H n k} {A : Tm H k} {B : Tm H (k+1)} {u : H} :
    Formed R Γ t (.pi A B) →
    FormationSensitive.Typing R (.snoc (t.context Γ) A) B (.head u) → R.isUniverse u →
    Formed R Γ (.snoc t A) B

theorem Formed.result {R : Rules H} {Γ : Ctx H n} {t : Locals H n k} {B : Tm H k}
    (formed : Formed R Γ t B) : ∃ u, FormationSensitive.Typing R (t.context Γ) B (.head u) ∧ R.isUniverse u := by
  cases formed with
  | empty proof univ => exact ⟨_,proof,univ⟩
  | snoc _ proof univ => exact ⟨_,proof,univ⟩

theorem closeBody_typed {R : Rules H} {Γ : Ctx H n} {t : Locals H n k} {b B : Tm H k}
    (formed : Formed R Γ t B) (body : FormationSensitive.Typing R (t.context Γ) b B) :
    FormationSensitive.Typing R Γ (t.closeBody b) (t.closeSort B) := by
  induction formed with
  | empty => exact body
  | snoc earlier _ _ ih =>
    obtain ⟨u, product, universeHead⟩ := earlier.result
    exact ih (.lamIntro product universeHead body)

theorem apply_typed {R : Rules H} {Γ : Ctx H n} {Δ : Ctx H m}
    (t : Locals H n k) (σ : Sub H k m) (B : Tm H k) (f : Tm H m)
    (spine : FormationSensitive.DeclarationSpine R Δ f (subst (t.ambient σ) (t.closeSort B)))
    (fields : FormationSensitive.CtxMor R (t.context Γ) Δ σ) :
    FormationSensitive.DeclarationSpine R Δ (t.applyArgs σ f) (subst σ B) := by
  induction t with
  | empty => exact spine
  | snoc t A ih =>
    have earlier := ih (fun i => σ i.succ) (.pi A B) spine fields.dropNewest
    have arg : FormationSensitive.Typing R Δ (σ 0) (subst (fun i => σ i.succ) A) := by
      simpa only [context, Ctx.lookup_snoc_zero, subst_rename, wk] using fields 0
    simpa only [applyArgs, subst, subst_open] using FormationSensitive.DeclarationSpine.app earlier arg

/-- With empty ambient context this recovers the existing declaration
telescope, including the order of every Pi binder. -/
def whole : {k : Nat} → Ctx H k → Locals H 0 k
  | _, .nil => .empty
  | _, .snoc Γ A => .snoc (whole Γ) A

theorem closeSort_whole (Γ : Ctx H k) (B : Tm H k) :
    (whole Γ).closeSort B = TelescopeAbstraction.closeType Γ B := by
  induction Γ with
  | nil => rfl
  | snoc prior A ih => exact ih (.pi A B)

/-- The local domain refers to the ambient variable. Abstracting a use of
the outer variable and abstracting a use of the local variable differ. -/
example : let telescope : Locals Unit 1 2 := .snoc .empty (.var 0)
    telescope.closeBody (.var 1) ≠ telescope.closeBody (.var 0) := by decide

end Locals
end Mettapedia.GSLT.LanguageDef.RelativeBindingTelescope
