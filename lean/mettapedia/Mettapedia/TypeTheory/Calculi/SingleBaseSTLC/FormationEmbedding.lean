module

public import Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.CwfMorphism
public import Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.TypedEqualityEmbedding
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveContextualCategory

/-!
# Lifting the simple fragment to formed contextual judgments

The source uses precisely the atom and function types. The target checks
the product in lambda introduction, not just the type of the body.
The head conditions are the same ones used for typed equality. We do not
infer formation-sensitive judgments from untyped conversion or raw typing.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.FormationEmbedding

open _root_.CategoryTheory
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation FormationSensitive IntrinsicSTT TowerDTT SubstitutionTranslation
open TypedEqualityEmbedding (HeadRules towerHeads)

variable {R : Rules Tower.Head} {Γ Δ : List Ty} {A : Ty}
variable (heads : HeadRules R)

include heads in
theorem type_formed (A : Ty) {n : Nat} (ctx : Tower.Ctx n) :
    Typing R ctx (eraseTypeAt n A) (sortTm (levelOf A)) := by
  induction A generalizing n with
  | atom => exact .headType heads.ground
  | arr dom cod left right =>
    exact .piForm (left ctx) (heads.universes _)
      (right (.snoc ctx (eraseTypeAt n dom))) (heads.universes _) (heads.product _ _)

def context (Γ : List Ty) : FormationSensitiveContextual.Context R where
  arity := Γ.length
  raw := eraseContext Γ
  formed := by
    induction Γ with
    | nil => exact .nil
    | cons A Γ ih =>
      exact .snoc ih (type_formed heads A (eraseContext Γ)) (heads.universes _)

include heads in
theorem typed (t : Term Γ A) :
    Typing R (eraseContext Γ) (eraseTerm t) (eraseTypeAt Γ.length A) := by
  induction t with
  | var v =>
    simpa only [lookup_eraseContext, eraseTerm] using
      Typing.var (R := R) (Γ := eraseContext _) (eraseVar v)
  | @lam A Γ B body ih =>
    exact .lamIntro (type_formed heads (.arr A B) (eraseContext Γ))
      (heads.universes _) ih
  | app f a hf ha =>
    simpa only [eraseTerm, eraseTypeAt, inst0, eraseTypeAt_subst] using
      Typing.appElim hf ha

def map (σ : Substitution Γ Δ) : context heads Δ ⟶ context heads Γ where
  substitution := eraseSubstitution σ
  typed := by
    intro i
    change Fin Γ.length at i
    have entry := typed heads (σ (typedVarAt Γ i))
    have lookup := lookup_eraseContext (typedVarAt Γ i)
    rw [eraseVar_typedVarAt] at lookup
    change Typing R (eraseContext Δ) (eraseSubstitution σ i)
      (subst (eraseSubstitution σ) ((eraseContext Γ).lookup i))
    rw [lookup, eraseTypeAt_subst]
    simpa only [← eraseSubstitution_apply, eraseVar_typedVarAt] using entry

/-- The refinement acts functorially on all typed substitutions,
including ones which install a term at a function-valued variable. -/
def contextual : syntacticCwfWithTerminal.toCwf.base.Context ⥤
    FormationSensitiveContextual.Context R where
  obj Γ := context heads Γ.val
  map σ := map heads σ
  map_id Γ := by
    apply FormationSensitiveContextual.Hom.ext
    exact eraseSubstitution_variables Γ.val
  map_comp σ τ := by
    apply FormationSensitiveContextual.Hom.ext
    exact CwfMorphism.eraseSubstitution_comp τ σ

theorem map_after_forgetting (σ : Substitution Γ Δ) :
    FormationSensitiveContextual.Hom.toRaw (map towerHeads σ) =
      CwfMorphism.mapSubstitution σ := by
  apply SyntacticContextual.ContextHom.ext
  rfl

theorem square (σ : Substitution Γ Δ) (t : Term Γ A) :
    eraseTerm (t.substitute σ) = subst (map heads σ).substitution (eraseTerm t) ∧
    Typing R (eraseContext Δ) (subst (map heads σ).substitution (eraseTerm t))
      (eraseTypeAt Δ.length A) := by
  refine ⟨eraseTerm_substitute σ t, ?_⟩
  exact (eraseTypeAt_subst A (eraseSubstitution σ)) ▸
    (typed heads t).substitute (map heads σ).typed

private theorem lambda_origin {B : Ty} {f : Term Γ (.arr A B)}
    {t : Tower.Tm (Γ.length + 1)} (he : eraseTerm f = .lam t) :
    ∃ b : Term (A :: Γ) B, f = .lam b ∧ eraseTerm b = t := by
  cases f with
  | var => cases he
  | app => cases he
  | lam b => exact ⟨b, rfl, by simpa only [eraseTerm, Tm.lam.injEq] using he⟩

/-- Every step out of an embedded term in the root-free tower lifts to
a source step, even below binders. This recovers *a* typed reduct, not
arbitrary erased annotations on a separately submitted target. -/
theorem lift_step (t : Term Γ A) {u : Tower.Tm Γ.length}
    (step : StepCore Tower.rules.computation Tower.rules.headEq (eraseTerm t) u) :
    ∃ t', BetaStep t t' ∧ eraseTerm t' = u := by
  induction t with
  | var v =>
    rw [eraseTerm] at step
    cases step with
    | root h => exact False.elim h
  | lam b ih =>
    rw [eraseTerm] at step
    cases step with
    | root h => exact False.elim h
    | congLam h =>
      obtain ⟨b', hs, rfl⟩ := ih h
      exact ⟨_, .lam hs, rfl⟩
  | app f a ihf iha =>
    rw [eraseTerm] at step
    generalize he : eraseTerm f = g at step
    cases step with
    | root h => exact False.elim h
    | betaPi =>
      obtain ⟨b, rfl, rfl⟩ := lambda_origin he
      exact ⟨_, .beta b a, eraseTerm_instantiateNewest b a⟩
    | congAppFun h =>
      obtain ⟨f', hs, rfl⟩ := ihf (he.symm ▸ h)
      exact ⟨_, .appLeft hs, rfl⟩
    | congAppArg h =>
      obtain ⟨a', hs, rfl⟩ := iha h
      exact ⟨_, .appRight hs, by rw [eraseTerm, he]⟩

end Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.FormationEmbedding
