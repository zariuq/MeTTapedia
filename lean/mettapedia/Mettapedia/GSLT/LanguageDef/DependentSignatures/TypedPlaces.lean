module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.Operational
public import Mettapedia.GSLT.LanguageDef.RelativeBindingTelescope
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AlgebraicSchema

/-! # Authored placement of dependent operational rewrites

An evaluation place carries the typing judgment of a term with exactly
one occurrence of its hole. Its result family may depend on the hole;
the type of that family after replacement must convert to its original
display. Local binders between the hole and the ambient context are
retained by the relative telescope. A presentation specifies its allowed
places independently of its operational rewrite declarations.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.DependentSignatures

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open FormationSensitive
open RelativeBindingTelescope (Locals)

variable {H : Type} {n m : Nat} {R : Rules H} {Γ : Ctx H n}

/-- The body has one distinguished free occurrence, at index zero.
The result family can mention that argument any number of times. -/
structure TypedPlace (R : Rules H) (Γ : Ctx H n) where
  scope : Nat
  locals : Locals H n scope
  domain : Tm H scope
  body : Tm H (scope+1)
  family : Tm H (scope+1)
  single : AlgebraicSchema.variableMultiplicity 0 body = 1
  judgment : Judgment R (.snoc (locals.context Γ) domain) body family

namespace TypedPlace

def filled (p : TypedPlace R Γ) (x : Tm H p.scope) := p.locals.closeBody (inst0 x p.body)
def display (p : TypedPlace R Γ) (x : Tm H p.scope) := p.locals.closeSort (inst0 x p.family)

/-- Conversion is required of the instantiated result family only. -/
def Stable (p : TypedPlace R Γ) (old new : Tm H p.scope) : Prop :=
  Conv R.headEq (inst0 new p.family) (inst0 old p.family) R.computation

theorem stable_of_conversion (p : TypedPlace R Γ) {old new : Tm H p.scope}
    (same : Conv R.headEq old new R.computation) : p.Stable old new :=
  Conv.inst0Argument (.symm _ _ same) p.family

theorem stable_of_constant (p : TypedPlace R Γ) {B : Tm H p.scope}
    (fixed : p.family = rename wk B) (old new : Tm H p.scope) : p.Stable old new := by
  rw [Stable,fixed,inst0_rename_wk,inst0_rename_wk]
  exact .refl _

private theorem ambient {k : Nat} (t : Locals H n k) (formed : ContextFormation R (t.context Γ)) :
    ContextFormation R Γ := by
  induction t with
  | empty => exact formed
  | snoc t A ih => cases formed with | snoc earlier _ _ => exact ih earlier

/-- Preservation for a root at this place. The replacement is first
typed at its own result family and then at the preserved family. Closing
the local binders retains the original dependent product display. -/
theorem preserves (p : TypedPlace R Γ) {l r : Tm H p.scope}
    (left : Judgment R (p.locals.context Γ) l p.domain)
    (right : Judgment R (p.locals.context Γ) r p.domain) (stable : p.Stable l r)
    (formed : p.locals.Formed R Γ (inst0 l p.family)) :
    Judgment R Γ (p.filled l) (p.display l) ∧ Judgment R Γ (p.filled r) (p.display l) := by
  obtain ⟨u,familySort,isUniverse⟩ := formed.result
  have originally := p.judgment.typing.instantiate left.typing
  have replaced := p.judgment.typing.instantiate right.typing
  have restored := Typing.conv replaced familySort isUniverse stable
  exact ⟨⟨ambient p.locals left.context,p.locals.closeBody_typed formed originally⟩,
    ⟨ambient p.locals left.context,p.locals.closeBody_typed formed restored⟩⟩

/-- Filling commutes with ambient substitution. Free indices cross every
enclosing local binder and the hole binder before substitution in the body. -/
theorem fill_reindex (p : TypedPlace R Γ) (σ : Sub H n m) (x : Tm H p.scope) :
    subst σ (p.filled x) = (p.locals.reindex σ).closeBody
      (inst0 (subst (p.locals.liftAmbient σ) x) (subst (liftSub (p.locals.liftAmbient σ)) p.body)) := by
  rw [filled,← p.locals.subst_closeBody,subst_inst0]

theorem display_reindex (p : TypedPlace R Γ) (σ : Sub H n m) (x : Tm H p.scope) :
    subst σ (p.display x) = (p.locals.reindex σ).closeSort
      (inst0 (subst (p.locals.liftAmbient σ) x) (subst (liftSub (p.locals.liftAmbient σ)) p.family)) := by
  rw [display,← p.locals.subst_closeSort,subst_inst0]

theorem stable_reindex (p : TypedPlace R Γ) (σ : Sub H n m) {l r : Tm H p.scope} (stable : p.Stable l r) :
    let τ := p.locals.liftAmbient σ
    let family := subst (liftSub τ) p.family
    Conv R.headEq (inst0 (subst τ r) family) (inst0 (subst τ l) family) R.computation := by
  dsimp only
  simpa only [subst_inst0] using stable.substitute (p.locals.liftAmbient σ)

section Reindex
open AlgebraicSchema (variableMultiplicity variableMultiplicity_rename_of_avoids)

private theorem lifted_comparison {i : Fin n} {j : Fin m} {ρ : Ren n m}
    (tracks : ∀ v, ρ v = j ↔ v = i) : ∀ v, liftRen ρ v = j.succ ↔ v = i.succ := by
  apply Fin.cases
  · simp [liftRen,Ne.symm i.succ_ne_zero,Ne.symm j.succ_ne_zero]
  · intro v
    simpa [liftRen] using tracks v

private theorem count_rename (t : Tm H n) (ρ : Ren n m) (i : Fin n) (j : Fin m)
    (tracks : ∀ v, ρ v = j ↔ v = i) :
    variableMultiplicity j (rename ρ t) = variableMultiplicity i t := by
  induction t generalizing m with
  | var v => simp [rename,variableMultiplicity,tracks]
  | const _ | head _ => rfl
  | pi _ _ ha hb | sigma _ _ ha hb =>
    exact congrArg₂ Nat.add (ha ρ i j tracks) (hb (liftRen ρ) i.succ j.succ (lifted_comparison tracks))
  | lam _ h => exact h (liftRen ρ) i.succ j.succ (lifted_comparison tracks)
  | id _ _ _ ha hb hc =>
    exact congrArg₂ Nat.add (congrArg₂ Nat.add (ha ρ i j tracks) (hb ρ i j tracks)) (hc ρ i j tracks)
  | app _ _ ha hb | pair _ _ ha hb => exact congrArg₂ Nat.add (ha ρ i j tracks) (hb ρ i j tracks)
  | fst _ h | snd _ h | refl _ h => exact h ρ i j tracks

private theorem lifted_count {i : Fin n} {j : Fin m} {σ : Sub H n m}
    (tracks : ∀ v, variableMultiplicity j (σ v) = if v = i then 1 else 0) :
    ∀ v, variableMultiplicity j.succ (liftSub σ v) = if v = i.succ then 1 else 0 := by
  apply Fin.cases
  · simp [variableMultiplicity,Ne.symm i.succ_ne_zero,Ne.symm j.succ_ne_zero]
  · intro v
    rw [liftSub_succ,count_rename (σ v) wk j j.succ (fun _ => Fin.succ_inj)]
    simpa using tracks v

private theorem count_subst (t : Tm H n) (σ : Sub H n m) (i : Fin n) (j : Fin m)
    (tracks : ∀ v, variableMultiplicity j (σ v) = if v = i then 1 else 0) :
    variableMultiplicity j (subst σ t) = variableMultiplicity i t := by
  induction t generalizing m with
  | var v => exact tracks v
  | const _ | head _ => rfl
  | pi _ _ ha hb | sigma _ _ ha hb =>
    exact congrArg₂ Nat.add (ha σ i j tracks) (hb (liftSub σ) i.succ j.succ (lifted_count tracks))
  | lam _ h => exact h (liftSub σ) i.succ j.succ (lifted_count tracks)
  | id _ _ _ ha hb hc =>
    exact congrArg₂ Nat.add (congrArg₂ Nat.add (ha σ i j tracks) (hb σ i j tracks)) (hc σ i j tracks)
  | app _ _ ha hb | pair _ _ ha hb => exact congrArg₂ Nat.add (ha σ i j tracks) (hb σ i j tracks)
  | fst _ h | snd _ h | refl _ h => exact h σ i j tracks

theorem hole_count_reindex (t : Tm H (n+1)) (σ : Sub H n m) :
    variableMultiplicity 0 (subst (liftSub σ) t) = variableMultiplicity 0 t := by
  apply count_subst
  apply Fin.cases
  · simp [variableMultiplicity]
  · intro i
    simpa only [liftSub_succ,Fin.succ_ne_zero,ite_false] using
      variableMultiplicity_rename_of_avoids (σ i) wk 0 (fun z => z.succ_ne_zero)

private theorem locals_morphism {k : Nat} (t : Locals H n k) {Δ : Ctx H m} {σ : Sub H n m}
    (typed : FormationSensitive.CtxMor R Γ Δ σ) :
    FormationSensitive.CtxMor R (t.context Γ) ((t.reindex σ).context Δ) (t.liftAmbient σ) := by
  induction t with
  | empty => exact typed
  | snoc t A ih => exact ih.lift A

private theorem locals_formed {k : Nat} (t : Locals H n k) {Δ : Ctx H m} {σ : Sub H n m}
    (typed : FormationSensitive.CtxMor R Γ Δ σ) (dst : ContextFormation R Δ) (src : ContextFormation R (t.context Γ)) :
    ContextFormation R ((t.reindex σ).context Δ) := by
  induction t with
  | empty => exact dst
  | snoc t A ih =>
    cases src with
    | snoc prior dom u => exact .snoc (ih prior) (dom.substitute (locals_morphism t typed)) u

/-- An ambient typed substitution transports the place itself, preserving
its single occurrence even when other variables are replaced by large
terms. The context morphism lifts through the entire local telescope. -/
def reindex (p : TypedPlace R Γ) {Δ : Ctx H m} (σ : Sub H n m)
    (dst : ContextFormation R Δ) (morphism : FormationSensitive.CtxMor R Γ Δ σ) : TypedPlace R Δ where
  scope := p.locals.newLength m
  locals := p.locals.reindex σ
  domain := subst (p.locals.liftAmbient σ) p.domain
  body := subst (liftSub (p.locals.liftAmbient σ)) p.body
  family := subst (liftSub (p.locals.liftAmbient σ)) p.family
  single := (hole_count_reindex p.body _).trans p.single
  judgment := by
    cases p.judgment.context with
    | snoc prior domainForm universeHead =>
      exact ⟨.snoc (locals_formed p.locals morphism dst prior)
          (domainForm.substitute (locals_morphism p.locals morphism)) universeHead,
        p.judgment.typing.substitute ((locals_morphism p.locals morphism).lift p.domain)⟩

theorem reindexed_filling (p : TypedPlace R Γ) {Δ : Ctx H m} (σ : Sub H n m)
    (dst : ContextFormation R Δ) (morphism : FormationSensitive.CtxMor R Γ Δ σ) (x : Tm H p.scope) :
    (p.reindex σ dst morphism).filled (subst (p.locals.liftAmbient σ) x) = subst σ (p.filled x) ∧
    (p.reindex σ dst morphism).display (subst (p.locals.liftAmbient σ) x) = subst σ (p.display x) :=
  ⟨(fill_reindex p σ x).symm,(display_reindex p σ x).symm⟩

end Reindex

end TypedPlace

/-- A policy grants specific typed evaluation positions. A root may already
use the presentation's equations. Enclosing a step is permitted only with the
result-family conversion and formation evidence at that actual occurrence. -/
inductive Placed (R : Rules H) (equations rewrites : Set (Schema H))
    (allowed : (k : Nat) → (Δ : Ctx H k) → TypedPlace R Δ → Prop) :
    {k : Nat} → Ctx H k → Tm H k → Tm H k → Tm H k → Prop
  | root {k : Nat} {Δ : Ctx H k} {A x y : Tm H k} (formed : Formed R Δ A)
      (step : (modulo R equations rewrites Δ A).Step x y) : Placed R equations rewrites allowed Δ A x y
  | atPlace {k : Nat} {Δ : Ctx H k} (p : TypedPlace R Δ) {l r : Tm H p.scope} (chosen : allowed k Δ p)
      (inside : Placed R equations rewrites allowed (p.locals.context Δ) p.domain l r)
      (stable : p.Stable l r) (formed : p.locals.Formed R Δ (inst0 l p.family)) :
      Placed R equations rewrites allowed Δ (p.display l) (p.filled l) (p.filled r)

namespace Placed
variable {E P : Set (Schema H)} {allow : (k : Nat) → (Δ : Ctx H k) → TypedPlace R Δ → Prop}

theorem preserves (eqs : ∀ s ∈ E, s.Qualified R) (rules : ∀ s ∈ P, s.Qualified R)
    {A x y : Tm H n} (step : Placed R E P allow Γ A x y) :
    Judgment R Γ x A ∧ Judgment R Γ y A := by
  induction step with
  | root formed step => exact step_preserves R E P _ _ eqs rules formed step
  | atPlace p chosen inside stable formed ih => exact p.preserves ih.1 ih.2 stable formed

/-- Declaring no places recovers exactly the root semantics at each formed
sort, independently of whether a term contains subexpressions. -/
theorem roots_only (E P : Set (Schema H)) {A x y : Tm H n} (formed : Formed R Γ A) :
    Placed R E P (fun _ _ _ => False) Γ A x y ↔ (modulo R E P Γ A).Step x y := by
  constructor
  · intro h
    cases h with
    | root _ step => exact step
    | atPlace _ denied _ _ _ => exact denied.elim
  · exact .root formed

end Placed
end Mettapedia.GSLT.LanguageDef.DependentSignatures
