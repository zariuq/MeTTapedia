import Mettapedia.Logic.HOL.Semantics.KripkeHenkinCanonical.Recursive

/-!
# Parameter-support tower for canonical truth bridges

Preorder-parametric support predicates and structural induction lemmas for the
open, level-open, body-closed, and parameter-extended canonical truth bridges.

## Literature context

Stratified parameter-support invariants track which witness parameters may enter
at each Kripke world in Beth–Kripke–Fitting completeness constructions
(Kripke 1965, *Semantical Analysis of Intuitionistic Logic I*;
Fitting 1969, *Intuitionistic Logic, Model Theory and Forcing*;
Troelstra & van Dalen 1988, *Constructivism in Mathematics*, Vol. I, Ch. 2.5).
Parameterizing `RelOpenTruthSupport` and `RelOpenSupportedAbove` over an
accessibility relation `R` unifies the `Le` and `LevelLe` monotonicity,
contravariant restriction, and structural truth-bridge induction theorems.
-/

namespace Mettapedia.Logic.HOL

universe u v w

variable {Base : Type u} {Const : Ty Base → Type v}

open Mettapedia.Logic.HOL.WithParams

namespace KripkeHenkin

namespace SupportedCanonicalFrame

open ClosedTheorySet

private abbrev World (Const : Ty Base → Type v) :=
  ClosedTheorySet.SupportedPresentedIntuitionisticWorld Const

private abbrev singleEnv {σ : Ty Base} (t : ClosedTerm (WithParams Const) σ) :
    ClosedEnv (Base := Base) (Const := WithParams Const) [σ] :=
  ClosedEnv.extend (Base := Base) (Const := WithParams Const)
    (ClosedEnv.empty (Base := Base) (Const := WithParams Const)) t

/-! ## Preorder-parametric support predicates -/

/-- Preorder-parametric support obligations for the open truth bridge induction.
Atomic, boolean negative, implication, and universal cases need no local support
data; local disjunction and existential clauses require support after every
environmental closing at every `R`-successor world. -/
def RelOpenTruthSupport (R : World Const → World Const → Prop) (W : World Const) :
    {Γ : Ctx Base} → Formula (WithParams Const) Γ → Prop
  | _, .var _ => True
  | _, .const _ => True
  | _, .app _ _ => True
  | _, .top => True
  | _, .bot => True
  | _, .and φ ψ => RelOpenTruthSupport R W φ ∧ RelOpenTruthSupport R W ψ
  | _, .or φ ψ =>
      RelOpenTruthSupport R W φ ∧ RelOpenTruthSupport R W ψ ∧
        ∀ V : World Const, R W V →
          ∀ ρ : ClosedEnv (Base := Base) (Const := WithParams Const) _,
            SupportedAt V (subst ρ (.or φ ψ))
  | _, .imp φ ψ => RelOpenTruthSupport R W φ ∧ RelOpenTruthSupport R W ψ
  | _, .not φ => RelOpenTruthSupport R W φ
  | _, .eq _ _ => True
  | _, .all φ => RelOpenTruthSupport R W φ
  | _, .ex φ =>
      RelOpenTruthSupport R W φ ∧
        ∀ V : World Const, R W V →
          ∀ ρ : ClosedEnv (Base := Base) (Const := WithParams Const) _,
            SupportedAt V (subst ρ (.ex φ))
termination_by _Γ φ => sizeOf φ

/-- Preorder-parametric open support above a world. -/
def RelOpenSupportedAbove (R : World Const → World Const → Prop) (W : World Const)
    {Γ : Ctx Base} (φ : Formula (WithParams Const) Γ) : Prop :=
  ∀ V : World Const, R W V →
    ∀ ρ : ClosedEnv (Base := Base) (Const := WithParams Const) Γ,
      SupportedAt V (subst ρ φ)

private theorem relOpenTruthSupport_imp {R R' : World Const → World Const → Prop}
    (hSub : ∀ {U V}, R' U V → R U V) {W : World Const} :
    {Γ : Ctx Base} → (φ : Formula (WithParams Const) Γ) →
      RelOpenTruthSupport R W φ → RelOpenTruthSupport R' W φ
  | _, .var _, _ | _, .const _, _ | _, .app _ _, _ | _, .top, _ | _, .bot, _ | _, .eq _ _, _ => by
      simp [RelOpenTruthSupport]
  | _, .and φ ψ, h | _, .imp φ ψ, h => by
      rw [RelOpenTruthSupport] at h ⊢
      exact ⟨relOpenTruthSupport_imp hSub φ h.1, relOpenTruthSupport_imp hSub ψ h.2⟩
  | _, .not φ, h | _, .all φ, h => by
      rw [RelOpenTruthSupport] at h ⊢
      exact relOpenTruthSupport_imp hSub φ h
  | _, .or φ ψ, h => by
      rw [RelOpenTruthSupport] at h ⊢
      exact ⟨relOpenTruthSupport_imp hSub φ h.1, relOpenTruthSupport_imp hSub ψ h.2.1,
        fun V hWV ρ => h.2.2 V (hSub hWV) ρ⟩
  | _, .ex φ, h => by
      rw [RelOpenTruthSupport] at h ⊢
      exact ⟨relOpenTruthSupport_imp hSub φ h.1, fun V hWV ρ => h.2 V (hSub hWV) ρ⟩
termination_by _Γ φ _ => sizeOf φ

private theorem relOpenTruthSupport_mono (R : World Const → World Const → Prop)
    (hRTrans : ∀ {U V Z}, R U V → R V Z → R U Z) {W V : World Const} (hWV : R W V) :
    {Γ : Ctx Base} → (φ : Formula (WithParams Const) Γ) →
      RelOpenTruthSupport R W φ → RelOpenTruthSupport R V φ
  | _, .var _, _ | _, .const _, _ | _, .app _ _, _ | _, .top, _ | _, .bot, _ | _, .eq _ _, _ => by
      simp [RelOpenTruthSupport]
  | _, .and φ ψ, h | _, .imp φ ψ, h => by
      rw [RelOpenTruthSupport] at h ⊢
      exact ⟨relOpenTruthSupport_mono R hRTrans hWV φ h.1,
        relOpenTruthSupport_mono R hRTrans hWV ψ h.2⟩
  | _, .not φ, h | _, .all φ, h => by
      rw [RelOpenTruthSupport] at h ⊢
      exact relOpenTruthSupport_mono R hRTrans hWV φ h
  | _, .or φ ψ, h => by
      rw [RelOpenTruthSupport] at h ⊢
      exact ⟨relOpenTruthSupport_mono R hRTrans hWV φ h.1,
        relOpenTruthSupport_mono R hRTrans hWV ψ h.2.1,
        fun U hVU ρ => h.2.2 U (hRTrans hWV hVU) ρ⟩
  | _, .ex φ, h => by
      rw [RelOpenTruthSupport] at h ⊢
      exact ⟨relOpenTruthSupport_mono R hRTrans hWV φ h.1,
        fun U hVU ρ => h.2 U (hRTrans hWV hVU) ρ⟩
termination_by _Γ φ _ => sizeOf φ

/-- Support obligations for the open truth bridge induction.  Atomic, boolean
negative, implication, and universal cases need no local support data; the
local disjunction and existential clauses require support after every
environmental closing at every successor world. -/
abbrev OpenTruthSupport (W : World Const) {Γ : Ctx Base}
    (φ : Formula (WithParams Const) Γ) : Prop :=
  RelOpenTruthSupport (Le (Base := Base) (Const := Const)) W φ

/-- Level-aware support obligations for the level-recursive open truth bridge.
This is the raw-world version of `OpenTruthSupport`: local disjunction and
existential support is required only along the level-aware preorder. -/
abbrev LevelOpenTruthSupport (W : World Const) {Γ : Ctx Base}
    (φ : Formula (WithParams Const) Γ) : Prop :=
  RelOpenTruthSupport (LevelLe (Base := Base) (Const := Const)) W φ

/-- Ordinary support obligations imply the level-aware ones by forgetting the
level component of accessibility. -/
theorem levelOpenTruthSupport_of_openTruthSupport {W : World Const} {Γ : Ctx Base}
    (φ : Formula (WithParams Const) Γ) (h : OpenTruthSupport W φ) :
    LevelOpenTruthSupport W φ :=
  relOpenTruthSupport_imp (R := Le) (R' := LevelLe) (fun h => h.2) φ h

/-- `LevelOpenTruthSupport` is monotone along level-aware successor worlds. -/
theorem levelOpenTruthSupport_mono {W V : World Const} (hWV : LevelLe W V) {Γ : Ctx Base}
    (φ : Formula (WithParams Const) Γ) (h : LevelOpenTruthSupport W φ) :
    LevelOpenTruthSupport V φ :=
  relOpenTruthSupport_mono (LevelLe (Base := Base) (Const := Const)) levelLe_trans hWV φ h

/-- A formula is supported above a world when every ordinary carrier-extension
successor supports every closed instance of it.  This is stronger than a
single `SupportedAt W (subst ρ φ)` fact, and matches the `Le` successors used
by implication and universal forcing. -/
abbrev OpenSupportedAbove (W : World Const) {Γ : Ctx Base}
    (φ : Formula (WithParams Const) Γ) : Prop :=
  RelOpenSupportedAbove (Le (Base := Base) (Const := Const)) W φ

/-- Level-aware support above a world.  This is the support invariant supplied
by the raw level construction; turning it into `OpenSupportedAbove` for the
ordinary carrier preorder requires an additional theorem that ordinary
successors preserve or increase levels. -/
abbrev LevelOpenSupportedAbove (W : World Const) {Γ : Ctx Base}
    (φ : Formula (WithParams Const) Γ) : Prop :=
  RelOpenSupportedAbove (LevelLe (Base := Base) (Const := Const)) W φ

/-- A formula is open-supported at a world when every closed environment
instance is inside that world's current parameter budget. -/
def OpenSupportedAt (W : World Const) {Γ : Ctx Base}
    (φ : Formula (WithParams Const) Γ) : Prop :=
  ∀ ρ : ClosedEnv (Base := Base) (Const := WithParams Const) Γ,
    SupportedAt W (subst ρ φ)

/-- Parameter-budget support for an open term before closing it by an
environment. -/
def TermSupportedAt (W : World Const) {Γ : Ctx Base} {τ : Ty Base}
    (t : Term (WithParams Const) Γ τ) : Prop :=
  maxParam t ≤ W.level

/-- Renaming variables does not change the parameter constants occurring in a
term. -/
theorem maxParam_rename {Γ Δ : Ctx Base} {τ : Ty Base} (ρ : Rename Base Γ Δ)
    (t : Term (WithParams Const) Γ τ) :
    maxParam (rename (Base := Base) (Const := WithParams Const) ρ t) = maxParam t := by
  induction t generalizing Δ with
  | var _ | const _ | top | bot => rfl
  | app _ _ h1 h2 | and _ _ h1 h2 | or _ _ h1 h2 | imp _ _ h1 h2 | eq _ _ h1 h2 =>
      simp [rename, maxParam, h1 (ρ := ρ), h2 (ρ := ρ)]
  | not _ ih => simp [rename, maxParam, ih (ρ := ρ)]
  | lam _ ih | all _ ih | ex _ ih =>
      simp [rename, maxParam, ih (ρ := Rename.lift (Base := Base) ρ)]

theorem maxParam_weaken {Γ : Ctx Base} {σ τ : Ty Base} (t : Term (WithParams Const) Γ τ) :
    maxParam (weaken (Base := Base) (Const := WithParams Const) (σ := σ) t) = maxParam t := by
  simpa [weaken] using
    maxParam_rename (Base := Base) (Const := Const)
      (Rename.weaken (Base := Base) (Γ := Γ) (σ := σ)) t

/-- A closed environment is supported at a world when every term it assigns to
a variable stays inside that world's current parameter budget. -/
def EnvSupportedAt (W : World Const) {Γ : Ctx Base}
    (ρ : ClosedEnv (Base := Base) (Const := WithParams Const) Γ) : Prop :=
  ∀ {τ : Ty Base} (v : Var Γ τ), TermSupportedAt W (ρ v)

/-- A substitution is supported at a world when every image term stays inside
that world's current parameter budget.  Unlike `EnvSupportedAt`, this allows
nonempty codomains and is therefore the form needed under binders. -/
def SubstSupportedAt (W : World Const) {Γ Δ : Ctx Base}
    (σs : Subst (WithParams Const) Γ Δ) : Prop :=
  ∀ {τ : Ty Base} (v : Var Γ τ), TermSupportedAt W (σs v)

theorem substSupportedAt_of_envSupportedAt {W : World Const} {Γ : Ctx Base}
    {ρ : ClosedEnv (Base := Base) (Const := WithParams Const) Γ}
    (hρ : EnvSupportedAt W ρ) : SubstSupportedAt W ρ :=
  hρ

theorem envSupportedAt_empty {W : World Const} :
    EnvSupportedAt W (ClosedEnv.empty (Base := Base) (Const := WithParams Const)) :=
  fun v => nomatch v

theorem envSupportedAt_extend {W : World Const} {Γ : Ctx Base} {σ : Ty Base}
    {ρ : ClosedEnv (Base := Base) (Const := WithParams Const) Γ}
    {t : ClosedTerm (WithParams Const) σ}
    (hρ : EnvSupportedAt W ρ) (ht : TermSupportedAt W t) :
    EnvSupportedAt W (ClosedEnv.extend (Base := Base) (Const := WithParams Const) ρ t) := by
  intro τ v
  cases v with
  | vz => simpa [ClosedEnv.extend] using ht
  | vs v => simpa [ClosedEnv.extend] using hρ v

theorem substSupportedAt_lift {W : World Const} {Γ Δ : Ctx Base} {σ : Ty Base}
    {σs : Subst (WithParams Const) Γ Δ} (hσs : SubstSupportedAt W σs) :
    SubstSupportedAt W (Subst.lift (Base := Base) (Const := WithParams Const) (σ := σ) σs) := by
  intro τ v
  cases v with
  | vz => simp [Subst.lift, TermSupportedAt, maxParam]
  | vs v => simpa [Subst.lift, TermSupportedAt, maxParam_rename] using hσs v

/-- Substitution by supported image terms preserves the world's parameter
budget.  This is the binder-aware support theorem used by quantifier and
abstraction cases. -/
theorem termSupportedAt_subst {W : World Const} {Γ Δ : Ctx Base} {τ : Ty Base}
    {σs : Subst (WithParams Const) Γ Δ} (hσs : SubstSupportedAt W σs)
    (t : Term (WithParams Const) Γ τ) (ht : TermSupportedAt W t) :
    TermSupportedAt W (subst σs t) := by
  induction t generalizing Δ with
  | var v => simpa [TermSupportedAt, subst] using hσs v
  | const _ => simpa [TermSupportedAt, subst, maxParam] using ht
  | top | bot => simp [TermSupportedAt, subst, maxParam]
  | app _ _ h1 h2 | and _ _ h1 h2 | or _ _ h1 h2 | imp _ _ h1 h2 | eq _ _ h1 h2 =>
      have hB := Nat.max_le.mp (by simpa [TermSupportedAt, maxParam] using ht)
      simpa [TermSupportedAt, subst, maxParam] using Nat.max_le.mpr ⟨h1 hσs hB.1, h2 hσs hB.2⟩
  | not _ ih =>
      simpa [TermSupportedAt, subst, maxParam] using
        ih hσs (by simpa [TermSupportedAt, maxParam] using ht)
  | lam _ ih | all _ ih | ex _ ih =>
      simpa [TermSupportedAt, subst, maxParam] using
        ih (substSupportedAt_lift hσs) (by simpa [TermSupportedAt, maxParam] using ht)

/-- Bounded open support: every closing environment whose assigned terms are
supported at the world closes the term to a supported closed term. -/
def BoundedTermSupportedAt (W : World Const) {Γ : Ctx Base} {τ : Ty Base}
    (t : Term (WithParams Const) Γ τ) : Prop :=
  ∀ ρ : ClosedEnv (Base := Base) (Const := WithParams Const) Γ,
    EnvSupportedAt W ρ → TermSupportedAt W (subst ρ t)

/-- Bounded open support specialized to proposition-valued terms. -/
abbrev BoundedOpenSupportedAt (W : World Const) {Γ : Ctx Base}
    (φ : Formula (WithParams Const) Γ) : Prop :=
  BoundedTermSupportedAt W φ

theorem boundedTermSupportedAt_of_termSupportedAt {W : World Const} {Γ : Ctx Base} {τ : Ty Base}
    {t : Term (WithParams Const) Γ τ} (ht : TermSupportedAt W t) :
    BoundedTermSupportedAt W t :=
  fun _ hρ => termSupportedAt_subst (substSupportedAt_of_envSupportedAt hρ) t ht

theorem termSupportedAt_subst_of_bounded {W : World Const} {Γ : Ctx Base} {τ : Ty Base}
    {t : Term (WithParams Const) Γ τ} (ht : BoundedTermSupportedAt W t)
    {ρ : ClosedEnv (Base := Base) (Const := WithParams Const) Γ}
    (hρ : EnvSupportedAt W ρ) : TermSupportedAt W (subst ρ t) :=
  ht ρ hρ

theorem supportedAt_of_boundedOpenSupportedAt {W : World Const} {Γ : Ctx Base}
    {φ : Formula (WithParams Const) Γ} (hφ : BoundedOpenSupportedAt W φ)
    {ρ : ClosedEnv (Base := Base) (Const := WithParams Const) Γ}
    (hρ : EnvSupportedAt W ρ) : SupportedAt W (subst ρ φ) :=
  hφ ρ hρ

theorem supportedAt_instantiate_of_bounded_body {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} (hφ : BoundedOpenSupportedAt W φ)
    {t : ClosedTerm (WithParams Const) σ} (ht : TermSupportedAt W t) :
    SupportedAt W (instantiate (Base := Base) t φ) := by
  simpa [ClosedEnv.subst_extend_empty] using
    supportedAt_of_boundedOpenSupportedAt hφ (envSupportedAt_extend envSupportedAt_empty ht)

theorem termSupportedAt_mono {W V : World Const} {Γ : Ctx Base} {τ : Ty Base}
    {t : Term (WithParams Const) Γ τ} (hWV : LevelLe W V) (ht : TermSupportedAt W t) :
    TermSupportedAt V t :=
  Nat.le_trans ht hWV.1

theorem envSupportedAt_mono {W V : World Const} {Γ : Ctx Base}
    {ρ : ClosedEnv (Base := Base) (Const := WithParams Const) Γ}
    (hWV : LevelLe W V) (hρ : EnvSupportedAt W ρ) : EnvSupportedAt V ρ :=
  fun v => termSupportedAt_mono hWV (hρ v)

theorem termSupportedAt_subst_of_bounded_mono {W V : World Const} {Γ : Ctx Base} {τ : Ty Base}
    {t : Term (WithParams Const) Γ τ} (hWV : LevelLe W V) (ht : BoundedTermSupportedAt W t)
    {ρ : ClosedEnv (Base := Base) (Const := WithParams Const) Γ}
    (hρ : EnvSupportedAt W ρ) : TermSupportedAt V (subst ρ t) :=
  termSupportedAt_mono hWV (ht ρ hρ)

theorem supportedAt_of_boundedOpenSupportedAt_mono {W V : World Const} {Γ : Ctx Base}
    {φ : Formula (WithParams Const) Γ} (hWV : LevelLe W V) (hφ : BoundedOpenSupportedAt W φ)
    {ρ : ClosedEnv (Base := Base) (Const := WithParams Const) Γ}
    (hρ : EnvSupportedAt W ρ) : SupportedAt V (subst ρ φ) :=
  termSupportedAt_subst_of_bounded_mono hWV hφ hρ

theorem supportedAt_instantiate_of_bounded_body_mono {W V : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} (hWV : LevelLe W V) (hφ : BoundedOpenSupportedAt W φ)
    {t : ClosedTerm (WithParams Const) σ} (ht : TermSupportedAt W t) :
    SupportedAt V (instantiate (Base := Base) t φ) :=
  supportedAt_mono hWV (supportedAt_instantiate_of_bounded_body hφ ht)

theorem supportedAt_instantiate_of_termSupportedAt_body_mono {W V : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} (hWV : LevelLe W V) (hφ : TermSupportedAt W φ)
    {t : ClosedTerm (WithParams Const) σ} (ht : TermSupportedAt W t) :
    SupportedAt V (instantiate (Base := Base) t φ) :=
  supportedAt_instantiate_of_bounded_body_mono hWV (boundedTermSupportedAt_of_termSupportedAt hφ) ht

theorem supportedAt_instantiate_of_supported_all {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]}
    (hAll : SupportedAt W (.all φ : ClosedFormula (WithParams Const)))
    {t : ClosedTerm (WithParams Const) σ} (ht : TermSupportedAt W t) :
    SupportedAt W (instantiate (Base := Base) t φ) :=
  supportedAt_instantiate_of_termSupportedAt_body_mono (levelLe_refl W) (supported_all_body hAll) ht

theorem supportedAt_instantiate_of_supported_ex {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]}
    (hEx : SupportedAt W (.ex φ : ClosedFormula (WithParams Const)))
    {t : ClosedTerm (WithParams Const) σ} (ht : TermSupportedAt W t) :
    SupportedAt W (instantiate (Base := Base) t φ) :=
  supportedAt_instantiate_of_termSupportedAt_body_mono (levelLe_refl W) (supported_ex_body hEx) ht

theorem supportedAt_instantiate_of_supported_all_above {W V : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} (hWV : LevelLe W V)
    (hAll : SupportedAt W (.all φ : ClosedFormula (WithParams Const)))
    {t : ClosedTerm (WithParams Const) σ} (ht : TermSupportedAt V t) :
    SupportedAt V (instantiate (Base := Base) t φ) :=
  supportedAt_instantiate_of_supported_all (supportedAt_mono hWV hAll) ht

theorem supportedAt_instantiate_of_supported_ex_above {W V : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} (hWV : LevelLe W V)
    (hEx : SupportedAt W (.ex φ : ClosedFormula (WithParams Const)))
    {t : ClosedTerm (WithParams Const) σ} (ht : TermSupportedAt V t) :
    SupportedAt V (instantiate (Base := Base) t φ) :=
  supportedAt_instantiate_of_supported_ex (supportedAt_mono hWV hEx) ht

theorem boundedTermSupportedAt_var {W : World Const} {Γ : Ctx Base} {τ : Ty Base} (v : Var Γ τ) :
    BoundedTermSupportedAt W (.var v : Term (WithParams Const) Γ τ) :=
  fun _ hρ => by simpa [TermSupportedAt, subst] using hρ v

theorem boundedTermSupportedAt_const {W : World Const} {Γ : Ctx Base} {τ : Ty Base}
    (c : WithParams Const τ) (hc : TermSupportedAt W (.const c : Term (WithParams Const) Γ τ)) :
    BoundedTermSupportedAt W (.const c : Term (WithParams Const) Γ τ) :=
  fun _ _ => by simpa [TermSupportedAt, subst, maxParam] using hc

theorem boundedTermSupportedAt_app {W : World Const} {Γ : Ctx Base} {σ τ : Ty Base}
    {f : Term (WithParams Const) Γ (σ ⇒ τ)} {t : Term (WithParams Const) Γ σ}
    (hf : BoundedTermSupportedAt W f) (ht : BoundedTermSupportedAt W t) :
    BoundedTermSupportedAt W (.app f t) :=
  fun ρ hρ => by simpa [TermSupportedAt, subst, maxParam] using Nat.max_le.mpr ⟨hf ρ hρ, ht ρ hρ⟩

theorem boundedOpenSupportedAt_var {W : World Const} {Γ : Ctx Base} (v : Var Γ propTy) :
    BoundedOpenSupportedAt W (.var v : Formula (WithParams Const) Γ) :=
  boundedTermSupportedAt_var v

theorem boundedOpenSupportedAt_const {W : World Const} {Γ : Ctx Base}
    (c : WithParams Const propTy)
    (hc : TermSupportedAt W (.const c : Formula (WithParams Const) Γ)) :
    BoundedOpenSupportedAt W (.const c : Formula (WithParams Const) Γ) :=
  boundedTermSupportedAt_const c hc

theorem boundedOpenSupportedAt_atom_app {W : World Const} {Γ : Ctx Base} {σ : Ty Base}
    {f : Term (WithParams Const) Γ (σ ⇒ propTy)} {t : Term (WithParams Const) Γ σ}
    (hf : BoundedTermSupportedAt W f) (ht : BoundedTermSupportedAt W t) :
    BoundedOpenSupportedAt W (.app f t) :=
  boundedTermSupportedAt_app hf ht

theorem boundedOpenSupportedAt_top {W : World Const} {Γ : Ctx Base} :
    BoundedOpenSupportedAt W (.top : Formula (WithParams Const) Γ) :=
  fun _ _ => by simp [TermSupportedAt, subst, maxParam]

theorem boundedOpenSupportedAt_bot {W : World Const} {Γ : Ctx Base} :
    BoundedOpenSupportedAt W (.bot : Formula (WithParams Const) Γ) :=
  fun _ _ => by simp [TermSupportedAt, subst, maxParam]

theorem boundedOpenSupportedAt_and {W : World Const} {Γ : Ctx Base}
    {φ ψ : Formula (WithParams Const) Γ}
    (hφ : BoundedOpenSupportedAt W φ) (hψ : BoundedOpenSupportedAt W ψ) :
    BoundedOpenSupportedAt W (.and φ ψ) :=
  fun ρ hρ => by simpa [TermSupportedAt, subst, maxParam] using Nat.max_le.mpr ⟨hφ ρ hρ, hψ ρ hρ⟩

theorem boundedOpenSupportedAt_or {W : World Const} {Γ : Ctx Base}
    {φ ψ : Formula (WithParams Const) Γ}
    (hφ : BoundedOpenSupportedAt W φ) (hψ : BoundedOpenSupportedAt W ψ) :
    BoundedOpenSupportedAt W (.or φ ψ) :=
  fun ρ hρ => by simpa [TermSupportedAt, subst, maxParam] using Nat.max_le.mpr ⟨hφ ρ hρ, hψ ρ hρ⟩

theorem boundedOpenSupportedAt_imp {W : World Const} {Γ : Ctx Base}
    {φ ψ : Formula (WithParams Const) Γ}
    (hφ : BoundedOpenSupportedAt W φ) (hψ : BoundedOpenSupportedAt W ψ) :
    BoundedOpenSupportedAt W (.imp φ ψ) :=
  fun ρ hρ => by simpa [TermSupportedAt, subst, maxParam] using Nat.max_le.mpr ⟨hφ ρ hρ, hψ ρ hρ⟩

theorem boundedOpenSupportedAt_not {W : World Const} {Γ : Ctx Base}
    {φ : Formula (WithParams Const) Γ} (hφ : BoundedOpenSupportedAt W φ) :
    BoundedOpenSupportedAt W (.not φ) :=
  fun ρ hρ => by simpa [TermSupportedAt, subst, maxParam] using hφ ρ hρ

theorem boundedOpenSupportedAt_eq {W : World Const} {Γ : Ctx Base} {τ : Ty Base}
    {s t : Term (WithParams Const) Γ τ}
    (hs : BoundedTermSupportedAt W s) (ht : BoundedTermSupportedAt W t) :
    BoundedOpenSupportedAt W (.eq s t : Formula (WithParams Const) Γ) :=
  fun ρ hρ => by simpa [TermSupportedAt, subst, maxParam] using Nat.max_le.mpr ⟨hs ρ hρ, ht ρ hρ⟩

theorem termSupportedAt_lam {W : World Const} {Γ : Ctx Base} {σ τ : Ty Base}
    {body : Term (WithParams Const) (σ :: Γ) τ} (hbody : TermSupportedAt W body) :
    TermSupportedAt W (.lam body) := by
  simpa [TermSupportedAt, maxParam] using hbody

theorem termSupportedAt_all {W : World Const} {Γ : Ctx Base} {σ : Ty Base}
    {φ : Formula (WithParams Const) (σ :: Γ)} (hφ : TermSupportedAt W φ) :
    TermSupportedAt W (.all φ : Formula (WithParams Const) Γ) := by
  simpa [TermSupportedAt, maxParam] using hφ

theorem termSupportedAt_ex {W : World Const} {Γ : Ctx Base} {σ : Ty Base}
    {φ : Formula (WithParams Const) (σ :: Γ)} (hφ : TermSupportedAt W φ) :
    TermSupportedAt W (.ex φ : Formula (WithParams Const) Γ) := by
  simpa [TermSupportedAt, maxParam] using hφ

theorem boundedTermSupportedAt_lam_of_termSupportedAt {W : World Const} {Γ : Ctx Base}
    {σ τ : Ty Base} {body : Term (WithParams Const) (σ :: Γ) τ} (hbody : TermSupportedAt W body) :
    BoundedTermSupportedAt W (.lam body) :=
  boundedTermSupportedAt_of_termSupportedAt (termSupportedAt_lam hbody)

theorem boundedOpenSupportedAt_all_of_termSupportedAt {W : World Const} {Γ : Ctx Base} {σ : Ty Base}
    {φ : Formula (WithParams Const) (σ :: Γ)} (hφ : TermSupportedAt W φ) :
    BoundedOpenSupportedAt W (.all φ : Formula (WithParams Const) Γ) :=
  boundedTermSupportedAt_of_termSupportedAt (termSupportedAt_all hφ)

theorem boundedOpenSupportedAt_ex_of_termSupportedAt {W : World Const} {Γ : Ctx Base} {σ : Ty Base}
    {φ : Formula (WithParams Const) (σ :: Γ)} (hφ : TermSupportedAt W φ) :
    BoundedOpenSupportedAt W (.ex φ : Formula (WithParams Const) Γ) :=
  boundedTermSupportedAt_of_termSupportedAt (termSupportedAt_ex hφ)

theorem openSupportedAbove_mono {W V : World Const} {Γ : Ctx Base}
    {φ : Formula (WithParams Const) Γ} (hWV : Le W V) (hφ : OpenSupportedAbove W φ) :
    OpenSupportedAbove V φ :=
  fun U hVU ρ => hφ U (le_trans hWV hVU) ρ

theorem levelOpenSupportedAbove_mono {W V : World Const} {Γ : Ctx Base}
    {φ : Formula (WithParams Const) Γ} (hWV : LevelLe W V) (hφ : LevelOpenSupportedAbove W φ) :
    LevelOpenSupportedAbove V φ :=
  fun U hVU ρ => hφ U (levelLe_trans hWV hVU) ρ

theorem openSupportedAt_mono {W V : World Const} {Γ : Ctx Base}
    {φ : Formula (WithParams Const) Γ} (hWV : LevelLe W V) (hφ : OpenSupportedAt W φ) :
    OpenSupportedAt V φ :=
  fun ρ => supportedAt_mono hWV (hφ ρ)

theorem levelOpenSupportedAbove_of_openSupportedAt {W : World Const} {Γ : Ctx Base}
    {φ : Formula (WithParams Const) Γ} (hφ : OpenSupportedAt W φ) :
    LevelOpenSupportedAbove W φ :=
  fun _ hWV ρ => openSupportedAt_mono hWV hφ ρ

theorem levelOpenSupportedAbove_of_openSupportedAbove {W : World Const} {Γ : Ctx Base}
    {φ : Formula (WithParams Const) Γ} (hφ : OpenSupportedAbove W φ) :
    LevelOpenSupportedAbove W φ :=
  fun V hWV ρ => hφ V hWV.2 ρ

theorem openSupportedAbove_of_levelOpenSupportedAbove {W : World Const} {Γ : Ctx Base}
    {φ : Formula (WithParams Const) Γ}
    (hLevel : ∀ V : World Const, Le W V → W.level ≤ V.level)
    (hφ : LevelOpenSupportedAbove W φ) : OpenSupportedAbove W φ :=
  fun V hWV ρ => hφ V ⟨hLevel V hWV, hWV⟩ ρ

theorem openSupportedAt_of_closed_supportedAt {W : World Const}
    {φ : ClosedFormula (WithParams Const)} (hφ : SupportedAt W φ) : OpenSupportedAt W φ :=
  fun _ => by simpa [ClosedEnv.subst_empty] using hφ

theorem levelOpenSupportedAbove_of_closed_supportedAt {W : World Const}
    {φ : ClosedFormula (WithParams Const)} (hφ : SupportedAt W φ) :
    LevelOpenSupportedAbove W φ :=
  levelOpenSupportedAbove_of_openSupportedAt (openSupportedAt_of_closed_supportedAt hφ)

theorem levelOpenTruthSupport_var {W : World Const} {Γ : Ctx Base} (v : Var Γ propTy) :
    LevelOpenTruthSupport W (.var v : Formula (WithParams Const) Γ) := by
  simp [RelOpenTruthSupport]

theorem levelOpenTruthSupport_const {W : World Const} {Γ : Ctx Base}
    (c : WithParams Const propTy) :
    LevelOpenTruthSupport W (.const c : Formula (WithParams Const) Γ) := by
  simp [RelOpenTruthSupport]

theorem levelOpenTruthSupport_atom_app {W : World Const} {Γ : Ctx Base} {σ : Ty Base}
    (f : Term (WithParams Const) Γ (σ ⇒ propTy)) (t : Term (WithParams Const) Γ σ) :
    LevelOpenTruthSupport W (.app f t) := by
  simp [RelOpenTruthSupport]

theorem levelOpenTruthSupport_top {W : World Const} {Γ : Ctx Base} :
    LevelOpenTruthSupport W (.top : Formula (WithParams Const) Γ) := by
  simp [RelOpenTruthSupport]

theorem levelOpenTruthSupport_bot {W : World Const} {Γ : Ctx Base} :
    LevelOpenTruthSupport W (.bot : Formula (WithParams Const) Γ) := by
  simp [RelOpenTruthSupport]

theorem levelOpenTruthSupport_and {W : World Const} {Γ : Ctx Base}
    {φ ψ : Formula (WithParams Const) Γ}
    (hφ : LevelOpenTruthSupport W φ) (hψ : LevelOpenTruthSupport W ψ) :
    LevelOpenTruthSupport W (.and φ ψ) := by
  rw [LevelOpenTruthSupport, RelOpenTruthSupport]; exact ⟨hφ, hψ⟩

theorem levelOpenTruthSupport_or_of_levelOpenSupportedAbove {W : World Const} {Γ : Ctx Base}
    {φ ψ : Formula (WithParams Const) Γ}
    (hφ : LevelOpenTruthSupport W φ) (hψ : LevelOpenTruthSupport W ψ)
    (hOr : LevelOpenSupportedAbove W (.or φ ψ)) :
    LevelOpenTruthSupport W (.or φ ψ) := by
  rw [LevelOpenTruthSupport, RelOpenTruthSupport]; exact ⟨hφ, hψ, hOr⟩

theorem levelOpenTruthSupport_ex_of_levelOpenSupportedAbove {W : World Const} {Γ : Ctx Base}
    {σ : Ty Base} {φ : Formula (WithParams Const) (σ :: Γ)}
    (hφ : LevelOpenTruthSupport W φ)
    (hEx : LevelOpenSupportedAbove W (.ex φ : Formula (WithParams Const) Γ)) :
    LevelOpenTruthSupport W (.ex φ : Formula (WithParams Const) Γ) := by
  rw [LevelOpenTruthSupport, RelOpenTruthSupport]; exact ⟨hφ, hEx⟩

theorem levelOpenTruthSupport_or_of_supportedAt {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)} (hSupport : SupportedAt W (.or φ ψ))
    (hφ : LevelOpenTruthSupport W φ) (hψ : LevelOpenTruthSupport W ψ) :
    LevelOpenTruthSupport W (.or φ ψ) :=
  levelOpenTruthSupport_or_of_levelOpenSupportedAbove hφ hψ
    (levelOpenSupportedAbove_of_closed_supportedAt hSupport)

theorem levelOpenTruthSupport_imp {W : World Const} {Γ : Ctx Base}
    {φ ψ : Formula (WithParams Const) Γ}
    (hφ : LevelOpenTruthSupport W φ) (hψ : LevelOpenTruthSupport W ψ) :
    LevelOpenTruthSupport W (.imp φ ψ) := by
  rw [LevelOpenTruthSupport, RelOpenTruthSupport]; exact ⟨hφ, hψ⟩

theorem levelOpenTruthSupport_not {W : World Const} {Γ : Ctx Base}
    {φ : Formula (WithParams Const) Γ} (hφ : LevelOpenTruthSupport W φ) :
    LevelOpenTruthSupport W (.not φ) := by
  rw [LevelOpenTruthSupport, RelOpenTruthSupport]; exact hφ

theorem levelOpenTruthSupport_eq {W : World Const} {Γ : Ctx Base} {τ : Ty Base}
    (s t : Term (WithParams Const) Γ τ) :
    LevelOpenTruthSupport W (.eq s t : Formula (WithParams Const) Γ) := by
  simp [RelOpenTruthSupport]

theorem levelOpenTruthSupport_all {W : World Const} {Γ : Ctx Base} {σ : Ty Base}
    {φ : Formula (WithParams Const) (σ :: Γ)} (hφ : LevelOpenTruthSupport W φ) :
    LevelOpenTruthSupport W (.all φ : Formula (WithParams Const) Γ) := by
  rw [LevelOpenTruthSupport, RelOpenTruthSupport]; exact hφ

theorem levelOpenTruthSupport_ex_of_supportedAt {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]}
    (hSupport : SupportedAt W (.ex φ : ClosedFormula (WithParams Const)))
    (hφ : LevelOpenTruthSupport W φ) :
    LevelOpenTruthSupport W (.ex φ : ClosedFormula (WithParams Const)) :=
  levelOpenTruthSupport_ex_of_levelOpenSupportedAbove hφ
    (levelOpenSupportedAbove_of_closed_supportedAt hSupport)

theorem openTruthSupport_or_of_openSupportedAbove {W : World Const} {Γ : Ctx Base}
    {φ ψ : Formula (WithParams Const) Γ}
    (hφ : OpenTruthSupport W φ) (hψ : OpenTruthSupport W ψ)
    (hOr : OpenSupportedAbove W (.or φ ψ)) : OpenTruthSupport W (.or φ ψ) := by
  rw [OpenTruthSupport, RelOpenTruthSupport]; exact ⟨hφ, hψ, hOr⟩

theorem openTruthSupport_or_of_levelOpenSupportedAbove {W : World Const} {Γ : Ctx Base}
    {φ ψ : Formula (WithParams Const) Γ}
    (hLevel : ∀ V : World Const, Le W V → W.level ≤ V.level)
    (hφ : OpenTruthSupport W φ) (hψ : OpenTruthSupport W ψ)
    (hOr : LevelOpenSupportedAbove W (.or φ ψ)) : OpenTruthSupport W (.or φ ψ) :=
  openTruthSupport_or_of_openSupportedAbove hφ hψ
    (openSupportedAbove_of_levelOpenSupportedAbove hLevel hOr)

theorem openTruthSupport_ex_of_openSupportedAbove {W : World Const} {Γ : Ctx Base} {σ : Ty Base}
    {φ : Formula (WithParams Const) (σ :: Γ)} (hφ : OpenTruthSupport W φ)
    (hEx : OpenSupportedAbove W (.ex φ : Formula (WithParams Const) Γ)) :
    OpenTruthSupport W (.ex φ : Formula (WithParams Const) Γ) := by
  rw [OpenTruthSupport, RelOpenTruthSupport]; exact ⟨hφ, hEx⟩

theorem openTruthSupport_ex_of_levelOpenSupportedAbove {W : World Const} {Γ : Ctx Base} {σ : Ty Base}
    {φ : Formula (WithParams Const) (σ :: Γ)}
    (hLevel : ∀ V : World Const, Le W V → W.level ≤ V.level)
    (hφ : OpenTruthSupport W φ)
    (hEx : LevelOpenSupportedAbove W (.ex φ : Formula (WithParams Const) Γ)) :
    OpenTruthSupport W (.ex φ : Formula (WithParams Const) Γ) :=
  openTruthSupport_ex_of_openSupportedAbove hφ
    (openSupportedAbove_of_levelOpenSupportedAbove hLevel hEx)

/-! ## Structural open truth bridge induction -/

private theorem relOpenTruthBridge_of_support (R : World Const → World Const → Prop)
    (hImp : ∀ {W : World Const} {Γ : Ctx Base} {φ ψ : Formula (WithParams Const) Γ},
      RelOpenTruthBridge R W φ → RelOpenTruthBridge R W ψ → RelOpenTruthBridge R W (.imp φ ψ))
    (hNot : ∀ {W : World Const} {Γ : Ctx Base} {φ : Formula (WithParams Const) Γ},
      RelOpenTruthBridge R W φ → RelOpenTruthBridge R W (.not φ))
    (hAll : ∀ {W : World Const} {Γ : Ctx Base} {σ : Ty Base}
      {φ : Formula (WithParams Const) (σ :: Γ)},
      RelOpenTruthBridge R W φ → RelOpenTruthBridge R W (.all φ))
    (hEx : ∀ {W : World Const} {Γ : Ctx Base} {σ : Ty Base}
      {φ : Formula (WithParams Const) (σ :: Γ)},
      (∀ V : World Const, R W V →
        ∀ ρ : ClosedEnv (Base := Base) (Const := WithParams Const) Γ,
          SupportedAt V (subst ρ (.ex φ : Formula (WithParams Const) Γ))) →
      RelOpenTruthBridge R W φ → RelOpenTruthBridge R W (.ex φ))
    (W : World Const) :
    {Γ : Ctx Base} → (φ : Formula (WithParams Const) Γ) →
      RelOpenTruthSupport R W φ → RelOpenTruthBridge R W φ
  | _, .var _, _ => fun _ _ _ => by simp [RelRecursiveForcesOpen, Forces, Atom]
  | _, .const _, _ => fun _ _ _ => by simp [RelRecursiveForcesOpen, Forces, Atom, subst]
  | _, .app _ _, _ => fun _ _ _ => by simp [RelRecursiveForcesOpen, Forces, Atom, subst]
  | _, .top, _ => fun V _ _ =>
      ⟨fun _ => by simpa [subst] using forces_top V, fun _ => by simp [RelRecursiveForcesOpen]⟩
  | _, .bot, _ => fun V _ _ =>
      ⟨fun h => by simp [RelRecursiveForcesOpen] at h,
        fun h => False.elim (forces_bot V (by simpa [subst] using h))⟩
  | _, .eq _ _, _ => fun _ _ _ => by simp [RelRecursiveForcesOpen, Forces, EqVal, subst]
  | _, .and φ ψ, h => by
      rw [RelOpenTruthSupport] at h
      have hφ := relOpenTruthBridge_of_support R hImp hNot hAll hEx W φ h.1
      have hψ := relOpenTruthBridge_of_support R hImp hNot hAll hEx W ψ h.2
      intro V hWV ρ
      rw [RelRecursiveForcesOpen, subst, forces_and]
      exact and_congr (hφ V hWV ρ) (hψ V hWV ρ)
  | _, .or φ ψ, h => by
      rw [RelOpenTruthSupport] at h
      have hφ := relOpenTruthBridge_of_support R hImp hNot hAll hEx W φ h.1
      have hψ := relOpenTruthBridge_of_support R hImp hNot hAll hEx W ψ h.2.1
      intro V hWV ρ
      rw [RelRecursiveForcesOpen, subst,
        forces_or_at (W := V) (by simpa [subst] using h.2.2 V hWV ρ)]
      exact or_congr (hφ V hWV ρ) (hψ V hWV ρ)
  | _, .imp φ ψ, h => by
      rw [RelOpenTruthSupport] at h
      exact hImp (relOpenTruthBridge_of_support R hImp hNot hAll hEx W φ h.1)
        (relOpenTruthBridge_of_support R hImp hNot hAll hEx W ψ h.2)
  | _, .not φ, h => by
      rw [RelOpenTruthSupport] at h
      exact hNot (relOpenTruthBridge_of_support R hImp hNot hAll hEx W φ h)
  | _, .all φ, h => by
      rw [RelOpenTruthSupport] at h
      exact hAll (relOpenTruthBridge_of_support R hImp hNot hAll hEx W φ h)
  | _, .ex φ, h => by
      rw [RelOpenTruthSupport] at h
      exact hEx h.2 (relOpenTruthBridge_of_support R hImp hNot hAll hEx W φ h.1)
termination_by _Γ φ _ => sizeOf φ

/-- Structural open truth bridge induction, conditional exactly on the local
support obligations for disjunctions and existentials. -/
theorem openTruthBridge_of_support
    (P : SchedulerProvider (Base := Base) Const) (W : World Const) {Γ : Ctx Base}
    (φ : Formula (WithParams Const) Γ) (h : OpenTruthSupport W φ) :
    OpenTruthBridge W φ :=
  relOpenTruthBridge_of_support (Le (Base := Base) (Const := Const))
    (openTruthBridge_imp P) (openTruthBridge_not P) (openTruthBridge_all P)
    openTruthBridge_ex_supported W φ h

/-- Level-recursive structural open truth bridge induction using the
level-native support predicate.  This is the preferred raw-world bridge: it
does not require ordinary carrier successors to preserve levels. -/
theorem levelRecursiveOpenTruthBridge_of_levelSupport
    (P : SchedulerProvider (Base := Base) Const) (W : World Const) {Γ : Ctx Base}
    (φ : Formula (WithParams Const) Γ) (h : LevelOpenTruthSupport W φ) :
    LevelRecursiveOpenTruthBridge W φ :=
  relOpenTruthBridge_of_support (LevelLe (Base := Base) (Const := Const))
    (levelRecursiveOpenTruthBridge_imp P) (levelRecursiveOpenTruthBridge_not P)
    (levelRecursiveOpenTruthBridge_all P) levelRecursiveOpenTruthBridge_ex_supported W φ h

/-- Level-recursive structural open truth bridge induction, conditional on the
same support obligations as `openTruthBridge_of_support`.  The local
disjunction and existential support hypotheses are read along the carrier
component of the level-aware preorder. -/
theorem levelRecursiveOpenTruthBridge_of_support
    (P : SchedulerProvider (Base := Base) Const) (W : World Const) {Γ : Ctx Base}
    (φ : Formula (WithParams Const) Γ) (h : OpenTruthSupport W φ) :
    LevelRecursiveOpenTruthBridge W φ :=
  levelRecursiveOpenTruthBridge_of_levelSupport P W φ (levelOpenTruthSupport_of_openTruthSupport φ h)

theorem levelRecursiveBodyClosedTruthBridge_of_support
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} (hφ : OpenTruthSupport W φ) :
    LevelRecursiveBodyClosedTruthBridge W φ :=
  levelRecursiveBodyClosedTruthBridge_of_openTruthBridge
    (levelRecursiveOpenTruthBridge_of_support P W φ hφ)

theorem levelRecursiveClosedTruthAt_of_support
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ : ClosedFormula (WithParams Const)} (hφ : OpenTruthSupport W φ) :
    LevelRecursiveClosedTruthAt W φ :=
  levelRecursiveClosedTruthAt_of_openTruthBridge
    (levelRecursiveOpenTruthBridge_of_support P W φ hφ)

theorem levelRecursiveBodyClosedTruthBridge_of_levelSupport
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} (hφ : LevelOpenTruthSupport W φ) :
    LevelRecursiveBodyClosedTruthBridge W φ :=
  levelRecursiveBodyClosedTruthBridge_of_openTruthBridge
    (levelRecursiveOpenTruthBridge_of_levelSupport P W φ hφ)

theorem levelRecursiveClosedTruthAt_of_levelSupport
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ : ClosedFormula (WithParams Const)} (hφ : LevelOpenTruthSupport W φ) :
    LevelRecursiveClosedTruthAt W φ :=
  levelRecursiveClosedTruthAt_of_openTruthBridge
    (levelRecursiveOpenTruthBridge_of_levelSupport P W φ hφ)

theorem levelRecursiveClosedTruthAbove_of_levelSupport
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ : ClosedFormula (WithParams Const)} (hφ : LevelOpenTruthSupport W φ) :
    LevelRecursiveClosedTruthAbove W φ :=
  fun _ hWV => levelRecursiveClosedTruthAt_of_levelSupport P (levelOpenTruthSupport_mono hWV φ hφ)

theorem levelRecursiveClosedTruthAbove_atom_const_of_levelSupport
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    (c : WithParams Const propTy) :
    LevelRecursiveClosedTruthAbove W (.const c : ClosedFormula (WithParams Const)) :=
  levelRecursiveClosedTruthAbove_of_levelSupport P (levelOpenTruthSupport_const c)

theorem levelRecursiveClosedTruthAbove_atom_app_of_levelSupport
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {σ : Ty Base}
    (f : ClosedTerm (WithParams Const) (σ ⇒ propTy)) (t : ClosedTerm (WithParams Const) σ) :
    LevelRecursiveClosedTruthAbove W (.app f t : ClosedFormula (WithParams Const)) :=
  levelRecursiveClosedTruthAbove_of_levelSupport P (levelOpenTruthSupport_atom_app f t)

theorem levelRecursiveClosedTruthAbove_top_of_levelSupport
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} :
    LevelRecursiveClosedTruthAbove W (.top : ClosedFormula (WithParams Const)) :=
  levelRecursiveClosedTruthAbove_of_levelSupport P levelOpenTruthSupport_top

theorem levelRecursiveClosedTruthAbove_bot_of_levelSupport
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} :
    LevelRecursiveClosedTruthAbove W (.bot : ClosedFormula (WithParams Const)) :=
  levelRecursiveClosedTruthAbove_of_levelSupport P levelOpenTruthSupport_bot

theorem levelRecursiveClosedTruthAbove_and_of_levelSupport
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : LevelOpenTruthSupport W φ) (hψ : LevelOpenTruthSupport W ψ) :
    LevelRecursiveClosedTruthAbove W (.and φ ψ) :=
  levelRecursiveClosedTruthAbove_of_levelSupport P (levelOpenTruthSupport_and hφ hψ)

theorem levelRecursiveClosedTruthAbove_or_of_levelSupportAbove
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : LevelOpenTruthSupport W φ) (hψ : LevelOpenTruthSupport W ψ)
    (hOr : LevelOpenSupportedAbove W (.or φ ψ)) :
    LevelRecursiveClosedTruthAbove W (.or φ ψ) :=
  levelRecursiveClosedTruthAbove_of_levelSupport P
    (levelOpenTruthSupport_or_of_levelOpenSupportedAbove hφ hψ hOr)

theorem levelRecursiveClosedTruthAbove_ex_of_levelSupportAbove
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} (hφ : LevelOpenTruthSupport W φ)
    (hEx : LevelOpenSupportedAbove W (.ex φ : ClosedFormula (WithParams Const))) :
    LevelRecursiveClosedTruthAbove W (.ex φ : ClosedFormula (WithParams Const)) :=
  levelRecursiveClosedTruthAbove_of_levelSupport P
    (levelOpenTruthSupport_ex_of_levelOpenSupportedAbove hφ hEx)

theorem levelRecursiveClosedTruthAbove_or_of_levelSupport_supportedAt
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)} (hSupport : SupportedAt W (.or φ ψ))
    (hφ : LevelOpenTruthSupport W φ) (hψ : LevelOpenTruthSupport W ψ) :
    LevelRecursiveClosedTruthAbove W (.or φ ψ) :=
  levelRecursiveClosedTruthAbove_of_levelSupport P
    (levelOpenTruthSupport_or_of_supportedAt hSupport hφ hψ)

theorem levelRecursiveClosedTruthAbove_imp_of_levelSupport
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : LevelOpenTruthSupport W φ) (hψ : LevelOpenTruthSupport W ψ) :
    LevelRecursiveClosedTruthAbove W (.imp φ ψ) :=
  levelRecursiveClosedTruthAbove_of_levelSupport P (levelOpenTruthSupport_imp hφ hψ)

theorem levelRecursiveClosedTruthAbove_not_of_levelSupport
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ : ClosedFormula (WithParams Const)} (hφ : LevelOpenTruthSupport W φ) :
    LevelRecursiveClosedTruthAbove W (.not φ) :=
  levelRecursiveClosedTruthAbove_of_levelSupport P (levelOpenTruthSupport_not hφ)

theorem levelRecursiveClosedTruthAbove_eq_of_levelSupport
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {τ : Ty Base}
    (s t : ClosedTerm (WithParams Const) τ) :
    LevelRecursiveClosedTruthAbove W (.eq s t : ClosedFormula (WithParams Const)) :=
  levelRecursiveClosedTruthAbove_of_levelSupport P (levelOpenTruthSupport_eq s t)

theorem levelRecursiveClosedTruthAbove_all_of_levelSupport
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} (hφ : LevelOpenTruthSupport W φ) :
    LevelRecursiveClosedTruthAbove W (.all φ : ClosedFormula (WithParams Const)) :=
  levelRecursiveClosedTruthAbove_of_levelSupport P (levelOpenTruthSupport_all hφ)

theorem levelRecursiveClosedTruthAbove_ex_of_levelSupport_supportedAt
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]}
    (hSupport : SupportedAt W (.ex φ : ClosedFormula (WithParams Const)))
    (hφ : LevelOpenTruthSupport W φ) :
    LevelRecursiveClosedTruthAbove W (.ex φ : ClosedFormula (WithParams Const)) :=
  levelRecursiveClosedTruthAbove_of_levelSupport P
    (levelOpenTruthSupport_ex_of_supportedAt hSupport hφ)

theorem openTruthBridge_or_of_openSupportedAbove
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {Γ : Ctx Base}
    {φ ψ : Formula (WithParams Const) Γ}
    (hφ : OpenTruthSupport W φ) (hψ : OpenTruthSupport W ψ)
    (hOr : OpenSupportedAbove W (.or φ ψ)) : OpenTruthBridge W (.or φ ψ) :=
  openTruthBridge_of_support P W (.or φ ψ) (openTruthSupport_or_of_openSupportedAbove hφ hψ hOr)

theorem openTruthBridge_or_of_levelOpenSupportedAbove
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {Γ : Ctx Base}
    {φ ψ : Formula (WithParams Const) Γ}
    (hLevel : ∀ V : World Const, Le W V → W.level ≤ V.level)
    (hφ : OpenTruthSupport W φ) (hψ : OpenTruthSupport W ψ)
    (hOr : LevelOpenSupportedAbove W (.or φ ψ)) : OpenTruthBridge W (.or φ ψ) :=
  openTruthBridge_of_support P W (.or φ ψ)
    (openTruthSupport_or_of_levelOpenSupportedAbove hLevel hφ hψ hOr)

theorem openTruthBridge_ex_of_openSupportedAbove
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {Γ : Ctx Base} {σ : Ty Base}
    {φ : Formula (WithParams Const) (σ :: Γ)} (hφ : OpenTruthSupport W φ)
    (hEx : OpenSupportedAbove W (.ex φ : Formula (WithParams Const) Γ)) :
    OpenTruthBridge W (.ex φ : Formula (WithParams Const) Γ) :=
  openTruthBridge_of_support P W (.ex φ) (openTruthSupport_ex_of_openSupportedAbove hφ hEx)

theorem openTruthBridge_ex_of_levelOpenSupportedAbove
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {Γ : Ctx Base} {σ : Ty Base}
    {φ : Formula (WithParams Const) (σ :: Γ)}
    (hLevel : ∀ V : World Const, Le W V → W.level ≤ V.level)
    (hφ : OpenTruthSupport W φ)
    (hEx : LevelOpenSupportedAbove W (.ex φ : Formula (WithParams Const) Γ)) :
    OpenTruthBridge W (.ex φ : Formula (WithParams Const) Γ) :=
  openTruthBridge_of_support P W (.ex φ)
    (openTruthSupport_ex_of_levelOpenSupportedAbove hLevel hφ hEx)

theorem closedTruthAt_or_of_openSupportedAbove
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : OpenTruthSupport W φ) (hψ : OpenTruthSupport W ψ)
    (hOr : OpenSupportedAbove W (.or φ ψ)) : ClosedTruthAt W (.or φ ψ) :=
  closedTruthAt_of_openTruthBridge (openTruthBridge_or_of_openSupportedAbove P hφ hψ hOr)

theorem closedTruthAt_or_of_levelOpenSupportedAbove
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)}
    (hLevel : ∀ V : World Const, Le W V → W.level ≤ V.level)
    (hφ : OpenTruthSupport W φ) (hψ : OpenTruthSupport W ψ)
    (hOr : LevelOpenSupportedAbove W (.or φ ψ)) : ClosedTruthAt W (.or φ ψ) :=
  closedTruthAt_of_openTruthBridge
    (openTruthBridge_or_of_levelOpenSupportedAbove P hLevel hφ hψ hOr)

theorem closedTruthAt_ex_of_openSupportedAbove
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} (hφ : OpenTruthSupport W φ)
    (hEx : OpenSupportedAbove W (.ex φ : ClosedFormula (WithParams Const))) :
    ClosedTruthAt W (.ex φ : ClosedFormula (WithParams Const)) :=
  closedTruthAt_of_openTruthBridge (openTruthBridge_ex_of_openSupportedAbove P hφ hEx)

theorem closedTruthAt_ex_of_levelOpenSupportedAbove
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]}
    (hLevel : ∀ V : World Const, Le W V → W.level ≤ V.level)
    (hφ : OpenTruthSupport W φ)
    (hEx : LevelOpenSupportedAbove W (.ex φ : ClosedFormula (WithParams Const))) :
    ClosedTruthAt W (.ex φ : ClosedFormula (WithParams Const)) :=
  closedTruthAt_of_openTruthBridge
    (openTruthBridge_ex_of_levelOpenSupportedAbove P hLevel hφ hEx)

/-- `OpenTruthSupport` is monotone along ordinary carrier extension.  This is
the support invariant needed by implication and universal clauses, whose
successors are ordered by `Le`, not only by the level-aware preorder. -/
theorem openTruthSupport_mono {W V : World Const} (hWV : Le W V) {Γ : Ctx Base}
    (φ : Formula (WithParams Const) Γ) (h : OpenTruthSupport W φ) :
    OpenTruthSupport V φ :=
  relOpenTruthSupport_mono (Le (Base := Base) (Const := Const)) le_trans hWV φ h

theorem bodyClosedTruthBridge_of_support
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} (hφ : OpenTruthSupport W φ) :
    BodyClosedTruthBridge W φ :=
  bodyClosedTruthBridge_of_openTruthBridge (openTruthBridge_of_support P W φ hφ)

theorem closedTruthAt_of_support
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ : ClosedFormula (WithParams Const)} (hφ : OpenTruthSupport W φ) :
    ClosedTruthAt W φ :=
  closedTruthAt_of_openTruthBridge (openTruthBridge_of_support P W φ hφ)

theorem closedTruthAbove_of_support
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ : ClosedFormula (WithParams Const)} (hφ : OpenTruthSupport W φ) :
    ClosedTruthAbove W φ :=
  fun _ hWV => closedTruthAt_of_support P (openTruthSupport_mono hWV φ hφ)

theorem levelClosedTruthAbove_of_support
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ : ClosedFormula (WithParams Const)} (hφ : OpenTruthSupport W φ) :
    LevelClosedTruthAbove W φ :=
  levelClosedTruthAbove_of_closedTruthAbove (closedTruthAbove_of_support P hφ)

theorem levelRecursiveClosedTruthAbove_of_support
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ : ClosedFormula (WithParams Const)} (hφ : OpenTruthSupport W φ) :
    LevelRecursiveClosedTruthAbove W φ :=
  fun _ hWV => levelRecursiveClosedTruthAt_of_support P (openTruthSupport_mono hWV.2 φ hφ)

theorem levelRecursiveClosedTruthAbove_or_of_supportedAt
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)} (hSupport : SupportedAt W (.or φ ψ))
    (hφ : OpenTruthSupport W φ) (hψ : OpenTruthSupport W ψ) :
    LevelRecursiveClosedTruthAbove W (.or φ ψ) :=
  levelRecursiveClosedTruthAbove_or_supportedAt hSupport
    (levelRecursiveClosedTruthAbove_of_support P hφ)
    (levelRecursiveClosedTruthAbove_of_support P hψ)

theorem levelRecursiveClosedTruthAbove_ex_of_supportedAt
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]}
    (hSupport : SupportedAt W (.ex φ : ClosedFormula (WithParams Const)))
    (hφ : OpenTruthSupport W φ) :
    LevelRecursiveClosedTruthAbove W (.ex φ : ClosedFormula (WithParams Const)) :=
  levelRecursiveClosedTruthAbove_ex_supportedAt hSupport
    (levelRecursiveBodyClosedTruthBridge_of_support P hφ)

theorem levelRecursiveOpenTruthBridge_or_of_openSupportedAbove
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {Γ : Ctx Base}
    {φ ψ : Formula (WithParams Const) Γ}
    (hφ : OpenTruthSupport W φ) (hψ : OpenTruthSupport W ψ)
    (hOr : OpenSupportedAbove W (.or φ ψ)) : LevelRecursiveOpenTruthBridge W (.or φ ψ) :=
  levelRecursiveOpenTruthBridge_or_supported (fun V hWV ρ => hOr V hWV.2 ρ)
    (levelRecursiveOpenTruthBridge_of_support P W φ hφ)
    (levelRecursiveOpenTruthBridge_of_support P W ψ hψ)

theorem levelRecursiveOpenTruthBridge_or_of_levelOpenSupportedAbove
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {Γ : Ctx Base}
    {φ ψ : Formula (WithParams Const) Γ}
    (hφ : OpenTruthSupport W φ) (hψ : OpenTruthSupport W ψ)
    (hOr : LevelOpenSupportedAbove W (.or φ ψ)) : LevelRecursiveOpenTruthBridge W (.or φ ψ) :=
  levelRecursiveOpenTruthBridge_or_supported hOr
    (levelRecursiveOpenTruthBridge_of_support P W φ hφ)
    (levelRecursiveOpenTruthBridge_of_support P W ψ hψ)

theorem levelRecursiveOpenTruthBridge_ex_of_openSupportedAbove
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {Γ : Ctx Base} {σ : Ty Base}
    {φ : Formula (WithParams Const) (σ :: Γ)} (hφ : OpenTruthSupport W φ)
    (hEx : OpenSupportedAbove W (.ex φ : Formula (WithParams Const) Γ)) :
    LevelRecursiveOpenTruthBridge W (.ex φ : Formula (WithParams Const) Γ) :=
  levelRecursiveOpenTruthBridge_ex_supported (fun V hWV ρ => hEx V hWV.2 ρ)
    (levelRecursiveOpenTruthBridge_of_support P W φ hφ)

theorem levelRecursiveOpenTruthBridge_ex_of_levelOpenSupportedAbove
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {Γ : Ctx Base} {σ : Ty Base}
    {φ : Formula (WithParams Const) (σ :: Γ)} (hφ : OpenTruthSupport W φ)
    (hEx : LevelOpenSupportedAbove W (.ex φ : Formula (WithParams Const) Γ)) :
    LevelRecursiveOpenTruthBridge W (.ex φ : Formula (WithParams Const) Γ) :=
  levelRecursiveOpenTruthBridge_ex_supported hEx
    (levelRecursiveOpenTruthBridge_of_support P W φ hφ)

theorem levelRecursiveClosedTruthAt_or_of_openSupportedAbove
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : OpenTruthSupport W φ) (hψ : OpenTruthSupport W ψ)
    (hOr : OpenSupportedAbove W (.or φ ψ)) : LevelRecursiveClosedTruthAt W (.or φ ψ) :=
  levelRecursiveClosedTruthAt_of_openTruthBridge
    (levelRecursiveOpenTruthBridge_or_of_openSupportedAbove P hφ hψ hOr)

theorem levelRecursiveClosedTruthAt_or_of_levelOpenSupportedAbove
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : OpenTruthSupport W φ) (hψ : OpenTruthSupport W ψ)
    (hOr : LevelOpenSupportedAbove W (.or φ ψ)) : LevelRecursiveClosedTruthAt W (.or φ ψ) :=
  levelRecursiveClosedTruthAt_of_openTruthBridge
    (levelRecursiveOpenTruthBridge_or_of_levelOpenSupportedAbove P hφ hψ hOr)

theorem levelRecursiveClosedTruthAt_ex_of_openSupportedAbove
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} (hφ : OpenTruthSupport W φ)
    (hEx : OpenSupportedAbove W (.ex φ : ClosedFormula (WithParams Const))) :
    LevelRecursiveClosedTruthAt W (.ex φ : ClosedFormula (WithParams Const)) :=
  levelRecursiveClosedTruthAt_of_openTruthBridge
    (levelRecursiveOpenTruthBridge_ex_of_openSupportedAbove P hφ hEx)

theorem levelRecursiveClosedTruthAt_ex_of_levelOpenSupportedAbove
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} (hφ : OpenTruthSupport W φ)
    (hEx : LevelOpenSupportedAbove W (.ex φ : ClosedFormula (WithParams Const))) :
    LevelRecursiveClosedTruthAt W (.ex φ : ClosedFormula (WithParams Const)) :=
  levelRecursiveClosedTruthAt_of_openTruthBridge
    (levelRecursiveOpenTruthBridge_ex_of_levelOpenSupportedAbove P hφ hEx)

theorem levelRecursiveClosedTruthAbove_or_of_openSupportedAbove
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : OpenTruthSupport W φ) (hψ : OpenTruthSupport W ψ)
    (hOr : OpenSupportedAbove W (.or φ ψ)) : LevelRecursiveClosedTruthAbove W (.or φ ψ) :=
  fun _ hWV => levelRecursiveClosedTruthAt_or_of_openSupportedAbove P
    (openTruthSupport_mono hWV.2 φ hφ) (openTruthSupport_mono hWV.2 ψ hψ)
    (openSupportedAbove_mono hWV.2 hOr)

theorem levelRecursiveClosedTruthAbove_or_of_levelOpenSupportedAbove
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : OpenTruthSupport W φ) (hψ : OpenTruthSupport W ψ)
    (hOr : LevelOpenSupportedAbove W (.or φ ψ)) : LevelRecursiveClosedTruthAbove W (.or φ ψ) :=
  fun _ hWV => levelRecursiveClosedTruthAt_or_of_levelOpenSupportedAbove P
    (openTruthSupport_mono hWV.2 φ hφ) (openTruthSupport_mono hWV.2 ψ hψ)
    (levelOpenSupportedAbove_mono hWV hOr)

theorem levelRecursiveClosedTruthAbove_ex_of_openSupportedAbove
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} (hφ : OpenTruthSupport W φ)
    (hEx : OpenSupportedAbove W (.ex φ : ClosedFormula (WithParams Const))) :
    LevelRecursiveClosedTruthAbove W (.ex φ : ClosedFormula (WithParams Const)) :=
  fun _ hWV => levelRecursiveClosedTruthAt_ex_of_openSupportedAbove P
    (openTruthSupport_mono hWV.2 φ hφ) (openSupportedAbove_mono hWV.2 hEx)

theorem levelRecursiveClosedTruthAbove_ex_of_levelOpenSupportedAbove
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} (hφ : OpenTruthSupport W φ)
    (hEx : LevelOpenSupportedAbove W (.ex φ : ClosedFormula (WithParams Const))) :
    LevelRecursiveClosedTruthAbove W (.ex φ : ClosedFormula (WithParams Const)) :=
  fun _ hWV => levelRecursiveClosedTruthAt_ex_of_levelOpenSupportedAbove P
    (openTruthSupport_mono hWV.2 φ hφ) (levelOpenSupportedAbove_mono hWV hEx)

/-! ## Body-closed and raw-refutation truth bridges -/

theorem bodyClosedTruthBridge_const {W : World Const} {σ : Ty Base}
    (c : WithParams Const propTy) :
    BodyClosedTruthBridge W (.const c : Formula (WithParams Const) [σ]) :=
  bodyClosedTruthBridge_of_openTruthBridge (openTruthBridge_const c)

theorem bodyClosedTruthBridge_atom_app {W : World Const} {σ τ : Ty Base}
    (f : Term (WithParams Const) [σ] (τ ⇒ propTy)) (a : Term (WithParams Const) [σ] τ) :
    BodyClosedTruthBridge W (.app f a : Formula (WithParams Const) [σ]) :=
  bodyClosedTruthBridge_of_openTruthBridge (openTruthBridge_atom_app f a)

theorem bodyClosedTruthBridge_top {W : World Const} {σ : Ty Base} :
    BodyClosedTruthBridge W (.top : Formula (WithParams Const) [σ]) :=
  bodyClosedTruthBridge_of_openTruthBridge openTruthBridge_top

theorem bodyClosedTruthBridge_bot {W : World Const} {σ : Ty Base} :
    BodyClosedTruthBridge W (.bot : Formula (WithParams Const) [σ]) :=
  bodyClosedTruthBridge_of_openTruthBridge openTruthBridge_bot

theorem bodyClosedTruthBridge_eq {W : World Const} {σ τ : Ty Base}
    (s t : Term (WithParams Const) [σ] τ) :
    BodyClosedTruthBridge W (.eq s t : Formula (WithParams Const) [σ]) :=
  bodyClosedTruthBridge_of_openTruthBridge (openTruthBridge_eq s t)

theorem bodyClosedTruthBridge_and {W : World Const} {σ : Ty Base}
    {φ ψ : Formula (WithParams Const) [σ]}
    (hφ : BodyClosedTruthBridge W φ) (hψ : BodyClosedTruthBridge W ψ) :
    BodyClosedTruthBridge W (.and φ ψ) := by
  intro V hWV t
  rw [RelRecursiveForcesOpen, instantiate, subst, forces_and]
  exact and_congr (hφ V hWV t) (hψ V hWV t)

theorem bodyClosedTruthBridge_or_supported {W : World Const} {σ : Ty Base}
    {φ ψ : Formula (WithParams Const) [σ]}
    (hSupport : ∀ V : World Const, Le W V → ∀ t : ClosedTerm (WithParams Const) σ,
      SupportedAt V (instantiate (Base := Base) t (.or φ ψ : Formula (WithParams Const) [σ])))
    (hφ : BodyClosedTruthBridge W φ) (hψ : BodyClosedTruthBridge W ψ) :
    BodyClosedTruthBridge W (.or φ ψ) := by
  intro V hWV t
  rw [RelRecursiveForcesOpen, instantiate, subst,
    forces_or_at (W := V) (by simpa [instantiate, subst] using hSupport V hWV t)]
  exact or_congr (hφ V hWV t) (hψ V hWV t)

theorem bodyClosedTruthBridge_imp
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {σ : Ty Base}
    {φ ψ : Formula (WithParams Const) [σ]}
    (hφ : BodyClosedTruthBridge W φ) (hψ : BodyClosedTruthBridge W ψ) :
    BodyClosedTruthBridge W (.imp φ ψ) := by
  intro V hWV t
  rw [RelRecursiveForcesOpen, instantiate, subst, forces_imp_provider P V]
  exact forall₂_congr fun U hVU => imp_congr
    (hφ U (le_trans hWV hVU) t) (hψ U (le_trans hWV hVU) t)

theorem bodyClosedTruthBridge_not
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} (hφ : BodyClosedTruthBridge W φ) :
    BodyClosedTruthBridge W (.not φ) := by
  intro V hWV t
  rw [RelRecursiveForcesOpen, instantiate, subst, forces_not_provider P V]
  exact forall₂_congr fun U hVU => not_congr (hφ U (le_trans hWV hVU) t)

theorem closedTruthAt_atom_const {W : World Const} (c : WithParams Const propTy) :
    ClosedTruthAt W (.const c : ClosedFormula (WithParams Const)) :=
  recursiveForces_iff_forces_atom_const c

theorem closedTruthAt_atom_app {W : World Const} {σ : Ty Base}
    (f : ClosedTerm (WithParams Const) (σ ⇒ propTy)) (t : ClosedTerm (WithParams Const) σ) :
    ClosedTruthAt W (.app f t : ClosedFormula (WithParams Const)) :=
  recursiveForces_iff_forces_atom_app f t

theorem closedTruthAt_top {W : World Const} :
    ClosedTruthAt W (.top : ClosedFormula (WithParams Const)) :=
  recursiveForces_iff_forces_top

theorem closedTruthAt_bot {W : World Const} :
    ClosedTruthAt W (.bot : ClosedFormula (WithParams Const)) :=
  recursiveForces_iff_forces_bot

theorem closedTruthAt_eq {W : World Const} {σ : Ty Base}
    {s t : ClosedTerm (WithParams Const) σ} :
    ClosedTruthAt W (.eq s t : ClosedFormula (WithParams Const)) :=
  recursiveForces_iff_forces_eq

theorem closedTruthAt_and {W : World Const} {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : ClosedTruthAt W φ) (hψ : ClosedTruthAt W ψ) : ClosedTruthAt W (.and φ ψ) :=
  recursiveForces_iff_forces_and hφ hψ

theorem closedTruthAbove_and {W : World Const} {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : ClosedTruthAbove W φ) (hψ : ClosedTruthAbove W ψ) : ClosedTruthAbove W (.and φ ψ) :=
  fun V hWV => closedTruthAt_and (hφ V hWV) (hψ V hWV)

theorem levelClosedTruthAbove_and {W : World Const} {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : LevelClosedTruthAbove W φ) (hψ : LevelClosedTruthAbove W ψ) :
    LevelClosedTruthAbove W (.and φ ψ) :=
  fun V hWV => closedTruthAt_and (hφ V hWV) (hψ V hWV)

theorem closedTruthAt_or_supported {W : World Const} {φ ψ : ClosedFormula (WithParams Const)}
    (hSupport : SupportedAt W (.or φ ψ))
    (hφ : ClosedTruthAt W φ) (hψ : ClosedTruthAt W ψ) : ClosedTruthAt W (.or φ ψ) :=
  recursiveForces_iff_forces_or_supported hSupport hφ hψ

theorem levelClosedTruthAbove_or_supported {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)} (hSupport : SupportedAt W (.or φ ψ))
    (hφ : LevelClosedTruthAbove W φ) (hψ : LevelClosedTruthAbove W ψ) :
    LevelClosedTruthAbove W (.or φ ψ) :=
  fun V hWV => closedTruthAt_or_supported (supportedAt_mono hWV hSupport) (hφ V hWV) (hψ V hWV)

theorem closedTruthAt_imp
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)}
    (hSucc : ∀ V : World Const, Le W V → ClosedTruthAt V φ ∧ ClosedTruthAt V ψ) :
    ClosedTruthAt W (.imp φ ψ) :=
  recursiveForces_iff_forces_imp P hSucc

theorem closedTruthAt_imp_of_above
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : ClosedTruthAbove W φ) (hψ : ClosedTruthAbove W ψ) : ClosedTruthAt W (.imp φ ψ) :=
  closedTruthAt_imp P (fun V hWV => ⟨hφ V hWV, hψ V hWV⟩)

theorem closedTruthAbove_imp
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : ClosedTruthAbove W φ) (hψ : ClosedTruthAbove W ψ) : ClosedTruthAbove W (.imp φ ψ) :=
  fun _ hWV => closedTruthAt_imp_of_above P
    (closedTruthAbove_mono hWV hφ) (closedTruthAbove_mono hWV hψ)

/-- Negative implication truth step, level-aware form.  If `φ → ψ` is absent
from the carrier, the supported successor construction produces a level-growing
counterworld; truth for the two subformulas at that counterworld refutes
recursive forcing of the implication. -/
theorem not_recursiveForces_imp_of_not_mem {W : World Const}
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) W.level)
    {φ ψ : ClosedFormula (WithParams Const)}
    (hφAvoid : ClosedTheorySet.FormulaAvoidsParamLayersFrom (Base := Base) (Const := Const) W.level φ)
    (hψAvoid : ClosedTheorySet.FormulaAvoidsParamLayersFrom (Base := Base) (Const := Const) W.level ψ)
    (hφTruth : LevelClosedTruthAbove W φ) (hψTruth : LevelClosedTruthAbove W ψ)
    (hNotImp : (.imp φ ψ : ClosedFormula (WithParams Const)) ∉ W.carrier) :
    ¬ RecursiveForces W (.imp φ ψ) := by
  intro hRec
  obtain ⟨V, _, hWV, hφV, hψNotV⟩ := exists_level_successor_for_imp W S hφAvoid hψAvoid hNotImp
  exact hψNotV ((hψTruth V hWV).mp ((recursiveForces_imp.mp hRec) V hWV.2 ((hφTruth V hWV).mpr hφV)))

/-- Local implication truth step assembled from the raw successor
construction.  The forward direction uses the level-growing counterworld; the
reverse direction is ordinary carrier monotonicity plus modus ponens. -/
theorem closedTruthAt_imp_of_raw_refutation {W : World Const}
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) W.level)
    {φ ψ : ClosedFormula (WithParams Const)}
    (hφAvoid : ClosedTheorySet.FormulaAvoidsParamLayersFrom (Base := Base) (Const := Const) W.level φ)
    (hψAvoid : ClosedTheorySet.FormulaAvoidsParamLayersFrom (Base := Base) (Const := Const) W.level ψ)
    (hφTruth : ClosedTruthAbove W φ) (hψTruth : ClosedTruthAbove W ψ) :
    ClosedTruthAt W (.imp φ ψ) := by
  constructor
  · intro hRec
    by_contra hNotImp
    exact not_recursiveForces_imp_of_not_mem S hφAvoid hψAvoid
      (levelClosedTruthAbove_of_closedTruthAbove hφTruth)
      (levelClosedTruthAbove_of_closedTruthAbove hψTruth) hNotImp hRec
  · intro hImp
    exact recursiveForces_imp.mpr fun V hWV hφRec =>
      (hψTruth V hWV).mpr (SupportedCanonicalMembership.imp_mp_mem (W := V) (hWV hImp)
        ((hφTruth V hWV).mp hφRec))

/-- Implication truth above a world, using the raw successor construction at
each ordinary successor whose level is known not to decrease. -/
theorem closedTruthAbove_imp_of_raw_refutation
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ ψ : ClosedFormula (WithParams Const)}
    (hLevel : ∀ V : World Const, Le W V → W.level ≤ V.level)
    (hSupport : SupportedAt W (.imp φ ψ))
    (hφTruth : ClosedTruthAbove W φ) (hψTruth : ClosedTruthAbove W ψ) :
    ClosedTruthAbove W (.imp φ ψ) := by
  intro V hWV
  have hSupportV : SupportedAt V (.imp φ ψ) := supportedAt_mono ⟨hLevel V hWV, hWV⟩ hSupport
  exact closedTruthAt_imp_of_raw_refutation (P.scheduler V.level)
    (FormulaAvoidsParamLayersFrom.mono (supported_imp_left hSupportV)
      (FormulaAvoidsParamLayersFrom.of_maxParam φ))
    (FormulaAvoidsParamLayersFrom.mono (supported_imp_right hSupportV)
      (FormulaAvoidsParamLayersFrom.of_maxParam ψ))
    (closedTruthAbove_mono hWV hφTruth) (closedTruthAbove_mono hWV hψTruth)

theorem closedTruthAt_not
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ : ClosedFormula (WithParams Const)} (hSucc : ClosedTruthAbove W φ) :
    ClosedTruthAt W (.not φ) :=
  recursiveForces_iff_forces_not P hSucc

theorem closedTruthAbove_not
    (P : SchedulerProvider (Base := Base) Const) {W : World Const}
    {φ : ClosedFormula (WithParams Const)} (hφ : ClosedTruthAbove W φ) :
    ClosedTruthAbove W (.not φ) :=
  fun _ hWV => closedTruthAt_not P (closedTruthAbove_mono hWV hφ)

theorem closedTruthAt_all
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]}
    (hBody : ∀ V : World Const, Le W V → ∀ t : ClosedTerm (WithParams Const) σ,
      RecursiveForcesOpen V φ (singleEnv t) ↔ Forces V (instantiate (Base := Base) t φ)) :
    ClosedTruthAt W (.all φ : ClosedFormula (WithParams Const)) :=
  recursiveForces_iff_forces_all P hBody

/-- Negative universal truth step, level-aware form.  If `∀x.φ` is absent from
the carrier, the supported successor construction omits one fresh parameter
instance; a body truth bridge at that level-growing successor refutes recursive
forcing of the universal. -/
theorem not_recursiveForces_all_of_not_mem {W : World Const} {m k : Nat}
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) (m + 1))
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hm : W.level ≤ m)
    (hφfresh : NoConstOccurrence (param σ (Nat.pair m k) : WithParams Const σ) φ)
    (hφfuture : ∀ (τ : Ty Base) (r j : Nat), m + 1 ≤ r →
      NoConstOccurrence (param τ (Nat.pair r j) : WithParams Const τ) φ)
    (hBody : ∀ V : World Const, LevelLe W V → ∀ t : ClosedTerm (WithParams Const) σ,
      RecursiveForcesOpen V φ (singleEnv t) ↔ Forces V (instantiate (Base := Base) t φ))
    (hNotAll : (.all φ : ClosedFormula (WithParams Const)) ∉ W.carrier) :
    ¬ RecursiveForces W (.all φ : ClosedFormula (WithParams Const)) := by
  intro hRec
  obtain ⟨V, _, hWV, hInstNot⟩ :=
    exists_level_successor_for_all W (m := m) (k := k) S hm hφfresh hφfuture hNotAll
  exact hInstNot ((hBody V hWV (.const (param σ (Nat.pair m k)))).mp
    ((recursiveForces_all_open.mp hRec) V hWV.2 (.const (param σ (Nat.pair m k)))))

/-- Local universal truth step assembled from the raw successor construction.
The same body bridge handles ordinary recursive successors and the
level-growing counterworld used for refutation. -/
theorem closedTruthAt_all_of_raw_refutation {W : World Const} {m k : Nat}
    (S : ClosedTheorySet.RawAlternatingStageScheduler (Base := Base) (Const := Const) (m + 1))
    {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hm : W.level ≤ m)
    (hφfresh : NoConstOccurrence (param σ (Nat.pair m k) : WithParams Const σ) φ)
    (hφfuture : ∀ (τ : Ty Base) (r j : Nat), m + 1 ≤ r →
      NoConstOccurrence (param τ (Nat.pair r j) : WithParams Const τ) φ)
    (hBody : BodyClosedTruthBridge W φ) :
    ClosedTruthAt W (.all φ : ClosedFormula (WithParams Const)) := by
  constructor
  · intro hRec
    by_contra hNotAll
    exact not_recursiveForces_all_of_not_mem S hm hφfresh hφfuture
      (fun V hWV t => hBody V hWV.2 t) hNotAll hRec
  · intro hAll
    exact recursiveForces_all_open.mpr fun V hWV t =>
      (hBody V hWV t).mpr (SupportedCanonicalMembership.all_elim_mem (W := V) t (hWV hAll))

/-- Universal truth above a world, using the raw successor construction at
each ordinary successor whose level is known not to decrease. -/
theorem closedTruthAbove_all_of_raw_refutation
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]}
    (hLevel : ∀ V : World Const, Le W V → W.level ≤ V.level)
    (hSupport : SupportedAt W (.all φ : ClosedFormula (WithParams Const)))
    (hBody : BodyClosedTruthBridge W φ) :
    ClosedTruthAbove W (.all φ : ClosedFormula (WithParams Const)) := by
  intro V hWV
  have hφLevel : maxParam φ ≤ V.level :=
    supported_all_body (supportedAt_mono ⟨hLevel V hWV, hWV⟩ hSupport)
  exact closedTruthAt_all_of_raw_refutation (P.scheduler (V.level + 1))
    (m := V.level) (k := 0) (Nat.le_refl _)
    (noConstOccurrence_param_of_ge (Nat.pair V.level 0) φ
      (Nat.le_trans hφLevel (Nat.left_le_pair V.level 0)))
    (fun _ r j hVr => noConstOccurrence_param_of_ge (Nat.pair r j) φ
      (Nat.le_trans (by omega) (Nat.left_le_pair r j)))
    (bodyClosedTruthBridge_mono hWV hBody)

/-- The global invariant needed to use level-supported local clauses along the
ordinary carrier preorder.  Canonical frames are expected to supply this once,
rather than every connective reproving it. -/
def CarrierLevelMonotone : Prop :=
  ∀ {W V : World Const}, Le W V → W.level ≤ V.level

/-- Disjunction truth above a world from level support and global level
monotonicity. -/
theorem closedTruthAbove_or_of_levelOpenSupportedAbove
    (P : SchedulerProvider (Base := Base) Const)
    (hLeLevel : CarrierLevelMonotone (Base := Base) (Const := Const))
    {W : World Const} {φ ψ : ClosedFormula (WithParams Const)}
    (hφ : OpenTruthSupport W φ) (hψ : OpenTruthSupport W ψ)
    (hOr : LevelOpenSupportedAbove W (.or φ ψ)) : ClosedTruthAbove W (.or φ ψ) :=
  fun _ hWV => closedTruthAt_or_of_levelOpenSupportedAbove P (fun _ hVU => hLeLevel hVU)
    (openTruthSupport_mono hWV φ hφ) (openTruthSupport_mono hWV ψ hψ)
    (levelOpenSupportedAbove_mono ⟨hLeLevel hWV, hWV⟩ hOr)

/-- Existential truth above a world from level support and global level
monotonicity. -/
theorem closedTruthAbove_ex_of_levelOpenSupportedAbove
    (P : SchedulerProvider (Base := Base) Const)
    (hLeLevel : CarrierLevelMonotone (Base := Base) (Const := Const))
    {W : World Const} {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hφ : OpenTruthSupport W φ)
    (hEx : LevelOpenSupportedAbove W (.ex φ : ClosedFormula (WithParams Const))) :
    ClosedTruthAbove W (.ex φ : ClosedFormula (WithParams Const)) :=
  fun _ hWV => closedTruthAt_ex_of_levelOpenSupportedAbove P (fun _ hVU => hLeLevel hVU)
    (openTruthSupport_mono hWV φ hφ) (levelOpenSupportedAbove_mono ⟨hLeLevel hWV, hWV⟩ hEx)

/-- Supported implication truth above a world, packaged for the closed truth
induction interface. -/
theorem closedTruthAbove_imp_of_support_raw_refutation
    (P : SchedulerProvider (Base := Base) Const)
    (hLeLevel : CarrierLevelMonotone (Base := Base) (Const := Const))
    {W : World Const} {φ ψ : ClosedFormula (WithParams Const)}
    (hSupport : SupportedAt W (.imp φ ψ))
    (hφ : OpenTruthSupport W φ) (hψ : OpenTruthSupport W ψ) :
    ClosedTruthAbove W (.imp φ ψ) :=
  closedTruthAbove_imp_of_raw_refutation P (fun _ hWV => hLeLevel hWV) hSupport
    (closedTruthAbove_of_support P hφ) (closedTruthAbove_of_support P hψ)

/-- Supported universal truth above a world, packaged for the closed truth
induction interface. -/
theorem closedTruthAbove_all_of_support_raw_refutation
    (P : SchedulerProvider (Base := Base) Const)
    (hLeLevel : CarrierLevelMonotone (Base := Base) (Const := Const))
    {W : World Const} {σ : Ty Base} {φ : Formula (WithParams Const) [σ]}
    (hSupport : SupportedAt W (.all φ : ClosedFormula (WithParams Const)))
    (hφ : OpenTruthSupport W φ) :
    ClosedTruthAbove W (.all φ : ClosedFormula (WithParams Const)) :=
  closedTruthAbove_all_of_raw_refutation P (fun _ hWV => hLeLevel hWV) hSupport
    (bodyClosedTruthBridge_of_support P hφ)

theorem closedTruthAt_ex_supported {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]}
    (hSupport : SupportedAt W (.ex φ : ClosedFormula (WithParams Const)))
    (hBody : ∀ V : World Const, Le W V → ∀ t : ClosedTerm (WithParams Const) σ,
      RecursiveForcesOpen V φ (singleEnv t) ↔ Forces V (instantiate (Base := Base) t φ)) :
    ClosedTruthAt W (.ex φ : ClosedFormula (WithParams Const)) :=
  recursiveForces_iff_forces_ex_supported hSupport hBody

theorem levelClosedTruthAbove_ex_supported {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]}
    (hSupport : SupportedAt W (.ex φ : ClosedFormula (WithParams Const)))
    (hBody : ∀ V : World Const, Le W V → ∀ t : ClosedTerm (WithParams Const) σ,
      RecursiveForcesOpen V φ (singleEnv t) ↔ Forces V (instantiate (Base := Base) t φ)) :
    LevelClosedTruthAbove W (.ex φ : ClosedFormula (WithParams Const)) :=
  fun _ hWV => closedTruthAt_ex_supported (supportedAt_mono hWV hSupport)
    (fun U hVU t => hBody U (le_trans hWV.2 hVU) t)

theorem closedTruthAt_all_of_bodyBridge
    (P : SchedulerProvider (Base := Base) Const) {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]} (hBody : BodyClosedTruthBridge W φ) :
    ClosedTruthAt W (.all φ : ClosedFormula (WithParams Const)) :=
  closedTruthAt_all P hBody

theorem closedTruthAt_ex_supported_of_bodyBridge {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]}
    (hSupport : SupportedAt W (.ex φ : ClosedFormula (WithParams Const)))
    (hBody : BodyClosedTruthBridge W φ) :
    ClosedTruthAt W (.ex φ : ClosedFormula (WithParams Const)) :=
  closedTruthAt_ex_supported hSupport hBody

theorem levelClosedTruthAbove_ex_supported_of_bodyBridge {W : World Const} {σ : Ty Base}
    {φ : Formula (WithParams Const) [σ]}
    (hSupport : SupportedAt W (.ex φ : ClosedFormula (WithParams Const)))
    (hBody : BodyClosedTruthBridge W φ) :
    LevelClosedTruthAbove W (.ex φ : ClosedFormula (WithParams Const)) :=
  levelClosedTruthAbove_ex_supported hSupport hBody

theorem closedTruthAt_all_prop_var_recursive {W : World Const}
    (hTruth : ∀ V : World Const, Le W V → ∀ t : ClosedFormula (WithParams Const),
      ClosedTruthAt V t) :
    RecursiveForces W (.all (.var .vz) : ClosedFormula (WithParams Const)) ↔
      ∀ V : World Const, Le W V → ∀ t : ClosedFormula (WithParams Const),
        RecursiveForces V
          (instantiate (Base := Base) t (.var .vz : Formula (WithParams Const) [propTy])) :=
  recursiveForces_all_prop_var_recursive_of_truth hTruth

theorem bodyClosedTruthBridge_prop_var {W : World Const} :
    BodyClosedTruthBridge W (.var .vz : Formula (WithParams Const) [propTy]) :=
  fun V _ t => by
    simpa [instantiate, subst, Subst.single] using
      recursiveForcesOpen_prop_var_extend_empty (W := V) t

end SupportedCanonicalFrame

end KripkeHenkin

end Mettapedia.Logic.HOL
