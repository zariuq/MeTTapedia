module

public import Mettapedia.Logic.HOL.BetaEtaNormalization

/-!
# HOL strong-normalization bridge for Megalodon's compiled kernel

Reuses `Mettapedia.Logic.HOL.BetaNormalization.stronglyNormalizing` directly (without duplicating
Tait reducibility) to provide two well-founded induction tools for `RuleModuleLazyConv.lean`:

1. **`acc_stepOrSub` / `acc_stepOrSub_pair`**: well-foundedness of one-step HOL `β`-reduction
   combined with strict subterm descent modulo renaming (`StepOrSub`), and its symmetric pair
   extension (`SymPair StepOrSub`).
2. **`simpleEta` / `fullEta` / `fullEtaNeu`**: total recursive η-long expansion on intrinsically
   typed `HOL.Term`s satisfying:
   - `fullEta_lamNeu`: `fullEta t = .lam (fullEta (.app (weaken t) (.var .vz)))` for every
     neutral term `t` of arrow type;
   - `fullEta_of_betaStep`: every `BetaStep s t` maps to a non-empty `BetaStep+` sequence
     `TransGen Reduces (fullEta s) (fullEta t)`;
   - `stepOrSub_fullEta_app_arg`: every spine argument `fullEta x` is strictly smaller than
     `fullEta (.app f x)` in `StepOrSub`.

Together, these power both termination of `TmNf` (discharging `NormalizingGenEnv`) and totality /
completeness of `ConvLazy` in `RuleModuleLazyConv.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.RuleModuleHolBridge

open Mettapedia.Logic.HOL
open Mettapedia.Logic.HOL.ContextualTrinity (BetaStep)
open Mettapedia.Logic.HOL.BetaNormalization (Reduces ReducesStar)

universe u v

variable {Base : Type u} {Const : Ty Base → Type v}

/-! ## Section 1: Congruence helpers for `Reduces` and `ReducesStar` -/

theorem reduces_appFun {Γ : Ctx Base} {σ τ : Ty Base}
    {f f' : Term Const Γ (σ ⇒ τ)} (x : Term Const Γ σ)
    (h : Reduces f f') : Reduces (.app f x) (.app f' x) :=
  let ⟨s⟩ := h; ⟨.appFun x s⟩

theorem reduces_appArg {Γ : Ctx Base} {σ τ : Ty Base}
    (f : Term Const Γ (σ ⇒ τ)) {x x' : Term Const Γ σ}
    (h : Reduces x x') : Reduces (.app f x) (.app f x') :=
  let ⟨s⟩ := h; ⟨.appArg f s⟩

theorem reduces_lam {Γ : Ctx Base} {σ τ : Ty Base}
    {b b' : Term Const (σ :: Γ) τ}
    (h : Reduces b b') : Reduces (.lam b) (.lam b') :=
  let ⟨s⟩ := h; ⟨.lam s⟩

theorem reduces_impLeft {Γ : Ctx Base} {p p' : Formula Const Γ} (q : Formula Const Γ)
    (h : Reduces p p') : Reduces (.imp p q) (.imp p' q) :=
  let ⟨s⟩ := h; ⟨.impLeft q s⟩

theorem reduces_impRight {Γ : Ctx Base} (p : Formula Const Γ) {q q' : Formula Const Γ}
    (h : Reduces q q') : Reduces (.imp p q) (.imp p q') :=
  let ⟨s⟩ := h; ⟨.impRight p s⟩

theorem reduces_all {Γ : Ctx Base} {σ : Ty Base} {b b' : Formula Const (σ :: Γ)}
    (h : Reduces b b') : Reduces (.all b) (.all b') :=
  let ⟨s⟩ := h; ⟨.all s⟩

theorem reduces_andLeft {Γ : Ctx Base} {p p' : Formula Const Γ} (q : Formula Const Γ)
    (h : Reduces p p') : Reduces (.and p q) (.and p' q) :=
  let ⟨s⟩ := h; ⟨.andLeft q s⟩

theorem reduces_andRight {Γ : Ctx Base} (p : Formula Const Γ) {q q' : Formula Const Γ}
    (h : Reduces q q') : Reduces (.and p q) (.and p q') :=
  let ⟨s⟩ := h; ⟨.andRight p s⟩

theorem reduces_orLeft {Γ : Ctx Base} {p p' : Formula Const Γ} (q : Formula Const Γ)
    (h : Reduces p p') : Reduces (.or p q) (.or p' q) :=
  let ⟨s⟩ := h; ⟨.orLeft q s⟩

theorem reduces_orRight {Γ : Ctx Base} (p : Formula Const Γ) {q q' : Formula Const Γ}
    (h : Reduces q q') : Reduces (.or p q) (.or p q') :=
  let ⟨s⟩ := h; ⟨.orRight p s⟩

theorem reduces_not {Γ : Ctx Base} {p p' : Formula Const Γ}
    (h : Reduces p p') : Reduces (.not p) (.not p') :=
  let ⟨s⟩ := h; ⟨.not s⟩

theorem reduces_eqLeft {Γ : Ctx Base} {τ : Ty Base} {l l' : Term Const Γ τ} (r : Term Const Γ τ)
    (h : Reduces l l') : Reduces (.eq l r) (.eq l' r) :=
  let ⟨s⟩ := h; ⟨.eqLeft r s⟩

theorem reduces_eqRight {Γ : Ctx Base} {τ : Ty Base} (l : Term Const Γ τ) {r r' : Term Const Γ τ}
    (h : Reduces r r') : Reduces (.eq l r) (.eq l r') :=
  let ⟨s⟩ := h; ⟨.eqRight l s⟩

theorem reduces_ex {Γ : Ctx Base} {σ : Ty Base} {b b' : Formula Const (σ :: Γ)}
    (h : Reduces b b') : Reduces (.ex b) (.ex b') :=
  let ⟨s⟩ := h; ⟨.ex s⟩

theorem reducesStar_appFun {Γ : Ctx Base} {σ τ : Ty Base}
    {f f' : Term Const Γ (σ ⇒ τ)} (x : Term Const Γ σ)
    (h : ReducesStar f f') : ReducesStar (.app f x) (.app f' x) :=
  h.lift (fun t => Term.app t x) (fun _ _ hs => reduces_appFun x hs)

theorem reducesStar_appArg {Γ : Ctx Base} {σ τ : Ty Base}
    (f : Term Const Γ (σ ⇒ τ)) {x x' : Term Const Γ σ}
    (h : ReducesStar x x') : ReducesStar (.app f x) (.app f x') :=
  h.lift (fun t => Term.app f t) (fun _ _ hs => reduces_appArg f hs)

theorem reducesStar_app {Γ : Ctx Base} {σ τ : Ty Base}
    {f f' : Term Const Γ (σ ⇒ τ)} {x x' : Term Const Γ σ}
    (hf : ReducesStar f f') (hx : ReducesStar x x') :
    ReducesStar (.app f x) (.app f' x') :=
  (reducesStar_appFun x hf).trans (reducesStar_appArg f' hx)

theorem reducesStar_lam {Γ : Ctx Base} {σ τ : Ty Base}
    {b b' : Term Const (σ :: Γ) τ}
    (h : ReducesStar b b') : ReducesStar (.lam b) (.lam b') :=
  h.lift Term.lam (fun _ _ hs => reduces_lam hs)

theorem reducesStar_imp {Γ : Ctx Base} {p p' q q' : Formula Const Γ}
    (hp : ReducesStar p p') (hq : ReducesStar q q') :
    ReducesStar (.imp p q) (.imp p' q') :=
  (hp.lift (fun t => Term.imp t q) (fun _ _ hs => reduces_impLeft q hs)).trans
    (hq.lift (fun t => Term.imp p' t) (fun _ _ hs => reduces_impRight p' hs))

theorem reducesStar_all {Γ : Ctx Base} {σ : Ty Base} {b b' : Formula Const (σ :: Γ)}
    (h : ReducesStar b b') : ReducesStar (.all b) (.all b') :=
  h.lift Term.all (fun _ _ hs => reduces_all hs)

theorem reducesStar_and {Γ : Ctx Base} {p p' q q' : Formula Const Γ}
    (hp : ReducesStar p p') (hq : ReducesStar q q') :
    ReducesStar (.and p q) (.and p' q') :=
  (hp.lift (fun t => Term.and t q) (fun _ _ hs => reduces_andLeft q hs)).trans
    (hq.lift (fun t => Term.and p' t) (fun _ _ hs => reduces_andRight p' hs))

theorem reducesStar_or {Γ : Ctx Base} {p p' q q' : Formula Const Γ}
    (hp : ReducesStar p p') (hq : ReducesStar q q') :
    ReducesStar (.or p q) (.or p' q') :=
  (hp.lift (fun t => Term.or t q) (fun _ _ hs => reduces_orLeft q hs)).trans
    (hq.lift (fun t => Term.or p' t) (fun _ _ hs => reduces_orRight p' hs))

theorem reducesStar_not {Γ : Ctx Base} {p p' : Formula Const Γ}
    (h : ReducesStar p p') : ReducesStar (.not p) (.not p') :=
  h.lift Term.not (fun _ _ hs => reduces_not hs)

theorem reducesStar_eq {Γ : Ctx Base} {τ : Ty Base} {l l' r r' : Term Const Γ τ}
    (hl : ReducesStar l l') (hr : ReducesStar r r') :
    ReducesStar (.eq l r) (.eq l' r') :=
  (hl.lift (fun t => Term.eq t r) (fun _ _ hs => reduces_eqLeft r hs)).trans
    (hr.lift (fun t => Term.eq l' t) (fun _ _ hs => reduces_eqRight l' hs))

theorem reducesStar_ex {Γ : Ctx Base} {σ : Ty Base} {b b' : Formula Const (σ :: Γ)}
    (h : ReducesStar b b') : ReducesStar (.ex b) (.ex b') :=
  h.lift Term.ex (fun _ _ hs => reduces_ex hs)

theorem reducesPlus_appFun {Γ : Ctx Base} {σ τ : Ty Base}
    {f f' : Term Const Γ (σ ⇒ τ)} (x : Term Const Γ σ)
    (h : Relation.TransGen Reduces f f') : Relation.TransGen Reduces (.app f x) (.app f' x) :=
  h.lift (fun t => Term.app t x) (fun _ _ hs => reduces_appFun x hs)

theorem reducesPlus_appArg {Γ : Ctx Base} {σ τ : Ty Base}
    (f : Term Const Γ (σ ⇒ τ)) {x x' : Term Const Γ σ}
    (h : Relation.TransGen Reduces x x') : Relation.TransGen Reduces (.app f x) (.app f x') :=
  h.lift (fun t => Term.app f t) (fun _ _ hs => reduces_appArg f hs)

theorem reducesPlus_lam {Γ : Ctx Base} {σ τ : Ty Base}
    {b b' : Term Const (σ :: Γ) τ}
    (h : Relation.TransGen Reduces b b') : Relation.TransGen Reduces (.lam b) (.lam b') :=
  h.lift Term.lam (fun _ _ hs => reduces_lam hs)

theorem reducesPlus_impLeft {Γ : Ctx Base} {p p' : Formula Const Γ} (q : Formula Const Γ)
    (h : Relation.TransGen Reduces p p') : Relation.TransGen Reduces (.imp p q) (.imp p' q) :=
  h.lift (fun t => Term.imp t q) (fun _ _ hs => reduces_impLeft q hs)

theorem reducesPlus_impRight {Γ : Ctx Base} (p : Formula Const Γ) {q q' : Formula Const Γ}
    (h : Relation.TransGen Reduces q q') : Relation.TransGen Reduces (.imp p q) (.imp p q') :=
  h.lift (fun t => Term.imp p t) (fun _ _ hs => reduces_impRight p hs)

theorem reducesPlus_all {Γ : Ctx Base} {σ : Ty Base} {b b' : Formula Const (σ :: Γ)}
    (h : Relation.TransGen Reduces b b') : Relation.TransGen Reduces (.all b) (.all b') :=
  h.lift Term.all (fun _ _ hs => reduces_all hs)

theorem reducesPlus_andLeft {Γ : Ctx Base} {p p' : Formula Const Γ} (q : Formula Const Γ)
    (h : Relation.TransGen Reduces p p') : Relation.TransGen Reduces (.and p q) (.and p' q) :=
  h.lift (fun t => Term.and t q) (fun _ _ hs => reduces_andLeft q hs)

theorem reducesPlus_andRight {Γ : Ctx Base} (p : Formula Const Γ) {q q' : Formula Const Γ}
    (h : Relation.TransGen Reduces q q') : Relation.TransGen Reduces (.and p q) (.and p q') :=
  h.lift (fun t => Term.and p t) (fun _ _ hs => reduces_andRight p hs)

theorem reducesPlus_orLeft {Γ : Ctx Base} {p p' : Formula Const Γ} (q : Formula Const Γ)
    (h : Relation.TransGen Reduces p p') : Relation.TransGen Reduces (.or p q) (.or p' q) :=
  h.lift (fun t => Term.or t q) (fun _ _ hs => reduces_orLeft q hs)

theorem reducesPlus_orRight {Γ : Ctx Base} (p : Formula Const Γ) {q q' : Formula Const Γ}
    (h : Relation.TransGen Reduces q q') : Relation.TransGen Reduces (.or p q) (.or p q') :=
  h.lift (fun t => Term.or p t) (fun _ _ hs => reduces_orRight p hs)

theorem reducesPlus_not {Γ : Ctx Base} {p p' : Formula Const Γ}
    (h : Relation.TransGen Reduces p p') : Relation.TransGen Reduces (.not p) (.not p') :=
  h.lift Term.not (fun _ _ hs => reduces_not hs)

theorem reducesPlus_eqLeft {Γ : Ctx Base} {τ : Ty Base} {l l' : Term Const Γ τ} (r : Term Const Γ τ)
    (h : Relation.TransGen Reduces l l') : Relation.TransGen Reduces (.eq l r) (.eq l' r) :=
  h.lift (fun t => Term.eq t r) (fun _ _ hs => reduces_eqLeft r hs)

theorem reducesPlus_eqRight {Γ : Ctx Base} {τ : Ty Base} (l : Term Const Γ τ) {r r' : Term Const Γ τ}
    (h : Relation.TransGen Reduces r r') : Relation.TransGen Reduces (.eq l r) (.eq l r') :=
  h.lift (fun t => Term.eq l t) (fun _ _ hs => reduces_eqRight l hs)

theorem reducesPlus_ex {Γ : Ctx Base} {σ : Ty Base} {b b' : Formula Const (σ :: Γ)}
    (h : Relation.TransGen Reduces b b') : Relation.TransGen Reduces (.ex b) (.ex b') :=
  h.lift Term.ex (fun _ _ hs => reduces_ex hs)

/-! ## Section 2: Well-foundedness of `β`-reduction + strict subterm modulo renaming -/

/-- A context- and type-indexed HOL term packed into a sigma node. -/
abbrev HolNode (Base : Type u) (Const : Ty Base → Type v) :=
  Σ (Γ : Ctx Base) (τ : Ty Base), Term Const Γ τ

/-- Direct immediate subterm relation on `HolNode`. -/
inductive ImmediateSub : HolNode Base Const → HolNode Base Const → Prop where
  | appFun {Γ : Ctx Base} {σ τ : Ty Base} (f : Term Const Γ (σ ⇒ τ)) (x : Term Const Γ σ) :
      ImmediateSub ⟨Γ, σ ⇒ τ, f⟩ ⟨Γ, τ, .app f x⟩
  | appArg {Γ : Ctx Base} {σ τ : Ty Base} (f : Term Const Γ (σ ⇒ τ)) (x : Term Const Γ σ) :
      ImmediateSub ⟨Γ, σ, x⟩ ⟨Γ, τ, .app f x⟩
  | lam {Γ : Ctx Base} {σ τ : Ty Base} (b : Term Const (σ :: Γ) τ) :
      ImmediateSub ⟨σ :: Γ, τ, b⟩ ⟨Γ, σ ⇒ τ, .lam b⟩
  | andLeft {Γ : Ctx Base} (p q : Formula Const Γ) :
      ImmediateSub ⟨Γ, propTy, p⟩ ⟨Γ, propTy, .and p q⟩
  | andRight {Γ : Ctx Base} (p q : Formula Const Γ) :
      ImmediateSub ⟨Γ, propTy, q⟩ ⟨Γ, propTy, .and p q⟩
  | orLeft {Γ : Ctx Base} (p q : Formula Const Γ) :
      ImmediateSub ⟨Γ, propTy, p⟩ ⟨Γ, propTy, .or p q⟩
  | orRight {Γ : Ctx Base} (p q : Formula Const Γ) :
      ImmediateSub ⟨Γ, propTy, q⟩ ⟨Γ, propTy, .or p q⟩
  | impLeft {Γ : Ctx Base} (p q : Formula Const Γ) :
      ImmediateSub ⟨Γ, propTy, p⟩ ⟨Γ, propTy, .imp p q⟩
  | impRight {Γ : Ctx Base} (p q : Formula Const Γ) :
      ImmediateSub ⟨Γ, propTy, q⟩ ⟨Γ, propTy, .imp p q⟩
  | not {Γ : Ctx Base} (p : Formula Const Γ) :
      ImmediateSub ⟨Γ, propTy, p⟩ ⟨Γ, propTy, .not p⟩
  | eqLeft {Γ : Ctx Base} {τ : Ty Base} (l r : Term Const Γ τ) :
      ImmediateSub ⟨Γ, τ, l⟩ ⟨Γ, propTy, .eq l r⟩
  | eqRight {Γ : Ctx Base} {τ : Ty Base} (l r : Term Const Γ τ) :
      ImmediateSub ⟨Γ, τ, r⟩ ⟨Γ, propTy, .eq l r⟩
  | all {Γ : Ctx Base} {σ : Ty Base} (b : Formula Const (σ :: Γ)) :
      ImmediateSub ⟨σ :: Γ, propTy, b⟩ ⟨Γ, propTy, .all b⟩
  | ex {Γ : Ctx Base} {σ : Ty Base} (b : Formula Const (σ :: Γ)) :
      ImmediateSub ⟨σ :: Γ, propTy, b⟩ ⟨Γ, propTy, .ex b⟩

theorem nodeCount_rename {Γ Δ : Ctx Base} {τ : Ty Base}
    (ρ : Rename Base Γ Δ) (t : Term Const Γ τ) :
    Term.nodeCount (rename ρ t) = Term.nodeCount t := by
  induction t generalizing Δ with
  | var _ | const _ | top | bot => rfl
  | app _ _ ihf ihx => simp [rename, Term.nodeCount, ihf, ihx]
  | lam _ ih | all _ ih | ex _ ih | not _ ih => simp [rename, Term.nodeCount, ih]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 | eq _ _ ih1 ih2 =>
      simp [rename, Term.nodeCount, ih1, ih2]

theorem immediateSub_nodeCount_lt {s t : HolNode Base Const} (h : ImmediateSub s t) :
    Term.nodeCount s.2.2 < Term.nodeCount t.2.2 := by
  cases h <;> simp [Term.nodeCount] <;> omega

theorem immediateSub_lift_reduces {Γ₁ Γ₂ : Ctx Base} {τ₁ τ₂ : Ty Base}
    {s s' : Term Const Γ₁ τ₁} {t : Term Const Γ₂ τ₂}
    (h : ImmediateSub ⟨Γ₁, τ₁, s⟩ ⟨Γ₂, τ₂, t⟩) (hred : Reduces s s') :
    ∃ t', Reduces t t' ∧ ImmediateSub ⟨Γ₁, τ₁, s'⟩ ⟨Γ₂, τ₂, t'⟩ := by
  cases h with
  | appFun _ x => exact ⟨.app s' x, reduces_appFun x hred, .appFun s' x⟩
  | appArg f _ => exact ⟨.app f s', reduces_appArg f hred, .appArg f s'⟩
  | lam _ => exact ⟨.lam s', reduces_lam hred, .lam s'⟩
  | andLeft _ q => exact ⟨.and s' q, reduces_andLeft q hred, .andLeft s' q⟩
  | andRight p _ => exact ⟨.and p s', reduces_andRight p hred, .andRight p s'⟩
  | orLeft _ q => exact ⟨.or s' q, reduces_orLeft q hred, .orLeft s' q⟩
  | orRight p _ => exact ⟨.or p s', reduces_orRight p hred, .orRight p s'⟩
  | impLeft _ q => exact ⟨.imp s' q, reduces_impLeft q hred, .impLeft s' q⟩
  | impRight p _ => exact ⟨.imp p s', reduces_impRight p hred, .impRight p s'⟩
  | not _ => exact ⟨.not s', reduces_not hred, .not s'⟩
  | eqLeft _ r => exact ⟨.eq s' r, reduces_eqLeft r hred, .eqLeft s' r⟩
  | eqRight l _ => exact ⟨.eq l s', reduces_eqRight l hred, .eqRight l s'⟩
  | all _ => exact ⟨.all s', reduces_all hred, .all s'⟩
  | ex _ => exact ⟨.ex s', reduces_ex hred, .ex s'⟩

/-- Reflexive-transitive subterm relation modulo renaming: `RenSub s t` means some renamed copy of
`s` occurs as a (proper or improper) subterm of `t`. -/
inductive RenSub : HolNode Base Const → HolNode Base Const → Prop where
  | refl {Γ Δ : Ctx Base} {τ : Ty Base} (ρ : Rename Base Γ Δ) (u : Term Const Γ τ) :
      RenSub ⟨Γ, τ, u⟩ ⟨Δ, τ, rename ρ u⟩
  | step {s m t : HolNode Base Const} : RenSub s m → ImmediateSub m t → RenSub s t

theorem renSub_refl_id {Γ : Ctx Base} {τ : Ty Base} (t : Term Const Γ τ) :
    RenSub ⟨Γ, τ, t⟩ ⟨Γ, τ, t⟩ := by
  have h := RenSub.refl (Rename.id (Base := Base) (Γ := Γ)) t
  rwa [rename_id] at h

theorem renSub_nodeCount_le {s t : HolNode Base Const} (h : RenSub s t) :
    Term.nodeCount s.2.2 ≤ Term.nodeCount t.2.2 := by
  induction h with
  | refl ρ u => simp [nodeCount_rename]
  | step _ himm ih => exact Nat.le_trans ih (Nat.le_of_lt (immediateSub_nodeCount_lt himm))

theorem renSub_rename_right {Γ₁ Γ₂ Δ₂ : Ctx Base} {τ₁ τ₂ : Ty Base}
    {s : Term Const Γ₁ τ₁} {t : Term Const Γ₂ τ₂} (ρ : Rename Base Γ₂ Δ₂)
    (h : RenSub ⟨Γ₁, τ₁, s⟩ ⟨Γ₂, τ₂, t⟩) :
    RenSub ⟨Γ₁, τ₁, s⟩ ⟨Δ₂, τ₂, rename ρ t⟩ := by
  generalize hs : (⟨Γ₁, τ₁, s⟩ : HolNode Base Const) = sn at h
  generalize ht : (⟨Γ₂, τ₂, t⟩ : HolNode Base Const) = tn at h
  induction h generalizing Γ₂ Δ₂ τ₂ t with
  | refl ρ₁ u =>
      cases hs; cases ht
      have hcomp := RenSub.refl (fun {_τ} v => ρ (ρ₁ v)) s
      rwa [← rename_comp] at hcomp
  | @step sn0 m tn0 hrm himm ih =>
      subst hs; cases ht
      cases himm with
      | appFun f x => exact .step (ih ρ rfl rfl) (.appFun (rename ρ f) (rename ρ x))
      | appArg f x => exact .step (ih ρ rfl rfl) (.appArg (rename ρ f) (rename ρ x))
      | lam b => exact .step (ih (Rename.lift ρ) rfl rfl) (.lam (rename (Rename.lift ρ) b))
      | andLeft p q => exact .step (ih ρ rfl rfl) (.andLeft (rename ρ p) (rename ρ q))
      | andRight p q => exact .step (ih ρ rfl rfl) (.andRight (rename ρ p) (rename ρ q))
      | orLeft p q => exact .step (ih ρ rfl rfl) (.orLeft (rename ρ p) (rename ρ q))
      | orRight p q => exact .step (ih ρ rfl rfl) (.orRight (rename ρ p) (rename ρ q))
      | impLeft p q => exact .step (ih ρ rfl rfl) (.impLeft (rename ρ p) (rename ρ q))
      | impRight p q => exact .step (ih ρ rfl rfl) (.impRight (rename ρ p) (rename ρ q))
      | not p => exact .step (ih ρ rfl rfl) (.not (rename ρ p))
      | eqLeft l r => exact .step (ih ρ rfl rfl) (.eqLeft (rename ρ l) (rename ρ r))
      | eqRight l r => exact .step (ih ρ rfl rfl) (.eqRight (rename ρ l) (rename ρ r))
      | all b => exact .step (ih (Rename.lift ρ) rfl rfl) (.all (rename (Rename.lift ρ) b))
      | ex b => exact .step (ih (Rename.lift ρ) rfl rfl) (.ex (rename (Rename.lift ρ) b))

theorem renSub_trans {s m t : HolNode Base Const}
    (h1 : RenSub s m) (h2 : RenSub m t) : RenSub s t := by
  induction h2 with
  | refl ρ _ =>
      rcases s with ⟨Γ₁, τ₁, u⟩
      exact renSub_rename_right ρ h1
  | step _ himm ih => exact .step (ih h1) himm

theorem renSub_lift_reduces {Γ₁ Γ₂ : Ctx Base} {τ₁ τ₂ : Ty Base}
    {s s' : Term Const Γ₁ τ₁} {t : Term Const Γ₂ τ₂}
    (h : RenSub ⟨Γ₁, τ₁, s⟩ ⟨Γ₂, τ₂, t⟩) (hred : Reduces s s') :
    ∃ t', Reduces t t' ∧ RenSub ⟨Γ₁, τ₁, s'⟩ ⟨Γ₂, τ₂, t'⟩ := by
  generalize hs : (⟨Γ₁, τ₁, s⟩ : HolNode Base Const) = sn at h
  generalize ht : (⟨Γ₂, τ₂, t⟩ : HolNode Base Const) = tn at h
  induction h generalizing Γ₂ τ₂ t with
  | refl ρ u =>
      cases hs; cases ht
      exact ⟨rename ρ s', BetaNormalization.reduces_rename ρ hred, .refl ρ s'⟩
  | @step sn0 m tn0 hrm himm ih =>
      subst hs; cases ht
      rcases m with ⟨Γm, τm, tm⟩
      obtain ⟨tm', hredm, hrm'⟩ := ih rfl rfl
      obtain ⟨t', hredt, himm'⟩ := immediateSub_lift_reduces himm hredm
      exact ⟨t', hredt, .step hrm' himm'⟩

/-- Combined well-founded step relation: either one `β`-step, or descending to a strict subterm
modulo renaming. Argument order matches `Acc`: `StepOrSub smaller larger`. -/
inductive StepOrSub : HolNode Base Const → HolNode Base Const → Prop where
  | beta {Γ : Ctx Base} {τ : Ty Base} {t t' : Term Const Γ τ} :
      Reduces t t' → StepOrSub ⟨Γ, τ, t'⟩ ⟨Γ, τ, t⟩
  | sub {s m t : HolNode Base Const} :
      RenSub s m → ImmediateSub m t → StepOrSub s t

theorem stepOrSub_of_immediate {s t : HolNode Base Const} (h : ImmediateSub s t) :
    StepOrSub s t := by
  rcases s with ⟨Γ, τ, u⟩
  exact .sub (renSub_refl_id u) h

theorem stepOrSub_of_reducesPlus {Γ : Ctx Base} {τ : Ty Base}
    {t t' : Term Const Γ τ} (h : Relation.TransGen Reduces t t') :
    Relation.TransGen (StepOrSub (Base := Base) (Const := Const)) ⟨Γ, τ, t'⟩ ⟨Γ, τ, t⟩ := by
  induction h with
  | single hs => exact .single (.beta hs)
  | tail _ hs ih => exact .trans (.single (.beta hs)) ih

theorem acc_stepOrSub_of_reducesStar {Γ : Ctx Base} {τ : Ty Base}
    {t t' : Term Const Γ τ} (hacc : Acc (StepOrSub (Base := Base) (Const := Const)) ⟨Γ, τ, t⟩)
    (hstar : ReducesStar t t') :
    Acc (StepOrSub (Base := Base) (Const := Const)) ⟨Γ, τ, t'⟩ := by
  induction hstar with
  | refl => exact hacc
  | tail _ hs ih => exact ih.inv (.beta hs)

/-- Every HOL term is accessible under `StepOrSub` (reusing `BetaNormalization.stronglyNormalizing`
directly). -/
theorem acc_stepOrSub {Γ : Ctx Base} {τ : Ty Base} (t : Term Const Γ τ) :
    Acc (StepOrSub (Base := Base) (Const := Const)) ⟨Γ, τ, t⟩ := by
  have hmain : ∀ {Γ₀ : Ctx Base} {τ₀ : Ty Base} (u : Term Const Γ₀ τ₀),
      Acc (fun later earlier => Reduces earlier later) u →
      ∀ (n : Nat) (s : HolNode Base Const),
        Term.nodeCount s.2.2 ≤ n → RenSub s ⟨Γ₀, τ₀, u⟩ →
        Acc (StepOrSub (Base := Base) (Const := Const)) s := by
    intro Γ₀ τ₀ u hacc
    induction hacc with
    | intro u _ ih_beta =>
      intro n
      induction n with
      | zero =>
        intro s hle _
        have hpos : 0 < Term.nodeCount s.2.2 := by
          rcases s with ⟨_, _, tm⟩; cases tm <;> simp [Term.nodeCount]
        omega
      | succ k ih_sz =>
        intro s hle hsub
        refine Acc.intro s (fun s' hstep => ?_)
        cases hstep with
        | @beta Γ' τ' _ t' hred =>
          obtain ⟨u', hredu, hsub'⟩ := renSub_lift_reduces hsub hred
          exact ih_beta u' hredu (Term.nodeCount t') ⟨Γ', τ', t'⟩ (Nat.le_refl _) hsub'
        | sub hrm himm =>
          have hlt1 := renSub_nodeCount_le hrm
          have hlt2 := immediateSub_nodeCount_lt himm
          have hsub' : RenSub s' ⟨Γ₀, τ₀, u⟩ :=
            renSub_trans hrm (renSub_trans (.step (renSub_refl_id _) himm) hsub)
          exact ih_sz s' (by omega) hsub'
  exact hmain t (BetaNormalization.stronglyNormalizing t)
    (Term.nodeCount t) ⟨Γ, τ, t⟩ (Nat.le_refl _) (renSub_refl_id t)

/-- Symmetric pair order: at least one component strictly decreases, and the other either stays
equal or strictly decreases. -/
inductive SymPair {α : Type*} (R : α → α → Prop) : α × α → α × α → Prop where
  | left {a' a b : α} : R a' a → SymPair R (a', b) (a, b)
  | right {a b' b : α} : R b' b → SymPair R (a, b') (a, b)
  | both {a' a b' b : α} : R a' a → R b' b → SymPair R (a', b') (a, b)

theorem acc_symPair {α : Type*} {R : α → α → Prop}
    {a b : α} (ha : Acc R a) (hb : Acc R b) : Acc (SymPair R) (a, b) := by
  induction ha generalizing b with
  | intro a _ iha =>
    induction hb with
    | intro b hb_inv ihb =>
      refine Acc.intro (a, b) (fun p hp => ?_)
      cases hp with
      | left h => exact iha _ h (Acc.intro b hb_inv)
      | right h => exact ihb _ h
      | both h1 h2 => exact iha _ h1 (hb_inv _ h2)

theorem acc_stepOrSub_pair (a b : HolNode Base Const) :
    Acc (SymPair (StepOrSub (Base := Base) (Const := Const))) (a, b) :=
  acc_symPair (acc_stepOrSub a.2.2) (acc_stepOrSub b.2.2)

/-! ## Section 3: Total recursive η-long expansion (`simpleEta`, `fullEta`, `fullEtaNeu`) -/

/-- Type size for well-founded induction on `Ty Base`. -/
def tySize : Ty Base → Nat
  | .prop => 1
  | .base _ => 1
  | .arr σ τ => 1 + tySize σ + tySize τ

/-- Non-arrow (base or proposition) type predicate. -/
def IsBaseTy : Ty Base → Prop
  | .prop => True
  | .base _ => True
  | .arr _ _ => False

/-- Wrap a term in its full outer η-expansion driven by type `τ`. -/
def simpleEta : (τ : Ty Base) → {Γ : Ctx Base} → Term Const Γ τ → Term Const Γ τ
  | .prop, _, t => t
  | .base _, _, t => t
  | .arr σ τ, _, t => .lam (simpleEta τ (.app (weaken t) (simpleEta σ (.var .vz))))

theorem rename_simpleEta (τ : Ty Base) {Γ Δ : Ctx Base} (ρ : Rename Base Γ Δ)
    (t : Term Const Γ τ) :
    rename ρ (simpleEta τ t) = simpleEta τ (rename ρ t) := by
  induction τ generalizing Γ Δ with
  | prop | base _ => rfl
  | arr σ τ ihσ ihτ =>
      simp only [simpleEta, rename]
      rw [ihτ]
      congr 1
      have hw : rename (Rename.lift (σ := σ) ρ) (weaken t) = weaken (rename ρ t) := by
        unfold weaken; rw [rename_comp, rename_comp]; rfl
      have hv : rename (Rename.lift (σ := σ) ρ) (simpleEta (Const := Const) σ (.var .vz)) =
          simpleEta (Const := Const) σ (.var .vz) := by
        rw [ihσ]; rfl
      simp only [rename, hw, hv]

theorem subst_simpleEta (τ : Ty Base) {Γ Δ : Ctx Base} (θ : Subst Const Γ Δ)
    (t : Term Const Γ τ) :
    subst θ (simpleEta τ t) = simpleEta τ (subst θ t) := by
  induction τ generalizing Γ Δ with
  | prop | base _ => rfl
  | arr σ τ ihσ ihτ =>
      simp only [simpleEta, subst]
      rw [ihτ]
      congr 1
      have hv : subst (Subst.lift (σ := σ) θ) (simpleEta σ (.var .vz)) = simpleEta σ (.var .vz) := by
        rw [ihσ]; rfl
      simp only [subst, subst_weaken, hv]

theorem simpleEta_reduces (τ : Ty Base) {Γ : Ctx Base} {s t : Term Const Γ τ}
    (h : Reduces s t) : Reduces (simpleEta τ s) (simpleEta τ t) := by
  induction τ generalizing Γ with
  | prop | base _ => exact h
  | arr σ τ _ ihτ =>
      simp only [simpleEta]
      exact reduces_lam (ihτ (reduces_appFun _ (BetaNormalization.reduces_rename Rename.weaken h)))

theorem simpleEta_reducesStar (τ : Ty Base) {Γ : Ctx Base} {s t : Term Const Γ τ}
    (h : ReducesStar s t) : ReducesStar (simpleEta τ s) (simpleEta τ t) :=
  h.lift (simpleEta τ) (fun _ _ hs => simpleEta_reduces τ hs)

theorem simpleEta_reducesPlus (τ : Ty Base) {Γ : Ctx Base} {s t : Term Const Γ τ}
    (h : Relation.TransGen Reduces s t) :
    Relation.TransGen Reduces (simpleEta τ s) (simpleEta τ t) :=
  h.lift (simpleEta τ) (fun _ _ hs => simpleEta_reduces τ hs)

theorem simpleEta_renSub (τ : Ty Base) {Γ : Ctx Base} (t : Term Const Γ τ) :
    RenSub ⟨Γ, τ, t⟩ ⟨Γ, τ, simpleEta τ t⟩ := by
  induction τ generalizing Γ with
  | prop | base _ => exact renSub_refl_id t
  | arr σ τ _ ihτ =>
      simp only [simpleEta]
      have h1 : RenSub ⟨Γ, σ ⇒ τ, t⟩ ⟨σ :: Γ, σ ⇒ τ, weaken t⟩ :=
        .refl Rename.weaken t
      have h2 : RenSub ⟨Γ, σ ⇒ τ, t⟩ ⟨σ :: Γ, τ, .app (weaken t) (simpleEta σ (.var .vz))⟩ :=
        .step h1 (.appFun _ _)
      have h3 := renSub_trans h2 (ihτ (.app (weaken t) (simpleEta σ (.var .vz))))
      exact .step h3 (.lam _)

theorem simpleEta_app_beta {Γ : Ctx Base} {σ τ : Ty Base}
    (u : Term Const Γ (σ ⇒ τ)) (arg : Term Const Γ σ) :
    Reduces (.app (simpleEta (σ ⇒ τ) u) arg) (simpleEta τ (.app u (simpleEta σ arg))) := by
  simp only [simpleEta]
  have heq : instantiate arg (simpleEta τ (.app (weaken u) (simpleEta σ (.var .vz)))) =
      simpleEta τ (.app u (simpleEta σ arg)) := by
    unfold instantiate
    rw [subst_simpleEta]
    simp only [subst, subst_simpleEta]
    have hw : subst (Subst.single arg) (weaken u) = u := instantiate_weaken arg u
    rw [hw]
    rfl
  rw [← heq]
  exact ⟨.beta _ arg⟩

mutual
  /-- Recursive η-long expansion of a HOL term (`fullEta t = simpleEta τ (fullEtaNeu t)`). -/
  def fullEta : {Γ : Ctx Base} → {τ : Ty Base} → Term Const Γ τ → Term Const Γ τ
    | _, _, .lam b => simpleEta _ (.lam (fullEta b))
    | _, _, .imp p q => .imp (fullEta p) (fullEta q)
    | _, _, .all b => .all (fullEta b)
    | _, _, .top => .top
    | _, _, .bot => .bot
    | _, _, .and p q => .and (fullEta p) (fullEta q)
    | _, _, .or p q => .or (fullEta p) (fullEta q)
    | _, _, .not p => .not (fullEta p)
    | _, _, .eq l r => .eq (fullEta l) (fullEta r)
    | _, _, .ex b => .ex (fullEta b)
    | _, τ, .var v => simpleEta τ (.var v)
    | _, τ, .const c => simpleEta τ (.const c)
    | _, τ, .app f x => simpleEta τ (.app (fullEtaNeu f) (fullEta x))

  /-- Spine-head helper for `fullEta`: expands arguments without re-wrapping function heads. -/
  def fullEtaNeu : {Γ : Ctx Base} → {τ : Ty Base} → Term Const Γ τ → Term Const Γ τ
    | _, _, .var v => .var v
    | _, _, .const c => .const c
    | _, _, .app f x => .app (fullEtaNeu f) (fullEta x)
    | _, _, .lam b => .lam (fullEta b)
    | _, _, .imp p q => .imp (fullEta p) (fullEta q)
    | _, _, .all b => .all (fullEta b)
    | _, _, .top => .top
    | _, _, .bot => .bot
    | _, _, .and p q => .and (fullEta p) (fullEta q)
    | _, _, .or p q => .or (fullEta p) (fullEta q)
    | _, _, .not p => .not (fullEta p)
    | _, _, .eq l r => .eq (fullEta l) (fullEta r)
    | _, _, .ex b => .ex (fullEta b)
end

theorem fullEta_eq_simpleEta {Γ : Ctx Base} {τ : Ty Base} (t : Term Const Γ τ) :
    fullEta t = simpleEta τ (fullEtaNeu t) := by
  cases t <;> rfl

theorem rename_fullEta_and_neu {Γ Δ : Ctx Base} (ρ : Rename Base Γ Δ) :
    (∀ {τ : Ty Base} (t : Term Const Γ τ), rename ρ (fullEta t) = fullEta (rename ρ t)) ∧
    (∀ {τ : Ty Base} (t : Term Const Γ τ), rename ρ (fullEtaNeu t) = fullEtaNeu (rename ρ t)) := by
  suffices h : ∀ {Γ Δ : Ctx Base} (ρ : Rename Base Γ Δ) {τ : Ty Base} (t : Term Const Γ τ),
      rename ρ (fullEta t) = fullEta (rename ρ t) ∧
      rename ρ (fullEtaNeu t) = fullEtaNeu (rename ρ t) from
    ⟨fun t => (h ρ t).1, fun t => (h ρ t).2⟩
  intro Γ Δ ρ τ t
  induction t generalizing Δ with
  | var v =>
      simp only [fullEta, fullEtaNeu, rename, rename_simpleEta, and_self]
  | const c =>
      simp only [fullEta, fullEtaNeu, rename, rename_simpleEta, and_self]
  | app f x ihf ihx =>
      simp only [fullEta, fullEtaNeu, rename, rename_simpleEta, (ihf ρ).2, (ihx ρ).1, and_self]
  | lam b ih =>
      simp only [fullEta, fullEtaNeu, rename, rename_simpleEta, (ih (Rename.lift ρ)).1, and_self]
  | top | bot => exact ⟨rfl, rfl⟩
  | and p q ihp ihq =>
      simp only [fullEta, fullEtaNeu, rename, (ihp ρ).1, (ihq ρ).1, and_self]
  | or p q ihp ihq =>
      simp only [fullEta, fullEtaNeu, rename, (ihp ρ).1, (ihq ρ).1, and_self]
  | imp p q ihp ihq =>
      simp only [fullEta, fullEtaNeu, rename, (ihp ρ).1, (ihq ρ).1, and_self]
  | not p ih =>
      simp only [fullEta, fullEtaNeu, rename, (ih ρ).1, and_self]
  | eq l r ihl ihr =>
      simp only [fullEta, fullEtaNeu, rename, (ihl ρ).1, (ihr ρ).1, and_self]
  | all b ih =>
      simp only [fullEta, fullEtaNeu, rename, (ih (Rename.lift ρ)).1, and_self]
  | ex b ih =>
      simp only [fullEta, fullEtaNeu, rename, (ih (Rename.lift ρ)).1, and_self]

theorem rename_fullEta {Γ Δ : Ctx Base} {τ : Ty Base} (ρ : Rename Base Γ Δ) (t : Term Const Γ τ) :
    rename ρ (fullEta t) = fullEta (rename ρ t) :=
  (rename_fullEta_and_neu ρ).1 t

theorem rename_fullEtaNeu {Γ Δ : Ctx Base} {τ : Ty Base} (ρ : Rename Base Γ Δ) (t : Term Const Γ τ) :
    rename ρ (fullEtaNeu t) = fullEtaNeu (rename ρ t) :=
  (rename_fullEta_and_neu ρ).2 t

/-- Unconditional η-expansion identity for EVERY term of arrow type (neutral or `lam`):
`fullEta t = .lam (fullEta (.app (weaken t) (.var .vz)))`. -/
theorem fullEta_arr {Γ : Ctx Base} {σ τ : Ty Base} (t : Term Const Γ (σ ⇒ τ)) :
    fullEta t = .lam (fullEta (.app (weaken t) (.var .vz))) := by
  calc fullEta t
      = simpleEta (σ ⇒ τ) (fullEtaNeu t) := fullEta_eq_simpleEta t
    _ = .lam (simpleEta τ (.app (weaken (fullEtaNeu t)) (simpleEta σ (.var .vz)))) := rfl
    _ = .lam (simpleEta τ (.app (fullEtaNeu (weaken t)) (fullEta (.var .vz)))) := by
          simp only [weaken, rename_fullEtaNeu]; rfl
    _ = .lam (fullEta (.app (weaken t) (.var .vz))) := rfl

theorem stepOrSub_of_renSub_immediate_renSub {s m₁ m₂ t : HolNode Base Const}
    (h1 : RenSub s m₁) (himm : ImmediateSub m₁ m₂) (h2 : RenSub m₂ t) :
    StepOrSub s t := by
  cases h2 with
  | refl ρ _ =>
      rcases s with ⟨Γ₁, τ₁, u⟩
      cases himm with
      | appFun f x => exact .sub (renSub_rename_right ρ h1) (.appFun (rename ρ f) (rename ρ x))
      | appArg f x => exact .sub (renSub_rename_right ρ h1) (.appArg (rename ρ f) (rename ρ x))
      | lam b => exact .sub (renSub_rename_right (Rename.lift ρ) h1) (.lam (rename (Rename.lift ρ) b))
      | andLeft p q => exact .sub (renSub_rename_right ρ h1) (.andLeft (rename ρ p) (rename ρ q))
      | andRight p q => exact .sub (renSub_rename_right ρ h1) (.andRight (rename ρ p) (rename ρ q))
      | orLeft p q => exact .sub (renSub_rename_right ρ h1) (.orLeft (rename ρ p) (rename ρ q))
      | orRight p q => exact .sub (renSub_rename_right ρ h1) (.orRight (rename ρ p) (rename ρ q))
      | impLeft p q => exact .sub (renSub_rename_right ρ h1) (.impLeft (rename ρ p) (rename ρ q))
      | impRight p q => exact .sub (renSub_rename_right ρ h1) (.impRight (rename ρ p) (rename ρ q))
      | not p => exact .sub (renSub_rename_right ρ h1) (.not (rename ρ p))
      | eqLeft l r => exact .sub (renSub_rename_right ρ h1) (.eqLeft (rename ρ l) (rename ρ r))
      | eqRight l r => exact .sub (renSub_rename_right ρ h1) (.eqRight (rename ρ l) (rename ρ r))
      | all b => exact .sub (renSub_rename_right (Rename.lift ρ) h1) (.all (rename (Rename.lift ρ) b))
      | ex b => exact .sub (renSub_rename_right (Rename.lift ρ) h1) (.ex (rename (Rename.lift ρ) b))
  | step hrm2 himm2 =>
      exact .sub (renSub_trans (.step h1 himm) hrm2) himm2

/-- Strict subterm descent for an application argument inside `fullEta`. -/
theorem stepOrSub_fullEta_app_arg {Γ : Ctx Base} {σ τ : Ty Base}
    (f : Term Const Γ (σ ⇒ τ)) (x : Term Const Γ σ) :
    StepOrSub ⟨Γ, σ, fullEta x⟩ ⟨Γ, τ, fullEta (.app f x)⟩ :=
  stepOrSub_of_renSub_immediate_renSub (renSub_refl_id (fullEta x))
    (.appArg (fullEtaNeu f) (fullEta x)) (simpleEta_renSub τ _)

/-- Strict subterm descent from `fullEta (.lam b)` to `fullEta b`. -/
theorem stepOrSub_fullEta_lam {Γ : Ctx Base} {σ τ : Ty Base}
    (b : Term Const (σ :: Γ) τ) :
    StepOrSub (Base := Base) (Const := Const)
      ⟨σ :: Γ, τ, fullEta b⟩ ⟨Γ, σ ⇒ τ, fullEta (.lam b)⟩ :=
  stepOrSub_of_renSub_immediate_renSub (renSub_refl_id (fullEta b))
    (.lam (fullEta b)) (simpleEta_renSub (σ ⇒ τ) (.lam (fullEta b)))

/-- Unconditional strict subterm descent from `fullEta t` (for any arrow-typed `t`, neutral or
`lam`) to its η-expanded body `fullEta (.app (weaken t) (.var .vz))`. -/
theorem stepOrSub_fullEta_arr {Γ : Ctx Base} {σ τ : Ty Base}
    (t : Term Const Γ (σ ⇒ τ)) :
    StepOrSub (Base := Base) (Const := Const)
      ⟨σ :: Γ, τ, fullEta (.app (weaken t) (.var .vz))⟩ ⟨Γ, σ ⇒ τ, fullEta t⟩ := by
  rw [fullEta_arr t]
  exact stepOrSub_of_immediate (.lam _)

/-- Strict subterm descent for any `fullEtaNeu` subterm into `fullEta`. -/
theorem renSub_fullEtaNeu_fullEta {Γ : Ctx Base} {τ : Ty Base} (t : Term Const Γ τ) :
    RenSub ⟨Γ, τ, fullEtaNeu t⟩ ⟨Γ, τ, fullEta t⟩ := by
  rw [fullEta_eq_simpleEta]
  exact simpleEta_renSub τ _

theorem stepOrSub_of_renSub_fullEtaNeu {Γ₁ Γ₂ : Ctx Base} {τ₁ τ₂ : Ty Base}
    {s : Term Const Γ₁ τ₁} {m : HolNode Base Const} {t : Term Const Γ₂ τ₂}
    (hrm : RenSub ⟨Γ₁, τ₁, s⟩ m) (himm : ImmediateSub m ⟨Γ₂, τ₂, fullEtaNeu t⟩) :
    StepOrSub ⟨Γ₁, τ₁, s⟩ ⟨Γ₂, τ₂, fullEta t⟩ :=
  stepOrSub_of_renSub_immediate_renSub hrm himm (renSub_fullEtaNeu_fullEta t)

/-! ## Section 4: `β`-simulation of substitution and `BetaStep` through `fullEta` -/

mutual
  /-- Syntax-directed predicate characterizing terms in the image of `fullEta`: every arrow-typed
  position is `lam`-headed except spine heads inside applications. -/
  def etaLong : {Γ : Ctx Base} → {τ : Ty Base} → Term Const Γ τ → Prop
    | _, τ, .var _ => IsBaseTy τ
    | _, τ, .const _ => IsBaseTy τ
    | _, τ, .app f x => IsBaseTy τ ∧ etaLongNeu f ∧ etaLong x
    | _, _, .lam b => etaLong b
    | _, _, .imp p q => etaLong p ∧ etaLong q
    | _, _, .all b => etaLong b
    | _, _, .and p q => etaLong p ∧ etaLong q
    | _, _, .or p q => etaLong p ∧ etaLong q
    | _, _, .not p => etaLong p
    | _, _, .eq l r => etaLong l ∧ etaLong r
    | _, _, .ex b => etaLong b
    | _, _, .top => True
    | _, _, .bot => True

  /-- Neutral/spine counterpart of `etaLong`. -/
  def etaLongNeu : {Γ : Ctx Base} → {τ : Ty Base} → Term Const Γ τ → Prop
    | _, _, .var _ => True
    | _, _, .const _ => True
    | _, _, .app f x => etaLongNeu f ∧ etaLong x
    | _, _, .lam b => etaLong b
    | _, _, .imp p q => etaLong p ∧ etaLong q
    | _, _, .all b => etaLong b
    | _, _, .and p q => etaLong p ∧ etaLong q
    | _, _, .or p q => etaLong p ∧ etaLong q
    | _, _, .not p => etaLong p
    | _, _, .eq l r => etaLong l ∧ etaLong r
    | _, _, .ex b => etaLong b
    | _, _, .top => True
    | _, _, .bot => True
end

theorem etaLong_rename_and_neu {Γ : Ctx Base} {τ : Ty Base} (t : Term Const Γ τ) :
    ∀ {Δ : Ctx Base} (ρ : Rename Base Γ Δ),
      (etaLong t → etaLong (rename ρ t)) ∧ (etaLongNeu t → etaLongNeu (rename ρ t)) := by
  induction t with
  | var _ | const _ | top | bot => intro Δ ρ; exact ⟨id, id⟩
  | app f x ihf ihx =>
      intro Δ ρ
      refine ⟨fun ⟨hb, hf, hx⟩ => ⟨hb, (ihf ρ).2 hf, (ihx ρ).1 hx⟩,
        fun ⟨hf, hx⟩ => ⟨(ihf ρ).2 hf, (ihx ρ).1 hx⟩⟩
  | lam b ih =>
      intro Δ ρ; exact ⟨fun h => (ih (Rename.lift ρ)).1 h, fun h => (ih (Rename.lift ρ)).1 h⟩
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 | eq _ _ ih1 ih2 =>
      intro Δ ρ
      exact ⟨fun ⟨h1, h2⟩ => ⟨(ih1 ρ).1 h1, (ih2 ρ).1 h2⟩,
        fun ⟨h1, h2⟩ => ⟨(ih1 ρ).1 h1, (ih2 ρ).1 h2⟩⟩
  | not _ ih =>
      intro Δ ρ; exact ⟨fun h => (ih ρ).1 h, fun h => (ih ρ).1 h⟩
  | all _ ih | ex _ ih =>
      intro Δ ρ; exact ⟨fun h => (ih (Rename.lift ρ)).1 h, fun h => (ih (Rename.lift ρ)).1 h⟩

theorem etaLong_rename {Γ Δ : Ctx Base} {τ : Ty Base} (ρ : Rename Base Γ Δ)
    {t : Term Const Γ τ} (h : etaLong t) : etaLong (rename ρ t) :=
  (etaLong_rename_and_neu t ρ).1 h

theorem etaLongNeu_rename {Γ Δ : Ctx Base} {τ : Ty Base} (ρ : Rename Base Γ Δ)
    {t : Term Const Γ τ} (h : etaLongNeu t) : etaLongNeu (rename ρ t) :=
  (etaLong_rename_and_neu t ρ).2 h

theorem simpleEta_etaLong : ∀ (τ : Ty Base) {Γ : Ctx Base} {t : Term Const Γ τ},
    etaLongNeu t → etaLong (simpleEta τ t)
  | .prop, _, .var _, _ => trivial
  | .prop, _, .const _, _ => trivial
  | .prop, _, .app _ _, h => ⟨trivial, h.1, h.2⟩
  | .prop, _, .top, _ => trivial
  | .prop, _, .bot, _ => trivial
  | .prop, _, .and _ _, h => h
  | .prop, _, .or _ _, h => h
  | .prop, _, .imp _ _, h => h
  | .prop, _, .not _, h => h
  | .prop, _, .eq _ _, h => h
  | .prop, _, .all _, h => h
  | .prop, _, .ex _, h => h
  | .base _, _, .var _, _ => trivial
  | .base _, _, .const _, _ => trivial
  | .base _, _, .app _ _, h => ⟨trivial, h.1, h.2⟩
  | .arr σ τ, _, _, hn =>
      simpleEta_etaLong τ (⟨etaLongNeu_rename Rename.weaken hn,
        simpleEta_etaLong σ (t := .var .vz) trivial⟩)

theorem fullEta_and_neu_etaLong {Γ : Ctx Base} {τ : Ty Base} (t : Term Const Γ τ) :
    etaLong (fullEta t) ∧ etaLongNeu (fullEtaNeu t) := by
  induction t with
  | var v => exact ⟨simpleEta_etaLong _ (t := .var v) trivial, trivial⟩
  | const c => exact ⟨simpleEta_etaLong _ (t := .const c) trivial, trivial⟩
  | app f x ihf ihx =>
      exact ⟨simpleEta_etaLong _ (t := .app (fullEtaNeu f) (fullEta x)) ⟨ihf.2, ihx.1⟩,
        ⟨ihf.2, ihx.1⟩⟩
  | lam _ ih => exact ⟨simpleEta_etaLong _ ih.1, ih.1⟩
  | top | bot => exact ⟨trivial, trivial⟩
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 | eq _ _ ih1 ih2 =>
      exact ⟨⟨ih1.1, ih2.1⟩, ⟨ih1.1, ih2.1⟩⟩
  | not _ ih | all _ ih | ex _ ih => exact ⟨ih.1, ih.1⟩

theorem fullEta_etaLong {Γ : Ctx Base} {τ : Ty Base} (t : Term Const Γ τ) :
    etaLong (fullEta t) := (fullEta_and_neu_etaLong t).1

private theorem simpleEta_base_eq {Γ : Ctx Base} {τ : Ty Base} (hb : IsBaseTy τ)
    (t : Term Const Γ τ) : simpleEta τ t = t := by
  cases τ with
  | prop | base _ => rfl
  | arr _ _ => cases hb

private theorem subst_etaVar_beta (bound : Nat)
    (ih_idem : ∀ {Γ : Ctx Base} {τ : Ty Base} {t : Term Const Γ τ},
      tySize τ < bound → etaLong t → ReducesStar (simpleEta τ t) t)
    {Γ : Ctx Base} {τ : Ty Base} (t : Term Const Γ τ) :
    ∀ {Δ : Ctx Base} (ρ : Rename Base Γ Δ) (θ : Subst Const Γ Δ),
      (∀ {α : Ty Base} (v : Var Γ α),
        θ v = .var (ρ v) ∨ (tySize α < bound ∧ θ v = simpleEta α (.var (ρ v)))) →
      (etaLong t → ReducesStar (subst θ t) (rename ρ t)) ∧
      (etaLongNeu t →
        ReducesStar (subst θ t) (rename ρ t) ∨
        (tySize τ < bound ∧ ReducesStar (subst θ t) (simpleEta τ (rename ρ t)))) := by
  have hlift : ∀ {Γ Δ : Ctx Base} {σ : Ty Base} (ρ : Rename Base Γ Δ) (θ : Subst Const Γ Δ),
      (∀ {α : Ty Base} (v : Var Γ α),
        θ v = .var (ρ v) ∨ (tySize α < bound ∧ θ v = simpleEta α (.var (ρ v)))) →
      ∀ {α : Ty Base} (v : Var (σ :: Γ) α),
        Subst.lift θ v = .var (Rename.lift ρ v) ∨
        (tySize α < bound ∧ Subst.lift θ v = simpleEta α (.var (Rename.lift ρ v))) := by
    intro Γ Δ σ ρ θ hθ α v
    cases v with
    | vz => exact .inl rfl
    | vs v =>
        rcases hθ v with h1 | ⟨hsz, h2⟩
        · exact .inl (by simp [Subst.lift, Rename.lift, Rename.weaken, h1])
        · exact .inr ⟨hsz, by simp [Subst.lift, Rename.lift, Rename.weaken, h2, rename_simpleEta]⟩
  induction t with
  | var v =>
      intro Δ ρ θ hθ
      refine ⟨fun hb => ?_, fun _ => ?_⟩
      · rcases hθ v with h1 | ⟨_, h2⟩
        · simp only [subst, rename, h1]; exact .refl
        · simp only [subst, rename, h2]; rw [simpleEta_base_eq hb]
      · rcases hθ v with h1 | ⟨hsz, h2⟩
        · exact .inl (by simp only [subst, rename, h1]; exact .refl)
        · exact .inr ⟨hsz, by simp only [subst, rename, h2]; exact .refl⟩
  | const _ | top | bot =>
      intro Δ ρ θ _; exact ⟨fun _ => .refl, fun _ => .inl .refl⟩
  | @app _ σ₀ τ₀ f x ihf ihx =>
      intro Δ ρ θ hθ
      have hneu : etaLongNeu (.app f x) →
          ReducesStar (subst θ (.app f x)) (rename ρ (.app f x)) ∨
          (tySize τ₀ < bound ∧ ReducesStar (subst θ (.app f x)) (simpleEta τ₀ (rename ρ (.app f x)))) := by
        rintro ⟨hf, hx⟩
        have hrx := (ihx ρ θ hθ).1 hx
        rcases (ihf ρ θ hθ).2 hf with hrf | ⟨hsz, hrf⟩
        · exact .inl (reducesStar_app hrf hrx)
        · refine .inr ⟨by simp only [tySize] at hsz; omega, ?_⟩
          have h1 : ReducesStar (.app (subst θ f) (subst θ x))
              (.app (simpleEta _ (rename ρ f)) (rename ρ x)) :=
            reducesStar_app hrf hrx
          have h2 : Reduces (.app (simpleEta _ (rename ρ f)) (rename ρ x))
              (simpleEta _ (.app (rename ρ f) (simpleEta _ (rename ρ x)))) :=
            simpleEta_app_beta (rename ρ f) (rename ρ x)
          have h3 : ReducesStar (simpleEta _ (rename ρ x)) (rename ρ x) :=
            ih_idem (by simp only [tySize] at hsz; omega) (etaLong_rename ρ hx)
          have h4 := simpleEta_reducesStar _ (reducesStar_appArg (rename ρ f) h3)
          exact (h1.tail h2).trans h4
      refine ⟨fun ⟨hb, hf, hx⟩ => ?_, hneu⟩
      rcases hneu ⟨hf, hx⟩ with h1 | ⟨_, h2⟩
      · exact h1
      · rwa [simpleEta_base_eq hb] at h2
  | lam b ih =>
      intro Δ ρ θ hθ
      have h := fun hb => reducesStar_lam ((ih (Rename.lift ρ) (Subst.lift θ) (hlift ρ θ hθ)).1 hb)
      exact ⟨h, fun hb => .inl (h hb)⟩
  | imp _ _ ih1 ih2 =>
      intro Δ ρ θ hθ
      have h : etaLong (.imp _ _) → _ := fun h => by
        simp only [etaLong] at h; exact reducesStar_imp ((ih1 ρ θ hθ).1 h.1) ((ih2 ρ θ hθ).1 h.2)
      exact ⟨h, fun hp => .inl (h hp)⟩
  | all _ ih =>
      intro Δ ρ θ hθ
      have h := fun hb => reducesStar_all ((ih (Rename.lift ρ) (Subst.lift θ) (hlift ρ θ hθ)).1 hb)
      exact ⟨h, fun hb => .inl (h hb)⟩
  | and _ _ ih1 ih2 =>
      intro Δ ρ θ hθ
      have h : etaLong (.and _ _) → _ := fun h => by
        simp only [etaLong] at h; exact reducesStar_and ((ih1 ρ θ hθ).1 h.1) ((ih2 ρ θ hθ).1 h.2)
      exact ⟨h, fun hp => .inl (h hp)⟩
  | or _ _ ih1 ih2 =>
      intro Δ ρ θ hθ
      have h : etaLong (.or _ _) → _ := fun h => by
        simp only [etaLong] at h; exact reducesStar_or ((ih1 ρ θ hθ).1 h.1) ((ih2 ρ θ hθ).1 h.2)
      exact ⟨h, fun hp => .inl (h hp)⟩
  | not _ ih =>
      intro Δ ρ θ hθ
      have h := fun hp => reducesStar_not ((ih ρ θ hθ).1 hp)
      exact ⟨h, fun hp => .inl (h hp)⟩
  | eq _ _ ih1 ih2 =>
      intro Δ ρ θ hθ
      have h : etaLong (.eq _ _) → _ := fun h => by
        simp only [etaLong] at h; exact reducesStar_eq ((ih1 ρ θ hθ).1 h.1) ((ih2 ρ θ hθ).1 h.2)
      exact ⟨h, fun hp => .inl (h hp)⟩
  | ex _ ih =>
      intro Δ ρ θ hθ
      have h := fun hb => reducesStar_ex ((ih (Rename.lift ρ) (Subst.lift θ) (hlift ρ θ hθ)).1 hb)
      exact ⟨h, fun hb => .inl (h hb)⟩

/-- `simpleEta τ` is `β`-idempotent on every `etaLong` term of type `τ`. -/
theorem simpleEta_beta_of_etaLong :
    ∀ {Γ : Ctx Base} {τ : Ty Base} {t : Term Const Γ τ},
      etaLong t → ReducesStar (simpleEta τ t) t := by
  have hbound : ∀ (n : Nat) {Γ : Ctx Base} {τ : Ty Base} {t : Term Const Γ τ},
      tySize τ ≤ n → etaLong t → ReducesStar (simpleEta τ t) t := by
    intro n
    induction n with
    | zero =>
        intro Γ τ _ hle _
        have hpos : 0 < tySize τ := by cases τ <;> simp [tySize]
        omega
    | succ k ih =>
        intro Γ τ t hle hl
        cases τ with
        | prop | base _ => exact .refl
        | arr σ ρ =>
            cases t with
            | var _ | const _ => cases hl
            | app _ _ => cases hl.1
            | lam b =>
                simp only [simpleEta]
                have hstep : Reduces
                    (.app (weaken (.lam b)) (simpleEta σ (.var .vz)))
                    (instantiate (simpleEta σ (.var .vz)) (rename (Rename.lift Rename.weaken) b)) :=
                  ⟨.beta _ _⟩
                have h1 := simpleEta_reduces ρ hstep
                let θ₀ : Subst Const (σ :: Γ) (σ :: Γ) :=
                  fun {_α'} w => Subst.single (simpleEta (Const := Const) σ (.var .vz)) (Rename.lift Rename.weaken w)
                have hθ : ∀ {α : Ty Base} (v : Var (σ :: Γ) α),
                    θ₀ v = .var (Rename.id v) ∨
                    (tySize α < k + 1 ∧ θ₀ v = simpleEta α (.var (Rename.id v))) := by
                  intro α v
                  cases v with
                  | vz =>
                      exact .inr ⟨by simp only [tySize] at hle; omega, rfl⟩
                  | vs w =>
                      exact .inl rfl
                have hinst_eq :
                    instantiate (simpleEta (Const := Const) σ (.var .vz)) (rename (Rename.lift Rename.weaken) b) =
                    subst θ₀ b := by
                  unfold instantiate
                  exact subst_rename _ _ b
                have hsub : ReducesStar
                    (instantiate (simpleEta (Const := Const) σ (.var .vz)) (rename (Rename.lift Rename.weaken) b)) b := by
                  rw [hinst_eq]
                  have h := (subst_etaVar_beta (k + 1)
                    (fun hlt hl' => ih (Nat.le_of_lt_succ hlt) hl') b
                    Rename.id θ₀ hθ).1 hl
                  rwa [rename_id] at h
                have h2 := simpleEta_reducesStar ρ hsub
                have h3 : ReducesStar (simpleEta ρ b) b :=
                  ih (by simp only [tySize] at hle; omega) hl
                exact reducesStar_lam ((Relation.ReflTransGen.single h1).trans (h2.trans h3))
  intro Γ τ t hl
  exact hbound (tySize τ) (Nat.le_refl _) hl

/-- `β`-simulation of substitutions through `fullEta` and `fullEtaNeu`, allowing untouched variables
to map to themselves (so `Subst.single (fullEta x)` fits directly!). -/
theorem subst_fullEta_and_neu_beta {Γ : Ctx Base} {τ : Ty Base} (t : Term Const Γ τ) :
    ∀ {Δ : Ctx Base} (σ θ : Subst Const Γ Δ),
      (∀ {α : Ty Base} (v : Var Γ α),
        θ v = fullEta (σ v) ∨ ∃ w : Var Δ α, σ v = .var w ∧ θ v = .var w) →
      ReducesStar (subst θ (fullEta t)) (fullEta (subst σ t)) ∧
      (ReducesStar (subst θ (fullEtaNeu t)) (fullEtaNeu (subst σ t)) ∨
       ReducesStar (subst θ (fullEtaNeu t)) (fullEta (subst σ t))) := by
  have hlift : ∀ {Γ Δ : Ctx Base} {γ : Ty Base} (σ θ : Subst Const Γ Δ),
      (∀ {α : Ty Base} (v : Var Γ α),
        θ v = fullEta (σ v) ∨ ∃ w : Var Δ α, σ v = .var w ∧ θ v = .var w) →
      ∀ {α : Ty Base} (v : Var (γ :: Γ) α),
        Subst.lift θ v = fullEta (Subst.lift σ v) ∨
        ∃ w : Var (γ :: Δ) α, Subst.lift σ v = .var w ∧ Subst.lift θ v = .var w := by
    intro Γ Δ γ σ θ hθ α v
    cases v with
    | vz => exact .inr ⟨.vz, rfl, rfl⟩
    | vs v =>
        rcases hθ v with h1 | ⟨w, hsw, htw⟩
        · exact .inl (by simp only [Subst.lift, h1, rename_fullEta])
        · exact .inr ⟨.vs w, by simp [Subst.lift, Rename.weaken, hsw], by simp [Subst.lift, Rename.weaken, htw]⟩
  induction t with
  | var v =>
      intro Δ σ θ hθ
      simp only [fullEta, fullEtaNeu, subst_simpleEta, subst]
      rcases hθ v with h1 | ⟨w, hsw, htw⟩
      · rw [h1]
        exact ⟨simpleEta_beta_of_etaLong (fullEta_etaLong (σ v)), .inr .refl⟩
      · rw [hsw, htw]
        exact ⟨.refl, .inl .refl⟩
  | const c =>
      intro Δ σ θ _
      simp only [fullEta, fullEtaNeu, subst_simpleEta, subst]
      exact ⟨.refl, .inl .refl⟩
  | top | bot =>
      intro Δ σ θ _
      exact ⟨.refl, .inl .refl⟩
  | app f x ihf ihx =>
      intro Δ σ θ hθ
      have hrx := (ihx σ θ hθ).1
      have hneu : ReducesStar (subst θ (fullEtaNeu (.app f x)))
            (fullEtaNeu (subst σ (.app f x))) ∨
          ReducesStar (subst θ (fullEtaNeu (.app f x)))
            (fullEta (subst σ (.app f x))) := by
        simp only [fullEtaNeu, subst]
        rcases (ihf σ θ hθ).2 with hrf | hrf
        · exact .inl (reducesStar_app hrf hrx)
        · rw [fullEta_eq_simpleEta (subst σ f)] at hrf
          have h1 := reducesStar_app hrf hrx
          have h2 := simpleEta_app_beta (fullEtaNeu (subst σ f)) (fullEta (subst σ x))
          have h3 := simpleEta_reducesStar _
            (reducesStar_appArg (fullEtaNeu (subst σ f))
              (simpleEta_beta_of_etaLong (fullEta_etaLong (subst σ x))))
          exact .inr ((h1.tail h2).trans h3)
      refine ⟨?_, hneu⟩
      simp only [fullEta, subst_simpleEta]
      rcases hneu with h1 | h2
      · exact simpleEta_reducesStar _ h1
      · exact (simpleEta_reducesStar _ h2).trans
          (simpleEta_beta_of_etaLong (fullEta_etaLong (subst σ (.app f x))))
  | lam b ih =>
      intro Δ σ θ hθ
      have h := reducesStar_lam (ih (Subst.lift σ) (Subst.lift θ) (hlift σ θ hθ)).1
      simp only [fullEta, fullEtaNeu, subst_simpleEta]
      exact ⟨simpleEta_reducesStar _ h, .inl h⟩
  | imp _ _ ihp ihq =>
      intro Δ σ θ hθ
      have h := reducesStar_imp (ihp σ θ hθ).1 (ihq σ θ hθ).1
      exact ⟨h, .inl h⟩
  | all _ ih =>
      intro Δ σ θ hθ
      have h := reducesStar_all (ih (Subst.lift σ) (Subst.lift θ) (hlift σ θ hθ)).1
      exact ⟨h, .inl h⟩
  | and _ _ ih1 ih2 =>
      intro Δ σ θ hθ; have h := reducesStar_and (ih1 σ θ hθ).1 (ih2 σ θ hθ).1; exact ⟨h, .inl h⟩
  | or _ _ ih1 ih2 =>
      intro Δ σ θ hθ; have h := reducesStar_or (ih1 σ θ hθ).1 (ih2 σ θ hθ).1; exact ⟨h, .inl h⟩
  | not _ ih =>
      intro Δ σ θ hθ; have h := reducesStar_not (ih σ θ hθ).1; exact ⟨h, .inl h⟩
  | eq _ _ ih1 ih2 =>
      intro Δ σ θ hθ; have h := reducesStar_eq (ih1 σ θ hθ).1 (ih2 σ θ hθ).1; exact ⟨h, .inl h⟩
  | ex _ ih =>
      intro Δ σ θ hθ
      have h := reducesStar_ex (ih (Subst.lift σ) (Subst.lift θ) (hlift σ θ hθ)).1
      exact ⟨h, .inl h⟩

theorem instantiate_fullEta_beta {Γ : Ctx Base} {σ τ : Ty Base}
    (x : Term Const Γ σ) (b : Term Const (σ :: Γ) τ) :
    ReducesStar (instantiate (fullEta x) (fullEta b)) (fullEta (instantiate x b)) := by
  refine (subst_fullEta_and_neu_beta b (Subst.single x) (Subst.single (fullEta x)) ?_).1
  intro α v
  cases v with
  | vz => exact .inl rfl
  | vs w => exact .inr ⟨w, rfl, rfl⟩

private theorem transGen_trans_reflTransGen {α : Type*} {r : α → α → Prop} {a b c : α}
    (h1 : Relation.TransGen r a b) (h2 : Relation.ReflTransGen r b c) :
    Relation.TransGen r a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact ih.tail hs

/-- Every one-step HOL `β`-reduction `BetaStep s t` maps under `fullEta` to a **non-empty**
`β`-reduction sequence (`TransGen Reduces (fullEta s) (fullEta t)`). -/
theorem fullEta_of_betaStep_and_neu {Γ : Ctx Base} {τ : Ty Base}
    {s t : Term Const Γ τ} (h : BetaStep s t) :
    Relation.TransGen Reduces (fullEta s) (fullEta t) ∧
    (Relation.TransGen Reduces (fullEtaNeu s) (fullEtaNeu t) ∨
     Relation.TransGen Reduces (fullEtaNeu s) (fullEta t)) := by
  induction h with
  | beta body arg =>
      have h1 : Reduces (.app (.lam (fullEta body)) (fullEta arg))
          (instantiate (fullEta arg) (fullEta body)) := ⟨.beta _ _⟩
      have h2 := instantiate_fullEta_beta arg body
      have hneu : Relation.TransGen Reduces (fullEtaNeu (.app (.lam body) arg))
          (fullEta (instantiate arg body)) :=
        Relation.TransGen.head' h1 h2
      have hfull : Relation.TransGen Reduces (fullEta (.app (.lam body) arg))
          (fullEta (instantiate arg body)) := by
        simp only [fullEta]
        have hs1 := simpleEta_reducesPlus _ hneu
        have hs2 := simpleEta_beta_of_etaLong (fullEta_etaLong (instantiate arg body))
        exact transGen_trans_reflTransGen hs1 hs2
      exact ⟨hfull, .inr hneu⟩
  | @appFun _ _ _ fn fn' arg hstep ih =>
      have hneu : Relation.TransGen Reduces (fullEtaNeu (.app fn arg)) (fullEtaNeu (.app fn' arg)) ∨
          Relation.TransGen Reduces (fullEtaNeu (.app fn arg)) (fullEta (.app fn' arg)) := by
        simp only [fullEtaNeu]
        rcases ih.2 with h1 | h1
        · exact .inl (reducesPlus_appFun (fullEta arg) h1)
        · rw [fullEta_eq_simpleEta fn'] at h1
          have hp1 := reducesPlus_appFun (fullEta arg) h1
          have h2 := simpleEta_app_beta (fullEtaNeu fn') (fullEta arg)
          have h3 := simpleEta_reducesStar _
            (reducesStar_appArg (fullEtaNeu fn')
              (simpleEta_beta_of_etaLong (fullEta_etaLong arg)))
          exact .inr (transGen_trans_reflTransGen (hp1.tail h2) h3)
      refine ⟨?_, hneu⟩
      simp only [fullEta]
      rcases hneu with h1 | h2
      · exact simpleEta_reducesPlus _ h1
      · exact transGen_trans_reflTransGen (simpleEta_reducesPlus _ h2)
          (simpleEta_beta_of_etaLong (fullEta_etaLong (.app fn' arg)))
  | appArg fn _ ih =>
      have hneu := reducesPlus_appArg (fullEtaNeu fn) ih.1
      exact ⟨simpleEta_reducesPlus _ hneu, .inl hneu⟩
  | lam _ ih =>
      have h1 := reducesPlus_lam ih.1
      exact ⟨simpleEta_reducesPlus _ h1, .inl h1⟩
  | andLeft right _ ih =>
      have h1 := reducesPlus_andLeft (fullEta right) ih.1; exact ⟨h1, .inl h1⟩
  | andRight left _ ih =>
      have h1 := reducesPlus_andRight (fullEta left) ih.1; exact ⟨h1, .inl h1⟩
  | orLeft right _ ih =>
      have h1 := reducesPlus_orLeft (fullEta right) ih.1; exact ⟨h1, .inl h1⟩
  | orRight left _ ih =>
      have h1 := reducesPlus_orRight (fullEta left) ih.1; exact ⟨h1, .inl h1⟩
  | impLeft right _ ih =>
      have h1 := reducesPlus_impLeft (fullEta right) ih.1; exact ⟨h1, .inl h1⟩
  | impRight left _ ih =>
      have h1 := reducesPlus_impRight (fullEta left) ih.1; exact ⟨h1, .inl h1⟩
  | not _ ih =>
      have h1 := reducesPlus_not ih.1; exact ⟨h1, .inl h1⟩
  | eqLeft right _ ih =>
      have h1 := reducesPlus_eqLeft (fullEta right) ih.1; exact ⟨h1, .inl h1⟩
  | eqRight left _ ih =>
      have h1 := reducesPlus_eqRight (fullEta left) ih.1; exact ⟨h1, .inl h1⟩
  | all _ ih =>
      have h1 := reducesPlus_all ih.1; exact ⟨h1, .inl h1⟩
  | ex _ ih =>
      have h1 := reducesPlus_ex ih.1; exact ⟨h1, .inl h1⟩

theorem fullEta_of_reduces {Γ : Ctx Base} {τ : Ty Base}
    {s t : Term Const Γ τ} (h : Reduces s t) :
    Relation.TransGen Reduces (fullEta s) (fullEta t) :=
  let ⟨step⟩ := h
  (fullEta_of_betaStep_and_neu step).1

/-- Every HOL `η`-step `EtaStep s t` maps under `fullEta` to zero or more pure `β`-steps
(`ReducesStar (fullEta s) (fullEta t)`). -/
theorem fullEta_of_etaStep_and_neu {Γ : Ctx Base} {τ : Ty Base}
    {s t : Term Const Γ τ} (h : EtaConversion.EtaStep s t) :
    ReducesStar (fullEta s) (fullEta t) ∧
    (ReducesStar (fullEtaNeu s) (fullEtaNeu t) ∨
     ReducesStar (fullEtaNeu s) (fullEta t)) := by
  induction h with
  | @eta Γ σ τ fn =>
      have hneu : fullEtaNeu (.lam (.app (weaken fn) (.var .vz))) = fullEta fn :=
        (fullEta_arr fn).symm
      have hfull : ReducesStar (fullEta (.lam (.app (weaken fn) (.var .vz)))) (fullEta fn) := by
        rw [fullEta_eq_simpleEta, hneu]
        exact simpleEta_beta_of_etaLong (fullEta_etaLong fn)
      exact ⟨hfull, .inr (hneu ▸ .refl)⟩
  | @appFun _ _ _ fn fn' arg _ ih =>
      have hneu : ReducesStar (fullEtaNeu (.app fn arg)) (fullEtaNeu (.app fn' arg)) ∨
          ReducesStar (fullEtaNeu (.app fn arg)) (fullEta (.app fn' arg)) := by
        simp only [fullEtaNeu]
        rcases ih.2 with h1 | h1
        · exact .inl (reducesStar_appFun (fullEta arg) h1)
        · rw [fullEta_eq_simpleEta fn'] at h1
          have hp1 := reducesStar_appFun (fullEta arg) h1
          have h2 := simpleEta_app_beta (fullEtaNeu fn') (fullEta arg)
          have h3 := simpleEta_reducesStar _
            (reducesStar_appArg (fullEtaNeu fn')
              (simpleEta_beta_of_etaLong (fullEta_etaLong arg)))
          exact .inr ((hp1.tail h2).trans h3)
      refine ⟨?_, hneu⟩
      simp only [fullEta]
      rcases hneu with h1 | h2
      · exact simpleEta_reducesStar _ h1
      · exact (simpleEta_reducesStar _ h2).trans
          (simpleEta_beta_of_etaLong (fullEta_etaLong (.app fn' arg)))
  | appArg fn _ ih =>
      have hneu := reducesStar_appArg (fullEtaNeu fn) ih.1
      exact ⟨simpleEta_reducesStar _ hneu, .inl hneu⟩
  | lam _ ih =>
      have h1 := reducesStar_lam ih.1
      exact ⟨simpleEta_reducesStar _ h1, .inl h1⟩
  | andLeft right _ ih =>
      have h1 := reducesStar_and ih.1 (Relation.ReflTransGen.refl (a := fullEta right)); exact ⟨h1, .inl h1⟩
  | andRight left _ ih =>
      have h1 := reducesStar_and (Relation.ReflTransGen.refl (a := fullEta left)) ih.1; exact ⟨h1, .inl h1⟩
  | orLeft right _ ih =>
      have h1 := reducesStar_or ih.1 (Relation.ReflTransGen.refl (a := fullEta right)); exact ⟨h1, .inl h1⟩
  | orRight left _ ih =>
      have h1 := reducesStar_or (Relation.ReflTransGen.refl (a := fullEta left)) ih.1; exact ⟨h1, .inl h1⟩
  | impLeft right _ ih =>
      have h1 := reducesStar_imp ih.1 (Relation.ReflTransGen.refl (a := fullEta right)); exact ⟨h1, .inl h1⟩
  | impRight left _ ih =>
      have h1 := reducesStar_imp (Relation.ReflTransGen.refl (a := fullEta left)) ih.1; exact ⟨h1, .inl h1⟩
  | not _ ih =>
      have h1 := reducesStar_not ih.1; exact ⟨h1, .inl h1⟩
  | eqLeft right _ ih =>
      have h1 := reducesStar_eq ih.1 (Relation.ReflTransGen.refl (a := fullEta right)); exact ⟨h1, .inl h1⟩
  | eqRight left _ ih =>
      have h1 := reducesStar_eq (Relation.ReflTransGen.refl (a := fullEta left)) ih.1; exact ⟨h1, .inl h1⟩
  | all _ ih =>
      have h1 := reducesStar_all ih.1; exact ⟨h1, .inl h1⟩
  | ex _ ih =>
      have h1 := reducesStar_ex ih.1; exact ⟨h1, .inl h1⟩

theorem fullEta_of_etaStep {Γ : Ctx Base} {τ : Ty Base}
    {s t : Term Const Γ τ} (h : EtaConversion.EtaStep s t) :
    ReducesStar (fullEta s) (fullEta t) :=
  (fullEta_of_etaStep_and_neu h).1

theorem acc_stepOrSub_fullEta {Γ : Ctx Base} {τ : Ty Base} (t : Term Const Γ τ) :
    Acc (StepOrSub (Base := Base) (Const := Const)) ⟨Γ, τ, fullEta t⟩ :=
  acc_stepOrSub (fullEta t)

/-! ## Section 5: `BetaEtaStep ∪ ImmediateSub` accessibility (via `BetaEtaNormalization.stronglyNormalizing`) -/

open Mettapedia.Logic.HOL.EtaConversion (EtaStep BetaEtaStep)

/-- Reflexive-transitive closure of `BetaEtaStep`. -/
abbrev BetaEtaStar {Γ : Ctx Base} {τ : Ty Base} : Term Const Γ τ → Term Const Γ τ → Prop :=
  Relation.ReflTransGen BetaEtaStep

theorem etaStep_rename {Γ Δ : Ctx Base} {τ : Ty Base} (ρ : Rename Base Γ Δ)
    {s t : Term Const Γ τ} (h : EtaStep s t) : EtaStep (rename ρ s) (rename ρ t) := by
  induction h generalizing Δ with
  | @eta Γ₀ σ₀ τ₀ fn =>
      have hw : rename (Rename.lift (σ := σ₀) ρ) (weaken fn) = weaken (rename ρ fn) := by
        unfold weaken; rw [rename_comp, rename_comp]; rfl
      simp only [rename, hw]
      exact .eta (rename ρ fn)
  | appFun arg _ ih => exact .appFun (rename ρ arg) (ih ρ)
  | appArg fn _ ih => exact .appArg (rename ρ fn) (ih ρ)
  | lam _ ih => exact .lam (ih (Rename.lift ρ))
  | andLeft r _ ih => exact .andLeft (rename ρ r) (ih ρ)
  | andRight l _ ih => exact .andRight (rename ρ l) (ih ρ)
  | orLeft r _ ih => exact .orLeft (rename ρ r) (ih ρ)
  | orRight l _ ih => exact .orRight (rename ρ l) (ih ρ)
  | impLeft r _ ih => exact .impLeft (rename ρ r) (ih ρ)
  | impRight l _ ih => exact .impRight (rename ρ l) (ih ρ)
  | not _ ih => exact .not (ih ρ)
  | eqLeft r _ ih => exact .eqLeft (rename ρ r) (ih ρ)
  | eqRight l _ ih => exact .eqRight (rename ρ l) (ih ρ)
  | all _ ih => exact .all (ih (Rename.lift ρ))
  | ex _ ih => exact .ex (ih (Rename.lift ρ))

theorem betaEtaStep_rename {Γ Δ : Ctx Base} {τ : Ty Base} (ρ : Rename Base Γ Δ)
    {s t : Term Const Γ τ} (h : BetaEtaStep s t) : BetaEtaStep (rename ρ s) (rename ρ t) :=
  h.elim (fun hb => .inl (BetaNormalization.reduces_rename ρ hb))
         (fun he => .inr (etaStep_rename ρ he))

theorem betaEtaStar_rename {Γ Δ : Ctx Base} {τ : Ty Base} (ρ : Rename Base Γ Δ)
    {s t : Term Const Γ τ} (h : BetaEtaStar s t) : BetaEtaStar (rename ρ s) (rename ρ t) :=
  h.lift (rename ρ) (fun _ _ hs => betaEtaStep_rename ρ hs)

theorem betaEtaStar_app {Γ : Ctx Base} {σ τ : Ty Base}
    {f f' : Term Const Γ (σ ⇒ τ)} {x x' : Term Const Γ σ}
    (hf : BetaEtaStar f f') (hx : BetaEtaStar x x') :
    BetaEtaStar (.app f x) (.app f' x') :=
  (hf.lift (fun t => Term.app t x) (fun _ _ hs => hs.elim (fun hb => .inl (reduces_appFun x hb))
      (fun he => .inr (.appFun x he)))).trans
    (hx.lift (fun t => Term.app f' t) (fun _ _ hs => hs.elim (fun hb => .inl (reduces_appArg f' hb))
      (fun he => .inr (.appArg f' he))))

theorem betaEtaStar_lam {Γ : Ctx Base} {σ τ : Ty Base}
    {b b' : Term Const (σ :: Γ) τ} (h : BetaEtaStar b b') :
    BetaEtaStar (.lam b) (.lam b') :=
  h.lift Term.lam (fun _ _ hs => hs.elim (fun hb => .inl (reduces_lam hb)) (fun he => .inr (.lam he)))

theorem betaEtaStar_imp {Γ : Ctx Base} {p p' q q' : Formula Const Γ}
    (hp : BetaEtaStar p p') (hq : BetaEtaStar q q') :
    BetaEtaStar (.imp p q) (.imp p' q') :=
  (hp.lift (fun t => Term.imp t q) (fun _ _ hs => hs.elim (fun hb => .inl (reduces_impLeft q hb))
      (fun he => .inr (.impLeft q he)))).trans
    (hq.lift (fun t => Term.imp p' t) (fun _ _ hs => hs.elim (fun hb => .inl (reduces_impRight p' hb))
      (fun he => .inr (.impRight p' he))))

theorem betaEtaStar_all {Γ : Ctx Base} {σ : Ty Base} {b b' : Formula Const (σ :: Γ)}
    (h : BetaEtaStar b b') : BetaEtaStar (.all b) (.all b') :=
  h.lift Term.all (fun _ _ hs => hs.elim (fun hb => .inl (reduces_all hb)) (fun he => .inr (.all he)))

theorem immediateSub_lift_betaEta {Γ₁ Γ₂ : Ctx Base} {τ₁ τ₂ : Ty Base}
    {s s' : Term Const Γ₁ τ₁} {t : Term Const Γ₂ τ₂}
    (h : ImmediateSub ⟨Γ₁, τ₁, s⟩ ⟨Γ₂, τ₂, t⟩) (hred : BetaEtaStep s s') :
    ∃ t', BetaEtaStep t t' ∧ ImmediateSub ⟨Γ₁, τ₁, s'⟩ ⟨Γ₂, τ₂, t'⟩ := by
  rcases hred with hb | he
  · obtain ⟨t', hr, hi⟩ := immediateSub_lift_reduces h hb; exact ⟨t', .inl hr, hi⟩
  · cases h with
    | appFun _ x => exact ⟨.app s' x, .inr (.appFun x he), .appFun s' x⟩
    | appArg f _ => exact ⟨.app f s', .inr (.appArg f he), .appArg f s'⟩
    | lam _ => exact ⟨.lam s', .inr (.lam he), .lam s'⟩
    | andLeft _ q => exact ⟨.and s' q, .inr (.andLeft q he), .andLeft s' q⟩
    | andRight p _ => exact ⟨.and p s', .inr (.andRight p he), .andRight p s'⟩
    | orLeft _ q => exact ⟨.or s' q, .inr (.orLeft q he), .orLeft s' q⟩
    | orRight p _ => exact ⟨.or p s', .inr (.orRight p he), .orRight p s'⟩
    | impLeft _ q => exact ⟨.imp s' q, .inr (.impLeft q he), .impLeft s' q⟩
    | impRight p _ => exact ⟨.imp p s', .inr (.impRight p he), .impRight p s'⟩
    | not _ => exact ⟨.not s', .inr (.not he), .not s'⟩
    | eqLeft _ r => exact ⟨.eq s' r, .inr (.eqLeft r he), .eqLeft s' r⟩
    | eqRight l _ => exact ⟨.eq l s', .inr (.eqRight l he), .eqRight l s'⟩
    | all _ => exact ⟨.all s', .inr (.all he), .all s'⟩
    | ex _ => exact ⟨.ex s', .inr (.ex he), .ex s'⟩

theorem renSub_lift_betaEta {Γ₁ Γ₂ : Ctx Base} {τ₁ τ₂ : Ty Base}
    {s s' : Term Const Γ₁ τ₁} {t : Term Const Γ₂ τ₂}
    (h : RenSub ⟨Γ₁, τ₁, s⟩ ⟨Γ₂, τ₂, t⟩) (hred : BetaEtaStep s s') :
    ∃ t', BetaEtaStep t t' ∧ RenSub ⟨Γ₁, τ₁, s'⟩ ⟨Γ₂, τ₂, t'⟩ := by
  generalize hs : (⟨Γ₁, τ₁, s⟩ : HolNode Base Const) = sn at h
  generalize ht : (⟨Γ₂, τ₂, t⟩ : HolNode Base Const) = tn at h
  induction h generalizing Γ₂ τ₂ t with
  | refl ρ _ =>
      cases hs; cases ht
      exact ⟨rename ρ s', betaEtaStep_rename ρ hred, .refl ρ s'⟩
  | @step sn0 m tn0 hrm himm ih =>
      subst hs; cases ht
      rcases m with ⟨Γm, τm, tm⟩
      obtain ⟨tm', hredm, hrm'⟩ := ih rfl rfl
      obtain ⟨t', hredt, himm'⟩ := immediateSub_lift_betaEta himm hredm
      exact ⟨t', hredt, .step hrm' himm'⟩

/-- Combined well-founded relation: one `BetaEtaStep`, or a strict subterm modulo renaming. -/
inductive BetaEtaOrSub : HolNode Base Const → HolNode Base Const → Prop where
  | step {Γ : Ctx Base} {τ : Ty Base} {t t' : Term Const Γ τ} :
      BetaEtaStep t t' → BetaEtaOrSub ⟨Γ, τ, t'⟩ ⟨Γ, τ, t⟩
  | sub {s m t : HolNode Base Const} :
      RenSub s m → ImmediateSub m t → BetaEtaOrSub s t

theorem acc_betaEtaOrSub_of_star {Γ : Ctx Base} {τ : Ty Base}
    {t t' : Term Const Γ τ} (hacc : Acc (BetaEtaOrSub (Base := Base) (Const := Const)) ⟨Γ, τ, t⟩)
    (hstar : BetaEtaStar t t') :
    Acc (BetaEtaOrSub (Base := Base) (Const := Const)) ⟨Γ, τ, t'⟩ := by
  induction hstar with
  | refl => exact hacc
  | tail _ hs ih => exact ih.inv (.step hs)

/-- Every HOL term is accessible under `BetaEtaOrSub` (reusing
`Mettapedia.Logic.HOL.BetaEtaNormalization.stronglyNormalizing` directly). -/
theorem acc_betaEtaOrSub {Γ : Ctx Base} {τ : Ty Base} (t : Term Const Γ τ) :
    Acc (BetaEtaOrSub (Base := Base) (Const := Const)) ⟨Γ, τ, t⟩ := by
  have hmain : ∀ {Γ₀ : Ctx Base} {τ₀ : Ty Base} (u : Term Const Γ₀ τ₀),
      Acc (fun later earlier => BetaEtaStep earlier later) u →
      ∀ (n : Nat) (s : HolNode Base Const),
        Term.nodeCount s.2.2 ≤ n → RenSub s ⟨Γ₀, τ₀, u⟩ →
        Acc (BetaEtaOrSub (Base := Base) (Const := Const)) s := by
    intro Γ₀ τ₀ u hacc
    induction hacc with
    | intro u _ ih_step =>
      intro n
      induction n with
      | zero =>
        intro s hle _
        have hpos : 0 < Term.nodeCount s.2.2 := by
          rcases s with ⟨_, _, tm⟩; cases tm <;> simp [Term.nodeCount]
        omega
      | succ k ih_sz =>
        intro s hle hsub
        refine Acc.intro s (fun s' hstep => ?_)
        cases hstep with
        | @step Γ' τ' _ t' hred =>
          obtain ⟨u', hredu, hsub'⟩ := renSub_lift_betaEta hsub hred
          exact ih_step u' hredu (Term.nodeCount t') ⟨Γ', τ', t'⟩ (Nat.le_refl _) hsub'
        | sub hrm himm =>
          have hlt1 := renSub_nodeCount_le hrm
          have hlt2 := immediateSub_nodeCount_lt himm
          have hsub' : RenSub s' ⟨Γ₀, τ₀, u⟩ :=
            renSub_trans hrm (renSub_trans (.step (renSub_refl_id _) himm) hsub)
          exact ih_sz s' (by omega) hsub'
  exact hmain t (BetaEtaNormalization.stronglyNormalizing t)
    (Term.nodeCount t) ⟨Γ, τ, t⟩ (Nat.le_refl _) (renSub_refl_id t)

end Mettapedia.Languages.Megalodon.RuleModuleHolBridge

