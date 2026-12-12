module

public import Mettapedia.Languages.Megalodon.KernelExactAdmission
public import Mettapedia.Logic.HOL.EtaConversion

/-!
# Constructed Standard HOL Model for Acyclic Megalodon Theories

This module constructs an actual standard HOL model (`HenkinModel.standard`) for any
well-typed, definition-acyclic Megalodon environment `(env, henv, hacyc)` without assuming
any model or definition equations:

1. **Constant-preserving HOL translation (`RawMegConst`, `toHolTmSem`)**:
   - Extends `RuleModuleLazyConv.toHolTp` / `toHolTm` so every primitive `(i, ty, args)` and
     every named constant `(n, ty, args)` gets its own distinct HOL constant at every choice
     of monomorphic type arguments `args : Fin (tpAllDepth ty) → Ty UNat`.
   - Proves stream-irrelevance (`toHolTmSem_agreeOn`), type-valuation irrelevance on closed
     terms (`toHolTmSem_agree_theta`), environment-extension invariance (`toHolTmSem_envExtends`),
     and exact commutation with term shifting/instantiation (`toHolTmSem_tmShift_pre`,
     `toHolTmSem_tmInst_pre`), type shifting/instantiation (`toHolTmSem_tmTShift`,
     `toHolTmSem_tmTInst`), and polymorphic beta/eta (`toHolTmSem_tbeta`, `toHolTmSem_teta`).
2. **Constructed model by well-founded recursion on `DefAcyclic` (`buildModel`)**:
   - Given arbitrary nonempty base-type carriers `Carrier : UNat → Type (max 1 w)`, arbitrary
     primitive values `primVal`, and arbitrary parameter values `paramVal` for unrealized
     parameters in `env.tt`, constructs `buildModel : HenkinModel.{0, 0, w} UNat RawMegConst`
     by well-founded recursion (`WellFounded.fix`) on `DefDepends env.tt`.
   - Proves the defining equations:
     * `buildModel_prim`: every primitive has its supplied value `primVal`;
     * `buildModel_param`: every unrealized parameter has its supplied value `paramVal`;
     * `buildModel_defn`: every definition `n := b` has the exact denotation of its body `b`,
       and therefore `ModelSatisfiesDefs env henv (buildModel ...)`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.KernelModel

open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.KernelExactAdmission
open Mettapedia.Logic.HOL hiding Ctx

universe w

/-! ## Section 1: Uniform Constant Signature `RawMegConst` & Type Helpers -/

/-- Canonical finite type-argument vector extracted from the prefix of a stream `α`. -/
def takeArgs (k : Nat) (α : Nat → Ty UNat) : Fin k → Ty UNat :=
  fun j => α j.val

/-- Pad a finite type-argument vector back to a stream using `Ty.prop`. -/
def padArgs {k : Nat} (args : Fin k → Ty UNat) : Nat → Ty UNat :=
  fun j => if h : j < k then args ⟨j, h⟩ else .prop

/-- Monomorphic HOL type of a closed prefix-polymorphic type `ty` instantiated at `args`. -/
def instPolyTp (ty : Tp) (args : Fin (tpAllDepth ty) → Ty UNat) : Ty UNat :=
  toHolTp defaultArgs (padArgs args) ty

/-- Uniform constant signature for Megalodon semantic models: each primitive `(i, ty, args)` and
each named constant `(n, ty, args)` has its own distinct constant at every choice of monomorphic
type arguments `args`, independent of the current theory trie so a single model interprets the
entire admission history. -/
inductive RawMegConst : Ty UNat → Type
  | prim (i : UNat) (ty : Tp) (args : Fin (tpAllDepth ty) → Ty UNat) :
      RawMegConst (instPolyTp ty args)
  | named (n : Name) (ty : Tp) (args : Fin (tpAllDepth ty) → Ty UNat) :
      RawMegConst (instPolyTp ty args)

/-- Type cast on `HOL.Term RawMegConst` along a propositional equality of target types. -/
def castTySem {Γ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat} (h : τ₁ = τ₂)
    (t : Term RawMegConst Γ τ₁) : Term RawMegConst Γ τ₂ := h ▸ t

@[simp] theorem castTySem_rfl {Γ : Mettapedia.Logic.HOL.Ctx UNat} {τ : Ty UNat}
    (t : Term RawMegConst Γ τ) : castTySem rfl t = t := rfl

theorem castTySem_heq {Γ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat} (h : τ₁ = τ₂)
    (t : Term RawMegConst Γ τ₁) : HEq (castTySem h t) t := by cases h; rfl

theorem rename_castTySem {Γ Δ : Mettapedia.Logic.HOL.Ctx UNat} (ρ : Rename UNat Γ Δ)
    {τ₁ τ₂ : Ty UNat} (h : τ₁ = τ₂) (t : Term RawMegConst Γ τ₁) :
    rename ρ (castTySem h t) = castTySem h (rename ρ t) := by cases h; rfl

theorem subst_castTySem {Γ Δ : Mettapedia.Logic.HOL.Ctx UNat} (σ : Subst RawMegConst Γ Δ)
    {τ₁ τ₂ : Ty UNat} (h : τ₁ = τ₂) (t : Term RawMegConst Γ τ₁) :
    subst σ (castTySem h t) = castTySem h (subst σ t) := by cases h; rfl

/-- Weaken a closed `HOL.Term RawMegConst` into an arbitrary context `Γ`. -/
def weakenNilSem {Γ : Mettapedia.Logic.HOL.Ctx UNat} {τ : Ty UNat}
    (t : Term RawMegConst [] τ) : Term RawMegConst Γ τ :=
  rename (emptyRename Γ) t

theorem rename_weakenNilSem {Γ Δ : Mettapedia.Logic.HOL.Ctx UNat} (ρ : Rename UNat Γ Δ)
    {τ : Ty UNat} (t : Term RawMegConst [] τ) :
    rename ρ (weakenNilSem t) = weakenNilSem t := by
  unfold weakenNilSem
  rw [rename_comp]
  exact rename_ext (fun v => by cases v) t

theorem subst_weakenNilSem {Γ Δ : Mettapedia.Logic.HOL.Ctx UNat} (σ : Subst RawMegConst Γ Δ)
    {τ : Ty UNat} (t : Term RawMegConst [] τ) :
    subst σ (weakenNilSem t) = weakenNilSem t := by
  unfold weakenNilSem
  rw [subst_rename]
  have hsub : subst (fun {τ₀} (v : Var [] τ₀) => Term.var (emptyRename Δ v)) t =
      rename (emptyRename Δ) t := by
    have := subst_rename (σs := Subst.id (Const := RawMegConst) (Γ := Δ)) (emptyRename Δ) t
    simpa [subst_id, Subst.id] using this.symm
  rw [← hsub]
  exact subst_ext (fun v => by cases v) t

theorem weakenNilSem_heq {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat}
    (hΓ : Γ₁ = Γ₂) (hτ : τ₁ = τ₂)
    {t₁ : Term RawMegConst [] τ₁} {t₂ : Term RawMegConst [] τ₂} (ht : HEq t₁ t₂) :
    HEq (weakenNilSem (Γ := Γ₁) t₁) (weakenNilSem (Γ := Γ₂) t₂) := by
  subst hΓ; subst hτ; cases eq_of_heq ht; rfl

theorem toHolTp_agree_theta (θ₁ θ₂ α : Nat → Ty UNat) (a : Tp)
    (h : ∀ i, i < tpFtv a → θ₁ i = θ₂ i) :
    toHolTp θ₁ α a = toHolTp θ₂ α a := by
  induction a generalizing θ₁ θ₂ α with
  | var i =>
    exact h i.toNat (by simp [tpFtv])
  | prop | base _ => rfl
  | arr x y ihx ihy =>
    simp only [toHolTp]
    rw [ihx θ₁ θ₂ defaultArgs (fun i hi => h i (by simp only [tpFtv]; omega)),
        ihy θ₁ θ₂ α (fun i hi => h i (by simp only [tpFtv]; omega))]
  | all b ih =>
    simp only [toHolTp]
    refine ih (tCons (α 0) θ₁) (tCons (α 0) θ₂) (tTail α) (fun i hi => ?_)
    cases i with
    | zero => rfl
    | succ j =>
      simp only [tCons_succ]
      exact h j (by simp only [tpFtv]; omega)

theorem toHolTp_eq_instPolyTp {ty : Tp} (hftv : tpFtv ty = 0) (θ α : Nat → Ty UNat) :
    instPolyTp ty (takeArgs (tpAllDepth ty) α) = toHolTp θ α ty := by
  unfold instPolyTp
  rw [toHolTp_agreeOn defaultArgs (padArgs (takeArgs (tpAllDepth ty) α)) α ty
        (fun k hk => by simp [padArgs, takeArgs, hk])]
  exact toHolTp_agree_theta defaultArgs θ α ty (fun i hi => by omega)

/-- Maximum free type variable bound across a `TpList`. -/
def tpsFtvFn : TpList → Nat
  | .nil => 0
  | .cons a rest => max (tpFtv a) (tpsFtvFn rest)

theorem tpFtv_le_tpsFtvFn {ts : TpList} {i : Nat} {a : Tp} (h : tpsNthFn ts i = some a) :
    tpFtv a ≤ tpsFtvFn ts := by
  induction ts generalizing i with
  | nil => cases h
  | cons b rest ih =>
    cases i with
    | zero =>
      simp only [tpsNthFn, Option.some.injEq] at h
      subst h; simp only [tpsFtvFn]; omega
    | succ j =>
      simp only [tpsFtvFn]
      have := ih h; omega

theorem tpsFtvFn_tshift1 (ts : TpList) :
    tpsFtvFn (tpsShift1Fn ts) ≤ tpsFtvFn ts + 1 := by
  have htp : ∀ (a : Tp), tpFtv (tpShift 0 1 a) ≤ tpFtv a + 1 := by
    intro a
    suffices ∀ c k a, tpFtv (tpShift c k a) ≤ tpFtv a + k from this 0 1 a
    intro c k a
    induction a generalizing c with
    | var i =>
      simp only [tpShift]
      split
      · simp only [tpFtv]; omega
      · simp only [tpFtv, UNat.toNat_ofNat]; omega
    | prop | base _ => simp [tpShift, tpFtv]
    | arr x y ihx ihy =>
      simp only [tpShift, tpFtv]
      have hx := ihx c; have hy := ihy c; omega
    | all b ih =>
      simp only [tpShift, tpFtv]
      have hb := ih (c + 1); omega
  induction ts with
  | nil => simp [tpsShift1Fn, tpsTShiftFn, tpsFtvFn]
  | cons a rest ih =>
    simp only [tpsShift1Fn, tpsTShiftFn, tpsFtvFn] at ih ⊢
    have ha := htp a
    omega

theorem tpFtv_tpInst_le (d : Nat) (u a : Tp) :
    tpFtv (tpInst d u a) ≤ max (tpFtv u + d) (tpFtv a - 1) := by
  have hshift : ∀ c k t, tpFtv (tpShift c k t) ≤ tpFtv t + k := by
    intro c k t
    induction t generalizing c with
    | var i =>
      simp only [tpShift]; split
      · simp only [tpFtv]; omega
      · simp only [tpFtv, UNat.toNat_ofNat]; omega
    | prop | base _ => simp [tpShift, tpFtv]
    | arr x y ihx ihy =>
      simp only [tpShift, tpFtv]; have := ihx c; have := ihy c; omega
    | all b ih =>
      simp only [tpShift, tpFtv]; have := ih (c + 1); omega
  induction a generalizing d with
  | var i =>
    simp only [tpInst]
    split
    · simp only [tpFtv]; omega
    · split
      · have hs := hshift 0 d u; omega
      · simp only [tpFtv, UNat.toNat_ofNat]; omega
  | prop | base _ => simp [tpInst, tpFtv]
  | arr x y ihx ihy =>
    simp only [tpInst, tpFtv]
    have hx := ihx d; have hy := ihy d; omega
  | all b ih =>
    simp only [tpInst, tpFtv]
    have hb := ih (d + 1); omega

/-- The inferred type of a term has free type variables bounded by the term and its context. -/
theorem tmPlainInfer_ty_ftv_le {env : TermEnv} (henv : WellTypedEnv env)
    {ts : TpList} {m : Tm} {ty : Tp} (hi : TmPlainInfer env ts m ty) :
    tpFtv ty ≤ max (tmFtv m) (tpsFtvFn ts) := by
  induction hi with
  | db hnth =>
    have h := tpFtv_le_tpsFtvFn hnth; omega
  | prim hnth =>
    have h := (henv.prims_closed _ _ hnth).1; omega
  | named hget hinf =>
    have h := (henv.inferNamed_ok hget hinf).1; omega
  | app _ _ ihf _ =>
    simp only [tpFtv] at ihf
    simp only [tmFtv]; omega
  | @typeApp _ _ a b _ _ ih =>
    simp only [tpFtv] at ih
    simp only [tmFtv]
    have h := tpFtv_tpInst_le 0 a b
    omega
  | lam _ _ ih =>
    simp only [tpsFtvFn] at ih
    simp only [tpFtv, tmFtv]; omega
  | @typeLam ts0 _ _ _ ih =>
    simp only [tpFtv, tmFtv]
    have hs := tpsFtvFn_tshift1 ts0
    omega
  | imp _ _ _ _ | all _ _ _ => simp [tpFtv]

theorem toHolCtx_agree_theta (θ₁ θ₂ : Nat → Ty UNat) (ts : TpList)
    (h : ∀ i, i < tpsFtvFn ts → θ₁ i = θ₂ i) :
    toHolCtx θ₁ ts = toHolCtx θ₂ ts := by
  induction ts with
  | nil => rfl
  | cons a rest ih =>
    simp only [toHolCtx]
    rw [toHolTp_agree_theta θ₁ θ₂ defaultArgs a (fun i hi => h i (by simp only [tpsFtvFn]; omega)),
        ih (fun i hi => h i (by simp only [tpsFtvFn]; omega))]

private theorem var_vz_heqSem {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat}
    (hΓ : Γ₁ = Γ₂) (hτ : τ₁ = τ₂) :
    HEq (Var.vz : Var (τ₁ :: Γ₁) τ₁) (Var.vz : Var (τ₂ :: Γ₂) τ₂) := by
  subst hΓ; subst hτ; rfl

private theorem var_vs_heqSem {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} {σ₁ σ₂ τ₁ τ₂ : Ty UNat}
    (hΓ : Γ₁ = Γ₂) (hσ : σ₁ = σ₂) (hτ : τ₁ = τ₂)
    {v₁ : Var Γ₁ τ₁} {v₂ : Var Γ₂ τ₂} (hv : HEq v₁ v₂) :
    HEq (Var.vs (σ := σ₁) v₁) (Var.vs (σ := σ₂) v₂) := by
  subst hΓ; subst hσ; subst hτ; cases eq_of_heq hv; rfl

private theorem toHolVar_heq_theta (θ₁ θ₂ : Nat → Ty UNat) (ts : TpList) (i : UNat) (a : Tp)
    (h1 : tpsNthFn ts i.toNat = some a)
    (hθ : ∀ k, k < tpsFtvFn ts → θ₁ k = θ₂ k) :
    HEq (toHolVar θ₁ ts i a h1) (toHolVar θ₂ ts i a h1) := by
  induction ts generalizing i with
  | nil => cases h1
  | cons b rest ih =>
    cases i with
    | z =>
      simp only [UNat.toNat_z, tpsNthFn, Option.some.injEq] at h1
      subst h1
      exact var_vz_heqSem
        (toHolCtx_agree_theta θ₁ θ₂ rest (fun k hk => hθ k (by simp only [tpsFtvFn]; omega)))
        (toHolTp_agree_theta θ₁ θ₂ defaultArgs b (fun k hk => hθ k (by simp only [tpsFtvFn]; omega)))
    | s j =>
      simp only [UNat.toNat_s, tpsNthFn] at h1
      exact var_vs_heqSem
        (toHolCtx_agree_theta θ₁ θ₂ rest (fun k hk => hθ k (by simp only [tpsFtvFn]; omega)))
        (toHolTp_agree_theta θ₁ θ₂ defaultArgs b (fun k hk => hθ k (by simp only [tpsFtvFn]; omega)))
        (toHolTp_agree_theta θ₁ θ₂ defaultArgs a (fun k hk =>
          hθ k (by have := tpFtv_le_tpsFtvFn h1; simp only [tpsFtvFn]; omega)))
        (ih j h1 (fun k hk => hθ k (by simp only [tpsFtvFn]; omega)))

/-! ## Section 2: Constant-Preserving Translation `toHolTmSem` -/

def getArrDomainSem : Option Tp → Option Tp
  | some (.arr a _) => some a
  | _ => none

def getAllBodySem : Option Tp → Option Tp
  | some (.all b) => some b
  | _ => none

/-- Constant-preserving translation of a `tmBindClosed` well-typed Megalodon term (in a plain
context) into an intrinsically-typed `HOL.Term RawMegConst`. -/
def toHolTmSem (env : TermEnv) (henv : WellTypedEnv env) (θ α : Nat → Ty UNat) :
    (ts : TpList) → PlainCtx ts → (m : Tm) → (ty : Tp) →
    tmBindClosed m = true → TmPlainInfer env ts m ty →
    Term RawMegConst (toHolCtx θ ts) (toHolTp θ α ty)
  | ts, hctx, .db i, ty, _, hi =>
    have hn : tpsNthFn ts i.toNat = some ty := by cases hi with | db h => exact h
    have hp : tpPlainShape ty = true := hctx i.toNat ty hn
    castTySem (toHolTp_plain θ defaultArgs α hp) (.var (toHolVar θ ts i ty hn))
  | _, _, .prim i, ty, _, hi =>
    have hftv : tpFtv ty = 0 := by
      cases hi with | prim hp => exact (henv.prims_closed i.toNat ty hp).1
    castTySem (toHolTp_eq_instPolyTp hftv θ α)
      (.const (.prim i ty (takeArgs (tpAllDepth ty) α)))
  | _, _, .named n, ty, _, hi =>
    have hftv : tpFtv ty = 0 := by
      cases hi with | named hg hinf => exact (henv.inferNamed_ok hg hinf).1
    castTySem (toHolTp_eq_instPolyTp hftv θ α)
      (.const (.named n ty (takeArgs (tpAllDepth ty) α)))
  | ts, hctx, .app f x, ty, hbc, hi =>
    match hdom : getArrDomainSem (inferTpFn env ts f) with
    | some a =>
      have hbc' : tmBindClosed f = true ∧ tmBindClosed x = true := by
        simpa [tmBindClosed, Bool.and_eq_true] using hbc
      have hpair : TmPlainInfer env ts f (.arr a ty) ∧ TmPlainInfer env ts x a := by
        cases hi with
        | @app _ _ _ a' _ hf hx =>
          have h1 := inferTpFn_eq_of_plainInfer hf
          rw [h1] at hdom
          simp only [getArrDomainSem, Option.some.injEq] at hdom
          subst hdom
          exact ⟨hf, hx⟩
      .app (toHolTmSem env henv θ α ts hctx f (.arr a ty) hbc'.1 hpair.1)
           (toHolTmSem env henv θ defaultArgs ts hctx x a hbc'.2 hpair.2)
    | none =>
      False.elim (by
        cases hi with
        | app hf _ =>
          have h1 := inferTpFn_eq_of_plainInfer hf
          rw [h1] at hdom; simp [getArrDomainSem] at hdom)
  | ts, hctx, .lam a b, ty, hbc, hi =>
    match ty with
    | .arr a' c =>
      have hpair : tpPlainShape a' = true ∧ TmPlainInfer env (.cons a' ts) b c := by
        cases hi with | lam ha hb => exact ⟨ha, hb⟩
      .lam (toHolTmSem env henv θ α (.cons a' ts) (plainCtx_cons hpair.1 hctx) b c hbc hpair.2)
    | .var _ | .prop | .base _ | .all _ => False.elim (by cases hi)
  | ts, hctx, .imp p q, ty, hbc, hi =>
    match ty with
    | .prop =>
      have hbc' : tmBindClosed p = true ∧ tmBindClosed q = true := by
        simpa [tmBindClosed, Bool.and_eq_true] using hbc
      have hpair : TmPlainInfer env ts p .prop ∧ TmPlainInfer env ts q .prop := by
        cases hi with | imp hp hq => exact ⟨hp, hq⟩
      .imp (toHolTmSem env henv θ defaultArgs ts hctx p .prop hbc'.1 hpair.1)
           (toHolTmSem env henv θ defaultArgs ts hctx q .prop hbc'.2 hpair.2)
    | .var _ | .base _ | .arr _ _ | .all _ => False.elim (by cases hi)
  | ts, hctx, .all a b, ty, hbc, hi =>
    match ty with
    | .prop =>
      have hpair : tpPlainShape a = true ∧ TmPlainInfer env (.cons a ts) b .prop := by
        cases hi with | all ha hb => exact ⟨ha, hb⟩
      .all (toHolTmSem env henv θ defaultArgs (.cons a ts) (plainCtx_cons hpair.1 hctx) b .prop hbc hpair.2)
    | .var _ | .base _ | .arr _ _ | .all _ => False.elim (by cases hi)
  | ts, hctx, .typeApp f a, ty, hbc, hi =>
    match hbody : getAllBodySem (inferTpFn env ts f) with
    | some b =>
      have hinfo : tpPlainShape a = true ∧ TmPlainInfer env ts f (.all b) ∧ ty = tpInst 0 a b := by
        cases hi with
        | @typeApp _ _ _ b' ha hf =>
          have h1 := inferTpFn_eq_of_plainInfer hf
          rw [h1] at hbody
          simp only [getAllBodySem, Option.some.injEq] at hbody
          subst hbody
          exact ⟨ha, hf, rfl⟩
      have hty : toHolTp θ (tCons (toHolTp θ defaultArgs a) α) (.all b) = toHolTp θ α ty := by
        rw [hinfo.2.2, toHolTp_tpInst0 hinfo.1]
        rfl
      castTySem hty
        (toHolTmSem env henv θ (tCons (toHolTp θ defaultArgs a) α) ts hctx f (.all b) hbc hinfo.2.1)
    | none =>
      False.elim (by
        cases hi with
        | typeApp _ hf =>
          have h1 := inferTpFn_eq_of_plainInfer hf
          rw [h1] at hbody; simp [getAllBodySem] at hbody)
  | _, _, .typeLam b, ty, hbc, hi =>
    match ty with
    | .all c =>
      have hbc' : tmFv b = 0 ∧ tmBindClosed b = true := by
        simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc
      have hb0 : TmPlainInfer env .nil b c := by
        cases hi with | typeLam hb => exact tmPlainInfer_ctx_agree (fun i hlt => by omega) hb
      weakenNilSem (toHolTmSem env henv (tCons (α 0) θ) (tTail α) .nil plainCtx_nil b c hbc'.2 hb0)
    | .var _ | .prop | .base _ | .arr _ _ => False.elim (by cases hi)
  | _, _, .typeAll _, _, _, hi => False.elim (by cases hi)

/-! ### Unfolding equations & congruence helpers for `toHolTmSem` -/

theorem toHolTmSem_app {env : TermEnv} (henv : WellTypedEnv env) (θ α : Nat → Ty UNat)
    {ts : TpList} (hctx : PlainCtx ts) {f x : Tm} {a ty : Tp}
    (hbc : tmBindClosed (.app f x) = true) (hbc_f : tmBindClosed f = true)
    (hbc_x : tmBindClosed x = true)
    (hi : TmPlainInfer env ts (.app f x) ty)
    (hf : TmPlainInfer env ts f (.arr a ty)) (hx : TmPlainInfer env ts x a) :
    toHolTmSem env henv θ α ts hctx (.app f x) ty hbc hi =
      .app (toHolTmSem env henv θ α ts hctx f (.arr a ty) hbc_f hf)
           (toHolTmSem env henv θ defaultArgs ts hctx x a hbc_x hx) := by
  conv_lhs => unfold toHolTmSem
  have hinf := inferTpFn_eq_of_plainInfer hf
  split
  · next a' heq =>
    rw [hinf] at heq
    simp only [getArrDomainSem, Option.some.injEq] at heq
    subst heq; rfl
  · next heq =>
    rw [hinf] at heq; simp [getArrDomainSem] at heq

theorem toHolTmSem_lam {env : TermEnv} (henv : WellTypedEnv env) (θ α : Nat → Ty UNat)
    {ts : TpList} (hctx : PlainCtx ts) {a b : Tp} {m : Tm}
    (ha : tpPlainShape a = true)
    (hbc : tmBindClosed (.lam a m) = true) (hi : TmPlainInfer env ts (.lam a m) (.arr a b))
    (hm : TmPlainInfer env (.cons a ts) m b) :
    toHolTmSem env henv θ α ts hctx (.lam a m) (.arr a b) hbc hi =
      .lam (toHolTmSem env henv θ α (.cons a ts) (plainCtx_cons ha hctx) m b hbc hm) := rfl

theorem toHolTmSem_imp {env : TermEnv} (henv : WellTypedEnv env) (θ α : Nat → Ty UNat)
    {ts : TpList} (hctx : PlainCtx ts) {p q : Tm}
    (hbc : tmBindClosed (.imp p q) = true) (hbc_p : tmBindClosed p = true)
    (hbc_q : tmBindClosed q = true)
    (hi : TmPlainInfer env ts (.imp p q) .prop)
    (hp : TmPlainInfer env ts p .prop) (hq : TmPlainInfer env ts q .prop) :
    toHolTmSem env henv θ α ts hctx (.imp p q) .prop hbc hi =
      .imp (toHolTmSem env henv θ defaultArgs ts hctx p .prop hbc_p hp)
           (toHolTmSem env henv θ defaultArgs ts hctx q .prop hbc_q hq) := rfl

theorem toHolTmSem_all {env : TermEnv} (henv : WellTypedEnv env) (θ α : Nat → Ty UNat)
    {ts : TpList} (hctx : PlainCtx ts) {a : Tp} {m : Tm}
    (ha : tpPlainShape a = true)
    (hbc : tmBindClosed (.all a m) = true) (hi : TmPlainInfer env ts (.all a m) .prop)
    (hm : TmPlainInfer env (.cons a ts) m .prop) :
    toHolTmSem env henv θ α ts hctx (.all a m) .prop hbc hi =
      .all (toHolTmSem env henv θ defaultArgs (.cons a ts) (plainCtx_cons ha hctx) m .prop hbc hm) := rfl

theorem toHolTmSem_typeApp {env : TermEnv} (henv : WellTypedEnv env) (θ α : Nat → Ty UNat)
    {ts : TpList} (hctx : PlainCtx ts) {f : Tm} {a b : Tp}
    (hbc : tmBindClosed (.typeApp f a) = true)
    (ha : tpPlainShape a = true)
    (hi : TmPlainInfer env ts (.typeApp f a) (tpInst 0 a b))
    (hf : TmPlainInfer env ts f (.all b)) :
    toHolTmSem env henv θ α ts hctx (.typeApp f a) (tpInst 0 a b) hbc hi =
      castTySem (by rw [toHolTp_tpInst0 ha]; rfl)
        (toHolTmSem env henv θ (tCons (toHolTp θ defaultArgs a) α) ts hctx f (.all b) hbc hf) := by
  conv_lhs => unfold toHolTmSem
  have hinf := inferTpFn_eq_of_plainInfer hf
  split
  · next b' heq =>
    rw [hinf] at heq
    simp only [getAllBodySem, Option.some.injEq] at heq
    subst heq; rfl
  · next heq =>
    rw [hinf] at heq; simp [getAllBodySem] at heq

theorem toHolTmSem_typeLam {env : TermEnv} (henv : WellTypedEnv env) (θ α : Nat → Ty UNat)
    {ts : TpList} (hctx : PlainCtx ts) {b : Tm} {c : Tp}
    (hbc : tmBindClosed (.typeLam b) = true) (hbc_b : tmBindClosed b = true)
    (hi : TmPlainInfer env ts (.typeLam b) (.all c))
    (hb0 : TmPlainInfer env .nil b c) :
    toHolTmSem env henv θ α ts hctx (.typeLam b) (.all c) hbc hi =
      weakenNilSem (toHolTmSem env henv (tCons (α 0) θ) (tTail α) .nil plainCtx_nil b c hbc_b hb0) := rfl

private theorem toHolTmSem_ty_heq {env : TermEnv} (henv : WellTypedEnv env) (θ α : Nat → Ty UNat)
    {ts : TpList} (hctx : PlainCtx ts) {m : Tm} {ty₁ ty₂ : Tp} (h : ty₁ = ty₂)
    (hbc : tmBindClosed m = true) (h1 : TmPlainInfer env ts m ty₁) (h2 : TmPlainInfer env ts m ty₂) :
    HEq (toHolTmSem env henv θ α ts hctx m ty₁ hbc h1)
        (toHolTmSem env henv θ α ts hctx m ty₂ hbc h2) := by
  subst h; rfl

private theorem toHolTmSem_alpha_heq {env : TermEnv} (henv : WellTypedEnv env) (θ : Nat → Ty UNat)
    {α₁ α₂ : Nat → Ty UNat} {ts : TpList} (hctx : PlainCtx ts) {m : Tm} {ty : Tp} (h : α₁ = α₂)
    (hbc : tmBindClosed m = true) (hi : TmPlainInfer env ts m ty) :
    HEq (toHolTmSem env henv θ α₁ ts hctx m ty hbc hi)
        (toHolTmSem env henv θ α₂ ts hctx m ty hbc hi) := by
  subst h; rfl

private theorem sem_var_heq {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat}
    (hΓ : Γ₁ = Γ₂) (hτ : τ₁ = τ₂) {v₁ : Var Γ₁ τ₁} {v₂ : Var Γ₂ τ₂} (hv : HEq v₁ v₂) :
    HEq (Term.var (Const := RawMegConst) v₁) (Term.var (Const := RawMegConst) v₂) := by
  subst hΓ; subst hτ; cases eq_of_heq hv; rfl

private theorem sem_const_heq {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat}
    (hΓ : Γ₁ = Γ₂) (hτ : τ₁ = τ₂) {c₁ : RawMegConst τ₁} {c₂ : RawMegConst τ₂} (hc : HEq c₁ c₂) :
    HEq (Term.const (Γ := Γ₁) c₁) (Term.const (Γ := Γ₂) c₂) := by
  subst hΓ; subst hτ; cases eq_of_heq hc; rfl

private theorem sem_app_heq {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} {σ₁ σ₂ τ₁ τ₂ : Ty UNat}
    (hΓ : Γ₁ = Γ₂) (hσ : σ₁ = σ₂) (hτ : τ₁ = τ₂)
    {f₁ : Term RawMegConst Γ₁ (.arr σ₁ τ₁)} {f₂ : Term RawMegConst Γ₂ (.arr σ₂ τ₂)}
    {x₁ : Term RawMegConst Γ₁ σ₁} {x₂ : Term RawMegConst Γ₂ σ₂}
    (hf : HEq f₁ f₂) (hx : HEq x₁ x₂) :
    HEq (Term.app f₁ x₁) (Term.app f₂ x₂) := by
  subst hΓ; subst hσ; subst hτ; cases eq_of_heq hf; cases eq_of_heq hx; rfl

private theorem sem_lam_heq {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} {σ₁ σ₂ τ₁ τ₂ : Ty UNat}
    (hΓ : Γ₁ = Γ₂) (hσ : σ₁ = σ₂) (hτ : τ₁ = τ₂)
    {b₁ : Term RawMegConst (σ₁ :: Γ₁) τ₁} {b₂ : Term RawMegConst (σ₂ :: Γ₂) τ₂}
    (hb : HEq b₁ b₂) :
    HEq (Term.lam b₁) (Term.lam b₂) := by
  subst hΓ; subst hσ; subst hτ; cases eq_of_heq hb; rfl

private theorem sem_imp_heq {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} (hΓ : Γ₁ = Γ₂)
    {p₁ q₁ : Formula RawMegConst Γ₁} {p₂ q₂ : Formula RawMegConst Γ₂}
    (hp : HEq p₁ p₂) (hq : HEq q₁ q₂) :
    HEq (Term.imp p₁ q₁) (Term.imp p₂ q₂) := by
  subst hΓ; cases eq_of_heq hp; cases eq_of_heq hq; rfl

private theorem sem_all_heq {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} {σ₁ σ₂ : Ty UNat}
    (hΓ : Γ₁ = Γ₂) (hσ : σ₁ = σ₂)
    {b₁ : Formula RawMegConst (σ₁ :: Γ₁)} {b₂ : Formula RawMegConst (σ₂ :: Γ₂)}
    (hb : HEq b₁ b₂) :
    HEq (Term.all b₁) (Term.all b₂) := by
  subst hΓ; subst hσ; cases eq_of_heq hb; rfl

private theorem takeArgs_eq_of_agree {k : Nat} {α β : Nat → Ty UNat}
    (h : ∀ j, j < k → α j = β j) : takeArgs k α = takeArgs k β :=
  funext (fun j => h j.val j.isLt)

/-- `toHolTmSem` only inspects the first `tpAllDepth ty` entries of the pending type stream `α`. -/
theorem toHolTmSem_agreeOn {env : TermEnv} (henv : WellTypedEnv env) (θ α β : Nat → Ty UNat)
    {ts : TpList} (hctx : PlainCtx ts) {m : Tm} {ty : Tp}
    (hbc : tmBindClosed m = true) (hi : TmPlainInfer env ts m ty)
    (hagree : ∀ k, k < tpAllDepth ty → α k = β k) :
    HEq (toHolTmSem env henv θ α ts hctx m ty hbc hi)
        (toHolTmSem env henv θ β ts hctx m ty hbc hi) := by
  induction m generalizing θ α β ts ty with
  | db i =>
    unfold toHolTmSem
    exact (castTySem_heq _ _).trans (castTySem_heq _ _).symm
  | prim i =>
    unfold toHolTmSem
    have hargs := takeArgs_eq_of_agree hagree
    refine (castTySem_heq _ _).trans ?_
    refine (sem_const_heq rfl (by rw [hargs]) (by rw [hargs])).trans (castTySem_heq _ _).symm
  | named n =>
    unfold toHolTmSem
    have hargs := takeArgs_eq_of_agree hagree
    refine (castTySem_heq _ _).trans ?_
    refine (sem_const_heq rfl (by rw [hargs]) (by rw [hargs])).trans (castTySem_heq _ _).symm
  | app f x ihf _ =>
    cases hi with
    | @app _ _ _ a _ hf hx =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      rw [toHolTmSem_app henv θ α hctx (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.app hf hx) hf hx,
          toHolTmSem_app henv θ β hctx (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.app hf hx) hf hx]
      exact sem_app_heq rfl rfl (toHolTp_agreeOn θ α β ty hagree)
        (ihf θ α β hctx hbc.1 hf hagree) HEq.rfl
  | lam a b ih =>
    cases hi with
    | @lam _ _ _ c hp hb =>
      rw [toHolTmSem_lam henv θ α hctx hp hbc (.lam hp hb) hb,
          toHolTmSem_lam henv θ β hctx hp hbc (.lam hp hb) hb]
      exact sem_lam_heq rfl rfl (toHolTp_agreeOn θ α β c hagree)
        (ih θ α β (plainCtx_cons hp hctx) hbc hb hagree)
  | imp p q _ _ =>
    cases hi with
    | imp hp hq =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      rw [toHolTmSem_imp henv θ α hctx (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.imp hp hq) hp hq,
          toHolTmSem_imp henv θ β hctx (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.imp hp hq) hp hq]
      rfl
  | all a b _ =>
    cases hi with
    | all hp hb =>
      rw [toHolTmSem_all henv θ α hctx hp hbc (.all hp hb) hb,
          toHolTmSem_all henv θ β hctx hp hbc (.all hp hb) hb]
      rfl
  | typeApp f a ih =>
    cases hi with
    | @typeApp _ _ _ b ha hf =>
      rw [toHolTmSem_typeApp henv θ α hctx hbc ha (.typeApp ha hf) hf,
          toHolTmSem_typeApp henv θ β hctx hbc ha (.typeApp ha hf) hf]
      refine (castTySem_heq _ _).trans ((ih θ (tCons (toHolTp θ defaultArgs a) α)
        (tCons (toHolTp θ defaultArgs a) β) hctx hbc hf ?_).trans (castTySem_heq _ _).symm)
      intro k hk
      cases k with
      | zero => rfl
      | succ j =>
        simp only [tpAllDepth] at hk
        rw [tpAllDepth_tpInst 0 ha] at hagree
        exact hagree j (by omega)
  | typeLam b ih =>
    cases hi with
    | @typeLam _ _ c hb =>
      have hbc' : tmFv b = 0 ∧ tmBindClosed b = true := by
        simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc
      have hb0 : TmPlainInfer env .nil b c := tmPlainInfer_ctx_agree (fun i hlt => by omega) hb
      rw [toHolTmSem_typeLam henv θ α hctx hbc hbc'.2 (.typeLam hb) hb0,
          toHolTmSem_typeLam henv θ β hctx hbc hbc'.2 (.typeLam hb) hb0]
      have h0 : α 0 = β 0 := hagree 0 (by simp [tpAllDepth])
      have htail : ∀ k, k < tpAllDepth c → tTail α k = tTail β k := fun k hk =>
        hagree (k + 1) (by simp only [tpAllDepth]; omega)
      have hinner : HEq (toHolTmSem env henv (tCons (α 0) θ) (tTail α) .nil plainCtx_nil b c hbc'.2 hb0)
                        (toHolTmSem env henv (tCons (β 0) θ) (tTail β) .nil plainCtx_nil b c hbc'.2 hb0) := by
        rw [h0]
        exact ih (tCons (β 0) θ) (tTail α) (tTail β) plainCtx_nil hbc'.2 hb0 htail
      exact weakenNilSem_heq rfl (by rw [h0]; exact toHolTp_agreeOn _ _ _ _ htail) hinner
  | typeAll _ => cases hi

theorem toHolTmSem_plain_alpha {env : TermEnv} (henv : WellTypedEnv env) (θ α β : Nat → Ty UNat)
    {ts : TpList} (hctx : PlainCtx ts) {m : Tm} {ty : Tp}
    (hp : tpPlainShape ty = true) (hbc : tmBindClosed m = true) (hi : TmPlainInfer env ts m ty) :
    toHolTmSem env henv θ α ts hctx m ty hbc hi =
      castTySem (toHolTp_plain θ β α hp) (toHolTmSem env henv θ β ts hctx m ty hbc hi) := by
  have h1 := toHolTmSem_agreeOn henv θ α β hctx hbc hi
    (fun k hk => by rw [tpAllDepth_eq_zero_of_plain hp] at hk; omega)
  exact eq_of_heq (h1.trans (castTySem_heq _ _).symm)

/-- `toHolTmSem` only depends on `θ` up to `max (tmFtv m) (tpsFtvFn ts)`. -/
theorem toHolTmSem_agree_theta {env : TermEnv} (henv : WellTypedEnv env)
    (θ₁ θ₂ α : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts) {m : Tm} {ty : Tp}
    (hbc : tmBindClosed m = true) (hi : TmPlainInfer env ts m ty)
    (hθ : ∀ k, k < max (tmFtv m) (tpsFtvFn ts) → θ₁ k = θ₂ k) :
    HEq (toHolTmSem env henv θ₁ α ts hctx m ty hbc hi)
        (toHolTmSem env henv θ₂ α ts hctx m ty hbc hi) := by
  induction m generalizing θ₁ θ₂ α ts ty with
  | db i =>
    unfold toHolTmSem
    have hΓ := toHolCtx_agree_theta θ₁ θ₂ ts (fun k hk => hθ k (by omega))
    have hτ := toHolTp_agree_theta θ₁ θ₂ defaultArgs ty
      (fun k hk => hθ k (by have := tmPlainInfer_ty_ftv_le henv hi; omega))
    refine (castTySem_heq _ _).trans ?_
    refine (sem_var_heq hΓ hτ (toHolVar_heq_theta θ₁ θ₂ ts i ty _ (fun k hk => hθ k (by omega)))).trans
      (castTySem_heq _ _).symm
  | prim i =>
    unfold toHolTmSem
    have hΓ := toHolCtx_agree_theta θ₁ θ₂ ts (fun k hk => hθ k (by omega))
    exact (castTySem_heq _ _).trans ((sem_const_heq hΓ rfl HEq.rfl).trans (castTySem_heq _ _).symm)
  | named n =>
    unfold toHolTmSem
    have hΓ := toHolCtx_agree_theta θ₁ θ₂ ts (fun k hk => hθ k (by omega))
    exact (castTySem_heq _ _).trans ((sem_const_heq hΓ rfl HEq.rfl).trans (castTySem_heq _ _).symm)
  | app f x ihf ihx =>
    cases hi with
    | @app _ _ _ a _ hf hx =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      rw [toHolTmSem_app henv θ₁ α hctx (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.app hf hx) hf hx,
          toHolTmSem_app henv θ₂ α hctx (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.app hf hx) hf hx]
      have hΓ := toHolCtx_agree_theta θ₁ θ₂ ts (fun k hk => hθ k (by simp only [tmFtv] at *; omega))
      have hσ := toHolTp_agree_theta θ₁ θ₂ defaultArgs a (fun k hk =>
        hθ k (by have := tmPlainInfer_ty_ftv_le henv hx; simp only [tmFtv]; omega))
      have hτ := toHolTp_agree_theta θ₁ θ₂ α ty (fun k hk =>
        hθ k (by have := tmPlainInfer_ty_ftv_le henv (.app hf hx); omega))
      exact sem_app_heq hΓ hσ hτ
        (ihf θ₁ θ₂ α hctx hbc.1 hf (fun k hk => hθ k (by simp only [tmFtv]; omega)))
        (ihx θ₁ θ₂ defaultArgs hctx hbc.2 hx (fun k hk => hθ k (by simp only [tmFtv]; omega)))
  | lam a b ih =>
    cases hi with
    | @lam _ _ _ c hp hb =>
      rw [toHolTmSem_lam henv θ₁ α hctx hp hbc (.lam hp hb) hb,
          toHolTmSem_lam henv θ₂ α hctx hp hbc (.lam hp hb) hb]
      have hΓ := toHolCtx_agree_theta θ₁ θ₂ ts (fun k hk => hθ k (by simp only [tmFtv]; omega))
      have hσ := toHolTp_agree_theta θ₁ θ₂ defaultArgs a (fun k hk =>
        hθ k (by simp only [tmFtv]; omega))
      have hτ := toHolTp_agree_theta θ₁ θ₂ α c (fun k hk =>
        hθ k (by have := tmPlainInfer_ty_ftv_le henv (.lam hp hb); simp only [tpFtv] at this; omega))
      exact sem_lam_heq hΓ hσ hτ
        (ih θ₁ θ₂ α (plainCtx_cons hp hctx) hbc hb (fun k hk =>
          hθ k (by simp only [tpsFtvFn, tmFtv] at hk ⊢; omega)))
  | imp p q ihp ihq =>
    cases hi with
    | imp hp hq =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      rw [toHolTmSem_imp henv θ₁ α hctx (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.imp hp hq) hp hq,
          toHolTmSem_imp henv θ₂ α hctx (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.imp hp hq) hp hq]
      have hΓ := toHolCtx_agree_theta θ₁ θ₂ ts (fun k hk => hθ k (by simp only [tmFtv]; omega))
      exact sem_imp_heq hΓ
        (ihp θ₁ θ₂ defaultArgs hctx hbc.1 hp (fun k hk => hθ k (by simp only [tmFtv]; omega)))
        (ihq θ₁ θ₂ defaultArgs hctx hbc.2 hq (fun k hk => hθ k (by simp only [tmFtv]; omega)))
  | all a b ih =>
    cases hi with
    | all hp hb =>
      rw [toHolTmSem_all henv θ₁ α hctx hp hbc (.all hp hb) hb,
          toHolTmSem_all henv θ₂ α hctx hp hbc (.all hp hb) hb]
      have hΓ := toHolCtx_agree_theta θ₁ θ₂ ts (fun k hk => hθ k (by simp only [tmFtv]; omega))
      have hσ := toHolTp_agree_theta θ₁ θ₂ defaultArgs a (fun k hk =>
        hθ k (by simp only [tmFtv]; omega))
      exact sem_all_heq hΓ hσ
        (ih θ₁ θ₂ defaultArgs (plainCtx_cons hp hctx) hbc hb (fun k hk =>
          hθ k (by simp only [tpsFtvFn, tmFtv] at hk ⊢; omega)))
  | typeApp f a ih =>
    cases hi with
    | @typeApp _ _ _ b ha hf =>
      rw [toHolTmSem_typeApp henv θ₁ α hctx hbc ha (.typeApp ha hf) hf,
          toHolTmSem_typeApp henv θ₂ α hctx hbc ha (.typeApp ha hf) hf]
      have ha_eq : toHolTp θ₁ defaultArgs a = toHolTp θ₂ defaultArgs a :=
        toHolTp_agree_theta θ₁ θ₂ defaultArgs a (fun k hk => hθ k (by simp only [tmFtv]; omega))
      refine (castTySem_heq _ _).trans ?_
      have hf_bc : tmBindClosed f = true := hbc
      have hih := ih θ₁ θ₂ (tCons (toHolTp θ₁ defaultArgs a) α) hctx hf_bc hf
        (fun k hk => hθ k (by simp only [tmFtv]; omega))
      have hα := toHolTmSem_alpha_heq henv θ₂ hctx (congrArg (fun t => tCons t α) ha_eq) hf_bc hf
      exact (hih.trans hα).trans (castTySem_heq _ _).symm
  | typeLam b ih =>
    cases hi with
    | @typeLam _ _ c hb =>
      have hbc' : tmFv b = 0 ∧ tmBindClosed b = true := by
        simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc
      have hb0 : TmPlainInfer env .nil b c := tmPlainInfer_ctx_agree (fun i hlt => by omega) hb
      rw [toHolTmSem_typeLam henv θ₁ α hctx hbc hbc'.2 (.typeLam hb) hb0,
          toHolTmSem_typeLam henv θ₂ α hctx hbc hbc'.2 (.typeLam hb) hb0]
      have hΓ := toHolCtx_agree_theta θ₁ θ₂ ts (fun k hk => hθ k (by simp only [tmFtv]; omega))
      have hθ_b : ∀ k, k < max (tmFtv b) (tpsFtvFn .nil) → tCons (α 0) θ₁ k = tCons (α 0) θ₂ k := by
        intro k hk
        cases k with
        | zero => rfl
        | succ j =>
          simp only [tpsFtvFn, Nat.max_zero] at hk
          exact hθ j (by simp only [tmFtv]; omega)
      have hτ := toHolTp_agree_theta (tCons (α 0) θ₁) (tCons (α 0) θ₂) (tTail α) c (fun k hk =>
        hθ_b k (by have := tmPlainInfer_ty_ftv_le henv hb0; simp only [tpsFtvFn] at this ⊢; omega))
      exact weakenNilSem_heq hΓ hτ (ih (tCons (α 0) θ₁) (tCons (α 0) θ₂) (tTail α) plainCtx_nil hbc'.2 hb0 hθ_b)
  | typeAll _ => cases hi

/-- Environment extension preserving primitive table and every existing named symbol's type
(satisfied by `admitParam`, `admitDef`, and `admitDefRealizeAcyclic`). -/
structure EnvExtends (env₁ env₂ : TermEnv) : Prop where
  ps_eq : env₁.ps = env₂.ps
  named_preserved : ∀ n e₁ a, ttGetFn env₁.tt n = e₁ → InferNamed e₁ a →
    ∃ e₂, ttGetFn env₂.tt n = e₂ ∧ InferNamed e₂ a

theorem tmPlainInfer_of_envExtends {env₁ env₂ : TermEnv} (hext : EnvExtends env₁ env₂)
    {ts : TpList} {m : Tm} {ty : Tp} (h : TmPlainInfer env₁ ts m ty) :
    TmPlainInfer env₂ ts m ty := by
  induction h with
  | db hn => exact .db hn
  | prim hp => exact .prim (hext.ps_eq ▸ hp)
  | named hg hi =>
    obtain ⟨e₂, hg₂, hi₂⟩ := hext.named_preserved _ _ _ hg hi
    exact .named hg₂ hi₂
  | app _ _ ihf ihx => exact .app ihf ihx
  | typeApp ha _ ih => exact .typeApp ha ih
  | lam ha _ ih => exact .lam ha ih
  | typeLam _ ih => exact .typeLam ih
  | imp _ _ ihp ihq => exact .imp ihp ihq
  | all ha _ ih => exact .all ha ih

theorem tmGenProp_of_envExtends {env₁ env₂ : TermEnv} (hext : EnvExtends env₁ env₂)
    {ts : TpList} {m : Tm} (h : TmGenProp env₁ ts m) : TmGenProp env₂ ts m := by
  induction h with
  | ofInfer hi => exact .ofInfer (tmPlainInfer_of_envExtends hext hi)
  | typeAll _ ih => exact .typeAll ih
  | imp _ _ ihp ihq => exact .imp ihp ihq
  | all ha _ ih => exact .all ha ih

/-- Environment invariance: extending an environment (via `admitParam`, `admitDef`, or
`admitDefRealizeAcyclic`) leaves `toHolTmSem` **strictly identical**. -/
theorem toHolTmSem_envExtends {env₁ env₂ : TermEnv} (hext : EnvExtends env₁ env₂)
    (henv₁ : WellTypedEnv env₁) (henv₂ : WellTypedEnv env₂)
    (θ α : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts) {m : Tm} {ty : Tp}
    (hbc : tmBindClosed m = true)
    (h1 : TmPlainInfer env₁ ts m ty) (h2 : TmPlainInfer env₂ ts m ty) :
    toHolTmSem env₁ henv₁ θ α ts hctx m ty hbc h1 =
      toHolTmSem env₂ henv₂ θ α ts hctx m ty hbc h2 := by
  induction m generalizing θ α ts ty with
  | db _ | prim _ | named _ => rfl
  | app f x ihf ihx =>
    cases h1 with
    | @app _ _ _ a₁ _ hf1 hx1 =>
      cases h2 with
      | @app _ _ _ a₂ _ hf2 hx2 =>
        have ha : a₁ = a₂ := tmPlainInfer_unique (tmPlainInfer_of_envExtends hext hx1) hx2
        subst ha
        simp only [tmBindClosed, Bool.and_eq_true] at hbc
        rw [toHolTmSem_app henv₁ θ α hctx (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.app hf1 hx1) hf1 hx1,
            toHolTmSem_app henv₂ θ α hctx (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.app hf2 hx2) hf2 hx2,
            ihf θ α hctx hbc.1 hf1 hf2, ihx θ defaultArgs hctx hbc.2 hx1 hx2]
  | lam a b ih =>
    cases h1 with
    | @lam _ _ _ c hp hb1 =>
      cases h2 with
      | lam _ hb2 =>
        rw [toHolTmSem_lam henv₁ θ α hctx hp hbc (.lam hp hb1) hb1,
            toHolTmSem_lam henv₂ θ α hctx hp hbc (.lam hp hb2) hb2,
            ih θ α (plainCtx_cons hp hctx) hbc hb1 hb2]
  | imp p q ihp ihq =>
    cases h1 with
    | imp hp1 hq1 =>
      cases h2 with
      | imp hp2 hq2 =>
        simp only [tmBindClosed, Bool.and_eq_true] at hbc
        rw [toHolTmSem_imp henv₁ θ α hctx (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.imp hp1 hq1) hp1 hq1,
            toHolTmSem_imp henv₂ θ α hctx (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.imp hp2 hq2) hp2 hq2,
            ihp θ defaultArgs hctx hbc.1 hp1 hp2, ihq θ defaultArgs hctx hbc.2 hq1 hq2]
  | all a b ih =>
    cases h1 with
    | all hp hb1 =>
      cases h2 with
      | all _ hb2 =>
        rw [toHolTmSem_all henv₁ θ α hctx hp hbc (.all hp hb1) hb1,
            toHolTmSem_all henv₂ θ α hctx hp hbc (.all hp hb2) hb2,
            ih θ defaultArgs (plainCtx_cons hp hctx) hbc hb1 hb2]
  | typeApp f a ih =>
    cases h1 with
    | @typeApp _ _ _ b₁ ha hf1 =>
      have hf2 : TmPlainInfer env₂ ts f (.all b₁) := tmPlainInfer_of_envExtends hext hf1
      have hf_bc : tmBindClosed f = true := hbc
      rw [toHolTmSem_typeApp henv₁ θ α hctx hbc ha (.typeApp ha hf1) hf1,
          toHolTmSem_typeApp henv₂ θ α hctx hbc ha h2 hf2,
          ih θ (tCons (toHolTp θ defaultArgs a) α) hctx hf_bc hf1 hf2]
  | typeLam b ih =>
    cases h1 with
    | @typeLam _ _ c hb1 =>
      cases h2 with
      | typeLam hb2 =>
        have hbc' : tmFv b = 0 ∧ tmBindClosed b = true := by
          simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc
        have hb10 : TmPlainInfer env₁ .nil b c := tmPlainInfer_ctx_agree (fun i hlt => by omega) hb1
        have hb20 : TmPlainInfer env₂ .nil b c := tmPlainInfer_ctx_agree (fun i hlt => by omega) hb2
        rw [toHolTmSem_typeLam henv₁ θ α hctx hbc hbc'.2 (.typeLam hb1) hb10,
            toHolTmSem_typeLam henv₂ θ α hctx hbc hbc'.2 (.typeLam hb2) hb20,
            ih (tCons (α 0) θ) (tTail α) plainCtx_nil hbc'.2 hb10 hb20]
  | typeAll _ => cases h1

/-! ## Section 3: Commutation of `toHolTmSem` with Term/Type Shift & Instantiation -/

private theorem toHolVar_congrSem (θ : Nat → Ty UNat) (ts : TpList) {i j : UNat} (hij : i = j)
    (a : Tp) (h1 : tpsNthFn ts i.toNat = some a) (h2 : tpsNthFn ts j.toNat = some a) :
    toHolVar θ ts i a h1 = toHolVar θ ts j a h2 := by
  subst hij; rfl

private theorem toHolVar_weakenMidSem (θ : Nat → Ty UNat) (mid rest : TpList) (i : UNat) (a : Tp)
    (h1 : tpsNthFn rest i.toNat = some a)
    (h2 : tpsNthFn (tpsAppendFn mid rest) (tpsLenFn mid + i.toNat) = some a) :
    weakenMidRename θ mid rest (toHolVar θ rest i a h1) =
      toHolVar θ (tpsAppendFn mid rest) (UNat.ofNat (tpsLenFn mid + i.toNat)) a
        (by rw [UNat.toNat_ofNat]; exact h2) := by
  induction mid with
  | nil =>
    have heq : i = UNat.ofNat (0 + i.toNat) := by simp [UNat.ofNat_toNat]
    exact toHolVar_congrSem θ rest heq a h1 _
  | cons b mid' ih =>
    simp only [tpsLenFn, tpsAppendFn, weakenMidRename]
    have hsucc : tpsLenFn mid' + 1 + i.toNat = (tpsLenFn mid' + i.toNat) + 1 := by omega
    have hof : .s (UNat.ofNat (tpsLenFn mid' + i.toNat)) =
        UNat.ofNat (tpsLenFn mid' + 1 + i.toNat) := by rw [hsucc]; rfl
    have h2' : tpsNthFn (tpsAppendFn mid' rest) (tpsLenFn mid' + i.toNat) = some a := by
      simp only [tpsLenFn, tpsAppendFn] at h2
      rw [hsucc] at h2; exact h2
    rw [ih h2']
    exact toHolVar_congrSem θ (.cons b (tpsAppendFn mid' rest)) hof a
      (by simpa [UNat.toNat_s, UNat.toNat_ofNat, tpsNthFn] using h2') _

private theorem toHolVar_shiftRenameSem (θ : Nat → Ty UNat) (pre mid rest : TpList)
    (i : UNat) (a : Tp)
    (h1 : tpsNthFn (tpsAppendFn pre rest) i.toNat = some a)
    (h2 : tpsNthFn (tpsAppendFn pre (tpsAppendFn mid rest))
            (if i.toNat < tpsLenFn pre then i else UNat.ofNat (tpsLenFn mid + i.toNat)).toNat =
          some a) :
    shiftRename θ pre mid rest (toHolVar θ (tpsAppendFn pre rest) i a h1) =
      toHolVar θ (tpsAppendFn pre (tpsAppendFn mid rest))
        (if i.toNat < tpsLenFn pre then i else UNat.ofNat (tpsLenFn mid + i.toNat)) a h2 := by
  induction pre generalizing i with
  | nil =>
    simp only [tpsLenFn, Nat.not_lt_zero, ↓reduceIte, tpsAppendFn, shiftRename] at h1 h2 ⊢
    exact toHolVar_weakenMidSem θ mid rest i a h1 (by simpa [UNat.toNat_ofNat] using h2)
  | cons b pre' ih =>
    cases i with
    | z =>
      simp only [UNat.toNat_z, tpsLenFn, Nat.zero_lt_succ, ↓reduceIte, tpsAppendFn,
        tpsNthFn, Option.some.injEq] at h1 h2 ⊢
      subst h1; rfl
    | s j =>
      simp only [UNat.toNat_s, tpsLenFn, tpsAppendFn, shiftRename] at h1 h2 ⊢
      by_cases hlt : j.toNat < tpsLenFn pre'
      · have hlt' : j.toNat + 1 < tpsLenFn pre' + 1 := by omega
        simp only [hlt', ↓reduceIte]
        simp only [hlt', ↓reduceIte, UNat.toNat_s, tpsNthFn] at h2
        have hstep := ih j h1 (by simpa [hlt] using h2)
        simp only [hlt, ↓reduceIte] at hstep
        exact congrArg Var.vs hstep
      · have hlt' : ¬ j.toNat + 1 < tpsLenFn pre' + 1 := by omega
        simp only [hlt', ↓reduceIte]
        have hof : .s (UNat.ofNat (tpsLenFn mid + j.toNat)) =
            UNat.ofNat (tpsLenFn mid + (j.toNat + 1)) := by
          have : tpsLenFn mid + (j.toNat + 1) = (tpsLenFn mid + j.toNat) + 1 := by omega
          rw [this]; rfl
        have h2' : tpsNthFn (tpsAppendFn pre' (tpsAppendFn mid rest)) (tpsLenFn mid + j.toNat) = some a := by
          simp only [hlt', ↓reduceIte, UNat.toNat_ofNat] at h2
          have : tpsLenFn mid + (j.toNat + 1) = (tpsLenFn mid + j.toNat) + 1 := by omega
          rw [this] at h2; exact h2
        have hstep := ih j h1 (by simpa [hlt, UNat.toNat_ofNat] using h2')
        simp only [hlt, ↓reduceIte] at hstep
        change Var.vs (shiftRename θ pre' mid rest (toHolVar θ (tpsAppendFn pre' rest) j a h1)) = _
        rw [hstep]
        exact toHolVar_congrSem θ (.cons b (tpsAppendFn pre' (tpsAppendFn mid rest))) hof a
          (by simpa [UNat.toNat_s, UNat.toNat_ofNat, tpsNthFn] using h2') _

theorem toHolTmSem_tmShift_pre {env : TermEnv} (henv : WellTypedEnv env)
    (θ α : Nat → Ty UNat) (pre mid rest : TpList)
    (hctx : PlainCtx (tpsAppendFn pre rest))
    (hctx' : PlainCtx (tpsAppendFn pre (tpsAppendFn mid rest)))
    (m : Tm) (ty : Tp)
    (hbc : tmBindClosed m = true) (hi : TmPlainInfer env (tpsAppendFn pre rest) m ty)
    (hbc' : tmBindClosed (tmShift (tpsLenFn pre) (tpsLenFn mid) m) = true)
    (hi' : TmPlainInfer env (tpsAppendFn pre (tpsAppendFn mid rest))
              (tmShift (tpsLenFn pre) (tpsLenFn mid) m) ty) :
    toHolTmSem env henv θ α (tpsAppendFn pre (tpsAppendFn mid rest)) hctx'
        (tmShift (tpsLenFn pre) (tpsLenFn mid) m) ty hbc' hi' =
      rename (shiftRename θ pre mid rest)
        (toHolTmSem env henv θ α (tpsAppendFn pre rest) hctx m ty hbc hi) := by
  induction m generalizing α pre ty with
  | db i =>
    simp only [tmShift] at hbc' hi' ⊢
    unfold toHolTmSem
    rw [rename_castTySem]; simp only [rename]
    congr 2
    exact (toHolVar_shiftRenameSem θ pre mid rest i ty _ _).symm
  | prim _ =>
    unfold toHolTmSem; rw [rename_castTySem]; rfl
  | named _ =>
    unfold toHolTmSem; rw [rename_castTySem]; rfl
  | app f x ihf ihx =>
    cases hi with
    | @app _ _ _ a _ hf hx =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      simp only [tmShift] at hbc' hi' ⊢
      simp only [tmBindClosed, Bool.and_eq_true] at hbc'
      have hf' := tmPlainInfer_shift_pre (pre := pre) (mid := mid) (rest := rest) hf
      have hx' := tmPlainInfer_shift_pre (pre := pre) (mid := mid) (rest := rest) hx
      rw [toHolTmSem_app henv θ α hctx (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.app hf hx) hf hx,
          toHolTmSem_app henv θ α hctx' (by simp [tmBindClosed, hbc'.1, hbc'.2]) hbc'.1 hbc'.2 hi' hf' hx']
      simp only [rename]
      rw [ihf α pre hctx hctx' (.arr a ty) hbc.1 hf hbc'.1 hf',
          ihx defaultArgs pre hctx hctx' a hbc.2 hx hbc'.2 hx']
      rfl
  | lam a b ih =>
    cases hi with
    | @lam _ _ _ c hp hb =>
      simp only [tmShift] at hbc' hi' ⊢
      have hb' : TmPlainInfer env (.cons a (tpsAppendFn pre (tpsAppendFn mid rest)))
          (tmShift (tpsLenFn (.cons a pre)) (tpsLenFn mid) b) c := by
        simpa [tpsAppendFn, tpsLenFn] using
          tmPlainInfer_shift_pre (pre := .cons a pre) (mid := mid) (rest := rest) hb
      rw [toHolTmSem_lam henv θ α hctx hp hbc (.lam hp hb) hb,
          toHolTmSem_lam henv θ α hctx' hp hbc' hi' hb']
      simp only [rename]
      exact congrArg Term.lam (ih α (.cons a pre) (plainCtx_cons hp hctx) (plainCtx_cons hp hctx') c hbc hb hbc' hb')
  | imp p q ihp ihq =>
    cases hi with
    | imp hp hq =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      simp only [tmShift] at hbc' hi' ⊢
      simp only [tmBindClosed, Bool.and_eq_true] at hbc'
      have hp' := tmPlainInfer_shift_pre (pre := pre) (mid := mid) (rest := rest) hp
      have hq' := tmPlainInfer_shift_pre (pre := pre) (mid := mid) (rest := rest) hq
      rw [toHolTmSem_imp henv θ α hctx (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.imp hp hq) hp hq,
          toHolTmSem_imp henv θ α hctx' (by simp [tmBindClosed, hbc'.1, hbc'.2]) hbc'.1 hbc'.2 hi' hp' hq']
      simp only [rename]
      rw [ihp defaultArgs pre hctx hctx' .prop hbc.1 hp hbc'.1 hp',
          ihq defaultArgs pre hctx hctx' .prop hbc.2 hq hbc'.2 hq']
      rfl
  | all a b ih =>
    cases hi with
    | all hp hb =>
      simp only [tmShift] at hbc' hi' ⊢
      have hb' : TmPlainInfer env (.cons a (tpsAppendFn pre (tpsAppendFn mid rest)))
          (tmShift (tpsLenFn (.cons a pre)) (tpsLenFn mid) b) .prop := by
        simpa [tpsAppendFn, tpsLenFn] using
          tmPlainInfer_shift_pre (pre := .cons a pre) (mid := mid) (rest := rest) hb
      rw [toHolTmSem_all henv θ α hctx hp hbc (.all hp hb) hb,
          toHolTmSem_all henv θ α hctx' hp hbc' hi' hb']
      simp only [rename]
      exact congrArg Term.all
        (ih defaultArgs (.cons a pre) (plainCtx_cons hp hctx) (plainCtx_cons hp hctx') .prop hbc hb hbc' hb')
  | typeApp f a ih =>
    cases hi with
    | @typeApp _ _ _ b ha hf =>
      simp only [tmShift] at hbc' hi' ⊢
      have hf' := tmPlainInfer_shift_pre (pre := pre) (mid := mid) (rest := rest) hf
      rw [toHolTmSem_typeApp henv θ α hctx hbc ha (.typeApp ha hf) hf,
          toHolTmSem_typeApp henv θ α hctx' hbc' ha hi' hf', rename_castTySem]
      congr 1
      exact ih (tCons (toHolTp θ defaultArgs a) α) pre hctx hctx' (.all b) hbc hf hbc' hf'
  | typeLam b _ =>
    cases hi with
    | @typeLam _ _ c hb =>
      have hbc_parts : tmFv b = 0 ∧ tmBindClosed b = true := by
        simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc
      have hnoop : tmShift (tpsLenFn pre) (tpsLenFn mid) b = b :=
        tmShift_fv_noop (by omega)
      have hb0 : TmPlainInfer env .nil b c := tmPlainInfer_ctx_agree (fun i hlt => by omega) hb
      simp only [tmShift, hnoop] at hbc' hi' ⊢
      rw [toHolTmSem_typeLam henv θ α hctx hbc hbc_parts.2 (.typeLam hb) hb0,
          toHolTmSem_typeLam henv θ α hctx' hbc' hbc_parts.2 hi' hb0]
      exact (rename_weakenNilSem (shiftRename θ pre mid rest)
        (toHolTmSem env henv (tCons (α 0) θ) (tTail α) .nil plainCtx_nil b c hbc_parts.2 hb0)).symm
  | typeAll _ => cases hi

theorem toHolTmSem_tmShift01 {env : TermEnv} (henv : WellTypedEnv env)
    (θ α : Nat → Ty UNat) {a : Tp} (ha : tpPlainShape a = true) {ts : TpList} (hctx : PlainCtx ts)
    (m : Tm) (ty : Tp)
    (hbc : tmBindClosed m = true) (hi : TmPlainInfer env ts m ty)
    (hbc' : tmBindClosed (tmShift 0 1 m) = true)
    (hi' : TmPlainInfer env (.cons a ts) (tmShift 0 1 m) ty) :
    toHolTmSem env henv θ α (.cons a ts) (plainCtx_cons ha hctx) (tmShift 0 1 m) ty hbc' hi' =
      weaken (toHolTmSem env henv θ α ts hctx m ty hbc hi) :=
  toHolTmSem_tmShift_pre henv θ α .nil (.cons a .nil) ts hctx (plainCtx_cons ha hctx) m ty hbc hi hbc' hi'

theorem toHolTmSem_eq_weakenNil {env : TermEnv} (henv : WellTypedEnv env)
    (θ α : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts)
    (m : Tm) (ty : Tp) (hfv : tmFv m = 0)
    (hbc : tmBindClosed m = true) (hi : TmPlainInfer env ts m ty)
    (hi0 : TmPlainInfer env .nil m ty) :
    toHolTmSem env henv θ α ts hctx m ty hbc hi =
      weakenNilSem (toHolTmSem env henv θ α .nil plainCtx_nil m ty hbc hi0) := by
  have hnoop : tmShift 0 (tpsLenFn ts) m = m := tmShift_fv_noop (by omega)
  have hctx_app : PlainCtx (tpsAppendFn ts .nil) := by simpa [tpsAppend_nil] using hctx
  have h1 := toHolTmSem_tmShift_pre henv θ α .nil ts .nil plainCtx_nil hctx_app m ty hbc hi0
    (by simpa [tpsLenFn, hnoop] using hbc)
    (by simpa [tpsLenFn, hnoop, tpsAppendFn, tpsAppend_nil] using hi)
  have haux : ∀ (ts' : TpList) (hts : ts' = tpsAppendFn ts .nil) (hctx' : PlainCtx ts')
      (hi' : TmPlainInfer env ts' m ty),
      toHolTmSem env henv θ α ts' hctx' m ty hbc hi' =
        weakenNilSem (toHolTmSem env henv θ α .nil plainCtx_nil m ty hbc hi0) := by
    intro ts' hts hctx' hi'
    subst hts
    have h1' : toHolTmSem env henv θ α (tpsAppendFn ts .nil) hctx' m ty hbc hi' =
        rename (shiftRename θ .nil ts .nil)
          (toHolTmSem env henv θ α .nil plainCtx_nil m ty hbc hi0) := by
      simpa [tpsLenFn, tpsAppendFn, hnoop] using h1
    rw [h1']
    exact rename_ext (fun v => by cases v) _
  exact haux ts (tpsAppend_nil ts).symm hctx hi

/-- Substitution corresponding to `tmInst (tpsLenFn pre) n` over `RawMegConst`. -/
def instSubstSem (θ : Nat → Ty UNat) (u : Tp) (rest : TpList)
    (t_n : Term RawMegConst (toHolCtx θ rest) (toHolTp θ defaultArgs u)) :
    (pre : TpList) →
    Subst RawMegConst (toHolCtx θ (tpsAppendFn pre (.cons u rest)))
                      (toHolCtx θ (tpsAppendFn pre rest))
  | .nil => Subst.single t_n
  | .cons _ pre' => Subst.lift (instSubstSem θ u rest t_n pre')

private theorem toHolVar_instSubstSem_lt (θ : Nat → Ty UNat) (u : Tp) (rest : TpList)
    (t_n : Term RawMegConst (toHolCtx θ rest) (toHolTp θ defaultArgs u))
    (pre : TpList) (i : UNat) (a : Tp) (hlt : i.toNat < tpsLenFn pre)
    (h1 : tpsNthFn (tpsAppendFn pre (.cons u rest)) i.toNat = some a)
    (h2 : tpsNthFn (tpsAppendFn pre rest) i.toNat = some a) :
    instSubstSem θ u rest t_n pre (toHolVar θ (tpsAppendFn pre (.cons u rest)) i a h1) =
      .var (toHolVar θ (tpsAppendFn pre rest) i a h2) := by
  induction pre generalizing i with
  | nil => simp [tpsLenFn] at hlt
  | cons b pre' ih =>
    cases i with
    | z =>
      simp only [UNat.toNat_z, tpsAppendFn, tpsNthFn, Option.some.injEq] at h1 h2
      subst h1; rfl
    | s j =>
      simp only [UNat.toNat_s, tpsLenFn] at hlt
      simp only [tpsAppendFn, instSubstSem, toHolVar, Subst.lift]
      rw [ih j (by omega) h1 h2]; rfl

private theorem toHolVar_instSubstSem_eq (θ : Nat → Ty UNat) (u : Tp) (rest : TpList)
    (t_n : Term RawMegConst (toHolCtx θ rest) (toHolTp θ defaultArgs u))
    (pre : TpList) (i : UNat) (heq : i.toNat = tpsLenFn pre)
    (h1 : tpsNthFn (tpsAppendFn pre (.cons u rest)) i.toNat = some u) :
    instSubstSem θ u rest t_n pre (toHolVar θ (tpsAppendFn pre (.cons u rest)) i u h1) =
      rename (weakenMidRename θ pre rest) t_n := by
  induction pre generalizing i with
  | nil =>
    cases i with
    | z =>
      simp only [tpsAppendFn, instSubstSem, toHolVar, Subst.single, weakenMidRename]
      exact (rename_id t_n).symm
    | s _ => simp [UNat.toNat_s, tpsLenFn] at heq
  | cons b pre' ih =>
    cases i with
    | z => simp [UNat.toNat_z, tpsLenFn] at heq
    | s j =>
      simp only [UNat.toNat_s, tpsLenFn] at heq
      simp only [tpsAppendFn, instSubstSem, toHolVar, Subst.lift]
      rw [ih j (by omega) h1, rename_comp]; rfl

private theorem toHolVar_instSubstSem_gt (θ : Nat → Ty UNat) (u : Tp) (rest : TpList)
    (t_n : Term RawMegConst (toHolCtx θ rest) (toHolTp θ defaultArgs u))
    (pre : TpList) (i : UNat) (a : Tp) (hgt : tpsLenFn pre < i.toNat)
    (h1 : tpsNthFn (tpsAppendFn pre (.cons u rest)) i.toNat = some a)
    (h2 : tpsNthFn (tpsAppendFn pre rest) (UNat.ofNat (i.toNat - 1)).toNat = some a) :
    instSubstSem θ u rest t_n pre (toHolVar θ (tpsAppendFn pre (.cons u rest)) i a h1) =
      .var (toHolVar θ (tpsAppendFn pre rest) (UNat.ofNat (i.toNat - 1)) a h2) := by
  induction pre generalizing i with
  | nil =>
    cases i with
    | z => simp [UNat.toNat_z, tpsLenFn] at hgt
    | s j =>
      have hof : j = UNat.ofNat ((UNat.s j).toNat - 1) := by
        simp [UNat.toNat_s, UNat.ofNat_toNat]
      exact congrArg Term.var (toHolVar_congrSem θ rest hof a h1 h2)
  | cons b pre' ih =>
    cases i with
    | z => simp [UNat.toNat_z, tpsLenFn] at hgt
    | s j =>
      simp only [UNat.toNat_s, tpsLenFn] at hgt
      have hpos : 0 < j.toNat := by omega
      have hof : .s (UNat.ofNat (j.toNat - 1)) = UNat.ofNat ((UNat.s j).toNat - 1) := by
        simp only [UNat.toNat_s, Nat.add_sub_cancel]
        cases j with
        | z => simp [UNat.toNat_z] at hpos
        | s j' => simp [UNat.toNat_s, UNat.ofNat_toNat]
      simp only [tpsAppendFn, instSubstSem, toHolVar, Subst.lift]
      have h2' : tpsNthFn (tpsAppendFn pre' rest) (UNat.ofNat (j.toNat - 1)).toNat = some a := by
        rw [UNat.toNat_ofNat] at h2 ⊢
        have hidx : (UNat.s j).toNat - 1 = (j.toNat - 1) + 1 := by simp [UNat.toNat_s]; omega
        rw [hidx] at h2; exact h2
      rw [ih j (by omega) h1 h2']
      exact congrArg Term.var (toHolVar_congrSem θ (.cons b (tpsAppendFn pre' rest)) hof a
        (by simpa [UNat.toNat_s, tpsNthFn] using h2') h2)

theorem toHolTmSem_tmInst_pre {env : TermEnv} (henv : WellTypedEnv env)
    (θ α : Nat → Ty UNat) (pre rest : TpList) {u : Tp} (hu : tpPlainShape u = true)
    (hctx_rest : PlainCtx rest)
    (hctx_m : PlainCtx (tpsAppendFn pre (.cons u rest)))
    (hctx' : PlainCtx (tpsAppendFn pre rest))
    (n m : Tm) (ty : Tp)
    (hbc_n : tmBindClosed n = true) (hn : TmPlainInfer env rest n u)
    (hbc_m : tmBindClosed m = true) (hm : TmPlainInfer env (tpsAppendFn pre (.cons u rest)) m ty)
    (hbc' : tmBindClosed (tmInst (tpsLenFn pre) n m) = true)
    (hi' : TmPlainInfer env (tpsAppendFn pre rest) (tmInst (tpsLenFn pre) n m) ty) :
    toHolTmSem env henv θ α (tpsAppendFn pre rest) hctx' (tmInst (tpsLenFn pre) n m) ty hbc' hi' =
      subst (instSubstSem θ u rest (toHolTmSem env henv θ defaultArgs rest hctx_rest n u hbc_n hn) pre)
        (toHolTmSem env henv θ α (tpsAppendFn pre (.cons u rest)) hctx_m m ty hbc_m hm) := by
  induction m generalizing α pre ty with
  | db i =>
    cases hm with
    | db hnth =>
      simp only [tmInst] at hbc' hi' ⊢
      by_cases hlt : i.toNat < tpsLenFn pre
      · simp only [hlt, ↓reduceIte] at hbc' hi' ⊢
        unfold toHolTmSem
        rw [subst_castTySem]; simp only [subst]
        rw [toHolVar_instSubstSem_lt θ u rest _ pre i ty hlt hnth]
      · by_cases heq : i.toNat = tpsLenFn pre
        · simp only [hlt, ↓reduceIte] at hbc' hi' ⊢
          simp only [heq, ↓reduceIte] at hbc' hi' ⊢
          have htyu : ty = u := by
            rw [heq, tpsNth_append_ge (Nat.le_refl _), Nat.sub_self] at hnth
            exact Option.some.inj hnth.symm
          subst htyu
          rw [toHolTmSem_plain_alpha henv θ α defaultArgs hctx' hu hbc' hi']
          have hshift := toHolTmSem_tmShift_pre henv θ defaultArgs .nil pre rest hctx_rest hctx' n ty
            hbc_n hn (by simpa [tpsLenFn] using hbc') (by simpa [tpsLenFn, tpsAppendFn] using hi')
          rw [show toHolTmSem env henv θ defaultArgs (tpsAppendFn pre rest) hctx'
                (tmShift 0 (tpsLenFn pre) n) ty hbc' hi' =
              rename (weakenMidRename θ pre rest)
                (toHolTmSem env henv θ defaultArgs rest hctx_rest n ty hbc_n hn) from hshift]
          unfold toHolTmSem
          rw [subst_castTySem]; simp only [subst]
          rw [toHolVar_instSubstSem_eq θ ty rest _ pre i heq hnth]
        · simp only [hlt, heq, ↓reduceIte] at hbc' hi' ⊢
          unfold toHolTmSem
          rw [subst_castTySem]; simp only [subst]
          rw [toHolVar_instSubstSem_gt θ u rest _ pre i ty (by omega) hnth]
  | prim _ =>
    unfold toHolTmSem; rw [subst_castTySem]; rfl
  | named _ =>
    unfold toHolTmSem; rw [subst_castTySem]; rfl
  | app f x ihf ihx =>
    cases hm with
    | @app _ _ _ a _ hf hx =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc_m
      simp only [tmInst] at hbc' hi' ⊢
      simp only [tmBindClosed, Bool.and_eq_true] at hbc'
      have hf' := tmPlainInfer_inst_pre (pre := pre) (rest := rest) hn hbc_m.1 hf
      have hx' := tmPlainInfer_inst_pre (pre := pre) (rest := rest) hn hbc_m.2 hx
      rw [toHolTmSem_app henv θ α hctx_m (by simp [tmBindClosed, hbc_m.1, hbc_m.2]) hbc_m.1 hbc_m.2 (.app hf hx) hf hx,
          toHolTmSem_app henv θ α hctx' (by simp [tmBindClosed, hbc'.1, hbc'.2]) hbc'.1 hbc'.2 hi' hf' hx']
      simp only [subst]
      rw [ihf α pre hctx_m hctx' (.arr a ty) hbc_m.1 hf hbc'.1 hf',
          ihx defaultArgs pre hctx_m hctx' a hbc_m.2 hx hbc'.2 hx']
      rfl
  | lam a b ih =>
    cases hm with
    | @lam _ _ _ c hp hb =>
      simp only [tmInst] at hbc' hi' ⊢
      have hb_bc : tmBindClosed b = true := hbc_m
      have hb' : TmPlainInfer env (.cons a (tpsAppendFn pre rest))
          (tmInst (tpsLenFn (.cons a pre)) n b) c := by
        simpa [tpsAppendFn, tpsLenFn] using
          tmPlainInfer_inst_pre (pre := .cons a pre) (rest := rest) hn hb_bc hb
      rw [toHolTmSem_lam henv θ α hctx_m hp hbc_m (.lam hp hb) hb,
          toHolTmSem_lam henv θ α hctx' hp hbc' hi' hb']
      simp only [subst]
      exact congrArg Term.lam (ih α (.cons a pre) (plainCtx_cons hp hctx_m) (plainCtx_cons hp hctx') c hb_bc hb hbc' hb')
  | imp p q ihp ihq =>
    cases hm with
    | imp hp hq =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc_m
      simp only [tmInst] at hbc' hi' ⊢
      simp only [tmBindClosed, Bool.and_eq_true] at hbc'
      have hp' := tmPlainInfer_inst_pre (pre := pre) (rest := rest) hn hbc_m.1 hp
      have hq' := tmPlainInfer_inst_pre (pre := pre) (rest := rest) hn hbc_m.2 hq
      rw [toHolTmSem_imp henv θ α hctx_m (by simp [tmBindClosed, hbc_m.1, hbc_m.2]) hbc_m.1 hbc_m.2 (.imp hp hq) hp hq,
          toHolTmSem_imp henv θ α hctx' (by simp [tmBindClosed, hbc'.1, hbc'.2]) hbc'.1 hbc'.2 hi' hp' hq']
      simp only [subst]
      rw [ihp defaultArgs pre hctx_m hctx' .prop hbc_m.1 hp hbc'.1 hp',
          ihq defaultArgs pre hctx_m hctx' .prop hbc_m.2 hq hbc'.2 hq']
      rfl
  | all a b ih =>
    cases hm with
    | all hp hb =>
      simp only [tmInst] at hbc' hi' ⊢
      have hb_bc : tmBindClosed b = true := hbc_m
      have hb' : TmPlainInfer env (.cons a (tpsAppendFn pre rest))
          (tmInst (tpsLenFn (.cons a pre)) n b) .prop := by
        simpa [tpsAppendFn, tpsLenFn] using
          tmPlainInfer_inst_pre (pre := .cons a pre) (rest := rest) hn hb_bc hb
      rw [toHolTmSem_all henv θ α hctx_m hp hbc_m (.all hp hb) hb,
          toHolTmSem_all henv θ α hctx' hp hbc' hi' hb']
      simp only [subst]
      exact congrArg Term.all
        (ih defaultArgs (.cons a pre) (plainCtx_cons hp hctx_m) (plainCtx_cons hp hctx') .prop hb_bc hb hbc' hb')
  | typeApp f a ih =>
    cases hm with
    | @typeApp _ _ _ b ha hf =>
      simp only [tmInst] at hbc' hi' ⊢
      have hf_bc : tmBindClosed f = true := hbc_m
      have hf' := tmPlainInfer_inst_pre (pre := pre) (rest := rest) hn hf_bc hf
      rw [toHolTmSem_typeApp henv θ α hctx_m hbc_m ha (.typeApp ha hf) hf,
          toHolTmSem_typeApp henv θ α hctx' hbc' ha hi' hf', subst_castTySem]
      congr 1
      exact ih (tCons (toHolTp θ defaultArgs a) α) pre hctx_m hctx' (.all b) hf_bc hf hbc' hf'
  | typeLam b _ =>
    cases hm with
    | @typeLam _ _ c hb =>
      have hbc_parts : tmFv b = 0 ∧ tmBindClosed b = true := by
        simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc_m
      have hnoop : tmInst (tpsLenFn pre) n b = b := tmInst_fv_noop (by omega)
      have hb0 : TmPlainInfer env .nil b c := tmPlainInfer_ctx_agree (fun i hlt => by omega) hb
      simp only [tmInst, hnoop] at hbc' hi' ⊢
      rw [toHolTmSem_typeLam henv θ α hctx_m hbc_m hbc_parts.2 (.typeLam hb) hb0,
          toHolTmSem_typeLam henv θ α hctx' hbc' hbc_parts.2 hi' hb0]
      exact (subst_weakenNilSem
        (instSubstSem θ u rest (toHolTmSem env henv θ defaultArgs rest hctx_rest n u hbc_n hn) pre)
        (toHolTmSem env henv (tCons (α 0) θ) (tTail α) .nil plainCtx_nil b c hbc_parts.2 hb0)).symm
  | typeAll _ => cases hm

theorem toHolTmSem_tmInst0 {env : TermEnv} (henv : WellTypedEnv env)
    (θ α : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts)
    {u : Tp} (hu : tpPlainShape u = true) (n m : Tm) (ty : Tp)
    (hbc_n : tmBindClosed n = true) (hn : TmPlainInfer env ts n u)
    (hbc_m : tmBindClosed m = true) (hm : TmPlainInfer env (.cons u ts) m ty)
    (hbc' : tmBindClosed (tmInst 0 n m) = true)
    (hi' : TmPlainInfer env ts (tmInst 0 n m) ty) :
    toHolTmSem env henv θ α ts hctx (tmInst 0 n m) ty hbc' hi' =
      instantiate (toHolTmSem env henv θ defaultArgs ts hctx n u hbc_n hn)
                  (toHolTmSem env henv θ α (.cons u ts) (plainCtx_cons hu hctx) m ty hbc_m hm) :=
  toHolTmSem_tmInst_pre henv θ α .nil ts hu hctx (plainCtx_cons hu hctx) hctx n m ty hbc_n hn hbc_m hm hbc' hi'

private theorem toHolVar_heq_tshiftSem (c k : Nat) (θ : Nat → Ty UNat) (ts : TpList) (i : UNat) (a : Tp)
    (h1 : tpsNthFn (tpsTShiftFn c k ts) i.toNat = some (tpShift c k a))
    (h2 : tpsNthFn ts i.toNat = some a) :
    HEq (toHolVar θ (tpsTShiftFn c k ts) i (tpShift c k a) h1)
        (toHolVar (tDrop c k θ) ts i a h2) := by
  induction ts generalizing i with
  | nil => cases h2
  | cons b rest ih =>
    cases i with
    | z =>
      simp only [UNat.toNat_z, tpsTShiftFn, tpsNthFn, Option.some.injEq] at h1 h2
      subst h2
      exact var_vz_heqSem (toHolCtx_tshift c k θ rest) (toHolTp_tpShift c k θ defaultArgs b)
    | s j =>
      simp only [UNat.toNat_s, tpsTShiftFn, tpsNthFn] at h1 h2
      exact var_vs_heqSem (toHolCtx_tshift c k θ rest)
        (toHolTp_tpShift c k θ defaultArgs b)
        (toHolTp_tpShift c k θ defaultArgs a) (ih j h1 h2)

theorem toHolTmSem_tmTShift {env : TermEnv} (henv : WellTypedEnv env)
    (c k : Nat) (θ α : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts) (m : Tm) (ty : Tp)
    (hbc : tmBindClosed m = true) (hi : TmPlainInfer env ts m ty)
    (hbc' : tmBindClosed (tmTShift c k m) = true)
    (hi' : TmPlainInfer env (tpsTShiftFn c k ts) (tmTShift c k m) (tpShift c k ty)) :
    HEq (toHolTmSem env henv θ α (tpsTShiftFn c k ts) (plainCtx_tshift hctx)
            (tmTShift c k m) (tpShift c k ty) hbc' hi')
        (toHolTmSem env henv (tDrop c k θ) α ts hctx m ty hbc hi) := by
  induction m generalizing c θ α ts ty with
  | db i =>
    cases hi with
    | db hnth =>
      simp only [tmTShift] at hbc' hi' ⊢
      unfold toHolTmSem
      refine (castTySem_heq _ _).trans ?_
      refine (sem_var_heq (toHolCtx_tshift c k θ ts) (toHolTp_tpShift c k θ defaultArgs ty)
        (toHolVar_heq_tshiftSem c k θ ts i ty _ hnth)).trans (castTySem_heq _ _).symm
  | prim i =>
    cases hi with
    | prim hp =>
      have hftv : tpFtv ty = 0 := (henv.prims_closed i.toNat ty hp).1
      have hty_eq : tpShift c k ty = ty := tpShift_ftv_noop (by omega)
      simp only [tmTShift] at hbc' hi' ⊢
      unfold toHolTmSem
      refine (castTySem_heq _ _).trans ?_
      refine (sem_const_heq (toHolCtx_tshift c k θ ts) (by rw [hty_eq]) (by rw [hty_eq])).trans
        (castTySem_heq _ _).symm
  | named n =>
    cases hi with
    | named hg hinf =>
      have hftv : tpFtv ty = 0 := (henv.inferNamed_ok hg hinf).1
      have hty_eq : tpShift c k ty = ty := tpShift_ftv_noop (by omega)
      simp only [tmTShift] at hbc' hi' ⊢
      unfold toHolTmSem
      refine (castTySem_heq _ _).trans ?_
      refine (sem_const_heq (toHolCtx_tshift c k θ ts) (by rw [hty_eq]) (by rw [hty_eq])).trans
        (castTySem_heq _ _).symm
  | app f x ihf ihx =>
    cases hi with
    | @app _ _ _ a _ hf hx =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      simp only [tmTShift] at hbc' hi' ⊢
      simp only [tmBindClosed, Bool.and_eq_true] at hbc'
      have hf' := tmPlainInfer_tshift henv (c := c) (k := k) hf
      have hx' := tmPlainInfer_tshift henv (c := c) (k := k) hx
      rw [toHolTmSem_app henv (tDrop c k θ) α hctx (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.app hf hx) hf hx,
          toHolTmSem_app henv θ α (plainCtx_tshift hctx) (by simp [tmBindClosed, hbc'.1, hbc'.2]) hbc'.1 hbc'.2 hi' hf' hx']
      exact sem_app_heq (toHolCtx_tshift c k θ ts)
        (toHolTp_tpShift c k θ defaultArgs a) (toHolTp_tpShift c k θ α ty)
        (ihf c θ α hctx (.arr a ty) hbc.1 hf hbc'.1 hf')
        (ihx c θ defaultArgs hctx a hbc.2 hx hbc'.2 hx')
  | lam a b ih =>
    cases hi with
    | @lam _ _ _ d hp hb =>
      simp only [tmTShift, tpShift] at hbc' hi' ⊢
      have hp' : tpPlainShape (tpShift c k a) = true := by rw [tpPlainShape_shift]; exact hp
      have hb' := tmPlainInfer_tshift henv (c := c) (k := k) hb
      rw [toHolTmSem_lam henv (tDrop c k θ) α hctx hp hbc (.lam hp hb) hb,
          toHolTmSem_lam henv θ α (plainCtx_tshift hctx) hp' hbc' hi' hb']
      exact sem_lam_heq (toHolCtx_tshift c k θ ts)
        (toHolTp_tpShift c k θ defaultArgs a) (toHolTp_tpShift c k θ α d)
        (ih c θ α (plainCtx_cons hp hctx) d hbc hb hbc' hb')
  | imp p q ihp ihq =>
    cases hi with
    | imp hp hq =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      simp only [tmTShift, tpShift] at hbc' hi' ⊢
      simp only [tmBindClosed, Bool.and_eq_true] at hbc'
      have hp' := tmPlainInfer_tshift henv (c := c) (k := k) hp
      have hq' := tmPlainInfer_tshift henv (c := c) (k := k) hq
      rw [toHolTmSem_imp henv (tDrop c k θ) α hctx (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.imp hp hq) hp hq,
          toHolTmSem_imp henv θ α (plainCtx_tshift hctx) (by simp [tmBindClosed, hbc'.1, hbc'.2]) hbc'.1 hbc'.2 hi' hp' hq']
      exact sem_imp_heq (toHolCtx_tshift c k θ ts)
        (ihp c θ defaultArgs hctx .prop hbc.1 hp hbc'.1 hp')
        (ihq c θ defaultArgs hctx .prop hbc.2 hq hbc'.2 hq')
  | all a b ih =>
    cases hi with
    | all hp hb =>
      simp only [tmTShift, tpShift] at hbc' hi' ⊢
      have hp' : tpPlainShape (tpShift c k a) = true := by rw [tpPlainShape_shift]; exact hp
      have hb' := tmPlainInfer_tshift henv (c := c) (k := k) hb
      rw [toHolTmSem_all henv (tDrop c k θ) α hctx hp hbc (.all hp hb) hb,
          toHolTmSem_all henv θ α (plainCtx_tshift hctx) hp' hbc' hi' hb']
      exact sem_all_heq (toHolCtx_tshift c k θ ts)
        (toHolTp_tpShift c k θ defaultArgs a)
        (ih c θ defaultArgs (plainCtx_cons hp hctx) .prop hbc hb hbc' hb')
  | typeApp f a ih =>
    cases hi with
    | @typeApp _ _ _ b ha hf =>
      simp only [tmTShift] at hbc' hi' ⊢
      have ha' : tpPlainShape (tpShift c k a) = true := by rw [tpPlainShape_shift]; exact ha
      have hcomm : tpShift c k (tpInst 0 a b) = tpInst 0 (tpShift c k a) (tpShift (c + 1) k b) := by
        simpa using tpShift_tpInst_le (d := 0) (c := c) (k := k) (Nat.zero_le c) a b
      have hf' : TmPlainInfer env (tpsTShiftFn c k ts) (tmTShift c k f) (.all (tpShift (c + 1) k b)) :=
        tmPlainInfer_tshift henv (c := c) (k := k) hf
      have hrew := toHolTmSem_ty_heq henv θ α (plainCtx_tshift hctx) hcomm hbc' hi' (hcomm ▸ hi')
      refine hrew.trans ?_
      rw [toHolTmSem_typeApp henv θ α (plainCtx_tshift hctx) hbc' ha' (hcomm ▸ hi') hf',
          toHolTmSem_typeApp henv (tDrop c k θ) α hctx hbc ha (.typeApp ha hf) hf]
      refine (castTySem_heq _ _).trans ?_
      have hf_bc : tmBindClosed f = true := hbc
      have hih := ih c θ (tCons (toHolTp θ defaultArgs (tpShift c k a)) α) hctx (.all b) hf_bc hf hbc' hf'
      have hα := toHolTmSem_alpha_heq henv (tDrop c k θ) hctx
        (congrArg (fun t => tCons t α) (toHolTp_tpShift c k θ defaultArgs a)) hf_bc hf
      exact (hih.trans hα).trans (castTySem_heq _ _).symm
  | typeLam b ih =>
    cases hi with
    | @typeLam _ _ d hb =>
      have hbc_parts : tmFv b = 0 ∧ tmBindClosed b = true := by
        simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc
      have hb0 : TmPlainInfer env .nil b d := tmPlainInfer_ctx_agree (fun i hlt => by omega) hb
      have hb0' : TmPlainInfer env .nil (tmTShift (c + 1) k b) (tpShift (c + 1) k d) :=
        tmPlainInfer_tshift henv (c := c + 1) (k := k) hb0
      simp only [tmTShift, tpShift] at hbc' hi' ⊢
      rw [toHolTmSem_typeLam henv (tDrop c k θ) α hctx hbc hbc_parts.2 (.typeLam hb) hb0,
          toHolTmSem_typeLam henv θ α (plainCtx_tshift hctx) hbc' (by simp [hbc_parts.2]) hi' hb0']
      have hih := ih (c + 1) (tCons (α 0) θ) (tTail α) plainCtx_nil d hbc_parts.2 hb0
        (by simp [hbc_parts.2]) hb0'
      rw [tDrop_succ_tCons] at hih
      exact weakenNilSem_heq (toHolCtx_tshift c k θ ts)
        (by rw [toHolTp_tpShift, tDrop_succ_tCons]) hih
  | typeAll _ => cases hi

private theorem toHolVar_heq_tinstSem (d : Nat) {u : Tp} (hu : tpPlainShape u = true)
    (θ : Nat → Ty UNat) (ts : TpList) (i : UNat) (a : Tp)
    (h1 : tpsNthFn (tpsTInstFn d u ts) i.toNat = some (tpInst d u a))
    (h2 : tpsNthFn ts i.toNat = some a) :
    HEq (toHolVar θ (tpsTInstFn d u ts) i (tpInst d u a) h1)
        (toHolVar (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) ts i a h2) := by
  induction ts generalizing i with
  | nil => cases h2
  | cons b rest ih =>
    cases i with
    | z =>
      simp only [UNat.toNat_z, tpsTInstFn, tpsNthFn, Option.some.injEq] at h1 h2
      subst h2
      exact var_vz_heqSem (toHolCtx_tinst d hu θ rest) (toHolTp_tpInst d hu θ defaultArgs b)
    | s j =>
      simp only [UNat.toNat_s, tpsTInstFn, tpsNthFn] at h1 h2
      exact var_vs_heqSem (toHolCtx_tinst d hu θ rest)
        (toHolTp_tpInst d hu θ defaultArgs b)
        (toHolTp_tpInst d hu θ defaultArgs a) (ih j h1 h2)

theorem toHolTmSem_tmTInst {env : TermEnv} (henv : WellTypedEnv env)
    (d : Nat) {u : Tp} (hu : tpPlainShape u = true)
    (θ α : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts) (m : Tm) (ty : Tp)
    (hbc : tmBindClosed m = true) (hi : TmPlainInfer env ts m ty)
    (hbc' : tmBindClosed (tmTInst d u m) = true)
    (hi' : TmPlainInfer env (tpsTInstFn d u ts) (tmTInst d u m) (tpInst d u ty)) :
    HEq (toHolTmSem env henv θ α (tpsTInstFn d u ts) (plainCtx_tinst hu hctx)
            (tmTInst d u m) (tpInst d u ty) hbc' hi')
        (toHolTmSem env henv (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) α ts hctx m ty hbc hi) := by
  induction m generalizing d θ α ts ty with
  | db i =>
    cases hi with
    | db hnth =>
      simp only [tmTInst] at hbc' hi' ⊢
      unfold toHolTmSem
      refine (castTySem_heq _ _).trans ?_
      refine (sem_var_heq (toHolCtx_tinst d hu θ ts) (toHolTp_tpInst d hu θ defaultArgs ty)
        (toHolVar_heq_tinstSem d hu θ ts i ty _ hnth)).trans (castTySem_heq _ _).symm
  | prim i =>
    cases hi with
    | prim hp =>
      have hftv : tpFtv ty = 0 := (henv.prims_closed i.toNat ty hp).1
      have hty_eq : tpInst d u ty = ty := tpInst_ftv_noop (by omega)
      simp only [tmTInst] at hbc' hi' ⊢
      unfold toHolTmSem
      refine (castTySem_heq _ _).trans ?_
      refine (sem_const_heq (toHolCtx_tinst d hu θ ts) (by rw [hty_eq]) (by rw [hty_eq])).trans
        (castTySem_heq _ _).symm
  | named n =>
    cases hi with
    | named hg hinf =>
      have hftv : tpFtv ty = 0 := (henv.inferNamed_ok hg hinf).1
      have hty_eq : tpInst d u ty = ty := tpInst_ftv_noop (by omega)
      simp only [tmTInst] at hbc' hi' ⊢
      unfold toHolTmSem
      refine (castTySem_heq _ _).trans ?_
      refine (sem_const_heq (toHolCtx_tinst d hu θ ts) (by rw [hty_eq]) (by rw [hty_eq])).trans
        (castTySem_heq _ _).symm
  | app f x ihf ihx =>
    cases hi with
    | @app _ _ _ a _ hf hx =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      simp only [tmTInst] at hbc' hi' ⊢
      simp only [tmBindClosed, Bool.and_eq_true] at hbc'
      have hf' := tmPlainInfer_tinst henv (d := d) hu hf
      have hx' := tmPlainInfer_tinst henv (d := d) hu hx
      rw [toHolTmSem_app henv (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) α hctx
            (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.app hf hx) hf hx,
          toHolTmSem_app henv θ α (plainCtx_tinst hu hctx)
            (by simp [tmBindClosed, hbc'.1, hbc'.2]) hbc'.1 hbc'.2 hi' hf' hx']
      exact sem_app_heq (toHolCtx_tinst d hu θ ts)
        (toHolTp_tpInst d hu θ defaultArgs a) (toHolTp_tpInst d hu θ α ty)
        (ihf d θ α hctx (.arr a ty) hbc.1 hf hbc'.1 hf')
        (ihx d θ defaultArgs hctx a hbc.2 hx hbc'.2 hx')
  | lam a b ih =>
    cases hi with
    | @lam _ _ _ c hp hb =>
      simp only [tmTInst, tpInst] at hbc' hi' ⊢
      have hp' : tpPlainShape (tpInst d u a) = true := tpPlainShape_inst hu hp
      have hb' := tmPlainInfer_tinst henv (d := d) hu hb
      rw [toHolTmSem_lam henv (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) α hctx hp hbc (.lam hp hb) hb,
          toHolTmSem_lam henv θ α (plainCtx_tinst hu hctx) hp' hbc' hi' hb']
      exact sem_lam_heq (toHolCtx_tinst d hu θ ts)
        (toHolTp_tpInst d hu θ defaultArgs a) (toHolTp_tpInst d hu θ α c)
        (ih d θ α (plainCtx_cons hp hctx) c hbc hb hbc' hb')
  | imp p q ihp ihq =>
    cases hi with
    | imp hp hq =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      simp only [tmTInst, tpInst] at hbc' hi' ⊢
      simp only [tmBindClosed, Bool.and_eq_true] at hbc'
      have hp' := tmPlainInfer_tinst henv (d := d) hu hp
      have hq' := tmPlainInfer_tinst henv (d := d) hu hq
      rw [toHolTmSem_imp henv (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) α hctx
            (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.imp hp hq) hp hq,
          toHolTmSem_imp henv θ α (plainCtx_tinst hu hctx)
            (by simp [tmBindClosed, hbc'.1, hbc'.2]) hbc'.1 hbc'.2 hi' hp' hq']
      exact sem_imp_heq (toHolCtx_tinst d hu θ ts)
        (ihp d θ defaultArgs hctx .prop hbc.1 hp hbc'.1 hp')
        (ihq d θ defaultArgs hctx .prop hbc.2 hq hbc'.2 hq')
  | all a b ih =>
    cases hi with
    | all hp hb =>
      simp only [tmTInst, tpInst] at hbc' hi' ⊢
      have hp' : tpPlainShape (tpInst d u a) = true := tpPlainShape_inst hu hp
      have hb' := tmPlainInfer_tinst henv (d := d) hu hb
      rw [toHolTmSem_all henv (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) α hctx hp hbc (.all hp hb) hb,
          toHolTmSem_all henv θ α (plainCtx_tinst hu hctx) hp' hbc' hi' hb']
      exact sem_all_heq (toHolCtx_tinst d hu θ ts)
        (toHolTp_tpInst d hu θ defaultArgs a)
        (ih d θ defaultArgs (plainCtx_cons hp hctx) .prop hbc hb hbc' hb')
  | typeApp f a ih =>
    cases hi with
    | @typeApp _ _ _ b ha hf =>
      simp only [tmTInst] at hbc' hi' ⊢
      have ha' : tpPlainShape (tpInst d u a) = true := tpPlainShape_inst hu ha
      have hcomm : tpInst d u (tpInst 0 a b) = tpInst 0 (tpInst d u a) (tpInst (d + 1) u b) := by
        simpa [Nat.sub_zero] using tpInst_tpInst (d1 := 0) (d2 := d) (Nat.zero_le d) u a b
      have hf' : TmPlainInfer env (tpsTInstFn d u ts) (tmTInst d u f) (.all (tpInst (d + 1) u b)) :=
        tmPlainInfer_tinst henv (d := d) hu hf
      have hrew := toHolTmSem_ty_heq henv θ α (plainCtx_tinst hu hctx) hcomm hbc' hi' (hcomm ▸ hi')
      refine hrew.trans ?_
      rw [toHolTmSem_typeApp henv θ α (plainCtx_tinst hu hctx) hbc' ha' (hcomm ▸ hi') hf',
          toHolTmSem_typeApp henv (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) α hctx hbc ha (.typeApp ha hf) hf]
      refine (castTySem_heq _ _).trans ?_
      have hf_bc : tmBindClosed f = true := hbc
      have hih := ih d θ (tCons (toHolTp θ defaultArgs (tpInst d u a)) α) hctx (.all b) hf_bc hf hbc' hf'
      have hα := toHolTmSem_alpha_heq henv (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) hctx
        (congrArg (fun t => tCons t α) (toHolTp_tpInst d hu θ defaultArgs a)) hf_bc hf
      exact (hih.trans hα).trans (castTySem_heq _ _).symm
  | typeLam b ih =>
    cases hi with
    | @typeLam _ _ c hb =>
      have hbc_parts : tmFv b = 0 ∧ tmBindClosed b = true := by
        simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc
      have hb0 : TmPlainInfer env .nil b c := tmPlainInfer_ctx_agree (fun i hlt => by omega) hb
      have hb0' : TmPlainInfer env .nil (tmTInst (d + 1) u b) (tpInst (d + 1) u c) :=
        tmPlainInfer_tinst henv (d := d + 1) hu hb0
      simp only [tmTInst, tpInst] at hbc' hi' ⊢
      rw [toHolTmSem_typeLam henv (tInsert d (toHolTp (tDrop 0 d θ) defaultArgs u) θ) α hctx hbc hbc_parts.2 (.typeLam hb) hb0,
          toHolTmSem_typeLam henv θ α (plainCtx_tinst hu hctx) hbc' (by simp [hbc_parts.2]) hi' hb0']
      have hih := ih (d + 1) (tCons (α 0) θ) (tTail α) plainCtx_nil c hbc_parts.2 hb0
        (by simp [hbc_parts.2]) hb0'
      have hdrop : tDrop 0 (d + 1) (tCons (α 0) θ) = tDrop 0 d θ := by
        funext n; simp [tDrop, tCons]
      rw [hdrop, tInsert_succ_tCons] at hih
      exact weakenNilSem_heq (toHolCtx_tinst d hu θ ts)
        (by rw [toHolTp_tpInst (d + 1) hu, hdrop, tInsert_succ_tCons]) hih
  | typeAll _ => cases hi

/-- Exact HOL invariance of `toHolTmSem` under `tbeta`. -/
theorem toHolTmSem_tbeta {env : TermEnv} (henv : WellTypedEnv env)
    (θ α : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts) {b : Tm} {a c : Tp}
    (ha : tpPlainShape a = true)
    (hbc : tmBindClosed (.typeApp (.typeLam b) a) = true)
    (hf : TmPlainInfer env ts (.typeLam b) (.all c))
    (hi : TmPlainInfer env ts (.typeApp (.typeLam b) a) (tpInst 0 a c))
    (hbc_t : tmBindClosed (tmTInst 0 a b) = true)
    (hi_t : TmPlainInfer env ts (tmTInst 0 a b) (tpInst 0 a c)) :
    toHolTmSem env henv θ α ts hctx (.typeApp (.typeLam b) a) (tpInst 0 a c) hbc hi =
      toHolTmSem env henv θ α ts hctx (tmTInst 0 a b) (tpInst 0 a c) hbc_t hi_t := by
  have hbc_parts : tmFv b = 0 ∧ tmBindClosed b = true := by
    simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc
  have hb0 : TmPlainInfer env .nil b c := by
    cases hf with
    | typeLam hb => exact tmPlainInfer_ctx_agree (fun i hlt => by omega) hb
  have hi_t0 : TmPlainInfer env .nil (tmTInst 0 a b) (tpInst 0 a c) :=
    tmPlainInfer_tinst henv (d := 0) ha hb0
  rw [toHolTmSem_typeApp henv θ α hctx hbc ha hi hf,
      toHolTmSem_typeLam henv θ (tCons (toHolTp θ defaultArgs a) α) hctx hbc hbc_parts.2 hf hb0,
      toHolTmSem_eq_weakenNil henv θ α hctx (tmTInst 0 a b) (tpInst 0 a c) (by simp [hbc_parts.1]) hbc_t hi_t hi_t0]
  have hinst := toHolTmSem_tmTInst henv 0 ha θ α plainCtx_nil b c hbc_parts.2 hb0 hbc_t hi_t0
  rw [tDrop_zero_zero, tInsert_zero] at hinst
  exact eq_of_heq ((castTySem_heq _ _).trans (weakenNilSem_heq rfl (toHolTp_tpInst0 ha θ α c).symm hinst.symm))

/-- Exact HOL invariance of `toHolTmSem` under `teta`. -/
theorem toHolTmSem_teta {env : TermEnv} (henv : WellTypedEnv env)
    (θ α : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts) {f r : Tm} {c : Tp}
    (hsh : tmTShift 0 1 r = f)
    (hbc : tmBindClosed (.typeLam (.typeApp f (.var .z))) = true)
    (hi : TmPlainInfer env ts (.typeLam (.typeApp f (.var .z))) (.all c))
    (hbc_r : tmBindClosed r = true)
    (hi_r : TmPlainInfer env ts r (.all c)) :
    toHolTmSem env henv θ α ts hctx (.typeLam (.typeApp f (.var .z))) (.all c) hbc hi =
      toHolTmSem env henv θ α ts hctx r (.all c) hbc_r hi_r := by
  have hbc_parts : tmFv f = 0 ∧ tmBindClosed f = true := by
    simpa [tmBindClosed, tmFv, Bool.and_eq_true, beq_iff_eq] using hbc
  have hfv_r : tmFv r = 0 := by rw [← tmFv_tshift 0 1 r, hsh]; exact hbc_parts.1
  have hr0 : TmPlainInfer env .nil r (.all c) :=
    tmPlainInfer_ctx_agree (fun i hlt => by omega) hi_r
  have hf0 : TmPlainInfer env .nil f (.all (tpShift 1 1 c)) := by
    simpa [hsh, tpShift, tpsTShiftFn] using tmPlainInfer_tshift henv (c := 0) (k := 1) hr0
  have hc_eq : tpInst 0 (.var .z) (tpShift 1 1 c) = c :=
    tpInst_var0_tpShift1_gen 0 c
  have hta0 : TmPlainInfer env .nil (.typeApp f (.var .z)) c :=
    hc_eq ▸ TmPlainInfer.typeApp rfl hf0
  rw [toHolTmSem_typeLam henv θ α hctx hbc hbc_parts.2 hi hta0,
      toHolTmSem_eq_weakenNil henv θ α hctx r (.all c) hfv_r hbc_r hi_r hr0]
  congr 1
  have hbc_ta : tmBindClosed (.typeApp f (.var .z)) = true := hbc_parts.2
  have hta_heq := toHolTmSem_ty_heq henv (tCons (α 0) θ) (tTail α) plainCtx_nil hc_eq.symm
    hbc_ta hta0 (.typeApp rfl hf0)
  have hshift := toHolTmSem_tmTShift henv 0 1 (tCons (α 0) θ) α plainCtx_nil r (.all c) hbc_r hr0
    (by rw [hsh]; exact hbc_parts.2) (by simpa [hsh, tpShift, tpsTShiftFn] using hf0)
  rw [tDrop_zero_one_tCons] at hshift
  refine eq_of_heq (hta_heq.trans ?_)
  rw [toHolTmSem_typeApp henv (tCons (α 0) θ) (tTail α) plainCtx_nil hbc_parts.2 rfl (.typeApp rfl hf0) hf0]
  refine (castTySem_heq _ _).trans ?_
  have hstream : tCons (toHolTp (tCons (α 0) θ) defaultArgs (.var .z)) (tTail α) = α := by
    simpa [toHolTp] using tCons_head_tail α
  have hα := toHolTmSem_alpha_heq henv (tCons (α 0) θ) plainCtx_nil hstream hbc_parts.2 hf0
  refine hα.trans ?_
  subst hsh
  exact hshift

/-! ## Section 4: Constructed Standard HOL Model via Well-Founded Recursion on `DefAcyclic` -/

/-- Default inhabitant of every HOL type denotation given nonempty base-type carriers. -/
noncomputable def defaultDenote (Carrier : UNat → Type (max 1 w))
    (hNonempty : ∀ i, Nonempty (Carrier i)) : (τ : Ty UNat) → Ty.denote Carrier τ
  | .prop => ULift.up True
  | .base i => Classical.choice (hNonempty i)
  | .arr _ τ => fun _ => defaultDenote Carrier hNonempty τ

/-- User-supplied interpretation of base types, primitives, and unrealized parameters
for an environment `env`. Definitions are NOT supplied — they are constructed by well-founded
recursion in `buildModel`. -/
structure EnvInterpretation (env : TermEnv) where
  Carrier : UNat → Type (max 1 w)
  carrier_nonempty : ∀ i, Nonempty (Carrier i)
  primVal : ∀ (i : UNat) (ty : Tp), primsNthFn env.ps i.toNat = .some ty →
    ∀ (args : Fin (tpAllDepth ty) → Ty UNat), Ty.denote Carrier (instPolyTp ty args)
  paramVal : ∀ (n : Name) (ty : Tp), ttGetFn env.tt n = .param ty →
    ∀ (args : Fin (tpAllDepth ty) → Ty UNat), Ty.denote Carrier (instPolyTp ty args)

/-- Canonical nonempty interpretation over `PUnit` (used to witness consistency of every
axiom-free, hole-free reachable theory). -/
noncomputable def canonicalInterp (env : TermEnv) : EnvInterpretation.{0} env where
  Carrier := fun _ => PUnit.{2}
  carrier_nonempty := fun _ => ⟨PUnit.unit⟩
  primVal := fun _ _ _ _ => defaultDenote (fun _ => PUnit.{2}) (fun _ => ⟨PUnit.unit⟩) _
  paramVal := fun _ _ _ _ => defaultDenote (fun _ => PUnit.{2}) (fun _ => ⟨PUnit.unit⟩) _

/-- All `.named` constants appearing in a `HOL.Term RawMegConst` are syntactically mentioned in `b`. -/
def termNamedSub (b : Tm) : {Γ : Mettapedia.Logic.HOL.Ctx UNat} → {τ : Ty UNat} →
    Term RawMegConst Γ τ → Prop
  | _, _, .var _ => True
  | _, _, .const (.prim _ _ _) => True
  | _, _, .const (.named m _ _) => tmMentions m b = true
  | _, _, .app f x => termNamedSub b f ∧ termNamedSub b x
  | _, _, .lam body => termNamedSub b body
  | _, _, .top | _, _, .bot => True
  | _, _, .and p q | _, _, .or p q | _, _, .imp p q | _, _, .eq p q =>
      termNamedSub b p ∧ termNamedSub b q
  | _, _, .not p | _, _, .all p | _, _, .ex p => termNamedSub b p

theorem termNamedSub_castTySem {b : Tm} {Γ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat}
    (h : τ₁ = τ₂) {t : Term RawMegConst Γ τ₁} (ht : termNamedSub b t) :
    termNamedSub b (castTySem h t) := by
  cases h; exact ht

theorem termNamedSub_rename {b : Tm} {Γ Δ : Mettapedia.Logic.HOL.Ctx UNat} (ρ : Rename UNat Γ Δ)
    {τ : Ty UNat} {t : Term RawMegConst Γ τ} (ht : termNamedSub b t) :
    termNamedSub b (rename ρ t) := by
  induction t generalizing Δ with
  | var _ | top | bot => trivial
  | const c => cases c <;> exact ht
  | app f x ihf ihx => exact ⟨ihf ρ ht.1, ihx ρ ht.2⟩
  | lam body ih => exact ih (Rename.lift ρ) ht
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq | eq p q ihp ihq =>
    exact ⟨ihp ρ ht.1, ihq ρ ht.2⟩
  | not p ih | all p ih | ex p ih => exact ih _ ht

theorem toHolTmSem_namedSub {env : TermEnv} (henv : WellTypedEnv env)
    (θ α : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts) {m b : Tm} {ty : Tp}
    (hbc : tmBindClosed m = true) (hi : TmPlainInfer env ts m ty)
    (hsub : ∀ k, tmMentions k m = true → tmMentions k b = true) :
    termNamedSub b (toHolTmSem env henv θ α ts hctx m ty hbc hi) := by
  induction m generalizing θ α ts ty with
  | db _ =>
    unfold toHolTmSem; exact termNamedSub_castTySem _ trivial
  | prim _ =>
    unfold toHolTmSem; exact termNamedSub_castTySem _ trivial
  | named n =>
    unfold toHolTmSem
    exact termNamedSub_castTySem _ (hsub n (by simp [tmMentions]))
  | app f x ihf ihx =>
    cases hi with
    | @app _ _ _ a _ hf hx =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      rw [toHolTmSem_app henv θ α hctx (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.app hf hx) hf hx]
      exact ⟨ihf θ α hctx hbc.1 hf (fun k hk => hsub k (by simp [tmMentions, hk])),
             ihx θ defaultArgs hctx hbc.2 hx (fun k hk => hsub k (by simp [tmMentions, hk]))⟩
  | lam a body ih =>
    cases hi with
    | @lam _ _ _ c hp hb =>
      rw [toHolTmSem_lam henv θ α hctx hp hbc (.lam hp hb) hb]
      exact ih θ α (plainCtx_cons hp hctx) hbc hb (fun k hk => hsub k (by simpa [tmMentions] using hk))
  | imp p q ihp ihq =>
    cases hi with
    | imp hp hq =>
      simp only [tmBindClosed, Bool.and_eq_true] at hbc
      rw [toHolTmSem_imp henv θ α hctx (by simp [tmBindClosed, hbc.1, hbc.2]) hbc.1 hbc.2 (.imp hp hq) hp hq]
      exact ⟨ihp θ defaultArgs hctx hbc.1 hp (fun k hk => hsub k (by simp [tmMentions, hk])),
             ihq θ defaultArgs hctx hbc.2 hq (fun k hk => hsub k (by simp [tmMentions, hk]))⟩
  | all a body ih =>
    cases hi with
    | all hp hb =>
      rw [toHolTmSem_all henv θ α hctx hp hbc (.all hp hb) hb]
      exact ih θ defaultArgs (plainCtx_cons hp hctx) hbc hb (fun k hk => hsub k (by simpa [tmMentions] using hk))
  | typeApp f a ih =>
    cases hi with
    | @typeApp _ _ _ c ha hf =>
      rw [toHolTmSem_typeApp henv θ α hctx hbc ha (.typeApp ha hf) hf]
      exact termNamedSub_castTySem _
        (ih θ (tCons (toHolTp θ defaultArgs a) α) hctx hbc hf (fun k hk => hsub k (by simpa [tmMentions] using hk)))
  | typeLam body ih =>
    cases hi with
    | @typeLam _ _ c hb =>
      have hbc' : tmFv body = 0 ∧ tmBindClosed body = true := by
        simpa [tmBindClosed, Bool.and_eq_true, beq_iff_eq] using hbc
      have hb0 : TmPlainInfer env .nil body c := tmPlainInfer_ctx_agree (fun i hlt => by omega) hb
      rw [toHolTmSem_typeLam henv θ α hctx hbc hbc'.2 (.typeLam hb) hb0]
      exact termNamedSub_rename _
        (ih (tCons (α 0) θ) (tTail α) plainCtx_nil hbc'.2 hb0 (fun k hk => hsub k (by simpa [tmMentions] using hk)))
  | typeAll _ => cases hi

private theorem eqv_standard_eq {Carrier : UNat → Type (max 1 w)}
    {cd₁ cd₂ : {τ : Ty UNat} → RawMegConst τ → Ty.denote Carrier τ}
    (τ : Ty UNat) (x y : Ty.denote Carrier τ) :
    PreModel.Eqv (HenkinModel.standard Carrier cd₁).toPreModel τ x y ↔
      PreModel.Eqv (HenkinModel.standard Carrier cd₂).toPreModel τ x y := by
  induction τ with
  | prop => rfl
  | base _ => rfl
  | arr σ τ _ ihτ =>
    simp only [PreModel.Eqv]
    exact forall_congr' (fun z => imp_congr Iff.rfl (ihτ (x z) (y z)))

theorem denote_standard_congr_namedSub {Carrier : UNat → Type (max 1 w)}
    {cd₁ cd₂ : {τ : Ty UNat} → RawMegConst τ → Ty.denote Carrier τ}
    {b : Tm}
    (hprim : ∀ i ty args, cd₁ (.prim i ty args) = cd₂ (.prim i ty args))
    (hnamed : ∀ m ty args, tmMentions m b = true → cd₁ (.named m ty args) = cd₂ (.named m ty args))
    {Γ : Mettapedia.Logic.HOL.Ctx UNat} {τ : Ty UNat}
    (t : Term RawMegConst Γ τ) (ht : termNamedSub b t)
    (ρ : (HenkinModel.standard Carrier cd₁).Valuation Γ) :
    (HenkinModel.standard Carrier cd₁).denote t ρ =
      (HenkinModel.standard Carrier cd₂).denote t ρ := by
  induction t with
  | var _ | top | bot => rfl
  | const c =>
    cases c with
    | prim i ty args => exact hprim i ty args
    | named m ty args => exact hnamed m ty args ht
  | app f x ihf ihx =>
    simp only [HenkinModel.denote, PreModel.denote] at ihf ihx ⊢
    rw [ihf ht.1 ρ, ihx ht.2 ρ]
  | lam body ih =>
    funext x
    exact ih ht (HenkinModel.extend (HenkinModel.standard Carrier cd₁) ρ x)
  | and p q ihp ihq =>
    simp only [HenkinModel.denote, PreModel.denote] at ihp ihq ⊢
    rw [ihp ht.1 ρ, ihq ht.2 ρ]
  | or p q ihp ihq =>
    simp only [HenkinModel.denote, PreModel.denote] at ihp ihq ⊢
    rw [ihp ht.1 ρ, ihq ht.2 ρ]
  | imp p q ihp ihq =>
    simp only [HenkinModel.denote, PreModel.denote] at ihp ihq ⊢
    rw [ihp ht.1 ρ, ihq ht.2 ρ]
  | not p ih =>
    simp only [HenkinModel.denote, PreModel.denote] at ih ⊢
    rw [ih ht ρ]
  | eq p q ihp ihq =>
    simp only [HenkinModel.denote, PreModel.denote] at ihp ihq ⊢
    rw [ihp ht.1 ρ, ihq ht.2 ρ]
    exact congrArg ULift.up (propext (eqv_standard_eq _ _ _))
  | all body ih =>
    apply congrArg ULift.up
    apply propext
    constructor <;> intro h x hx
    · exact (congrArg ULift.down (ih ht (HenkinModel.extend (HenkinModel.standard Carrier cd₁) ρ x))).mp (h x hx)
    · exact (congrArg ULift.down (ih ht (HenkinModel.extend (HenkinModel.standard Carrier cd₁) ρ x))).mpr (h x hx)
  | ex body ih =>
    apply congrArg ULift.up
    apply propext
    constructor <;> rintro ⟨x, hx, h⟩
    · exact ⟨x, hx, (congrArg ULift.down (ih ht (HenkinModel.extend (HenkinModel.standard Carrier cd₁) ρ x))).mp h⟩
    · exact ⟨x, hx, (congrArg ULift.down (ih ht (HenkinModel.extend (HenkinModel.standard Carrier cd₁) ρ x))).mpr h⟩

/-- Canonical empty valuation for any `Carrier`. -/
def emptyVal (Carrier : UNat → Type (max 1 w)) :
    ∀ {τ : Ty UNat}, Var [] τ → Ty.denote Carrier τ :=
  fun v => nomatch v

/-- Primitive constant lookup function for `EnvInterpretation`. -/
noncomputable def primDenote {env : TermEnv} (I : EnvInterpretation.{w} env)
    (i : UNat) (ty : Tp) (args : Fin (tpAllDepth ty) → Ty UNat) :
    Ty.denote I.Carrier (instPolyTp ty args) :=
  match hp : primsNthFn env.ps i.toNat with
  | .some ty' =>
    if heq : ty = ty' then
      by subst heq; exact I.primVal i ty hp args
    else
      defaultDenote I.Carrier I.carrier_nonempty _
  | .none => defaultDenote I.Carrier I.carrier_nonempty _

/-- Value of every named symbol `(n, ty, args)` constructed by **well-founded recursion**
on `DefDepends env.tt`: parameters get `I.paramVal` and each definition `n := b` gets the
denotation of its body `b` evaluated in the recursively constructed interpretation of all
strictly smaller dependencies! -/
noncomputable def defValOf {env : TermEnv} (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    (I : EnvInterpretation.{w} env) (n : Name) :
    ∀ (ty : Tp) (args : Fin (tpAllDepth ty) → Ty UNat),
      Ty.denote I.Carrier (instPolyTp ty args) :=
  WellFounded.fix
    (C := fun _ => ∀ (ty : Tp) (args : Fin (tpAllDepth ty) → Ty UNat),
      Ty.denote I.Carrier (instPolyTp ty args))
    (WellFounded.intro hacyc)
    (fun n rec ty args =>
      match hget : ttGetFn env.tt n with
      | .absent => defaultDenote I.Carrier I.carrier_nonempty _
      | .param a =>
        if hty : ty = a then
          by subst hty; exact I.paramVal n ty hget args
        else
          defaultDenote I.Carrier I.carrier_nonempty _
      | .defn a b =>
        if hty : ty = a then
          by
            subst hty
            let M_n : HenkinModel.{0, 0, w} UNat RawMegConst :=
              HenkinModel.standard I.Carrier (fun c =>
                match c with
                | .prim i pty pargs => primDenote I i pty pargs
                | .named m mty margs =>
                  if hm : tmMentions m b = true then
                    rec m ⟨ty, b, hget, hm⟩ mty margs
                  else
                    defaultDenote I.Carrier I.carrier_nonempty _)
            have hok := henv.defs_ok n ty b hget
            let t_b : Term RawMegConst [] (instPolyTp ty args) :=
              toHolTmSem env henv defaultArgs (padArgs args) .nil plainCtx_nil b ty
                (tmBindClosed_of_prot hok.2.2.2.2.1) (tmPlainInfer_of_inferEnv hok.2.2.2.2.2)
            exact M_n.denote t_b (emptyVal I.Carrier)
        else
          defaultDenote I.Carrier I.carrier_nonempty _)
    n

/-- **Constructed Standard HOL Model** for any well-typed, definition-acyclic Megalodon
environment `(env, henv, hacyc)` and arbitrary base/primitive/parameter interpretation `I`. -/
noncomputable def buildModel {env : TermEnv} (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    (I : EnvInterpretation.{w} env) : HenkinModel.{0, 0, w} UNat RawMegConst :=
  HenkinModel.standard I.Carrier (fun c =>
    match c with
    | .prim i ty args => primDenote I i ty args
    | .named n ty args => defValOf henv hacyc I n ty args)

/-- `buildModel` has full function domains (`adm = True`). -/
theorem buildModel_fullDomains {env : TermEnv} (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    (I : EnvInterpretation.{w} env) :
    ∀ τ x, (buildModel henv hacyc I).adm τ x := fun _ _ => trivial

/-- `buildModel` interprets every primitive by its supplied `I.primVal`. -/
theorem buildModel_prim {env : TermEnv} (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    (I : EnvInterpretation.{w} env) {i : UNat} {ty : Tp}
    (hp : primsNthFn env.ps i.toNat = .some ty) (args : Fin (tpAllDepth ty) → Ty UNat) :
    (buildModel henv hacyc I).constDen (.prim i ty args) = I.primVal i ty hp args := by
  change primDenote I i ty args = I.primVal i ty hp args
  unfold primDenote
  split
  · next ty' heq =>
    rw [hp] at heq; cases heq; simp
  · next heq => rw [hp] at heq; cases heq

/-- `buildModel` interprets every unrealized parameter by its supplied `I.paramVal`. -/
theorem buildModel_param {env : TermEnv} (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    (I : EnvInterpretation.{w} env) {n : Name} {a : Tp}
    (hget : ttGetFn env.tt n = .param a) (args : Fin (tpAllDepth a) → Ty UNat) :
    (buildModel henv hacyc I).constDen (.named n a args) = I.paramVal n a hget args := by
  change defValOf henv hacyc I n a args = I.paramVal n a hget args
  unfold defValOf
  rw [WellFounded.fix_eq]
  dsimp only
  split
  · next heq => rw [hget] at heq; cases heq
  · next a' heq => rw [hget] at heq; cases heq; simp
  · next a' b' heq => rw [hget] at heq; cases heq

/-- Predicate that a model `M` satisfies every definition equation `n := b` of `env.tt`. -/
def ModelSatisfiesDefs (env : TermEnv) (henv : WellTypedEnv env)
    (M : HenkinModel.{0, 0, w} UNat RawMegConst) : Prop :=
  ∀ (n : Name) (a : Tp) (b : Tm) (hget : ttGetFn env.tt n = .defn a b)
    (args : Fin (tpAllDepth a) → Ty UNat),
    have hok := henv.defs_ok n a b hget
    M.constDen (.named n a args) =
      M.denote (toHolTmSem env henv defaultArgs (padArgs args) .nil plainCtx_nil b a
        (tmBindClosed_of_prot hok.2.2.2.2.1) (tmPlainInfer_of_inferEnv hok.2.2.2.2.2))
        (emptyVal M.Carrier)

/-- **`buildModel` satisfies every definition equation `n := b` of `env.tt`** (by unfolding
`WellFounded.fix_eq` and `denote_standard_congr_namedSub`). -/
theorem buildModel_satisfiesDefs {env : TermEnv} (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    (I : EnvInterpretation.{w} env) :
    ModelSatisfiesDefs env henv (buildModel henv hacyc I) := by
  intro n a b hget args
  have hok := henv.defs_ok n a b hget
  change defValOf henv hacyc I n a args = _
  unfold defValOf
  rw [WellFounded.fix_eq]
  dsimp only
  split
  · next heq => rw [hget] at heq; cases heq
  · next a' heq => rw [hget] at heq; cases heq
  · next a' b' heq =>
    rw [hget] at heq; cases heq
    simp only [↓reduceDIte]
    exact denote_standard_congr_namedSub
      (cd₂ := fun c => match c with
        | .prim i ty args => primDenote I i ty args
        | .named n ty args => defValOf henv hacyc I n ty args)
      (fun _ _ _ => rfl)
      (fun m mty margs hm => by simp only [hm, ↓reduceDIte]; rfl)
      (toHolTmSem env henv defaultArgs (padArgs args) .nil plainCtx_nil b a
        (tmBindClosed_of_prot hok.2.2.2.2.1) (tmPlainInfer_of_inferEnv hok.2.2.2.2.2))
      (toHolTmSem_namedSub henv defaultArgs (padArgs args) plainCtx_nil
        (tmBindClosed_of_prot hok.2.2.2.2.1) (tmPlainInfer_of_inferEnv hok.2.2.2.2.2) (fun _ h => h))
      (emptyVal I.Carrier)

/-- Any model satisfying the definition equations of an extended environment `env₂`
also satisfies all definition equations of `env₁`, whenever every definition of `env₁`
remains the same definition in `env₂` (`admitParam`, `admitDef`, `admitDefRealizeAcyclic`). -/
theorem modelSatisfiesDefs_mono {env₁ env₂ : TermEnv} (hext : EnvExtends env₁ env₂)
    (hdefs_pres : ∀ n a b, ttGetFn env₁.tt n = .defn a b → ttGetFn env₂.tt n = .defn a b)
    (henv₁ : WellTypedEnv env₁) (henv₂ : WellTypedEnv env₂)
    {M : HenkinModel.{0, 0, w} UNat RawMegConst}
    (hM : ModelSatisfiesDefs env₂ henv₂ M) :
    ModelSatisfiesDefs env₁ henv₁ M := by
  intro n a b hget args
  have hget₂ := hdefs_pres n a b hget
  have hEq := hM n a b hget₂ args
  have hok₁ := henv₁.defs_ok n a b hget
  have hok₂ := henv₂.defs_ok n a b hget₂
  dsimp only
  rw [toHolTmSem_envExtends hext henv₁ henv₂ defaultArgs (padArgs args) plainCtx_nil
    (tmBindClosed_of_prot hok₁.2.2.2.2.1) (tmPlainInfer_of_inferEnv hok₁.2.2.2.2.2)
    (tmPlainInfer_of_inferEnv hok₂.2.2.2.2.2)]
  exact hEq

theorem denote_weakenNilSem (M : HenkinModel.{0, 0, w} UNat RawMegConst)
    {Γ : Mettapedia.Logic.HOL.Ctx UNat} {τ : Ty UNat}
    (t : Term RawMegConst [] τ) (ρ : M.Valuation Γ) :
    M.denote (weakenNilSem t) ρ = M.denote t (emptyVal M.Carrier) := by
  unfold weakenNilSem
  rw [Soundness.denote_rename]
  congr 1
  funext _ v; cases v

/-- In any model satisfying `ModelSatisfiesDefs env henv M`, every occurrence of `.named n`
(for `ttGetFn env.tt n = .defn a b`) in ANY context `ts`, type valuation `θ`, type-arg stream `α`,
and valuation `ρ` has the exact same denotation as its body `b`! -/
theorem denote_named_defn_eq {env : TermEnv} (henv : WellTypedEnv env)
    {M : HenkinModel.{0, 0, w} UNat RawMegConst} (hM : ModelSatisfiesDefs env henv M)
    (θ α : Nat → Ty UNat) {ts : TpList} (hctx : PlainCtx ts)
    {n : Name} {a : Tp} {b : Tm} (hget : ttGetFn env.tt n = .defn a b)
    (hi_n : TmPlainInfer env ts (.named n) a)
    (hbc_b : tmBindClosed b = true) (hi_b : TmPlainInfer env ts b a)
    (ρ : M.Valuation (toHolCtx θ ts)) :
    M.denote (toHolTmSem env henv θ α ts hctx (.named n) a rfl hi_n) ρ =
      M.denote (toHolTmSem env henv θ α ts hctx b a hbc_b hi_b) ρ := by
  have hok := henv.defs_ok n a b hget
  have hb0 : TmPlainInfer env .nil b a := tmPlainInfer_of_inferEnv hok.2.2.2.2.2
  have hdefEq := hM n a b hget (takeArgs (tpAllDepth a) α)
  have hlhs : HEq (M.denote (toHolTmSem env henv θ α ts hctx (.named n) a rfl hi_n) ρ)
                  (M.constDen (.named n a (takeArgs (tpAllDepth a) α))) := by
    have hcast : ∀ {τ₁ τ₂ : Ty UNat} (h : τ₁ = τ₂) (t : Term RawMegConst (toHolCtx θ ts) τ₁),
        HEq (M.denote (castTySem h t) ρ) (M.denote t ρ) := fun h t => by cases h; rfl
    exact hcast _ (.const (.named n a (takeArgs (tpAllDepth a) α)))
  have hweak : M.denote (toHolTmSem env henv θ α ts hctx b a hbc_b hi_b) ρ =
      M.denote (toHolTmSem env henv θ α .nil plainCtx_nil b a hbc_b hb0) (emptyVal M.Carrier) := by
    rw [toHolTmSem_eq_weakenNil henv θ α hctx b a hok.2.2.1 hbc_b hi_b hb0]
    exact denote_weakenNilSem M (toHolTmSem env henv θ α .nil plainCtx_nil b a hbc_b hb0) ρ
  rw [hweak]
  have hθ_heq : HEq (toHolTmSem env henv θ α .nil plainCtx_nil b a hbc_b hb0)
                    (toHolTmSem env henv defaultArgs α .nil plainCtx_nil b a hbc_b hb0) :=
    toHolTmSem_agree_theta henv θ defaultArgs α plainCtx_nil hbc_b hb0
      (fun k hk => by simp [hok.2.2.2.1, tpsFtvFn] at hk)
  have hα_heq : HEq (toHolTmSem env henv defaultArgs α .nil plainCtx_nil b a hbc_b hb0)
                    (toHolTmSem env henv defaultArgs (padArgs (takeArgs (tpAllDepth a) α))
                      .nil plainCtx_nil b a hbc_b hb0) :=
    toHolTmSem_agreeOn henv defaultArgs α (padArgs (takeArgs (tpAllDepth a) α)) plainCtx_nil hbc_b hb0
      (fun k hk => by simp [padArgs, takeArgs, hk])
  have hterm_heq : HEq (toHolTmSem env henv θ α .nil plainCtx_nil b a hbc_b hb0)
                       (toHolTmSem env henv defaultArgs (padArgs (takeArgs (tpAllDepth a) α))
                         .nil plainCtx_nil b a (tmBindClosed_of_prot hok.2.2.2.2.1) hb0) :=
    hθ_heq.trans hα_heq
  have hrhs : HEq (M.denote (toHolTmSem env henv θ α .nil plainCtx_nil b a hbc_b hb0) (emptyVal M.Carrier))
                  (M.denote (toHolTmSem env henv defaultArgs (padArgs (takeArgs (tpAllDepth a) α))
                    .nil plainCtx_nil b a (tmBindClosed_of_prot hok.2.2.2.2.1) hb0) (emptyVal M.Carrier)) := by
    have hτ : toHolTp θ α a = instPolyTp a (takeArgs (tpAllDepth a) α) :=
      (toHolTp_eq_instPolyTp hok.1 θ α).symm
    have hgen : ∀ {τ₁ τ₂ : Ty UNat} (h : τ₁ = τ₂)
        {t₁ : Term RawMegConst [] τ₁} {t₂ : Term RawMegConst [] τ₂},
        HEq t₁ t₂ → HEq (M.denote t₁ (emptyVal M.Carrier)) (M.denote t₂ (emptyVal M.Carrier)) := by
      intro τ₁ τ₂ h t₁ t₂ ht; subst h; cases eq_of_heq ht; rfl
    exact hgen (τ₁ := toHolTp θ α a) (τ₂ := instPolyTp a (takeArgs (tpAllDepth a) α)) hτ hterm_heq
  exact eq_of_heq (hlhs.trans ((heq_of_eq hdefEq).trans hrhs.symm))

/-! ## Axiom audit -/

#print axioms toHolTmSem_tmShift_pre
#print axioms toHolTmSem_tmInst_pre
#print axioms toHolTmSem_tmTShift
#print axioms toHolTmSem_tmTInst
#print axioms toHolTmSem_tbeta
#print axioms toHolTmSem_teta
#print axioms buildModel
#print axioms buildModel_prim
#print axioms buildModel_param
#print axioms buildModel_satisfiesDefs
#print axioms denote_named_defn_eq

end Mettapedia.Languages.Megalodon.KernelModel
