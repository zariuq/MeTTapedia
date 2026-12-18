module

public import Mettapedia.Languages.MM0.LeanLogic.LeanProjConservativity

/-!
# Unified Scoped `let`-Obligation Soundness for `proj.mm0` (`.unary`) & `natlit.mm0` (`.compact`)

Parameterizes scoped `projJudgmentApartInScopeWith mode` replay soundness over `ProjRouteSound T mode`
so BOTH `.unary` (`proj.mm0`) and `.compact` (`natlit.mm0`) share ONE scoped soundness proof.

All existing `.unary` names (`readsTerm_projScopeApartAux_readsScope`,
`shipped_mmb_replay_proj_let_trust_theorem`, etc.) are preserved verbatim as instances.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.ProjLetSoundness

open Lean4Lean Kernel
open Mettapedia.Languages.Lean
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON (natLitUnaryBound)
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON (LitMode SpecCtxClosed ArenaProjDeclM)
open Mettapedia.OSLF.Binding (Ctx Var sameVar sameVar_self)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment signature)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.SpecParserSoundness (specVerifyBytes?)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge
open Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables
open Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.ProjStatement
open Mettapedia.Languages.MM0.LeanLogic.LeanProjSemantics
open Mettapedia.Languages.MM0.LeanLogic.LeanProjAxiomSoundness
open Mettapedia.Languages.MM0.LeanLogic.LeanProjConservativity
open Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission (BlockMap)

/-! ## Section 1: Unified Scoped Telescope Reading & Layers A/B/D over `ProjRouteSound T mode` -/

section UnifiedScopedSoundness

variable {T : Theory} {mode : LitMode} [R : ProjRouteSound T mode]

/-- Any `ReadsTerm` reading of `projScopeApartAuxWith mode H next Γ = some (pG, n')` over an
injective expression-variable environment covering `1 .. H + Γ.length` realizes `ReadsScope` into
`Γ.map Spec.LocalDecl.cdecl` with exact de Bruijn mapping `H + Γ.length - i ↦ some i`. -/
theorem readsTerm_projScopeApartAuxWith_readsScope
    {F : Frame (mm0Sig T)} {rm : RegMap T F}
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world F).arity (emptyFrame (S_world T)).arity)
    {Δ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Δ} {H : Nat} :
    ∀ {Γ : List Spec.Expr} {next n' : Nat} {pG : Preterm},
      H + Γ.length + 1 ≤ next →
      SpecCtxClosed Γ →
      (∀ j, 1 ≤ j → j ≤ H + Γ.length → ∃ w : Var Δ exprSort, env_v j = some ⟨exprSort, w⟩) →
      (∀ j₁ j₂ (w₁ w₂ : Var Δ exprSort),
        env_v j₁ = some ⟨exprSort, w₁⟩ → env_v j₂ = some ⟨exprSort, w₂⟩ →
        sameVar (S := mm0Sig T) w₁ w₂ = true → j₁ = j₂) →
      projScopeApartAuxWith mode H next Γ = some (pG, n') →
      ∀ {tG : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) F.arity) Δ scopeSort},
        ReadsTerm rm env_v pG scopeSort tG →
        ∃ ρ : GScope Δ,
          ReadsScope (instF σ' tG) (Γ.map Spec.LocalDecl.cdecl) ρ ∧
          (∀ (i : Nat) (_ : i < Γ.length) (w : Var Δ exprSort),
            env_v (H + Γ.length - i) = some ⟨exprSort, w⟩ → ρ w = some i) ∧
          (∀ (j : Nat) (w : Var Δ exprSort),
            H + Γ.length < j → env_v j = some ⟨exprSort, w⟩ → ρ w = none)
  | [], _, _, _, _, _, _, _, hpG, _, hr => by
      simp only [projScopeApartAuxWith, Option.some.injEq, Prod.mk.injEq] at hpG
      rcases hpG with ⟨rfl, _⟩
      have hempty := reads_empty σ' hr
      refine ⟨fun _ => none, ?_, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
      rw [hempty]
      exact .empty
  | A :: Γ, next, _, pG, hnext, hΓ, henv, hinj, hpG, tG, hr => by
      have hΓ' : A.ClosedN Γ.length ∧ SpecCtxClosed Γ := hΓ
      simp only [List.length_cons] at hnext
      simp only [projScopeApartAuxWith, Bind.bind, Option.bind, Pure.pure] at hpG
      cases hGopt : projScopeApartAuxWith mode H next Γ with
      | none => simp [hGopt] at hpG
      | some pG0 =>
          cases hAopt : projApartTermWith mode (projScopeVarSubst H Γ.length) next A with
          | none => simp [hGopt, hAopt] at hpG
          | some pA0 =>
              simp only [hGopt, hAopt, Option.some.injEq, Prod.mk.injEq] at hpG
              rcases hpG with ⟨rfl, _⟩
              have hr' : ReadsTerm rm env_v
                  (.app (.app (.app (.term 16) pG0.1) (.var (H + Γ.length + 1))) pA0.1)
                  scopeSort tG := hr
              obtain ⟨tG', tx, tA, hrG, hrx, hrA, hInst⟩ := reads_push σ' hr'
              obtain ⟨ρ', hSc', hDom', hOut'⟩ :=
                readsTerm_projScopeApartAuxWith_readsScope σ' (Γ := Γ) (next := next)
                  (by omega) hΓ'.2 (fun j h1 h2 => henv j h1 (by simp; omega)) hinj hGopt hrG
              obtain ⟨wx, hwx⟩ := henv (H + Γ.length + 1) (by omega) (by simp)
              obtain ⟨_, htx⟩ := inst_reads_bvar hrx hwx σ'
              have hρ'wx : ρ' wx = none := hOut' (H + Γ.length + 1) wx (by omega) hwx
              have hEvalA : EvalExpr ρ' (instF σ' tA) A := by
                refine readsTerm_projApartTermWith_eval σ' (fun hcomp => R.evalNatLit hcomp σ') (fun hstr => R.evalStrLit hstr σ') hΓ'.1 hAopt (fun i hi => ?_) hrA
                obtain ⟨wi, hwi⟩ := henv (H + Γ.length - i) (by omega) (by simp; omega)
                exact ⟨H + Γ.length - i, wi, by omega, rfl, hwi, hDom' i hi wi hwi⟩
              refine ⟨pushVar wx ρ', ?_, ?_, ?_⟩
              · rw [hInst, show instF σ' tx = .var wx from htx]
                exact .push hSc' hρ'wx hEvalA
              · intro i hi w hw
                cases i with
                | zero =>
                    simp only [List.length_cons, Nat.sub_zero, ← Nat.add_assoc] at hw
                    have hEqW : w = wx := by rw [hwx] at hw; cases hw; rfl
                    subst hEqW
                    simp [pushVar, (sameVar_fsig_eq w w).trans (sameVar_self w)]
                | succ i =>
                    have hi' : i < Γ.length := Nat.lt_of_succ_lt_succ hi
                    have hsub : H + (A :: Γ).length - (i + 1) = H + Γ.length - i := by simp; omega
                    rw [hsub] at hw
                    have hne : sameVar (S := mm0Sig T) w wx = false := by
                      cases hsv : sameVar (S := mm0Sig T) w wx with
                      | false => rfl
                      | true => have heqIdx := hinj _ _ _ _ hw hwx hsv; omega
                    unfold pushVar
                    rw [sameVar_fsig_eq w wx, hne]
                    simp [hDom' i hi' w hw]
              · intro j w hgt hw
                simp only [List.length_cons] at hgt
                have hne : sameVar (S := mm0Sig T) w wx = false := by
                  cases hsv : sameVar (S := mm0Sig T) w wx with
                  | false => rfl
                  | true => have heqIdx := hinj _ _ _ _ hw hwx hsv; omega
                unfold pushVar
                rw [sameVar_fsig_eq w wx, hne]
                simp [hOut' j w (by omega) hw]

theorem typedDefEq_of_semClaimTerm_projJudgmentApartInScopeWith
    {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {Δ : Ctx (mm0Sig T)}
    {rm_w : RegMap T B_world} {env_w : VarEnv (mm0Sig T) Δ}
    {U H : Nat} {Γ : List Spec.Expr} {l r A : Spec.Expr} {pt : Preterm}
    (hΓ : SpecCtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (henv : ∀ j, 1 ≤ j → j ≤ H + Γ.length → ∃ w : Var Δ exprSort, env_w j = some ⟨exprSort, w⟩)
    (hinj : ∀ j₁ j₂ (w₁ w₂ : Var Δ exprSort),
      env_w j₁ = some ⟨exprSort, w₁⟩ → env_w j₂ = some ⟨exprSort, w₂⟩ →
      sameVar (S := mm0Sig T) w₁ w₂ = true → j₁ = j₂)
    (hpt : projJudgmentApartInScopeWith mode U H Γ l r A = some pt)
    {tC : GTerm Δ claimSort}
    (hread : ReadsTerm rm_w env_w pt claimSort tC)
    (hsem : semClaimTerm E eqs (freezeTerm tC)) :
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe (Γ.map Spec.LocalDecl.cdecl) l r A := by
  unfold projJudgmentApartInScopeWith projScopeApartWith projExprApartInScopeWith at hpt
  cases hGopt : projScopeApartAuxWith mode H (H + Γ.length + 1) Γ with
  | none => simp [hGopt] at hpt
  | some pG =>
      cases hlopt : projApartTermWith mode (projScopeVarSubst H Γ.length) (H + Γ.length + 1) l with
      | none => simp [hGopt, hlopt] at hpt
      | some pl =>
          cases hropt : projApartTermWith mode (projScopeVarSubst H Γ.length) (H + Γ.length + 1) r with
          | none => simp [hGopt, hlopt, hropt] at hpt
          | some pr =>
              cases hAopt : projApartTermWith mode (projScopeVarSubst H Γ.length) (H + Γ.length + 1) A with
              | none => simp [hGopt, hlopt, hropt, hAopt] at hpt
              | some pA =>
                  simp only [hGopt, hlopt, hropt, hAopt, Option.map_some, Option.bind_eq_bind,
                    Option.bind_some, Option.pure_def, Option.some.injEq] at hpt
                  subst hpt
                  have hread' : ReadsTerm rm_w env_w
                      (.app (.app (.app (.app (.app (.app (.term 43) world) (num U)) pG.1)
                        pl.1) pr.1) pA.1) claimSort tC := hread
                  obtain ⟨_, tn, tG, ta, tb, tAt, _, hn, hG, ha, hb, hAread, hEq⟩ :=
                    reads_eq (σ_world T) E eqs hread'
                  rw [instF_world_eq_freeze tC] at hEq
                  have hsem' := hEq.mp hsem
                  rw [reads_num_den (σ_world T) hn] at hsem'
                  obtain ⟨ρ, hSc, hDom, _⟩ :=
                    readsTerm_projScopeApartAuxWith_readsScope (T := T) (mode := mode) (σ_world T) (H := H) (Γ := Γ)
                      (next := H + Γ.length + 1) le_rfl hΓ henv hinj hGopt hG
                  obtain ⟨ea, eb, eA, hea, heb, heA, hdef⟩ := hsem' (Γ.map Spec.LocalDecl.cdecl) ρ hSc
                  have hθ : ∀ i < Γ.length, ∃ (vi : Nat) (wi : Var Δ exprSort),
                      vi < H + Γ.length + 1 ∧
                      projScopeVarSubst H Γ.length i = .var vi ∧
                      env_w vi = some ⟨exprSort, wi⟩ ∧ ρ wi = some i := fun i hi => by
                    obtain ⟨wi, hwi⟩ := henv (H + Γ.length - i) (by omega) (by omega)
                    exact ⟨H + Γ.length - i, wi, by omega, rfl, hwi, hDom i hi wi hwi⟩
                  have haEq : ea = l := hea.unique (readsTerm_projApartTermWith_eval (σ_world T) (fun hcomp => R.evalNatLit hcomp (σ_world T)) (fun hstr => R.evalStrLit hstr (σ_world T)) hl hlopt hθ ha)
                  have hbEq : eb = r := heb.unique (readsTerm_projApartTermWith_eval (σ_world T) (fun hcomp => R.evalNatLit hcomp (σ_world T)) (fun hstr => R.evalStrLit hstr (σ_world T)) hr hropt hθ hb)
                  have hAEq : eA = A := heA.unique (readsTerm_projApartTermWith_eval (σ_world T) (fun hcomp => R.evalNatLit hcomp (σ_world T)) (fun hstr => R.evalStrLit hstr (σ_world T)) hA hAopt hθ hAread)
                  subst haEq; subst hbEq; subst hAEq
                  exact hdef

theorem g_route_eq_inScope_sound {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {Δ : Ctx (mm0Sig T)} (hΔ : AllExpr Δ)
    {rm_w : RegMap T B_world} {env_w : VarEnv (mm0Sig T) Δ}
    {hs : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity T) B_world)}
    (hwf : SpecEnvWF E eqs)
    (hlic : LicensedProjApartWith mode E eqs hs)
    (hfa : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity T) B_world) =>
        ∃ t, j = ⟨j.head, Δ, .cons t .nil⟩ ∧ ReadsTerm rm_w env_w h j.head.val t)
      hs hypsJ)
    {U H : Nat} {Γ : List Spec.Expr} {l r A : Spec.Expr} {pt : Preterm}
    (hΓ : SpecCtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (henv : ∀ j, 1 ≤ j → j ≤ H + Γ.length → ∃ w : Var Δ exprSort, env_w j = some ⟨exprSort, w⟩)
    (hinj : ∀ j₁ j₂ (w₁ w₂ : Var Δ exprSort),
      env_w j₁ = some ⟨exprSort, w₁⟩ → env_w j₂ = some ⟨exprSort, w₂⟩ →
      sameVar (S := mm0Sig T) w₁ w₂ = true → j₁ = j₂)
    (hpt : projJudgmentApartInScopeWith mode U H Γ l r A = some pt)
    {tC : GTerm Δ claimSort}
    (hread : ReadsTerm rm_w env_w pt claimSort tC)
    (hholds : (G_LeanProj hypsJ).Holds (B := emptyFrame (S_world T))
      (freezeJudgment ⟨claimHead, Δ, .cons tC .nil⟩)) :
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe (Γ.map Spec.LocalDecl.cdecl) l r A :=
  typedDefEq_of_semClaimTerm_projJudgmentApartInScopeWith (mode := mode) hΓ hl hr hA henv hinj hpt hread
    (g_route_holds_semJudgment (mode := mode) E eqs hΔ hwf hlic hfa hΔ hholds)

private theorem routeEnvPub_covers {base H len : Nat} (hle : H + len ≤ base) :
    ∀ j, 1 ≤ j → j ≤ H + len → ∃ w : Var (routeExprCtx T base) exprSort,
      routeEnvPub T base j = some ⟨exprSort, w⟩ := by
  intro j h1 h2
  cases j with
  | zero => omega
  | succ k =>
      have hlt : k < base := by omega
      exact ⟨routeVarAt T base k hlt, by simp [routeEnvPub, hlt]⟩

private theorem routeEnvPub_inj {base : Nat} :
    ∀ j₁ j₂ (w₁ w₂ : Var (routeExprCtx T base) exprSort),
      routeEnvPub T base j₁ = some ⟨exprSort, w₁⟩ →
      routeEnvPub T base j₂ = some ⟨exprSort, w₂⟩ →
      sameVar (S := mm0Sig T) w₁ w₂ = true → j₁ = j₂ := by
  intro j₁ j₂ w₁ w₂ h1 h2 hsv
  cases j₁ with
  | zero => simp [routeEnvPub] at h1
  | succ k₁ =>
      cases j₂ with
      | zero => simp [routeEnvPub] at h2
      | succ k₂ =>
          simp only [routeEnvPub] at h1 h2
          split at h1
          · split at h2
            · rename_i hlt1 hlt2; cases h1; cases h2
              have := (routeSameVar_varAt_iff hlt1 hlt2).mp hsv; omega
            · cases h2
          · cases h1

theorem mm0_route_derivesAlpha_judgmentApartInScope_sound
    {E : Spec.Env} {eqs : Spec.Equation → Prop} {U H base : Nat}
    {hs : List Preterm} {Γ : List Spec.Expr} {l r A : Spec.Expr} {pt : Preterm}
    (hwf : SpecEnvWF E eqs)
    (hlic : LicensedProjApartWith mode E eqs hs)
    (hhypsTyped : ∀ f ∈ hs, Preterm.HasType T.termSignature (pubCtx base) f [] claimSortIdx)
    (hconclTyped : Preterm.HasType T.termSignature (pubCtx base) pt [] claimSortIdx)
    (hH : H + Γ.length ≤ base)
    (hΓ : SpecCtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hpt : projJudgmentApartInScopeWith mode U H Γ l r A = some pt)
    (hder : DerivesAlpha T (pubCtx base) hs pt) :
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe (Γ.map Spec.LocalDecl.cdecl) l r A := by
  obtain ⟨hypsJ, hfa⟩ := route_hypsJ_of_hasType R.tableWF_eq hs hhypsTyped
  obtain ⟨tC, hread⟩ := route_readsTerm_of_claimHasType R.tableWF_eq hconclTyped
  have hhypsBelow : ∀ f ∈ hs, Preterm.VarsBelow (pubCtx base).length f :=
    fun f hf => (hhypsTyped f hf).varsBelow
  have hholds := derivesAlpha_sound R.tableWF_eq (routePubCtx_wf T base)
    (routePubCtxReading T base) hhypsBelow hfa (hd := claimHead) hread hder
  exact g_route_eq_inScope_sound (mode := mode) (routeAllExpr_exprCtx T base) hwf hlic hfa hΓ hl hr hA
    (routeEnvPub_covers (T := T) (mode := mode) hH) (routeEnvPub_inj (T := T) (mode := mode)) hpt hread hholds

theorem mm0_route_derives_judgmentApartInScope_sound
    {E : Spec.Env} {eqs : Spec.Equation → Prop} {U H base : Nat} {ds : List Nat}
    {hs : List Preterm} {Γ : List Spec.Expr} {l r A : Spec.Expr} {pt : Preterm}
    (hwf : SpecEnvWF E eqs)
    (hlic : LicensedProjApartWith mode E eqs hs)
    (hhypsTyped : ∀ f ∈ hs, Preterm.HasType T.termSignature (pubCtx base) f [] claimSortIdx)
    (hconclTyped : Preterm.HasType T.termSignature (pubCtx base) pt [] claimSortIdx)
    (hallow : ∀ s ∈ ds, DummyAllowedVal T s)
    (hH : H + Γ.length ≤ base)
    (hΓ : SpecCtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hpt : projJudgmentApartInScopeWith mode U H Γ l r A = some pt)
    (hder : Kernel.Derives T.termSignature (fun _ => none)
      T.theoremSignature (pubCtx base ++ ds.map Binder.bound) hs pt) :
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe (Γ.map Spec.LocalDecl.cdecl) l r A := by
  have hdefFree : T.definitionSignature = fun _ => none := by
    funext i; exact tableWF_defFree R.tableWF_eq i
  have hder' : Kernel.Derives T.termSignature T.definitionSignature
      T.theoremSignature (pubCtx base ++ ds.map Binder.bound) hs pt := by
    rw [hdefFree]; exact hder
  exact mm0_route_derivesAlpha_judgmentApartInScope_sound (mode := mode) hwf hlic hhypsTyped hconclTyped
    hH hΓ hl hr hA hpt
    (DerivesAlpha.of_derives_with_dummies R.tableWF_eq hallow hconclTyped.varsBelow hder')

theorem mm0_route_checks_judgmentApartInScope_sound
    {E : Spec.Env} {eqs : Spec.Equation → Prop} {U H base numDummies : Nat}
    {hs : List Preterm} {pf : Kernel.ProofWitness}
    {Γ : List Spec.Expr} {l r A : Spec.Expr} {pt : Preterm}
    (hwf : SpecEnvWF E eqs)
    (hlic : LicensedProjApartWith mode E eqs hs)
    (hhypsTyped : ∀ f ∈ hs, Preterm.HasType T.termSignature (pubCtx base) f [] claimSortIdx)
    (hconclTyped : Preterm.HasType T.termSignature (pubCtx base) pt [] claimSortIdx)
    (hH : H + Γ.length ≤ base)
    (hΓ : SpecCtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hpt : projJudgmentApartInScopeWith mode U H Γ l r A = some pt)
    (hcheck : Kernel.ProofWitness.check T.termSignature (fun _ => none)
      T.theoremSignature (pubCtx (base + numDummies)) hs pf pt = true) :
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe (Γ.map Spec.LocalDecl.cdecl) l r A := by
  have hder := ((Kernel.ProofWitness.check_iff _ _ _ _ _ _ _).mp hcheck).derives
  have hctx : pubCtx (base + numDummies) =
      pubCtx base ++ (List.replicate numDummies exprSortIdx).map Binder.bound := by
    simpa [List.map_replicate] using (pubCtx_append_dummies base numDummies).symm
  rw [hctx] at hder
  refine mm0_route_derives_judgmentApartInScope_sound (mode := mode) hwf hlic hhypsTyped hconclTyped ?_
    hH hΓ hl hr hA hpt hder
  intro s hsMem
  rw [(List.mem_replicate.mp hsMem).2]
  exact R.exprSort_dummyAllowed

theorem shipped_mmb_replay_route_let_core
    {hist : List ProjAdmittedEntry}
    (hnd : ((hist.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup)
    (hstruct : ∀ e ∈ hist, ∀ r ∈ e.structInfos,
      r.DeclaredIn e.constInfos)
    (hwf : SpecEnvWF (specEnvOfProjHistory hist) (specEqsOfProjHistory hist))
    {baseRules : Nat} {file : ByteArray} {expected : List TheoremDecl}
    {result : Tables × List Decode.DecodedStatement}
    (checked : ProofEncoding.readExport? T baseRules file expected = some result)
    {base U H : Nat} {hs : List Preterm} {Γ : List Spec.Expr} {l r A : Spec.Expr} {pt : Preterm}
    (hmem : (⟨pubCtx base, hs, pt⟩ : TheoremDecl) ∈ expected)
    (hlicCheck : checkProjDeclWorldFactsWith mode hist hs = true)
    (hhypsTyped : ∀ f ∈ hs, Preterm.HasType T.termSignature (pubCtx base) f [] claimSortIdx)
    (hconclTyped : Preterm.HasType T.termSignature (pubCtx base) pt [] claimSortIdx)
    (hH : H + Γ.length ≤ base)
    (hΓ : SpecCtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hpt : projJudgmentApartInScopeWith mode U H Γ l r A = some pt) :
    Spec.TypedDefEq true .strictNeverZero
      (specEnvOfProjHistory hist) (specEqsOfProjHistory hist) U .safe (Γ.map Spec.LocalDecl.cdecl) l r A := by
  obtain ⟨ds, hallow, hder⟩ := ProofEncoding.readExport_derives_with_sorts checked hmem
  have hlic : LicensedProjApartWith mode (specEnvOfProjHistory hist) (specEqsOfProjHistory hist) hs :=
    checkProjDeclWorldFactsWith_licensed hnd hstruct hlicCheck
  exact mm0_route_derives_judgmentApartInScope_sound (mode := mode) hwf hlic hhypsTyped hconclTyped hallow
    hH hΓ hl hr hA hpt hder

/-- **Unified Scoped End-to-End Trust Theorem (`buildProjDeclStatementsWith` + `ProofEncoding.readExport?`)**:
ZERO external `Nodup`, `hstruct`, `SpecEnvWF`, or `EnvClosed` premises! -/
theorem shipped_mmb_replay_route_let_end_to_end
    {vOf : BlockMap}
    {earlier : List (ArenaProjDeclM mode)} {d : ArenaProjDeclM mode} {later : List (ArenaProjDeclM mode)}
    {ss : List (PublicProjDeclStatementM mode)}
    (built : buildProjDeclStatementsWith mode vOf (earlier ++ d :: later) = .ok ss)
    {baseRules : Nat} {file : ByteArray} {expected : List TheoremDecl}
    {result : Tables × List Decode.DecodedStatement}
    (checked : ProofEncoding.readExport? T baseRules file expected = some result)
    {base U H : Nat} {hs : List Preterm} {Γ : List Spec.Expr} {l r A : Spec.Expr} {pt : Preterm}
    (hmem : (⟨pubCtx base, hs, pt⟩ : TheoremDecl) ∈ expected)
    (hlicCheck : checkProjDeclWorldFactsWith mode
      (earlier.filterMap (ProjAdmittedEntry.ofDeclWithBlocks vOf)) hs = true)
    (hhypsTyped : ∀ f ∈ hs, Preterm.HasType T.termSignature (pubCtx base) f [] claimSortIdx)
    (hconclTyped : Preterm.HasType T.termSignature (pubCtx base) pt [] claimSortIdx)
    (hH : H + Γ.length ≤ base)
    (hΓ : SpecCtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hpt : projJudgmentApartInScopeWith mode U H Γ l r A = some pt) :
    let hist := earlier.filterMap (ProjAdmittedEntry.ofDeclWithBlocks vOf)
    Spec.TypedDefEq true .strictNeverZero
      (specEnvOfProjHistory hist) (specEqsOfProjHistory hist) U .safe (Γ.map Spec.LocalDecl.cdecl) l r A := by
  obtain ⟨hist, _, hhistEq, hinv, _, _, _⟩ := buildProjDeclStatementsWith_split built
  subst hhistEq
  exact shipped_mmb_replay_route_let_core (T := T) (mode := mode)
    hinv.nodup hinv.structSound hinv.toSpecEnvWF checked hmem hlicCheck hhypsTyped hconclTyped
    hH hΓ hl hr hA hpt

end UnifiedScopedSoundness

/-! ## Section 2: Preserved `.unary` (`proj.mm0`) Instance Names & Exact Signatures -/

theorem readsTerm_projScopeApartAux_readsScope
    {F : Frame (mm0Sig leanProjTheory)} {rm : RegMap leanProjTheory F}
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world F).arity (emptyFrame (S_world leanProjTheory)).arity)
    {Δ : Ctx (mm0Sig leanProjTheory)} {env_v : VarEnv (mm0Sig leanProjTheory) Δ} {H : Nat}
    {Γ : List Spec.Expr} {next n' : Nat} {pG : Preterm}
    (hnext : H + Γ.length + 1 ≤ next) (hΓ : SpecCtxClosed Γ)
    (henv : ∀ j, 1 ≤ j → j ≤ H + Γ.length → ∃ w : Var Δ exprSort, env_v j = some ⟨exprSort, w⟩)
    (hinj : ∀ j₁ j₂ (w₁ w₂ : Var Δ exprSort),
      env_v j₁ = some ⟨exprSort, w₁⟩ → env_v j₂ = some ⟨exprSort, w₂⟩ →
      sameVar (S := mm0Sig leanProjTheory) w₁ w₂ = true → j₁ = j₂)
    (hpG : projScopeApartAux H next Γ = some (pG, n'))
    {tG : Mettapedia.OSLF.Binding.Term (signature (mm0Sig leanProjTheory) F.arity) Δ scopeSort}
    (hr : ReadsTerm rm env_v pG scopeSort tG) :
    ∃ ρ : GScope Δ,
      ReadsScope (instF σ' tG) (Γ.map Spec.LocalDecl.cdecl) ρ ∧
      (∀ (i : Nat) (_ : i < Γ.length) (w : Var Δ exprSort),
        env_v (H + Γ.length - i) = some ⟨exprSort, w⟩ → ρ w = some i) ∧
      (∀ (j : Nat) (w : Var Δ exprSort),
        H + Γ.length < j → env_v j = some ⟨exprSort, w⟩ → ρ w = none) :=
  readsTerm_projScopeApartAuxWith_readsScope (T := leanProjTheory) (mode := .unary natLitUnaryBound)
    σ' hnext hΓ henv hinj hpG hr

theorem typedDefEq_of_semClaimTerm_projJudgmentApartInScope
    {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {Δ : Ctx (mm0Sig leanProjTheory)}
    {rm_w : RegMap leanProjTheory B_world} {env_w : VarEnv (mm0Sig leanProjTheory) Δ}
    {U H : Nat} {Γ : List Spec.Expr} {l r A : Spec.Expr} {pt : Preterm}
    (hΓ : SpecCtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (henv : ∀ j, 1 ≤ j → j ≤ H + Γ.length → ∃ w : Var Δ exprSort, env_w j = some ⟨exprSort, w⟩)
    (hinj : ∀ j₁ j₂ (w₁ w₂ : Var Δ exprSort),
      env_w j₁ = some ⟨exprSort, w₁⟩ → env_w j₂ = some ⟨exprSort, w₂⟩ →
      sameVar (S := mm0Sig leanProjTheory) w₁ w₂ = true → j₁ = j₂)
    (hpt : projJudgmentApartInScope U H Γ l r A = some pt)
    {tC : GTerm Δ claimSort}
    (hread : ReadsTerm rm_w env_w pt claimSort tC)
    (hsem : semClaimTerm E eqs (freezeTerm tC)) :
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe (Γ.map Spec.LocalDecl.cdecl) l r A :=
  typedDefEq_of_semClaimTerm_projJudgmentApartInScopeWith (T := leanProjTheory) (mode := .unary natLitUnaryBound)
    hΓ hl hr hA henv hinj hpt hread hsem

theorem g_leanProj_eq_inScope_sound {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {Δ : Ctx (mm0Sig leanProjTheory)} (hΔ : AllExpr Δ)
    {rm_w : RegMap leanProjTheory B_world} {env_w : VarEnv (mm0Sig leanProjTheory) Δ}
    {hs : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity leanProjTheory) B_world)}
    (hwf : SpecEnvWF E eqs)
    (hlic : LicensedProjApart E eqs hs)
    (hfa : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity leanProjTheory) B_world) =>
        ∃ t, j = ⟨j.head, Δ, .cons t .nil⟩ ∧ ReadsTerm rm_w env_w h j.head.val t)
      hs hypsJ)
    {U H : Nat} {Γ : List Spec.Expr} {l r A : Spec.Expr} {pt : Preterm}
    (hΓ : SpecCtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (henv : ∀ j, 1 ≤ j → j ≤ H + Γ.length → ∃ w : Var Δ exprSort, env_w j = some ⟨exprSort, w⟩)
    (hinj : ∀ j₁ j₂ (w₁ w₂ : Var Δ exprSort),
      env_w j₁ = some ⟨exprSort, w₁⟩ → env_w j₂ = some ⟨exprSort, w₂⟩ →
      sameVar (S := mm0Sig leanProjTheory) w₁ w₂ = true → j₁ = j₂)
    (hpt : projJudgmentApartInScope U H Γ l r A = some pt)
    {tC : GTerm Δ claimSort}
    (hread : ReadsTerm rm_w env_w pt claimSort tC)
    (hholds : (G_LeanProj hypsJ).Holds (B := emptyFrame (S_world leanProjTheory))
      (freezeJudgment ⟨claimHead, Δ, .cons tC .nil⟩)) :
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe (Γ.map Spec.LocalDecl.cdecl) l r A :=
  g_route_eq_inScope_sound (T := leanProjTheory) (mode := .unary natLitUnaryBound)
    hΔ hwf hlic hfa hΓ hl hr hA henv hinj hpt hread hholds

theorem mm0_proj_derivesAlpha_judgmentApartInScope_sound
    {E : Spec.Env} {eqs : Spec.Equation → Prop} {U H base : Nat}
    {hs : List Preterm} {Γ : List Spec.Expr} {l r A : Spec.Expr} {pt : Preterm}
    (hwf : SpecEnvWF E eqs)
    (hlic : LicensedProjApart E eqs hs)
    (hhypsTyped : ∀ f ∈ hs, Preterm.HasType leanProjTheory.termSignature (pubCtx base) f [] claimSortIdx)
    (hconclTyped : Preterm.HasType leanProjTheory.termSignature (pubCtx base) pt [] claimSortIdx)
    (hH : H + Γ.length ≤ base)
    (hΓ : SpecCtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hpt : projJudgmentApartInScope U H Γ l r A = some pt)
    (hder : DerivesAlpha leanProjTheory (pubCtx base) hs pt) :
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe (Γ.map Spec.LocalDecl.cdecl) l r A :=
  mm0_route_derivesAlpha_judgmentApartInScope_sound (T := leanProjTheory) (mode := .unary natLitUnaryBound)
    hwf hlic hhypsTyped hconclTyped hH hΓ hl hr hA hpt hder

theorem mm0_proj_derives_judgmentApartInScope_sound
    {E : Spec.Env} {eqs : Spec.Equation → Prop} {U H base : Nat} {ds : List Nat}
    {hs : List Preterm} {Γ : List Spec.Expr} {l r A : Spec.Expr} {pt : Preterm}
    (hwf : SpecEnvWF E eqs)
    (hlic : LicensedProjApart E eqs hs)
    (hhypsTyped : ∀ f ∈ hs, Preterm.HasType leanProjTheory.termSignature (pubCtx base) f [] claimSortIdx)
    (hconclTyped : Preterm.HasType leanProjTheory.termSignature (pubCtx base) pt [] claimSortIdx)
    (hallow : ∀ s ∈ ds, DummyAllowedVal leanProjTheory s)
    (hH : H + Γ.length ≤ base)
    (hΓ : SpecCtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hpt : projJudgmentApartInScope U H Γ l r A = some pt)
    (hder : Kernel.Derives leanProjTheory.termSignature (fun _ => none)
      leanProjTheory.theoremSignature (pubCtx base ++ ds.map Binder.bound) hs pt) :
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe (Γ.map Spec.LocalDecl.cdecl) l r A :=
  mm0_route_derives_judgmentApartInScope_sound (T := leanProjTheory) (mode := .unary natLitUnaryBound)
    hwf hlic hhypsTyped hconclTyped hallow hH hΓ hl hr hA hpt hder

theorem mm0_proj_checks_judgmentApartInScope_sound
    {E : Spec.Env} {eqs : Spec.Equation → Prop} {U H base numDummies : Nat}
    {hs : List Preterm} {pf : Kernel.ProofWitness}
    {Γ : List Spec.Expr} {l r A : Spec.Expr} {pt : Preterm}
    (hwf : SpecEnvWF E eqs)
    (hlic : LicensedProjApart E eqs hs)
    (hhypsTyped : ∀ f ∈ hs, Preterm.HasType leanProjTheory.termSignature (pubCtx base) f [] claimSortIdx)
    (hconclTyped : Preterm.HasType leanProjTheory.termSignature (pubCtx base) pt [] claimSortIdx)
    (hH : H + Γ.length ≤ base)
    (hΓ : SpecCtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hpt : projJudgmentApartInScope U H Γ l r A = some pt)
    (hcheck : Kernel.ProofWitness.check leanProjTheory.termSignature (fun _ => none)
      leanProjTheory.theoremSignature (pubCtx (base + numDummies)) hs pf pt = true) :
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe (Γ.map Spec.LocalDecl.cdecl) l r A :=
  mm0_route_checks_judgmentApartInScope_sound (T := leanProjTheory) (mode := .unary natLitUnaryBound)
    hwf hlic hhypsTyped hconclTyped hH hΓ hl hr hA hpt hcheck

/-- **Layer D-scoped (`shipped_mmb_replay_proj_let_trust_theorem`, `.unary` instance)**:
preserved with its exact original name and signature. -/
theorem shipped_mmb_replay_proj_let_trust_theorem
    {hist : List ProjAdmittedEntry}
    (hnd : ((hist.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup)
    (hstruct : ∀ e ∈ hist, ∀ r ∈ e.structInfos,
      r.DeclaredIn e.constInfos)
    (hwf : SpecEnvWF (specEnvOfProjHistory hist) (specEqsOfProjHistory hist))
    {file : ByteArray} {expected : List TheoremDecl}
    {result : Tables × List Decode.DecodedStatement}
    (checked : ProofEncoding.readExport? leanProjTheory projRuleNames.size file expected = some result)
    {base U H : Nat} {hs : List Preterm} {Γ : List Spec.Expr} {l r A : Spec.Expr} {pt : Preterm}
    (hmem : (⟨pubCtx base, hs, pt⟩ : TheoremDecl) ∈ expected)
    (hlicCheck : checkProjDeclWorldFacts hist hs = true)
    (hhypsTyped : ∀ f ∈ hs, Preterm.HasType leanProjTheory.termSignature (pubCtx base) f [] claimSortIdx)
    (hconclTyped : Preterm.HasType leanProjTheory.termSignature (pubCtx base) pt [] claimSortIdx)
    (hH : H + Γ.length ≤ base)
    (hΓ : SpecCtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hpt : projJudgmentApartInScope U H Γ l r A = some pt) :
    specVerifyBytes? leanProjBytes leanProjDecls = some leanProjTheory ∧
    Spec.TypedDefEq true .strictNeverZero
      (specEnvOfProjHistory hist) (specEqsOfProjHistory hist) U .safe (Γ.map Spec.LocalDecl.cdecl) l r A :=
  ⟨leanProjTheory_verified,
    shipped_mmb_replay_route_let_core (T := leanProjTheory) (mode := .unary natLitUnaryBound)
      hnd hstruct hwf checked hmem hlicCheck hhypsTyped hconclTyped hH hΓ hl hr hA hpt⟩

end Mettapedia.Languages.MM0.LeanLogic.ProjLetSoundness
