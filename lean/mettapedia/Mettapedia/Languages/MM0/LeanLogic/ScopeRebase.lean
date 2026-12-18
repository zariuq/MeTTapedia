module

public import Mettapedia.Languages.MM0.LeanLogic.LeanToMM0TMap
public import Mettapedia.Languages.MM0.LeanLogic.ScopeEncoding
public import Mettapedia.Languages.MM0.LeanLogic.DummyCompaction

/-!
# Scoped Wrapper around `leanToMM0TMap` (`ScopeRebase`)

Compiles open `LeanHypothetical.Derives` derivations `Γ ⊢ l ≡ r : A` (`leanSeq Γ (eqJ l r A)`)
into kernel-checked MM0 `ProofWitness` trees for `ScopeEncoding.judgmentApartInScope U H Γ l r A`
without duplicating ANY of the 14 Lean rules:

1. Transports the derivation ONCE through the single `LeanToMM0TMap.leanToMM0TMap` at open root
   `ofCtx H Γ` (whose `objCtx` is `exprCtx Γ.length ++ exprCtx H` and whose `hypsJ` is
   unchanged `hypsJOfFacts H hs hreadyH`).
2. Runs the single `GSLTAlphaExtract.derivFromToAlphaDerivAux` + `GSLTExtract.elimAlphaDeriv`
   pipeline to obtain a checked witness for `mkEq E n (canonAt M [] (scopeApart H Γ)) ...`.
3. Applies a checks-preserving post-pass (analogous to `DummyCompaction`) that:
   - shifts internal dummies `≥ H + Γ.length + 1` above `base` so the internal binders of
     `scopeApart H Γ` never occur in the proof;
   - rebases the proof's base scope `canonAt (M + D) [] (scopeApart H Γ) ↦ scopeApart H Γ`
     (leaving all non-`var` rules structurally identical and bridging base `var` lookups via
     `here`/`there` on `scopeApart H Γ` + `eqAlpha`);
   - aligns `(a, b, A)` via `GSLTExtract.eqAlignWitness` and compacts dummies via
     `DummyCompaction.compactProofWitness`.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.ScopeRebase

open Lean4Lean Kernel
open Mettapedia.Tools.Formats.Lean
open Mettapedia.OSLF.Binding (Signature Ctx Var Ren rename weaken weakenVar sameVar sameVar_self)
open Mettapedia.OSLF.Binding.ContextualFamily (signature Judgment)
open Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps (DerivFrom)
open Mettapedia.Logic.TierZero.Adequacy
open Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical (eqJ)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness
open Mettapedia.Languages.MM0.GSLTAlphaExtract
open Mettapedia.Languages.MM0.LeanLogic hiding bind Assignment
open Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.GSLTEquivalence
open Mettapedia.Languages.MM0.LeanLogic.ApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.ScopeEncoding
open Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge
open Mettapedia.Languages.MM0.LeanLogic.ArenaReconstruct
open Mettapedia.Languages.MM0.LeanLogic.GSLTExtract
open Mettapedia.Languages.MM0.LeanLogic.LeanToMM0TMap
open Mettapedia.Languages.MM0.LeanLogic.DummyCompaction

/-! ## Section 1: Open-root `ofCtx` and scoped `CtxReading` (`envPubScope`) -/

/-- Build the `LeanCtx` corresponding to `LeanHypothetical.hyps Γ` over `base` world-fact slots. -/
def ofCtx (base : Nat) : (Γ : List VExpr) → LeanCtx base Γ.length (LeanHypothetical.hyps Γ)
  | [] => .empty
  | A :: Γ => (ofCtx base Γ).pushBinder A

theorem ofCtx_extraCtx (base : Nat) :
    ∀ (Γ : List VExpr), (ofCtx base Γ).extraCtx = exprCtx Γ.length
  | [] => rfl
  | _ :: Γ => congrArg (List.cons exprSort) (ofCtx_extraCtx base Γ)

/-- Embed a variable from the prefix context `Δ` into `Δ ++ Γ`. -/
def varHead {S : Signature} (Γ : Ctx S) : {Δ : Ctx S} → {s : S.Srt} → Var Δ s → Var (Δ ++ Γ) s
  | _ :: _, _, .zero => .zero
  | _ :: _, _, .succ v => .succ (varHead Γ v)

/-- Split a variable in `Δ ++ Γ` into either a prefix variable in `Δ` or a suffix variable in `Γ`. -/
def splitVar {S : Signature} : (Δ : Ctx S) → {Γ : Ctx S} → {s : S.Srt} →
    Var (Δ ++ Γ) s → Var Δ s ⊕ Var Γ s
  | [], _, _, v => .inr v
  | _ :: _, _, _, .zero => .inl .zero
  | _ :: Δ, _, _, .succ v =>
      match splitVar Δ v with
      | .inl v1 => .inl (.succ v1)
      | .inr v2 => .inr v2

theorem varHead_of_splitVar_inl {S : Signature} :
    ∀ (Δ : Ctx S) {Γ : Ctx S} {s : S.Srt} {v : Var (Δ ++ Γ) s} {v1 : Var Δ s},
      splitVar Δ v = .inl v1 → v = varHead Γ v1
  | [], _, _, _, _, h => by cases h
  | _ :: _, _, _, .zero, _, h => by cases h; rfl
  | _ :: Δ, _, _, .succ v, _, h => by
      simp only [splitVar] at h
      cases hs : splitVar Δ v with
      | inl w =>
          rw [hs] at h; cases h
          exact congrArg Var.succ (varHead_of_splitVar_inl Δ hs)
      | inr _ => rw [hs] at h; cases h

theorem weakenBy_of_splitVar_inr {S : Signature} :
    ∀ (Δ : Ctx S) {Γ : Ctx S} {s : S.Srt} {v : Var (Δ ++ Γ) s} {v2 : Var Γ s},
      splitVar Δ v = .inr v2 → v = weakenBy (S := S) Δ s v2
  | [], _, _, _, _, h => by cases h; rfl
  | _ :: _, _, _, .zero, _, h => by cases h
  | _ :: Δ, _, _, .succ v, _, h => by
      simp only [splitVar] at h
      cases hs : splitVar Δ v with
      | inl _ => rw [hs] at h; cases h
      | inr w =>
          rw [hs] at h; cases h
          exact congrArg Var.succ (weakenBy_of_splitVar_inr Δ hs)

theorem sameVar_weakenBy {S : Signature} :
    ∀ (Δ : Ctx S) {Γ : Ctx S} {s₁ s₂ : S.Srt} (v₁ : Var Γ s₁) (v₂ : Var Γ s₂),
      sameVar (weakenBy (S := S) Δ s₁ v₁) (weakenBy (S := S) Δ s₂ v₂) = sameVar v₁ v₂
  | [], _, _, _, _, _ => rfl
  | _ :: Δ, _, _, _, v₁, v₂ => sameVar_weakenBy Δ v₁ v₂

theorem sameVar_varHead {S : Signature} (Γ : Ctx S) :
    ∀ {Δ : Ctx S} {s₁ s₂ : S.Srt} (v₁ : Var Δ s₁) (v₂ : Var Δ s₂),
      sameVar (varHead Γ v₁) (varHead Γ v₂) = sameVar v₁ v₂
  | _ :: _, _, _, .zero, .zero => rfl
  | _ :: _, _, _, .zero, .succ _ => rfl
  | _ :: _, _, _, .succ _, .zero => rfl
  | _ :: _, _, _, .succ v₁, .succ v₂ => sameVar_varHead Γ v₁ v₂

theorem sameVar_varHead_weakenBy {S : Signature} :
    ∀ {Δ Γ : Ctx S} {s₁ s₂ : S.Srt} (v₁ : Var Δ s₁) (v₂ : Var Γ s₂),
      sameVar (varHead Γ v₁) (weakenBy (S := S) Δ s₂ v₂) = false
  | _ :: _, _, _, _, .zero, _ => rfl
  | _ :: _, _, _, _, .succ v₁, v₂ => sameVar_varHead_weakenBy v₁ v₂

theorem sameVar_weakenBy_varHead {S : Signature} :
    ∀ {Δ Γ : Ctx S} {s₁ s₂ : S.Srt} (v₁ : Var Γ s₁) (v₂ : Var Δ s₂),
      sameVar (weakenBy (S := S) Δ s₁ v₁) (varHead Γ v₂) = false
  | _ :: _, _, _, _, _, .zero => rfl
  | _ :: _, _, _, _, v₁, .succ v₂ => sameVar_weakenBy_varHead v₁ v₂

theorem ofCtx_vars_eq (H : Nat) :
    ∀ (Γ : List VExpr) (i : Fin Γ.length),
      (ofCtx H Γ).vars i =
        (congrArg (fun (ctx : Ctx (mm0Sig leanAlphaTheory)) => Var (ctx ++ exprCtx H) exprSort)
          (ofCtx_extraCtx H Γ)).symm ▸
          varHead (exprCtx H) (varAt Γ.length i.val i.isLt)
  | [], i => Fin.elim0 i
  | A :: Γ, ⟨0, _⟩ => by
      have he : (ofCtx H Γ).extraCtx = exprCtx Γ.length := ofCtx_extraCtx H Γ
      change (Var.zero : Var ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: ((ofCtx H Γ).extraCtx ++ exprCtx H)) exprSort) = _
      have hgo : ∀ (Δ : Ctx (mm0Sig leanAlphaTheory)) (h : Δ = exprCtx Γ.length),
          (Var.zero : Var ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: (Δ ++ exprCtx H)) exprSort) =
            (congrArg (fun (ctx : Ctx (mm0Sig leanAlphaTheory)) => Var (ctx ++ exprCtx H) exprSort)
              (congrArg (List.cons (exprSort : (mm0Sig leanAlphaTheory).Srt)) h)).symm ▸
              (Var.zero : Var (exprCtx (Γ.length + 1) ++ exprCtx H) exprSort) := by
        intro Δ h; subst h; rfl
      exact hgo (ofCtx H Γ).extraCtx he
  | A :: Γ, ⟨j + 1, hj⟩ => by
      have ih := ofCtx_vars_eq H Γ ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      have he : (ofCtx H Γ).extraCtx = exprCtx Γ.length := ofCtx_extraCtx H Γ
      change Var.succ ((ofCtx H Γ).vars ⟨j, Nat.lt_of_succ_lt_succ hj⟩) = _
      rw [ih]
      have hgo : ∀ (Δ : Ctx (mm0Sig leanAlphaTheory)) (h : Δ = exprCtx Γ.length)
          (w : Var (exprCtx Γ.length ++ exprCtx H) exprSort),
          (Var.succ ((congrArg (fun (ctx : Ctx (mm0Sig leanAlphaTheory)) => Var (ctx ++ exprCtx H) exprSort) h).symm ▸ w) :
            Var ((exprSort : (mm0Sig leanAlphaTheory).Srt) :: (Δ ++ exprCtx H)) exprSort) =
          (congrArg (fun (ctx : Ctx (mm0Sig leanAlphaTheory)) => Var (ctx ++ exprCtx H) exprSort)
            (congrArg (List.cons (exprSort : (mm0Sig leanAlphaTheory).Srt)) h)).symm ▸
            (Var.succ w : Var (exprCtx (Γ.length + 1) ++ exprCtx H) exprSort) := by
        intro Δ h w; subst h; rfl
      exact hgo (ofCtx H Γ).extraCtx he (varHead (exprCtx H) (varAt Γ.length j (Nat.lt_of_succ_lt_succ hj)))

/-- Three-block variable environment mapping `pubCtx (H + k + D)` bijectively onto
`exprCtx D ++ (exprCtx k ++ exprCtx H)`:
- `0` → `none` (`E : world`);
- `1 .. H` → suffix `exprCtx H` (preserving `hypsJOfFacts H hs hreadyH` under tail weakening);
- `H + 1 .. H + k` → middle `exprCtx k` (`H + k - j ↦ varAt k j`, matching `scopeVarSubst`);
- `H + k + 1 .. H + k + D` → prefix `exprCtx D`. -/
def envPubScope (H k D : Nat) :
    VarEnv (mm0Sig leanAlphaTheory) (exprCtx D ++ (exprCtx k ++ exprCtx H))
  | 0 => none
  | i + 1 =>
      if h1 : i < H then
        some ⟨exprSort, weakenBy (S := mm0Sig leanAlphaTheory) (exprCtx D) exprSort
          (weakenBy (S := mm0Sig leanAlphaTheory) (exprCtx k) exprSort (varAt H i h1))⟩
      else if h2 : i < H + k then
        some ⟨exprSort, weakenBy (S := mm0Sig leanAlphaTheory) (exprCtx D) exprSort
          (varHead (exprCtx H) (varAt k (H + k - (i + 1)) (by omega)))⟩
      else if h3 : i < H + k + D then
        some ⟨exprSort, varHead (exprCtx k ++ exprCtx H) (varAt D (i - (H + k)) (by omega))⟩
      else none

/-- Inverse of `envPubScope H k D`. -/
def varOfPubScope (H k D : Nat) :
    ∀ (s : MM0Sort leanAlphaTheory), Var (exprCtx D ++ (exprCtx k ++ exprCtx H)) s → Nat :=
  fun _ v =>
    match splitVar (exprCtx D) v with
    | .inl vD => H + k + 1 + varIdx vD
    | .inr vKH =>
        match splitVar (exprCtx k) vKH with
        | .inl vk => H + k - varIdx vk
        | .inr vH => varIdx vH + 1

theorem varOfPubScope_spec (H k D : Nat) (s : MM0Sort leanAlphaTheory)
    (v : Var (exprCtx D ++ (exprCtx k ++ exprCtx H)) s) :
    envPubScope H k D (varOfPubScope H k D s v) = some ⟨s, v⟩ := by
  unfold varOfPubScope
  cases hD : splitVar (exprCtx D) v with
  | inl vD =>
      dsimp only
      have hs : s = exprSort := varIdx_sort vD
      subst hs
      have hv := varHead_of_splitVar_inl (exprCtx D) hD
      have hlt := varIdx_lt vD
      have hidx : H + k + 1 + varIdx vD = (H + k + varIdx vD) + 1 := by omega
      rw [hidx]
      simp only [envPubScope, show ¬ (H + k + varIdx vD < H) by omega,
        show ¬ (H + k + varIdx vD < H + k) by omega,
        show H + k + varIdx vD < H + k + D by omega, ↓reduceDIte]
      have hsub : H + k + varIdx vD - (H + k) = varIdx vD := by omega
      have hvar : varAt D (H + k + varIdx vD - (H + k)) (by omega) = vD := by
        have h' := eq_of_heq (Sigma.mk.inj_iff.mp (varAt_varIdx vD)).2
        simpa [hsub] using h'
      rw [hvar, ← hv]
  | inr vKH =>
      dsimp only
      have hv1 := weakenBy_of_splitVar_inr (exprCtx D) hD
      cases hK : splitVar (exprCtx k) vKH with
      | inl vk =>
          dsimp only
          have hs : s = exprSort := varIdx_sort vk
          subst hs
          have hv2 := varHead_of_splitVar_inl (exprCtx k) hK
          have hlt := varIdx_lt vk
          have hidx : H + k - varIdx vk = (H + k - varIdx vk - 1) + 1 := by omega
          rw [hidx]
          simp only [envPubScope, show ¬ (H + k - varIdx vk - 1 < H) by omega,
            show H + k - varIdx vk - 1 < H + k by omega, ↓reduceDIte]
          have hsub : H + k - (H + k - varIdx vk - 1 + 1) = varIdx vk := by omega
          have hvar : varAt k (H + k - (H + k - varIdx vk - 1 + 1)) (by omega) = vk := by
            have h' := eq_of_heq (Sigma.mk.inj_iff.mp (varAt_varIdx vk)).2
            simpa [hsub] using h'
          rw [hvar, ← hv2, ← hv1]
      | inr vH =>
          dsimp only
          have hs : s = exprSort := varIdx_sort vH
          subst hs
          have hv2 := weakenBy_of_splitVar_inr (exprCtx k) hK
          have hlt := varIdx_lt vH
          simp only [envPubScope, hlt, ↓reduceDIte]
          have hvar : varAt H (varIdx vH) hlt = vH :=
            eq_of_heq (Sigma.mk.inj_iff.mp (varAt_varIdx vH)).2
          rw [hvar, ← hv2, ← hv1]

private theorem mm0_sameVar_weakenBy (Δ : Ctx (mm0Sig leanAlphaTheory))
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {s₁ s₂ : MM0Sort leanAlphaTheory}
    (v₁ : Var Γ s₁) (v₂ : Var Γ s₂) :
    sameVar (S := mm0Sig leanAlphaTheory) (weakenBy (S := mm0Sig leanAlphaTheory) Δ s₁ v₁)
      (weakenBy (S := mm0Sig leanAlphaTheory) Δ s₂ v₂) = sameVar (S := mm0Sig leanAlphaTheory) v₁ v₂ :=
  sameVar_weakenBy (S := mm0Sig leanAlphaTheory) Δ v₁ v₂

private theorem mm0_sameVar_varHead (Γ : Ctx (mm0Sig leanAlphaTheory))
    {Δ : Ctx (mm0Sig leanAlphaTheory)} {s₁ s₂ : MM0Sort leanAlphaTheory}
    (v₁ : Var Δ s₁) (v₂ : Var Δ s₂) :
    sameVar (S := mm0Sig leanAlphaTheory) (varHead (S := mm0Sig leanAlphaTheory) Γ v₁)
      (varHead (S := mm0Sig leanAlphaTheory) Γ v₂) = sameVar (S := mm0Sig leanAlphaTheory) v₁ v₂ :=
  sameVar_varHead (S := mm0Sig leanAlphaTheory) Γ v₁ v₂

private theorem mm0_sameVar_varHead_weakenBy {Δ Γ : Ctx (mm0Sig leanAlphaTheory)}
    {s₁ s₂ : MM0Sort leanAlphaTheory} (v₁ : Var Δ s₁) (v₂ : Var Γ s₂) :
    sameVar (S := mm0Sig leanAlphaTheory) (varHead (S := mm0Sig leanAlphaTheory) Γ v₁)
      (weakenBy (S := mm0Sig leanAlphaTheory) Δ s₂ v₂) = false :=
  sameVar_varHead_weakenBy (S := mm0Sig leanAlphaTheory) v₁ v₂

private theorem mm0_sameVar_weakenBy_varHead {Δ Γ : Ctx (mm0Sig leanAlphaTheory)}
    {s₁ s₂ : MM0Sort leanAlphaTheory} (v₁ : Var Γ s₁) (v₂ : Var Δ s₂) :
    sameVar (S := mm0Sig leanAlphaTheory) (weakenBy (S := mm0Sig leanAlphaTheory) Δ s₁ v₁)
      (varHead (S := mm0Sig leanAlphaTheory) Γ v₂) = false :=
  sameVar_weakenBy_varHead (S := mm0Sig leanAlphaTheory) v₁ v₂

theorem pubCtxScopeReading (H k D : Nat) :
    CtxReading leanAlphaTheory (pubCtx (H + k + D))
      (exprCtx D ++ (exprCtx k ++ exprCtx H)) (envPubScope H k D) B_world regMap_world where
  bound_some i s hi := by
    cases i with
    | zero => simp [pubCtx] at hi
    | succ j =>
        simp only [pubCtx, List.getElem?_cons_succ, List.getElem?_replicate] at hi
        split at hi
        · rename_i hlt
          cases hi
          by_cases h1 : j < H
          · exact ⟨exprSort,
              weakenBy (S := mm0Sig leanAlphaTheory) (exprCtx D) exprSort
                (weakenBy (S := mm0Sig leanAlphaTheory) (exprCtx k) exprSort (varAt H j h1)),
              rfl, by simp [envPubScope, h1]⟩
          · by_cases h2 : j < H + k
            · exact ⟨exprSort,
                weakenBy (S := mm0Sig leanAlphaTheory) (exprCtx D) exprSort
                  (varHead (exprCtx H) (varAt k (H + k - (j + 1)) (by omega))),
                rfl, by simp [envPubScope, h1, h2]⟩
            · exact ⟨exprSort,
                varHead (exprCtx k ++ exprCtx H) (varAt D (j - (H + k)) (by omega)),
                rfl, by simp [envPubScope, h1, h2, hlt]⟩
        · cases hi
  env_some_bound i s v he := by
    cases i with
    | zero => simp [envPubScope] at he
    | succ j =>
        simp only [envPubScope] at he
        split at he
        · cases he; exact pubCtx_bound (by omega) (by omega)
        · split at he
          · cases he; exact pubCtx_bound (by omega) (by omega)
          · split at he
            · cases he; exact pubCtx_bound (by omega) (by omega)
            · cases he
  reg_none j s deps hj := by
    cases j with
    | zero => rfl
    | succ i =>
        simp only [pubCtx, List.getElem?_cons_succ, List.getElem?_replicate] at hj
        split at hj <;> cases hj
  env_inj i₁ i₂ s₁ s₂ v₁ v₂ h1 h2 hs := by
    cases i₁ with
    | zero => simp [envPubScope] at h1
    | succ j₁ =>
        cases i₂ with
        | zero => simp [envPubScope] at h2
        | succ j₂ =>
            simp only [envPubScope] at h1 h2
            split at h1 <;> split at h2
            · cases h1; cases h2
              rw [mm0_sameVar_weakenBy, mm0_sameVar_weakenBy] at hs
              have := (sameVar_varAt_iff ‹_› ‹_›).mp hs; omega
            · split at h2
              · cases h1; cases h2
                rw [mm0_sameVar_weakenBy, mm0_sameVar_weakenBy_varHead] at hs; cases hs
              · split at h2
                · cases h1; cases h2
                  rw [mm0_sameVar_weakenBy_varHead] at hs; cases hs
                · cases h2
            · split at h1
              · cases h1; cases h2
                rw [mm0_sameVar_weakenBy, mm0_sameVar_varHead_weakenBy] at hs; cases hs
              · split at h1
                · cases h1; cases h2
                  rw [mm0_sameVar_varHead_weakenBy] at hs; cases hs
                · cases h1
            · split at h1 <;> split at h2
              · cases h1; cases h2
                rw [mm0_sameVar_weakenBy, mm0_sameVar_varHead] at hs
                have := (sameVar_varAt_iff (by omega) (by omega)).mp hs; omega
              · split at h2
                · cases h1; cases h2
                  rw [mm0_sameVar_weakenBy_varHead] at hs; cases hs
                · cases h2
              · split at h1
                · cases h1; cases h2
                  rw [mm0_sameVar_varHead_weakenBy] at hs; cases hs
                · cases h1
              · split at h1 <;> split at h2
                · cases h1; cases h2
                  rw [mm0_sameVar_varHead] at hs
                  have := (sameVar_varAt_iff (by omega) (by omega)).mp hs; omega
                · cases h2
                · cases h1
                · cases h1
  env_surj s v := ⟨varOfPubScope H k D s v, varOfPubScope_spec H k D s v⟩
  reg_some j s deps hj := by
    cases j with
    | zero =>
        simp only [pubCtx, List.getElem?_cons_zero, Option.some.injEq] at hj
        cases hj
        exact ⟨(), [], rfl, rfl, (boundDeps_empty _).symm, .nil⟩
    | succ i =>
        simp only [pubCtx, List.getElem?_cons_succ, List.getElem?_replicate] at hj
        split at hj <;> cases hj
  reg_some_ctx j u depIdxs hr := by
    cases j with
    | zero =>
        simp only [regMap_world, Option.some.injEq] at hr
        cases hr
        exact ⟨worldSortIdx, ∅, rfl, rfl, (boundDeps_empty _).symm⟩
    | succ _ => simp [regMap_world] at hr

/-- World facts typed in `pubCtx H` read identically under `envPubScope H k D` after tail weakening. -/
theorem readsTerm_envPub_to_envPubScope (H k D : Nat) (e0 : Preterm) (s0 : MM0Sort leanAlphaTheory)
    (t0 : GTerm (exprCtx H) s0)
    (hvb : Preterm.VarsBelow (pubCtx H).length e0)
    (hread : ReadsTerm regMap_world (envPub H) e0 s0 t0) :
    ReadsTerm regMap_world (envPubScope H k D) e0 s0
      (rename (S := S_world)
        (fun s v => weakenBy (S := mm0Sig leanAlphaTheory) (exprCtx D) s
          (weakenBy (S := mm0Sig leanAlphaTheory) (exprCtx k) s v)) t0) := by
  have hren := hread.rename_env (Δ := exprCtx D ++ (exprCtx k ++ exprCtx H))
    (fun s v => weakenBy (S := mm0Sig leanAlphaTheory) (exprCtx D) s
      (weakenBy (S := mm0Sig leanAlphaTheory) (exprCtx k) s v))
  refine hren.congr_env fun j hj => ?_
  have hjlt : j < H + 1 := by
    have := hvb.occurs_lt hj
    simpa [pubCtx] using this
  cases j with
  | zero =>
      refine ⟨rfl, fun _ _ _ hreg d hd => ?_⟩
      simp [regMap_world] at hreg; cases hreg; cases hd
  | succ i =>
      have hiH : i < H := by omega
      refine ⟨by simp [VarEnv.mapRen, envPub, envPubScope, hiH], fun _ _ _ hreg _ _ => ?_⟩
      simp [regMap_world] at hreg

/-! ## Section 2: `LHasType` and `ReadsTerm` for `scopeApart`, `exprApartInScope`, `judgmentApartInScope` -/

theorem apartTerm_hasType_pubCtx {base next m : Nat} {σ : Nat → Term} {e : VExpr}
    (hnext : 1 ≤ next) (hbound : next + binderCount e ≤ base + 1)
    (hcl : e.ClosedN m)
    (hσ : ∀ i < m, LHasType (pubCtx base) (σ i) exprSortIdx) :
    LHasType (pubCtx base) (apartTerm σ next e).1 exprSortIdx := by
  induction e generalizing σ next m with
  | bvar i => exact hσ i hcl
  | sort l => exact hasType_mkUniv (hasType_level l)
  | const c ls => exact hasType_mkConst (hasType_encodeName c) (hasType_levels ls)
  | app f a ihf iha =>
      simp only [VExpr.ClosedN] at hcl
      simp only [apartTerm, binderCount] at hbound ⊢
      exact hasType_mkApp (ihf hnext (by omega) hcl.1 hσ)
        (iha hnext (by omega) hcl.2 hσ)
  | lam A b ihA ihb =>
      simp only [VExpr.ClosedN] at hcl
      simp only [apartTerm, binderCount] at hbound ⊢
      have hn1 : (pubCtx base)[next]? = some (.bound exprSortIdx) :=
        pubCtx_bound (by omega) (by omega)
      have hA := ihA (next := next + 1) (by omega) (by omega) hcl.1 hσ
      have hb := ihb (σ := LeanLogic.bind (.var next) σ) (next := next + 1) (m := m + 1)
        (by omega) (by omega) hcl.2 (by
          rintro (_ | i) hi
          · exact .var hn1
          · exact hσ i (by omega))
      exact hasType_mkLam hn1 hA hb
  | forallE A b ihA ihb =>
      simp only [VExpr.ClosedN] at hcl
      simp only [apartTerm, binderCount] at hbound ⊢
      have hn1 : (pubCtx base)[next]? = some (.bound exprSortIdx) :=
        pubCtx_bound (by omega) (by omega)
      have hA := ihA (next := next + 1) (by omega) (by omega) hcl.1 hσ
      have hb := ihb (σ := LeanLogic.bind (.var next) σ) (next := next + 1) (m := m + 1)
        (by omega) (by omega) hcl.2 (by
          rintro (_ | i) hi
          · exact .var hn1
          · exact hσ i (by omega))
      exact hasType_mkPi hn1 hA hb

theorem scopeApartAux_hasType_pubCtx {H next base : Nat} {Γ : List VExpr}
    (hnext : H + Γ.length + 1 ≤ next)
    (hbound : next + scopeBinderCount Γ ≤ base + 1)
    (hΓ : ArenaNDJSON.CtxClosed Γ) :
    LHasType (pubCtx base) (scopeApartAux H next Γ).1 scopeSortIdx := by
  induction Γ generalizing next with
  | nil => exact hasType_mkEmpty
  | cons A Γ ih =>
      simp only [ArenaNDJSON.CtxClosed] at hΓ
      simp only [scopeApartAux, scopeBinderCount, List.length_cons] at hnext hbound ⊢
      have hG := ih (next := next) (by omega) (by omega) hΓ.2
      have hx : (pubCtx base)[H + Γ.length + 1]? = some (.bound exprSortIdx) :=
        pubCtx_bound (by omega) (by omega)
      have hA := apartTerm_hasType_pubCtx (base := base) (next := next)
        (σ := scopeVarSubst H Γ.length) (m := Γ.length) (by omega) (by omega) hΓ.1 (fun i hi =>
          .var (pubCtx_bound (by omega) (by omega)))
      exact hasType_mkPush hG (.var hx) hA

theorem scopeApart_hasType_pubCtx {H base : Nat} {Γ : List VExpr}
    (hbound : H + Γ.length + scopeBinderCount Γ ≤ base)
    (hΓ : ArenaNDJSON.CtxClosed Γ) :
    LHasType (pubCtx base) (scopeApart H Γ) scopeSortIdx :=
  scopeApartAux_hasType_pubCtx le_rfl (by omega) hΓ

theorem exprApartInScope_hasType_pubCtx {H base : Nat} {Γ : List VExpr} {e : VExpr}
    (hbound : H + Γ.length + binderCount e ≤ base)
    (hcl : e.ClosedN Γ.length) :
    LHasType (pubCtx base) (exprApartInScope H Γ e) exprSortIdx :=
  apartTerm_hasType_pubCtx (by omega) (by omega) hcl (fun i hi =>
    .var (pubCtx_bound (by omega) (by omega)))

/-- Renaming from `(ofCtx H Γ).objCtx` into `exprCtx D ++ (exprCtx Γ.length ++ exprCtx H)`. -/
def renOfCtxToExt (H D : Nat) (Γ : List VExpr) :
    Ren (mm0Sig leanAlphaTheory) (ofCtx H Γ).objCtx (exprCtx D ++ (exprCtx Γ.length ++ exprCtx H)) :=
  fun s v =>
    weakenBy (S := mm0Sig leanAlphaTheory) (exprCtx D) s
      ((congrArg (fun ctx => Var (ctx ++ exprCtx H) s) (ofCtx_extraCtx H Γ)) ▸ v)

theorem renOfCtxToExt_var_spec (H D : Nat) (Γ : List VExpr) (i : Nat) (hi : i < Γ.length) :
    envPubScope H Γ.length D (H + Γ.length - i) =
      some ⟨exprSort, renOfCtxToExt H D Γ exprSort ((ofCtx H Γ).vars ⟨i, hi⟩)⟩ := by
  have hidx : H + Γ.length - i = (H + Γ.length - i - 1) + 1 := by omega
  rw [hidx]
  simp only [envPubScope, show ¬ (H + Γ.length - i - 1 < H) by omega,
    show H + Γ.length - i - 1 < H + Γ.length by omega, ↓reduceDIte]
  have hsub : H + Γ.length - (H + Γ.length - i - 1 + 1) = i := by omega
  have hv := ofCtx_vars_eq H Γ ⟨i, hi⟩
  simp only [renOfCtxToExt, hv, hsub]
  congr 2
  have hcancel : ∀ {Δ₁ Δ₂ : Ctx (mm0Sig leanAlphaTheory)} (h : Δ₁ = Δ₂)
      (w : Var (Δ₂ ++ exprCtx H) exprSort),
      (congrArg (fun (ctx : Ctx (mm0Sig leanAlphaTheory)) => Var (ctx ++ exprCtx H) exprSort) h) ▸
        ((congrArg (fun (ctx : Ctx (mm0Sig leanAlphaTheory)) => Var (ctx ++ exprCtx H) exprSort) h).symm ▸ w) = w := by
    intro _ _ h w; subst h; rfl
  exact congrArg (weakenBy (S := mm0Sig leanAlphaTheory) (exprCtx D) exprSort)
    (hcancel (ofCtx_extraCtx H Γ) _).symm

theorem readsTerm_apartTerm_gen {H next : Nat} {Γ : List VExpr} {e : VExpr}
    {Γ_env : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ_env}
    (hnext : H + Γ.length + 1 ≤ next) (hcl : e.ClosedN Γ.length)
    (ρ : Ren (mm0Sig leanAlphaTheory) (ofCtx H Γ).objCtx Γ_env)
    (hρ : ∀ (i : Nat) (hi : i < Γ.length),
      env (H + Γ.length - i) = some ⟨exprSort, ρ exprSort ((ofCtx H Γ).vars ⟨i, hi⟩)⟩) :
    ReadsTerm regMap_world env (apartTerm (scopeVarSubst H Γ.length) next e).1 exprSort
      (rename (S := S_world) ρ ((ofCtx H Γ).encExpr e)) := by
  rw [show rename (S := S_world) ρ ((ofCtx H Γ).encExpr e) =
      encExprEnv (fun i => rename (S := S_world) ρ ((ofCtx H Γ).varEnv i)) e from
    rename_encExprEnv ρ (ofCtx H Γ).varEnv e]
  refine readsTerm_apartTerm (by omega) hcl
    (fun i hi => by simp only [scopeVarSubst, AllVarsIn]; omega) (fun i hi => ?_)
  simp only [scopeVarSubst, LeanCtx.varEnv, hi, ↓reduceDIte]
  exact ReadsTerm.bvar (hρ i hi)

theorem readsTerm_scopeApartAux_gen {H : Nat} :
    ∀ {Γ : List VExpr} {next : Nat}
      {Γ_env : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ_env},
      H + Γ.length + 1 ≤ next → ArenaNDJSON.CtxClosed Γ →
      ∀ (ρ : Ren (mm0Sig leanAlphaTheory) (ofCtx H Γ).objCtx Γ_env),
        (∀ (i : Nat) (hi : i < Γ.length),
          env (H + Γ.length - i) = some ⟨exprSort, ρ exprSort ((ofCtx H Γ).vars ⟨i, hi⟩)⟩) →
        ReadsTerm regMap_world env (scopeApartAux H next Γ).1 scopeSort
          (rename (S := S_world) ρ (ofCtx H Γ).scopeTerm)
  | [], _, _, _, _, _, ρ, _ => by
      have hst : (ofCtx H []).scopeTerm = tEmpty (Γ := exprCtx H) := LeanCtx.scopeTerm_empty H
      rw [hst]
      exact ReadsTerm.term (args := []) opEmpty rfl rfl ReadsArgs.nil
  | A :: Γ, next, Γ_env, env, hnext, hΓ, ρ, hρ => by
      simp only [ArenaNDJSON.CtxClosed] at hΓ
      simp only [List.length_cons] at hnext
      let ρ' : Ren (mm0Sig leanAlphaTheory) (ofCtx H Γ).objCtx Γ_env :=
        fun s v => ρ s (Var.succ v)
      have hρ' : ∀ (i : Nat) (hi : i < Γ.length),
          env (H + Γ.length - i) = some ⟨exprSort, ρ' exprSort ((ofCtx H Γ).vars ⟨i, hi⟩)⟩ := by
        intro i hi
        have h := hρ (i + 1) (Nat.succ_lt_succ hi)
        have hsub : H + (Γ.length + 1) - (i + 1) = H + Γ.length - i := by omega
        simpa [hsub, ofCtx, LeanCtx.vars, ρ'] using h
      have hG := readsTerm_scopeApartAux_gen (Γ := Γ) (next := next) (by omega) hΓ.2 ρ' hρ'
      have hA := readsTerm_apartTerm_gen (next := next)
        (by omega) hΓ.1 ρ' hρ'
      have hx : ReadsTerm regMap_world env (.var (H + Γ.length + 1)) exprSort
          (rename (S := S_world) ρ (.var .zero)) := by
        have h0 : env (H + Γ.length + 1) = some ⟨exprSort, ρ exprSort .zero⟩ := by
          have h := hρ 0 (Nat.zero_lt_succ _)
          simp only [List.length_cons] at h
          have hsub : H + (Γ.length + 1) - 0 = H + Γ.length + 1 := by omega
          rw [hsub] at h
          exact h
        exact ReadsTerm.bvar h0
      have hst : (ofCtx H (A :: Γ)).scopeTerm =
          tPush (weaken (S := S_world) (ofCtx H Γ).scopeTerm) (.var .zero)
            (weaken (S := S_world) ((ofCtx H Γ).encExpr A)) :=
        LeanCtx.scopeTerm_pushBinder (ofCtx H Γ) A
      rw [hst]
      have hrenG : rename (S := S_world) ρ (weaken (S := S_world) (ofCtx H Γ).scopeTerm) =
          rename (S := S_world) ρ' (ofCtx H Γ).scopeTerm :=
        OSLF.Binding.rename_comp _ _ _
      have hrenA : rename (S := S_world) ρ (weaken (S := S_world) ((ofCtx H Γ).encExpr A)) =
          rename (S := S_world) ρ' ((ofCtx H Γ).encExpr A) :=
        OSLF.Binding.rename_comp _ _ _
      change ReadsTerm regMap_world env
        (mkPush (scopeApartAux H next Γ).1 (.var (H + Γ.length + 1))
          (apartTerm (scopeVarSubst H Γ.length) next A).1) scopeSort
        (tPush (rename (S := S_world) ρ (weaken (S := S_world) (ofCtx H Γ).scopeTerm))
          (rename (S := S_world) ρ (.var .zero))
          (rename (S := S_world) ρ (weaken (S := S_world) ((ofCtx H Γ).encExpr A))))
      rw [hrenG, hrenA]
      exact ReadsTerm.term (args := [(scopeApartAux H next Γ).1, .var (H + Γ.length + 1),
          (apartTerm (scopeVarSubst H Γ.length) next A).1]) opPush rfl rfl
        (ReadsArgs.cons (xs := []) (by decide) hG
          (ReadsArgs.cons (xs := []) (by decide) hx
            (ReadsArgs.cons (xs := []) (by decide) hA ReadsArgs.nil)))

theorem readsTerm_judgmentApartInScope (U H D : Nat) {Γ : List VExpr} {l r A : VExpr}
    (hΓ : ArenaNDJSON.CtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length) :
    ReadsTerm regMap_world (envPubScope H Γ.length D)
      (judgmentApartInScope U H Γ l r A) claimHead.val
      (rename (S := S_world) (renOfCtxToExt H D Γ)
        (tEq (tNum U) (ofCtx H Γ).scopeTerm
          ((ofCtx H Γ).encExpr l) ((ofCtx H Γ).encExpr r) ((ofCtx H Γ).encExpr A))) := by
  have hG := readsTerm_scopeApartAux_gen (H := H) (Γ := Γ) (next := H + Γ.length + 1)
    le_rfl hΓ (renOfCtxToExt H D Γ) (renOfCtxToExt_var_spec H D Γ)
  have hL := readsTerm_apartTerm_gen (H := H) (Γ := Γ)
    (next := H + Γ.length + 1) le_rfl hl
    (renOfCtxToExt H D Γ) (renOfCtxToExt_var_spec H D Γ)
  have hR := readsTerm_apartTerm_gen (H := H) (Γ := Γ)
    (next := H + Γ.length + 1) le_rfl hr
    (renOfCtxToExt H D Γ) (renOfCtxToExt_var_spec H D Γ)
  have hT := readsTerm_apartTerm_gen (H := H) (Γ := Γ)
    (next := H + Γ.length + 1) le_rfl hA
    (renOfCtxToExt H D Γ) (renOfCtxToExt_var_spec H D Γ)
  change ReadsTerm regMap_world (envPubScope H Γ.length D)
    (mkEq world (num U) (scopeApart H Γ)
      (exprApartInScope H Γ l) (exprApartInScope H Γ r) (exprApartInScope H Γ A)) claimSort
    (tEq (rename (S := S_world) (renOfCtxToExt H D Γ) (tNum U))
      (rename (S := S_world) (renOfCtxToExt H D Γ) (ofCtx H Γ).scopeTerm)
      (rename (S := S_world) (renOfCtxToExt H D Γ) ((ofCtx H Γ).encExpr l))
      (rename (S := S_world) (renOfCtxToExt H D Γ) ((ofCtx H Γ).encExpr r))
      (rename (S := S_world) (renOfCtxToExt H D Γ) ((ofCtx H Γ).encExpr A)))
  rw [rename_tNum]
  exact ReadsTerm.term
    (args := [world, num U, scopeApart H Γ,
      exprApartInScope H Γ l, exprApartInScope H Γ r, exprApartInScope H Γ A])
    opEq rfl rfl
    (ReadsArgs.cons (xs := []) (by decide) (readsTerm_world rfl)
      (ReadsArgs.cons (xs := []) (by decide) (readsTerm_num _ U)
        (ReadsArgs.cons (xs := []) (by decide) hG
          (ReadsArgs.cons (xs := []) (by decide) hL
            (ReadsArgs.cons (xs := []) (by decide) hR
              (ReadsArgs.cons (xs := []) (by decide) hT ReadsArgs.nil))))))

/-! ## Section 3: Variable-shift post-pass (`shiftVar`, `shiftProof`, `ProofAvoids`) -/

/-- Shift variables `≥ S` up by `D`, fixing `0 .. S - 1`. -/
def shiftVar (S D v : Nat) : Nat :=
  if v < S then v else v + D

theorem shiftVar_lt {S D v : Nat} (h : v < S) : shiftVar S D v = v := by
  simp [shiftVar, h]

theorem shiftVar_ge {S D v : Nat} (h : S ≤ v) : shiftVar S D v = v + D := by
  simp [shiftVar, show ¬ v < S by omega]

theorem shiftVar_inj {S D v₁ v₂ : Nat} (h : shiftVar S D v₁ = shiftVar S D v₂) : v₁ = v₂ := by
  unfold shiftVar at h
  split at h <;> split at h <;> omega

theorem shiftVar_not_in_gap (S D v : Nat) : ¬ (S ≤ shiftVar S D v ∧ shiftVar S D v < S + D) := by
  unfold shiftVar
  split <;> omega

/-- Shift all variables in a `ProofWitness` via `f`. -/
def shiftProof (f : Nat → Nat) : ProofWitness → ProofWitness
  | .hyp i => .hyp i
  | .theoremApp idx args prems =>
      .theoremApp idx (args.map (renameVars f)) (prems.map (shiftProof f))
  | .conversion w child => .conversion (renameConv f w) (shiftProof f child)

/-- Every variable occurring in any `.theoremApp` argument of `pf` avoids `[lo, hi)`. -/
inductive ProofAvoids (lo hi : Nat) : ProofWitness → Prop where
  | hyp (i : Nat) : ProofAvoids lo hi (.hyp i)
  | theoremApp {idx : Nat} {args : List Preterm} {prems : List ProofWitness}
      (hargs : ∀ a ∈ args, ∀ v, Preterm.Occurs v a → ¬ (lo ≤ v ∧ v < hi))
      (hprems : ∀ p ∈ prems, ProofAvoids lo hi p) :
      ProofAvoids lo hi (.theoremApp idx args prems)
  | conversion {w : ConvWitness} {child : ProofWitness}
      (hchild : ProofAvoids lo hi child) :
      ProofAvoids lo hi (.conversion w child)

theorem ProofAvoids.args {lo hi idx : Nat} {args : List Preterm} {prems : List ProofWitness}
    (h : ProofAvoids lo hi (.theoremApp idx args prems)) :
    ∀ a ∈ args, ∀ v, Preterm.Occurs v a → ¬ (lo ≤ v ∧ v < hi) := by
  cases h with | theoremApp ha _ => exact ha

theorem ProofAvoids.child {lo hi idx : Nat} {args : List Preterm} {prems : List ProofWitness}
    (h : ProofAvoids lo hi (.theoremApp idx args prems)) {p : ProofWitness} (hp : p ∈ prems) :
    ProofAvoids lo hi p := by
  cases h with | theoremApp _ hp' => exact hp' p hp

theorem ProofAvoids.of_conv {lo hi : Nat} {w : ConvWitness} {child : ProofWitness}
    (h : ProofAvoids lo hi (.conversion w child)) : ProofAvoids lo hi child := by
  cases h with | conversion hc => exact hc

theorem occurs_renameVars_iff {f : Nat → Nat} {e : Preterm} {w : Nat} :
    Preterm.Occurs w (renameVars f e) ↔ ∃ v, Preterm.Occurs v e ∧ f v = w := by
  induction e with
  | var i =>
      simp only [renameVars]
      constructor
      · intro h; cases h; exact ⟨i, .var, rfl⟩
      · rintro ⟨v, hv, rfl⟩; cases hv; exact .var
  | term _ =>
      simp only [renameVars]
      constructor
      · intro h; cases h
      · rintro ⟨_, hv, _⟩; cases hv
  | app fn arg ih1 ih2 =>
      simp only [renameVars]
      constructor
      · intro h
        cases h with
        | function hf =>
            obtain ⟨v, hv, rfl⟩ := ih1.mp hf
            exact ⟨v, .function hv, rfl⟩
        | argument ha =>
            obtain ⟨v, hv, rfl⟩ := ih2.mp ha
            exact ⟨v, .argument hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        cases hv with
        | function hf => exact .function (ih1.mpr ⟨v, hf, rfl⟩)
        | argument ha => exact .argument (ih2.mpr ⟨v, ha, rfl⟩)

theorem shiftProof_avoids (S D : Nat) :
    ∀ (pf : ProofWitness), ProofAvoids S (S + D) (shiftProof (shiftVar S D) pf)
  | .hyp _ => by rw [shiftProof]; exact .hyp _
  | .theoremApp _ args prems => by
      rw [shiftProof]
      refine .theoremApp (fun a ha v hv => ?_) (fun p hp => ?_)
      · obtain ⟨a0, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨v0, _, rfl⟩ := occurs_renameVars_iff.mp hv
        exact shiftVar_not_in_gap S D v0
      · obtain ⟨p0, _, rfl⟩ := List.mem_map.mp hp
        exact shiftProof_avoids S D p0
  | .conversion _ child => by
      rw [shiftProof]
      exact .conversion (shiftProof_avoids S D child)

theorem shiftVar_pubCtx_getElem? {S D n i : Nat} (hS : 1 ≤ S)
    {b : Binder} (hlk : (pubCtx n)[i]? = some b) :
    (pubCtx (n + D))[shiftVar S D i]? = some b := by
  cases i with
  | zero =>
      rw [shiftVar_lt (by omega)]
      simpa [pubCtx] using hlk
  | succ j =>
      simp only [pubCtx, List.getElem?_cons_succ, List.getElem?_replicate] at hlk
      split at hlk
      · rename_i hlt
        cases hlk
        unfold shiftVar
        split
        · exact pubCtx_bound (by omega) (by omega)
        · exact pubCtx_bound (by omega) (by omega)
      · cases hlk

theorem shiftVar_hasType {S D n : Nat} (hS : 1 ≤ S) {e : Preterm} {rem : Context} {r : Nat}
    (ht : Preterm.HasType leanAlphaTheory.termSignature (pubCtx n) e rem r) :
    Preterm.HasType leanAlphaTheory.termSignature (pubCtx (n + D))
      (renameVars (shiftVar S D) e) rem r := by
  induction ht with
  | var hlk => exact .var (shiftVar_pubCtx_getElem? hS hlk)
  | term hsig => exact .term hsig
  | bound _ hlk ih => exact .bound ih (shiftVar_pubCtx_getElem? hS hlk)
  | regular _ _ ih1 ih2 => exact .regular ih1 ih2

theorem shiftVar_fitsBinder {S D n : Nat} (hS : 1 ≤ S) {e : Preterm} {b : Binder}
    (hf : Preterm.FitsBinder leanAlphaTheory.termSignature (pubCtx n) e b) :
    Preterm.FitsBinder leanAlphaTheory.termSignature (pubCtx (n + D))
      (renameVars (shiftVar S D) e) b := by
  cases hf with
  | bound hlk => exact .bound (shiftVar_pubCtx_getElem? hS hlk)
  | regular ht => exact .regular (shiftVar_hasType hS ht)

theorem shiftVar_hasVar_inv {S D n y sy : Nat}
    (hy : (pubCtx n)[y]? = some (.bound sy)) {e : Preterm}
    (hhv : Preterm.HasVar (pubCtx (n + D)) (shiftVar S D y) (renameVars (shiftVar S D) e)) :
    Preterm.HasVar (pubCtx n) y e := by
  induction e with
  | var z =>
      simp only [renameVars] at hhv
      generalize hsz : shiftVar S D z = sz at hhv
      generalize hsy : shiftVar S D y = sy0 at hhv
      cases hhv with
      | bound _ =>
          have hzy : z = y := shiftVar_inj (hsz.trans hsy.symm)
          subst hzy; exact .bound hy
      | regular hlk hmem =>
          cases sz with
          | zero =>
              simp only [pubCtx, List.getElem?_cons_zero, Option.some.injEq] at hlk
              cases hlk; exact absurd hmem (Finset.notMem_empty _)
          | succ j =>
              simp only [pubCtx, List.getElem?_cons_succ, List.getElem?_replicate] at hlk
              split at hlk <;> cases hlk
  | term _ => simp only [renameVars] at hhv; cases hhv
  | app fn arg ih1 ih2 =>
      simp only [renameVars] at hhv
      cases hhv with
      | function hf => exact .function (ih1 hf)
      | argument ha => exact .argument (ih2 ha)

theorem shiftVar_admissible {S D n : Nat} (hS : 1 ≤ S) {formal : Context} {args : List Preterm}
    (hadm : Substitution.Admissible leanAlphaTheory.termSignature formal (pubCtx n) args) :
    Substitution.Admissible leanAlphaTheory.termSignature formal (pubCtx (n + D))
      (args.map (renameVars (shiftVar S D))) := by
  let f := shiftVar S D
  have htyped : List.Forall₂ (Preterm.FitsBinder leanAlphaTheory.termSignature (pubCtx (n + D)))
      (args.map (renameVars f)) formal := by
    have hfa := hadm.typed
    clear hadm
    induction hfa with
    | nil => exact .nil
    | cons hf _ ih => exact .cons (shiftVar_fitsBinder hS hf) ih
  refine ⟨htyped, ?_⟩
  have hentriesMap : Substitution.entries formal (args.map (renameVars f)) =
      (Substitution.entries formal args).map (fun e => ((e.1.1, renameVars f e.1.2), e.2)) := by
    unfold Substitution.entries
    have hzip : formal.zip (args.map (renameVars f)) =
        (formal.zip args).map (fun p => (p.1, renameVars f p.2)) := by
      clear hadm htyped
      induction formal generalizing args with
      | nil => simp
      | cons b bs ih =>
          cases args with
          | nil => simp
          | cons a rest => simp [ih]
    rw [hzip, List.zipIdx_map]; rfl
  intro entry hEntryMem
  rw [hentriesMap] at hEntryMem
  obtain ⟨e₀, he₀Mem, rfl⟩ := List.mem_map.mp hEntryMem
  intro sb img hEq other hOtherMem hNotDep hHasVar
  rw [hentriesMap] at hOtherMem
  obtain ⟨o₀, ho₀Mem, rfl⟩ := List.mem_map.mp hOtherMem
  have hpairE : e₀.1 ∈ formal.zip args := List.fst_mem_of_mem_zipIdx he₀Mem
  have hfitsE : Preterm.FitsBinder leanAlphaTheory.termSignature (pubCtx n) e₀.1.2 e₀.1.1 :=
    List.forall₂_zip hadm.typed.flip hpairE
  have hEq1 : e₀.1.1 = .bound sb := (Prod.mk.inj hEq).1
  have hEq2 : renameVars f e₀.1.2 = .var img := (Prod.mk.inj hEq).2
  rw [hEq1] at hfitsE
  generalize he0Eq : e₀.1.2 = e0val at hfitsE hEq2
  cases hfitsE with
  | @bound y _ hyB =>
      rw [renameVars] at hEq2
      have himgEq : f y = img := Preterm.var.inj hEq2
      subst himgEq
      have hHasVarOrig : Preterm.HasVar (pubCtx n) y o₀.1.2 :=
        shiftVar_hasVar_inv hyB hHasVar
      exact hadm.independent e₀ he₀Mem sb y (Prod.ext hEq1 he0Eq) o₀ ho₀Mem hNotDep hHasVarOrig

theorem shiftConv_checks {S D n : Nat} (hS : 1 ≤ S) {w : ConvWitness} {l r : Preterm} {sort : Nat}
    (hchk : ConvWitness.Checks leanAlphaTheory.termSignature (fun _ => none) (pubCtx n) w l r sort) :
    ConvWitness.Checks leanAlphaTheory.termSignature (fun _ => none) (pubCtx (n + D))
      (renameConv (shiftVar S D) w)
      (renameVars (shiftVar S D) l) (renameVars (shiftVar S D) r) sort := by
  induction hchk using ConvWitness.Checks.rec
      (motive_2 := fun ws ls rs bs _ =>
        ConvWitness.ChecksArgs leanAlphaTheory.termSignature (fun _ => none) (pubCtx (n + D))
          (ws.map (renameConv (shiftVar S D)))
          (ls.map (renameVars (shiftVar S D)))
          (rs.map (renameVars (shiftVar S D))) bs) with
  | refl ht => rw [renameConv]; exact .refl (shiftVar_hasType hS ht)
  | symm _ ih => rw [renameConv]; exact .symm ih
  | trans _ _ ih1 ih2 => rw [renameConv]; exact .trans ih1 ih2
  | congruence hsig _ ih => simpa [renameConv, renameVars_applyArgs] using .congruence hsig ih
  | unfold _ hunf _ => cases hunf with | intro _ hdef _ _ _ => cases hdef
  | nil => exact .nil
  | cons hfl hfr _ _ ih1 ih2 =>
      exact .cons (shiftVar_fitsBinder hS hfl) (shiftVar_fitsBinder hS hfr) ih1 ih2

theorem shiftProof_checks {S D n : Nat} (hS : 1 ≤ S) {hyps : List Preterm}
    (hhyps : ∀ h ∈ hyps, Preterm.VarsBelow S h)
    {pf : ProofWitness} {c : Preterm}
    (hchk : LChecks (pubCtx n) hyps pf c) :
    LChecks (pubCtx (n + D)) hyps (shiftProof (shiftVar S D) pf) (renameVars (shiftVar S D) c) := by
  induction hchk using ProofWitness.Checks.rec
      (motive_2 := fun ps cs _ =>
        LChecksList (pubCtx (n + D)) hyps
          (ps.map (shiftProof (shiftVar S D))) (cs.map (renameVars (shiftVar S D)))) with
  | @hyp idx e hlk =>
      have hvb := hhyps e (List.mem_of_getElem? hlk)
      have hId : renameVars (shiftVar S D) e = e :=
        renameVars_id_of_eq fun v hv => shiftVar_lt (hvb.occurs_lt hv)
      rw [shiftProof, hId]
      exact .hyp hlk
  | @theoremApp idx decl args prems inst hsig hinst _ ih =>
      rw [shiftProof]
      exact .theoremApp
        (instantiation := ⟨inst.hypotheses.map (renameVars (shiftVar S D)),
          renameVars (shiftVar S D) inst.conclusion⟩) hsig
        ⟨shiftVar_admissible hS hinst.admissible,
          renameVars_substitutesList hinst.hypotheses,
          renameVars_substitutes hinst.conclusion⟩ ih
  | conversion hconv _ ih =>
      rw [shiftProof]
      exact .conversion (shiftConv_checks hS hconv) ih
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

/-- In a definition-free theory, every checked `ConvWitness` proves syntactic equality. -/
theorem conv_eq_of_no_defs {sig : TermSignature} {ctx : Context} {w : ConvWitness}
    {l r : Preterm} {sort : Nat}
    (h : ConvWitness.Checks sig (fun _ => none) ctx w l r sort) : l = r := by
  induction h using ConvWitness.Checks.rec
      (motive_2 := fun _ ls rs _ _ => ls = rs) with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congruence _ _ ih => rw [ih]
  | unfold _ hunf _ => cases hunf with | intro _ hdef _ _ _ => cases hdef
  | nil => rfl
  | cons _ _ _ _ ih1 ih2 => rw [ih1, ih2]

/-- Free variables of a `lam`/`pi`-scoped preterm (outside `bound`) are strictly below `S`. -/
def FreeVarsBelow (S : Nat) (bound : List Nat) : Preterm → Prop
  | .var i => i ∈ bound ∨ i < S
  | .term _ => True
  | .app (.app (.app (.term tid) (.var x)) A) b =>
      if tid = lamTermIdx ∨ tid = piTermIdx then
        FreeVarsBelow S bound A ∧ FreeVarsBelow S (x :: bound) b
      else
        (x ∈ bound ∨ x < S) ∧ FreeVarsBelow S bound A ∧ FreeVarsBelow S bound b
  | .app f a => FreeVarsBelow S bound f ∧ FreeVarsBelow S bound a

theorem freeVarsBelow_of_allVarsIn {S lo hi : Nat} {bound : List Nat} {e : Preterm}
    (hhi : hi ≤ S) (h : AllVarsIn lo hi e) : FreeVarsBelow S bound e := by
  match e with
  | .var i => exact .inr (by simp [AllVarsIn] at h; omega)
  | .term _ => trivial
  | .app (.app (.app (.term tid) (.var x)) A) b =>
      simp only [FreeVarsBelow]
      have h1 : AllVarsIn lo hi (.var x) := h.1.1.2
      have hA : AllVarsIn lo hi A := h.1.2
      have hb : AllVarsIn lo hi b := h.2
      split
      · exact ⟨freeVarsBelow_of_allVarsIn hhi hA, freeVarsBelow_of_allVarsIn hhi hb⟩
      · exact ⟨.inr (by simp [AllVarsIn] at h1; omega),
          freeVarsBelow_of_allVarsIn hhi hA, freeVarsBelow_of_allVarsIn hhi hb⟩
  | .app (.app (.app (.term _) (.term _)) _) _
  | .app (.app (.app (.term _) (.app _ _)) _) _
  | .app (.app (.app (.var _) _) _) _
  | .app (.app (.app (.app _ _) _) _) _
  | .app (.app (.term _) _) _
  | .app (.app (.var _) _) _
  | .app (.term _) _
  | .app (.var _) _ =>
      exact ⟨freeVarsBelow_of_allVarsIn hhi h.1, freeVarsBelow_of_allVarsIn hhi h.2⟩

theorem freeVarsBelow_mono {S : Nat} {b₁ b₂ : List Nat} {e : Preterm}
    (hsub : ∀ v, v ∈ b₁ → v ∈ b₂) (h : FreeVarsBelow S b₁ e) : FreeVarsBelow S b₂ e := by
  match e with
  | .var i =>
      rcases h with hm | hlt
      · exact .inl (hsub i hm)
      · exact .inr hlt
  | .term _ => trivial
  | .app (.app (.app (.term tid) (.var x)) A) b =>
      simp only [FreeVarsBelow] at h ⊢
      by_cases hlp : tid = lamTermIdx ∨ tid = piTermIdx
      · simp only [hlp, ↓reduceIte] at h ⊢
        exact ⟨freeVarsBelow_mono hsub h.1,
          freeVarsBelow_mono (fun v hv => by
            rcases List.mem_cons.mp hv with rfl | ht
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hsub v ht)) h.2⟩
      · simp only [hlp, ↓reduceIte] at h ⊢
        exact ⟨h.1.elim (fun hm => .inl (hsub _ hm)) .inr,
          freeVarsBelow_mono hsub h.2.1, freeVarsBelow_mono hsub h.2.2⟩
  | .app (.app (.app (.term _) (.term _)) _) _
  | .app (.app (.app (.term _) (.app _ _)) _) _
  | .app (.app (.app (.var _) _) _) _
  | .app (.app (.app (.app _ _) _) _) _
  | .app (.app (.term _) _) _
  | .app (.app (.var _) _) _
  | .app (.term _) _
  | .app (.var _) _ =>
      exact ⟨freeVarsBelow_mono hsub h.1, freeVarsBelow_mono hsub h.2⟩

theorem apartTerm_freeVarsBelow {S next m : Nat} {σ : Nat → Term} {bound : List Nat} {e : VExpr}
    (hcl : e.ClosedN m) (hσ : ∀ i < m, FreeVarsBelow S bound (σ i)) :
    FreeVarsBelow S bound (apartTerm σ next e).1 := by
  induction e generalizing σ next m bound with
  | bvar i => exact hσ i hcl
  | sort l =>
      exact freeVarsBelow_of_allVarsIn (Nat.zero_le S)
        (allVarsIn_op (by intro t ht; simp at ht; subst ht; exact allVarsIn_level 0 0 l))
  | const c ls =>
      exact freeVarsBelow_of_allVarsIn (Nat.zero_le S)
        (allVarsIn_op (by
          intro t ht; simp at ht; rcases ht with rfl | rfl
          · exact allVarsIn_encodeName 0 0 c
          · exact allVarsIn_levels 0 0 ls))
  | app f a ihf iha =>
      simp only [VExpr.ClosedN] at hcl
      exact ⟨⟨trivial, ihf hcl.1 hσ⟩, iha hcl.2 hσ⟩
  | lam A b ihA ihb =>
      simp only [VExpr.ClosedN] at hcl
      simp only [apartTerm, op, List.foldl_cons, List.foldl_nil, FreeVarsBelow]
      have hlam : Symbol.lam.ctorIdx = lamTermIdx ∨ Symbol.lam.ctorIdx = piTermIdx := .inl rfl
      simp only [hlam, ↓reduceIte]
      refine ⟨ihA hcl.1 hσ, ihb hcl.2 ?_⟩
      rintro (_ | i) hi
      · exact .inl List.mem_cons_self
      · exact freeVarsBelow_mono (fun _ hv => List.mem_cons_of_mem _ hv) (hσ i (by omega))
  | forallE A b ihA ihb =>
      simp only [VExpr.ClosedN] at hcl
      simp only [apartTerm, op, List.foldl_cons, List.foldl_nil, FreeVarsBelow]
      have hpi : Symbol.pi.ctorIdx = lamTermIdx ∨ Symbol.pi.ctorIdx = piTermIdx := .inr rfl
      simp only [hpi, ↓reduceIte]
      refine ⟨ihA hcl.1 hσ, ihb hcl.2 ?_⟩
      rintro (_ | i) hi
      · exact .inl List.mem_cons_self
      · exact freeVarsBelow_mono (fun _ hv => List.mem_cons_of_mem _ hv) (hσ i (by omega))

theorem exprApartInScope_freeVarsBelow {H : Nat} {Γ : List VExpr} {e : VExpr}
    (hcl : e.ClosedN Γ.length) :
    FreeVarsBelow (H + Γ.length + 1) [] (exprApartInScope H Γ e) :=
  apartTerm_freeVarsBelow hcl fun i hi => by
    simp only [scopeVarSubst, FreeVarsBelow]; exact .inr (by omega)

theorem scopeApartAux_freeVarsBelow {H next S : Nat} {Γ : List VExpr}
    (hS : H + Γ.length + 1 ≤ S) (hΓ : ArenaNDJSON.CtxClosed Γ) :
    FreeVarsBelow S [] (scopeApartAux H next Γ).1 := by
  induction Γ with
  | nil => trivial
  | cons A Γ ih =>
      simp only [ArenaNDJSON.CtxClosed] at hΓ
      simp only [List.length_cons] at hS
      simp only [scopeApartAux, op, List.foldl_cons, List.foldl_nil]
      change FreeVarsBelow S [] (.app (.app (.app (.term pushTermIdx) (scopeApartAux H next Γ).1)
        (.var (H + Γ.length + 1))) (apartTerm (scopeVarSubst H Γ.length) next A).1)
      have hpush : ¬ (pushTermIdx = lamTermIdx ∨ pushTermIdx = piTermIdx) := by decide
      have h1 : FreeVarsBelow S [] (scopeApartAux H next Γ).1 := ih (by omega) hΓ.2
      have h2 : FreeVarsBelow S [] (.var (H + Γ.length + 1)) := .inr (by omega)
      have h3 : FreeVarsBelow S [] (apartTerm (scopeVarSubst H Γ.length) next A).1 :=
        apartTerm_freeVarsBelow hΓ.1 fun i hi => by
          simp only [scopeVarSubst, FreeVarsBelow]; exact .inr (by omega)
      cases hG : (scopeApartAux H next Γ).1 with
      | var _ =>
          simp only [FreeVarsBelow, hpush, ↓reduceIte]
          rw [hG] at h1; exact ⟨h1, h2, h3⟩
      | term _ => exact ⟨⟨⟨trivial, by rw [← hG]; exact h1⟩, h2⟩, h3⟩
      | app _ _ => exact ⟨⟨⟨trivial, by rw [← hG]; exact h1⟩, h2⟩, h3⟩

theorem scopeApart_freeVarsBelow {H : Nat} {Γ : List VExpr} (hΓ : ArenaNDJSON.CtxClosed Γ) :
    FreeVarsBelow (H + Γ.length + 1) [] (scopeApart H Γ) :=
  scopeApartAux_freeVarsBelow le_rfl hΓ

private theorem substEnv_map_shift {S D : Nat} (env : List (Nat × Nat))
    (henv : ∀ p ∈ env, S ≤ p.2) (i : Nat) (hi : i ∈ env.map Prod.fst ∨ i < S) :
    shiftVar S D (substEnv env i) = substEnv (env.map (fun p => (p.1, p.2 + D))) i := by
  induction env with
  | nil =>
      rcases hi with hm | hlt
      · simp at hm
      · simp [substEnv, shiftVar_lt hlt]
  | cons p rest ih =>
      simp only [List.map_cons, substEnv]
      by_cases hix : i = p.1
      · subst hix
        simp only [beq_self_eq_true, ↓reduceIte]
        exact shiftVar_ge (henv p List.mem_cons_self)
      · simp only [beq_iff_eq, hix, ↓reduceIte]
        have hi' : i ∈ rest.map Prod.fst ∨ i < S := by
          rcases hi with hm | hlt
          · simp only [List.map_cons, List.mem_cons] at hm
            rcases hm with rfl | hrest
            · exact absurd rfl hix
            · exact .inl hrest
          · exact .inr hlt
        exact ih (fun q hq => henv q (List.mem_cons_of_mem _ hq)) hi'

/-- Key shift-canonicalization identity: shifting variables `≥ S` up by `D` turns
`canonAt M [] t` into `canonAt (M + D) [] t` for every term `t` whose free variables are `< S`! -/
theorem renameVars_shiftVar_canonAt {S D : Nat} :
    ∀ (M : Nat) (env : List (Nat × Nat)) (t : Preterm),
      S ≤ M →
      (∀ p ∈ env, S ≤ p.2) →
      FreeVarsBelow S (env.map Prod.fst) t →
      renameVars (shiftVar S D) (canonAt M env t) =
        canonAt (M + D) (env.map (fun p => (p.1, p.2 + D))) t := by
  intro M env t
  induction M, env, t using canonAt.induct with
  | case1 d env i =>
      intro _ henv hfb
      simp only [canonAt_var, renameVars, Preterm.var.injEq]
      exact substEnv_map_shift env henv i hfb
  | case2 _ _ _ => intro _ _ _; rfl
  | case3 d env tid x A b hlp ihA ihb =>
      intro hd henv hfb
      simp only [canonAt, hlp, ↓reduceIte, Preterm.applyArgs, renameVars]
      simp only [FreeVarsBelow, hlp, ↓reduceIte] at hfb
      rw [shiftVar_ge hd]
      have hA := ihA (by omega) henv hfb.1
      have hb := ihb (by omega) (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hrest
        · exact hd
        · exact henv p hrest) hfb.2
      simpa [show d + 1 + D = d + D + 1 by omega] using
        congrArg₂ (fun u v => Preterm.app (Preterm.app (Preterm.app (.term tid) (.var (d + D))) u) v) hA hb
  | case4 d env tid x A b hnlp ihA ihb =>
      intro hd henv hfb
      simp only [canonAt, hnlp, ↓reduceIte, renameVars]
      simp only [FreeVarsBelow, hnlp, ↓reduceIte] at hfb
      rw [substEnv_map_shift env henv x hfb.1, ihA hd henv hfb.2.1, ihb hd henv hfb.2.2]
  | case5 d env f a hnot ihf iha =>
      intro hd henv hfb
      have hrew : ∀ (d' : Nat) (env' : List (Nat × Nat)),
          canonAt d' env' (.app f a) = .app (canonAt d' env' f) (canonAt d' env' a) := by
        intro d' env'
        cases f with
        | var _ => rfl
        | term _ => rfl
        | app f1 a1 =>
            cases f1 with
            | var _ => rfl
            | term _ => rfl
            | app f2 a2 =>
                cases f2 with
                | var _ => rfl
                | app _ _ => rfl
                | term tid =>
                    cases a2 with
                    | term _ => rfl
                    | app _ _ => rfl
                    | var x => exact absurd rfl (hnot tid x a1)
      have hfb' : FreeVarsBelow S (env.map Prod.fst) f ∧ FreeVarsBelow S (env.map Prod.fst) a := by
        cases f with
        | var _ => exact hfb
        | term _ => exact hfb
        | app f1 a1 =>
            cases f1 with
            | var _ => exact hfb
            | term _ => exact hfb
            | app f2 a2 =>
                cases f2 with
                | var _ => exact hfb
                | app _ _ => exact hfb
                | term tid =>
                    cases a2 with
                    | term _ => exact hfb
                    | app _ _ => exact hfb
                    | var x => exact absurd rfl (hnot tid x a1)
      rw [hrew d env, hrew (d + D) _, renameVars, ihf hd henv hfb'.1, iha hd henv hfb'.2]

/-! ## Section 4: Checks-preserving base-scope rebase (`rebaseScope`) -/

/-- Push a stack of `(x, A)` bindings onto a base scope `baseG` (head = outermost push). -/
def pushStack (baseG : Preterm) : List (Nat × Preterm) → Preterm
  | [] => baseG
  | (x, A) :: rest => mkPush (pushStack baseG rest) (.var x) A

theorem pushStack_hasType {ctx : Context} {baseG : Preterm}
    (hG : LHasType ctx baseG scopeSortIdx) :
    ∀ {stack : List (Nat × Preterm)},
      (∀ p ∈ stack, ctx[p.1]? = some (.bound exprSortIdx) ∧ LHasType ctx p.2 exprSortIdx) →
      LHasType ctx (pushStack baseG stack) scopeSortIdx
  | [], _ => hG
  | (_, _) :: _, hst =>
      have h1 := hst _ List.mem_cons_self
      hasType_mkPush (pushStack_hasType hG (fun p hp => hst p (List.mem_cons_of_mem _ hp)))
        (.var h1.1) h1.2

theorem occurs_pushStack_iff {baseG : Preterm} {v : Nat} :
    ∀ {stack : List (Nat × Preterm)},
      Preterm.Occurs v (pushStack baseG stack) ↔
        Preterm.Occurs v baseG ∨ ∃ p ∈ stack, v = p.1 ∨ Preterm.Occurs v p.2
  | [] => by simp [pushStack]
  | (x, A) :: rest => by
      simp only [pushStack, mkPush, Preterm.applyArgs]
      constructor
      · intro h
        cases h with
        | function h1 =>
            cases h1 with
            | function h2 =>
                cases h2 with
                | function h3 => cases h3
                | argument hG =>
                    rcases occurs_pushStack_iff.mp hG with hB | ⟨p, hp, hv⟩
                    · exact .inl hB
                    · exact .inr ⟨p, List.mem_cons_of_mem _ hp, hv⟩
            | argument hx =>
                cases hx
                exact .inr ⟨(v, A), List.mem_cons_self, .inl rfl⟩
        | argument hA =>
            exact .inr ⟨(x, A), List.mem_cons_self, .inr hA⟩
      · rintro (hB | ⟨p, hp, hv⟩)
        · exact .function (.function (.argument (occurs_pushStack_iff.mpr (.inl hB))))
        · rcases List.mem_cons.mp hp with rfl | hrest
          · rcases hv with rfl | hA
            · exact .function (.argument .var)
            · exact .argument hA
          · exact .function (.function (.argument (occurs_pushStack_iff.mpr (.inr ⟨p, hrest, hv⟩))))

/-- Head term symbol of a `Preterm`, if any. -/
def headTerm : Preterm → Option Nat
  | .term tid => some tid
  | .var _ => none
  | .app fn _ => headTerm fn

theorem headTerm_substitutes {σ : Substitution} {t u : Preterm} {tid : Nat}
    (hs : Preterm.Substitutes σ t u) (hh : headTerm t = some tid) :
    headTerm u = some tid := by
  induction hs with
  | var _ => simp [headTerm] at hh
  | term _ => simpa [headTerm] using hh
  | app _ _ ih1 _ => exact ih1 hh

theorem worldHyp_head_ne_eq {ctx : Context} {h E n G a b A : Preterm}
    (hw : WorldHypReady ctx h) : h ≠ mkEq E n G a b A := by
  intro heq
  have hh := congrArg headTerm heq
  cases hw <;>
    simp [headTerm, mkHas, mkEquation, mkEq, Preterm.applyArgs,
      hasTermIdx, equationTermIdx, eqTermIdx] at hh

theorem worldHyp_head_ne_lookup {ctx : Context} {h G x A : Preterm}
    (hw : WorldHypReady ctx h) : h ≠ mkLookup G x A := by
  intro heq
  have hh := congrArg headTerm heq
  cases hw <;>
    simp [headTerm, mkHas, mkEquation, mkLookup, Preterm.applyArgs,
      hasTermIdx, equationTermIdx, lookupTermIdx] at hh

theorem lchecks_hyp_inv {ctx : Context} {hyps : List Preterm} {idx : Nat} {concl : Preterm}
    (h : LChecks ctx hyps (.hyp idx) concl) : hyps[idx]? = some concl := by
  generalize hpf : ProofWitness.hyp idx = pf at h
  cases h with
  | hyp hlk => cases hpf; exact hlk
  | theoremApp _ _ _ => cases hpf
  | conversion _ _ => cases hpf

theorem lchecks_conv_inv {ctx : Context} {hyps : List Preterm} {w : ConvWitness}
    {child : ProofWitness} {concl : Preterm}
    (h : LChecks ctx hyps (.conversion w child) concl) : LChecks ctx hyps child concl := by
  generalize hpf : ProofWitness.conversion w child = pf at h
  cases h with
  | hyp _ => cases hpf
  | theoremApp _ _ _ => cases hpf
  | conversion hconv hchild =>
      cases hpf; rwa [conv_eq_of_no_defs hconv] at hchild

theorem lchecks_app_inv {ctx : Context} {hyps : List Preterm}
    {idx : Nat} {args : List Preterm} {prems : List ProofWitness} {concl : Preterm}
    (h : LChecks ctx hyps (.theoremApp idx args prems) concl) :
    ∃ (decl : TheoremDecl) (inst : TheoremInstance),
      leanAlphaTheory.theoremSignature idx = some decl ∧
      TheoremDecl.Instantiates leanAlphaTheory.termSignature ctx decl args inst ∧
      LChecksList ctx hyps prems inst.hypotheses ∧
      inst.conclusion = concl := by
  generalize hpf : ProofWitness.theoremApp idx args prems = pf at h
  cases h with
  | hyp _ => cases hpf
  | conversion _ _ => cases hpf
  | theoremApp hsig hinst hpl => cases hpf; exact ⟨_, _, hsig, hinst, hpl, rfl⟩

theorem inst_hyps_len {cur : Context} {idx n : Nat} {args : List Preterm} {inst : TheoremInstance}
    (hinst : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl idx) args inst)
    (hlen : (axDecl idx).hypotheses.length = n := by decide) :
    inst.hypotheses.length = n :=
  (List.Forall₂.length_eq hinst.hypotheses).symm.trans hlen

theorem occurs_var_iff {v w : Nat} : Preterm.Occurs v (.var w) ↔ v = w :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .var⟩

theorem mem_of_lookup_eq_some {α β : Type _} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {k : α} {v : β} (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
      simp only [List.lookup] at h
      split at h
      · rename_i heq
        cases h
        rw [beq_iff_eq.mp heq]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

theorem theoremSignature_lt_82 {idx : Nat} {decl : TheoremDecl}
    (hsig : leanAlphaTheory.theoremSignature idx = some decl) : idx < 82 := by
  have hall : ∀ p ∈ leanAlphaTheory.theorems, p.1 < 82 := by decide
  exact hall (idx, decl) (mem_of_lookup_eq_some hsig)

theorem lookup_axiom_idx_cases {idx : Nat} {decl : TheoremDecl}
    (hsig : leanAlphaTheory.theoremSignature idx = some decl)
    (hh : headTerm decl.conclusion = some lookupTermIdx) :
    idx = hereAxIdx ∨ idx = thereAxIdx := by
  have hlt : idx < 82 := theoremSignature_lt_82 hsig
  have hcheck : ∀ i : Fin 82,
      (match leanAlphaTheory.theoremSignature i.val with
       | some d => headTerm d.conclusion == some lookupTermIdx
       | none => false) = true →
      i.val = hereAxIdx ∨ i.val = thereAxIdx := by decide
  exact hcheck ⟨idx, hlt⟩ (by rw [hsig]; simpa using hh)

theorem eq_axiom_idx_cases {idx : Nat} {decl : TheoremDecl}
    (hsig : leanAlphaTheory.theoremSignature idx = some decl)
    (hh : headTerm decl.conclusion = some eqTermIdx) :
    idx = varAxIdx ∨ idx = symmAxIdx ∨ idx = transAxIdx ∨ idx = sortEqAxIdx ∨
    idx = constEqAxIdx ∨ idx = appEqAxIdx ∨ idx = lamEqAxIdx ∨ idx = piEqAxIdx ∨
    idx = convAxIdx ∨ idx = betaAxIdx ∨ idx = etaAxIdx ∨ idx = proofIrrelAxIdx ∨
    idx = extraAxIdx ∨ idx = eqAlphaAxIdx := by
  have hlt : idx < 82 := theoremSignature_lt_82 hsig
  have hcheck : ∀ i : Fin 82,
      (match leanAlphaTheory.theoremSignature i.val with
       | some d => headTerm d.conclusion == some eqTermIdx
       | none => false) = true →
      i.val = varAxIdx ∨ i.val = symmAxIdx ∨ i.val = transAxIdx ∨ i.val = sortEqAxIdx ∨
      i.val = constEqAxIdx ∨ i.val = appEqAxIdx ∨ i.val = lamEqAxIdx ∨ i.val = piEqAxIdx ∨
      i.val = convAxIdx ∨ i.val = betaAxIdx ∨ i.val = etaAxIdx ∨ i.val = proofIrrelAxIdx ∨
      i.val = extraAxIdx ∨ i.val = eqAlphaAxIdx := by decide
  exact hcheck ⟨idx, hlt⟩ (by rw [hsig]; simpa using hh)

theorem hasVar_of_occurs {ctx : Context} {x s : Nat} {e : Preterm}
    (hx : ctx[x]? = some (.bound s)) (hoc : Preterm.Occurs x e) : Preterm.HasVar ctx x e := by
  induction e with
  | var i => cases hoc; exact .bound hx
  | term _ => cases hoc
  | app fn arg ih1 ih2 =>
      cases hoc with
      | function hf => exact .function (ih1 hf)
      | argument ha => exact .argument (ih2 ha)

theorem not_occurs_of_not_hasVar {ctx : Context} {x s : Nat} {e : Preterm}
    (hx : ctx[x]? = some (.bound s)) (hnhv : ¬ Preterm.HasVar ctx x e) :
    ¬ Preterm.Occurs x e :=
  fun hoc => hnhv (hasVar_of_occurs hx hoc)

theorem getElem?_zip_eq {α β : Type _} {xs : List α} {ys : List β} {k : Nat} {a : α} {b : β}
    (ha : xs[k]? = some a) (hb : ys[k]? = some b) : (xs.zip ys)[k]? = some (a, b) := by
  induction xs generalizing ys k with
  | nil => cases ha
  | cons x xs ih =>
      cases ys with
      | nil => cases hb
      | cons y ys =>
          cases k with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
              subst ha; subst hb; rfl
          | succ k => exact ih ha hb

theorem mem_entries_of_getElem? {formal : Context} {args : List Preterm} {k : Nat}
    {b : Binder} {a : Preterm} (_hlen : args.length = formal.length)
    (hf : formal[k]? = some b) (ha : args[k]? = some a) :
    ((b, a), k) ∈ Substitution.entries formal args := by
  unfold Substitution.entries
  have hget : (formal.zip args)[k]? = some (b, a) := getElem?_zip_eq hf ha
  have hzi : ((formal.zip args).zipIdx 0)[k]? = some ((b, a), k) := by
    rw [List.getElem?_zipIdx]
    simp [hget]
  exact List.mem_of_getElem? hzi

/-- Extract `¬ Preterm.Occurs x e` from `Substitution.Admissible` in one line. -/
theorem dv_not_occurs {formal ctx : Context} {args : List Preterm}
    (hadm : Substitution.Admissible leanAlphaTheory.termSignature formal ctx args)
    {i j x sb sr : Nat} {deps : Finset Nat} {e : Preterm}
    (hi : formal[i]? = some (.bound sb)) (hai : args[i]? = some (.var x))
    (hx : ctx[x]? = some (.bound sb))
    (hj : formal[j]? = some (.regular sr deps)) (haj : args[j]? = some e)
    (hnd : i ∉ deps) :
    ¬ Preterm.Occurs x e := by
  have hlen := hadm.typed.length_eq
  have heMem := mem_entries_of_getElem? hlen hi hai
  have hoMem := mem_entries_of_getElem? hlen hj haj
  have hndEntry : ¬ Binder.DependsOn (.regular sr deps) j i := by
    simp [Binder.DependsOn, hnd]
  have hnhv := hadm.independent _ heMem sb x rfl _ hoMem hndEntry
  exact not_occurs_of_not_hasVar hx hnhv

/-- Extract `x ≠ y` from `Substitution.Admissible` for two distinct bound positions `i ≠ j`. -/
theorem dv_bound_ne {formal ctx : Context} {args : List Preterm}
    (hadm : Substitution.Admissible leanAlphaTheory.termSignature formal ctx args)
    {i j x y sb1 sb2 : Nat}
    (hne : i ≠ j)
    (hi : formal[i]? = some (.bound sb1)) (hai : args[i]? = some (.var x))
    (hj : formal[j]? = some (.bound sb2)) (haj : args[j]? = some (.var y))
    (hy : ctx[y]? = some (.bound sb2)) :
    x ≠ y := by
  intro hxy; subst hxy
  have hlen := hadm.typed.length_eq
  have heMem := mem_entries_of_getElem? hlen hi hai
  have hoMem := mem_entries_of_getElem? hlen hj haj
  have hndEntry : ¬ Binder.DependsOn (.bound sb2) j i := by
    simp [Binder.DependsOn, hne]
  exact hadm.independent _ heMem sb1 x rfl _ hoMem hndEntry (.bound hy)

theorem occurs_canonAt_scopeApartAux_pushed {H next M : Nat} :
    ∀ {Γ : List VExpr} {x : Nat},
      H + 1 ≤ x → x ≤ H + Γ.length →
      Preterm.Occurs x (canonAt M [] (scopeApartAux H next Γ).1)
  | [], x, h1, h2 => by simp at h2; omega
  | A :: Γ, x, h1, h2 => by
      simp only [List.length_cons] at h2
      change Preterm.Occurs x (canonAt M [] (mkPush (scopeApartAux H next Γ).1
        (.var (H + Γ.length + 1)) (apartTerm (scopeVarSubst H Γ.length) next A).1))
      rw [canonAt_mkPush, canonAt_var]
      simp only [substEnv, mkPush, Preterm.applyArgs]
      by_cases htop : x = H + Γ.length + 1
      · subst htop; exact .function (.argument .var)
      · exact .function (.function (.argument (occurs_canonAt_scopeApartAux_pushed h1 (by omega))))

theorem allVarsIn_bounds {lo hi v : Nat} {e : Preterm}
    (h : AllVarsIn lo hi e) (hv : Preterm.Occurs v e) : lo ≤ v ∧ v < hi := by
  induction e with
  | var i => cases hv; exact h
  | term _ => cases hv
  | app fn arg ih1 ih2 =>
      cases hv with
      | function hf => exact ih1 h.1 hf
      | argument ha => exact ih2 h.2 ha

theorem not_occurs_scopeApart_of_canon {H base M x : Nat} {Γ : List VExpr}
    (hΓ : ArenaNDJSON.CtxClosed Γ)
    (hbound : H + Γ.length + scopeBinderCount Γ ≤ base)
    (hAvoid : ¬ (H + Γ.length + 1 ≤ x ∧ x < base + 1))
    (hnOld : ¬ Preterm.Occurs x (canonAt M [] (scopeApart H Γ))) :
    ¬ Preterm.Occurs x (scopeApart H Γ) := by
  intro hoc
  have hrange := allVarsIn_bounds (scopeApart_allVarsIn (H := H) hΓ) hoc
  have hle : x ≤ H + Γ.length := by omega
  exact hnOld (occurs_canonAt_scopeApartAux_pushed hrange.1 hle)

theorem not_occurs_pushStack_of_canon {H base M x : Nat} {Γ : List VExpr}
    {stack : List (Nat × Preterm)}
    (hΓ : ArenaNDJSON.CtxClosed Γ)
    (hbound : H + Γ.length + scopeBinderCount Γ ≤ base)
    (hAvoid : ¬ (H + Γ.length + 1 ≤ x ∧ x < base + 1))
    (hnOld : ¬ Preterm.Occurs x (pushStack (canonAt M [] (scopeApart H Γ)) stack)) :
    ¬ Preterm.Occurs x (pushStack (scopeApart H Γ) stack) := by
  intro hoc
  rcases occurs_pushStack_iff.mp hoc with hG | hst
  · exact not_occurs_scopeApart_of_canon hΓ hbound hAvoid
      (fun ho => hnOld (occurs_pushStack_iff.mpr (.inl ho))) hG
  · exact hnOld (occurs_pushStack_iff.mpr (.inr hst))

theorem apartTerm_occurs_disj {σ : Nat → Term} {next m : Nat} {e : VExpr}
    (hcl : e.ClosedN m) {v : Nat} (hv : Preterm.Occurs v (apartTerm σ next e).1) :
    (∃ i < m, Preterm.Occurs v (σ i)) ∨ (next ≤ v ∧ v < next + binderCount e) := by
  induction e generalizing σ next m with
  | bvar i => exact .inl ⟨i, hcl, hv⟩
  | sort l =>
      have hr := allVarsIn_bounds (allVarsIn_op (lo := 0) (hi := 0) (by
        intro t ht; simp at ht; subst ht; exact allVarsIn_level 0 0 l)) hv
      omega
  | const c ls =>
      have hr := allVarsIn_bounds (allVarsIn_op (lo := 0) (hi := 0) (by
        intro t ht; simp at ht; rcases ht with rfl | rfl
        · exact allVarsIn_encodeName 0 0 c
        · exact allVarsIn_levels 0 0 ls)) hv
      omega
  | app f a ihf iha =>
      simp only [VExpr.ClosedN] at hcl
      simp only [apartTerm, op, List.foldl_cons, List.foldl_nil, binderCount] at hv ⊢
      cases hv with
      | function h1 =>
          cases h1 with
          | function h2 => cases h2
          | argument hf =>
              rcases ihf hcl.1 hf with hL | hR
              · exact .inl hL
              · exact .inr ⟨hR.1, by omega⟩
      | argument ha =>
          rcases iha hcl.2 ha with hL | hR
          · exact .inl hL
          · exact .inr ⟨hR.1, by omega⟩
  | lam U1 b1 ih1 ih2 | forallE U1 b1 ih1 ih2 =>
      simp only [VExpr.ClosedN] at hcl
      simp only [apartTerm, op, List.foldl_cons, List.foldl_nil, binderCount] at hv ⊢
      cases hv with
      | function h1 =>
          cases h1 with
          | function h2 =>
              cases h2 with
              | function h3 => cases h3
              | argument hx => cases hx; exact .inr ⟨by omega, by omega⟩
          | argument hU1 =>
              rcases ih1 hcl.1 hU1 with hL | hR
              · exact .inl hL
              · exact .inr ⟨by omega, by omega⟩
      | argument hb1 =>
          rcases ih2 (σ := LeanLogic.bind (.var next) σ)
            (next := next + 1) (m := m + 1) hcl.2 hb1 with ⟨i, hi, ho⟩ | hR
          · cases i with
            | zero => cases ho; exact .inr ⟨by omega, by omega⟩
            | succ j => exact .inl ⟨j, by omega, ho⟩
          · exact .inr ⟨by omega, by omega⟩

theorem scopeApartAux_occurs_disj {H next : Nat} :
    ∀ {Γ : List VExpr},
      H + Γ.length + 1 ≤ next → ArenaNDJSON.CtxClosed Γ →
      ∀ {v : Nat}, Preterm.Occurs v (scopeApartAux H next Γ).1 →
        (H + 1 ≤ v ∧ v ≤ H + Γ.length) ∨ (next ≤ v ∧ v < next + scopeBinderCount Γ)
  | [], _, _, _, hv => by
      simp [scopeApartAux, op] at hv; cases hv
  | U :: Γ, hnext, hΓ, v, hv => by
      simp only [ArenaNDJSON.CtxClosed] at hΓ
      simp only [List.length_cons] at hnext ⊢
      simp only [scopeApartAux, op, List.foldl_cons, List.foldl_nil] at hv
      cases hv with
      | function h1 =>
          cases h1 with
          | function h2 =>
              cases h2 with
              | function h3 => cases h3
              | argument hG =>
                  rcases scopeApartAux_occurs_disj (by omega) hΓ.2 hG with ⟨a, b⟩ | ⟨a, b⟩
                  · exact .inl ⟨a, by omega⟩
                  · exact .inr ⟨a, by simp [scopeBinderCount]; omega⟩
          | argument hx => cases hx; exact .inl ⟨by omega, by omega⟩
      | argument hU =>
          rcases apartTerm_occurs_disj hΓ.1 hU with ⟨i, hi, ho⟩ | hR
          · cases ho; exact .inl ⟨by omega, by omega⟩
          · exact .inr ⟨by omega, by simp [scopeBinderCount]; omega⟩

private theorem headTerm_isSome_of_sig {idx : Nat} {decl : TheoremDecl}
    (hsig : leanAlphaTheory.theoremSignature idx = some decl) :
    (headTerm decl.conclusion).isSome = true := by
  have hlt := theoremSignature_lt_82 hsig
  have hne : ∀ i : Fin 82, (match leanAlphaTheory.theoremSignature i.val with
    | some d => (headTerm d.conclusion).isSome | none => false) = true := by decide
  have hs := hne ⟨idx, hlt⟩
  rw [hsig] at hs; exact hs

theorem headTerm_eq_of_subst {ctx : Context} {idx : Nat} {decl : TheoremDecl}
    {args : List Preterm} {inst : TheoremInstance} {tid : Nat}
    (hsig : leanAlphaTheory.theoremSignature idx = some decl)
    (hinst : TheoremDecl.Instantiates leanAlphaTheory.termSignature ctx decl args inst)
    (hconcl : headTerm inst.conclusion = some tid) :
    headTerm decl.conclusion = some tid := by
  cases hh : headTerm decl.conclusion with
  | none =>
      have hs := headTerm_isSome_of_sig hsig
      rw [hh] at hs; cases hs
  | some t0 =>
      have h1 := headTerm_substitutes hinst.conclusion hh
      rw [h1] at hconcl; cases hconcl; rfl

/-- Rebase a `lookup` proof at the base scope `canonAt M [] (scopeApartAux H next Γ).1`
directly onto `(scopeApartAux H next Γ).1`, returning the corresponding uncanonicalized
type `A_new` inside `scopeApartAux` together with `CanonEq A_new A_old`. -/
def rebaseLookupBase {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    (hg : GroundRegular ctx)
    (hhyps : ∀ h ∈ hyps, WorldHypReady ctx h)
    {H next base M : Nat}
    (hctx : ∃ k, ctx = pubCtx (base + k))
    (hM : base + 1 ≤ M) :
    ∀ {Γ : List VExpr},
      H + Γ.length + 1 ≤ next →
      next + scopeBinderCount Γ ≤ base + 1 →
      ArenaNDJSON.CtxClosed Γ →
      ∀ {x : Nat} {A_old : Preterm} (p : ProofWitness),
      LChecks ctx hyps p (mkLookup (canonAt M [] (scopeApartAux H next Γ).1) (.var x) A_old) →
      Σ (A_new : Preterm) (p_new : ProofWitness),
        PLift (LHasType ctx A_new exprSortIdx ∧
          (∀ v, Preterm.Occurs v A_new → Preterm.Occurs v (scopeApartAux H next Γ).1) ∧
          CanonEq A_new A_old ∧
          LChecks ctx hyps p_new (mkLookup (scopeApartAux H next Γ).1 (.var x) A_new))
  | _, _, _, _, _, _, .hyp _, hchk =>
      False.elim (by
        exact worldHyp_head_ne_lookup (hhyps _ (List.mem_of_getElem? (lchecks_hyp_inv hchk))) rfl)
  | Γ, hnext, hbound, hΓ, x, A_old, .conversion _ child, hchk =>
      rebaseLookupBase hwf hg hhyps hctx hM hnext hbound hΓ child (lchecks_conv_inv hchk)
  | [], _, _, _, _, _, .theoremApp idx args _, hchk =>
      False.elim (by
        obtain ⟨decl, inst, hsig, hinst, _, hconclEq⟩ := lchecks_app_inv hchk
        have hhead := headTerm_eq_of_subst hsig hinst (tid := lookupTermIdx) (by rw [hconclEq]; rfl)
        rcases lookup_axiom_idx_cases hsig hhead with rfl | rfl
        · have hax := eq_axDecl hsig; subst hax
          have hlen := inst_args_len hinst (n := 3)
          rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hlen
          have hev := (substitutes_of_eval hinst.conclusion (r := mkLookup (mkPush a1 a0 a2) a0 a2) rfl).symm.trans hconclEq
          simp [mkLookup, mkPush, Preterm.applyArgs, scopeApartAux, op, canonAt] at hev
        · have hax := eq_axDecl hsig; subst hax
          have hlen := inst_args_len hinst (n := 5)
          rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
          have hev := (substitutes_of_eval hinst.conclusion (r := mkLookup (mkPush a2 a1 a4) a0 a3) rfl).symm.trans hconclEq
          simp [mkLookup, mkPush, Preterm.applyArgs, scopeApartAux, op, canonAt] at hev)
  | T :: Γ, hnext, hbound, hΓ, x, A_old, .theoremApp idx args prems, hchk =>
      let T_new := (apartTerm (scopeVarSubst H Γ.length) next T).1
      have hG_new_ty : LHasType ctx (scopeApartAux H next Γ).1 scopeSortIdx := by
        obtain ⟨k, rfl⟩ := hctx
        exact scopeApartAux_hasType_pubCtx (by simp at hnext; omega)
          (by simp [scopeBinderCount] at hbound; omega) hΓ.2
      have hx_top_bound : ctx[H + Γ.length + 1]? = some (.bound exprSortIdx) := by
        obtain ⟨k, rfl⟩ := hctx
        exact pubCtx_bound (by omega) (by simp [List.length_cons] at hnext hbound; omega)
      have hT_new_ty : LHasType ctx T_new exprSortIdx := by
        obtain ⟨k, rfl⟩ := hctx
        simp only [scopeBinderCount, List.length_cons] at hnext hbound
        exact apartTerm_hasType_pubCtx (base := base + k) (by omega) (by omega) hΓ.1
          (fun i hi => .var (pubCtx_bound (by omega) (by omega)))
      have hnTopG : ¬ Preterm.Occurs (H + Γ.length + 1) (scopeApartAux H next Γ).1 := by
        intro hoc
        rcases scopeApartAux_occurs_disj (by simp at hnext; omega) hΓ.2 hoc with ⟨_, hb⟩ | ⟨ha, _⟩ <;>
          (simp [List.length_cons] at hnext; omega)
      have hnTopT : ¬ Preterm.Occurs (H + Γ.length + 1) T_new := by
        intro hoc
        rcases apartTerm_occurs_disj hΓ.1 hoc with ⟨i, hi, ho⟩ | ⟨ha, _⟩
        · have heq := occurs_var_iff.mp ho; omega
        · simp [List.length_cons] at hnext; omega
      if hidx : idx = hereAxIdx then
        have hFacts : x = H + Γ.length + 1 ∧ A_old = canonAt M [] T_new := by
          subst hidx
          obtain ⟨decl, inst, hsig, hinst, _, hconclEq⟩ := lchecks_app_inv hchk
          have hax := eq_axDecl hsig; subst hax
          have hlen := inst_args_len hinst (n := 3)
          rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hlen
          have hev : mkLookup (mkPush a1 a0 a2) a0 a2 =
              mkLookup (canonAt M [] (mkPush (scopeApartAux H next Γ).1 (.var (H + Γ.length + 1)) T_new)) (.var x) A_old :=
            (substitutes_of_eval hinst.conclusion (r := mkLookup (mkPush a1 a0 a2) a0 a2) rfl).symm.trans hconclEq
          rw [canonAt_mkPush, canonAt_var] at hev
          simp only [substEnv, mkLookup, mkPush, Preterm.applyArgs, Preterm.app.injEq] at hev
          exact ⟨Preterm.var.inj (hev.1.2.symm.trans hev.1.1.2.1.2), hev.2.symm.trans hev.1.1.2.2⟩
        have hCan : CanonEq T_new A_old := by
          rw [hFacts.2]
          have hvb : Preterm.VarsBelow M T_new := by
            have hlt : T_new.VarsBelow (base + 1) := by
              have h0 := apartTerm_hasType_pubCtx (base := base)
                (next := next) (σ := scopeVarSubst H Γ.length) (m := Γ.length)
                (by simp [List.length_cons] at hnext; omega)
                (by simp [scopeBinderCount] at hbound; omega) hΓ.1
                (fun i hi => .var (pubCtx_bound (by omega)
                  (by simp [List.length_cons, scopeBinderCount] at hnext hbound; omega)))
              simpa [pubCtx] using h0.varsBelow
            exact varsBelow_mono hM hlt
          exact canonEq_symm (canonEq_canonAt_self_expr hwf hvb hT_new_ty)
        Sigma.mk T_new (Sigma.mk (.theoremApp hereAxIdx [.var x, (scopeApartAux H next Γ).1, T_new] [])
          ⟨hT_new_ty,
            fun v hv => .argument hv,
            hCan,
            by rw [hFacts.1]; exact check_here hg hx_top_bound hG_new_ty hT_new_ty hnTopG hnTopT⟩)
      else
        have hThere : idx = thereAxIdx := by
          obtain ⟨decl, inst, hsig, hinst, _, hconclEq⟩ := lchecks_app_inv hchk
          have hhead := headTerm_eq_of_subst hsig hinst (tid := lookupTermIdx) (by rw [hconclEq]; rfl)
          rcases lookup_axiom_idx_cases hsig hhead with h0 | h1
          · exact absurd h0 hidx
          · exact h1
        match prems, hchk with
        | [p0], hchk =>
            have hChild : x ≠ H + Γ.length + 1 ∧ ctx[x]? = some (.bound exprSortIdx) ∧
                LChecks ctx hyps p0 (mkLookup (canonAt M [] (scopeApartAux H next Γ).1) (.var x) A_old) := by
              subst hThere
              obtain ⟨decl, inst, hsig, hinst, hpl, hconclEq⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              have hlen := inst_args_len hinst (n := 5)
              rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
              have hfa := hinst.admissible.typed
              rcases hfa with _ | ⟨hf0, _ | ⟨hf1, _⟩⟩
              cases hf0 with | @bound x0 _ hx0 =>
              cases hf1 with | @bound y0 _ hy0 =>
              have hneXY : x0 ≠ y0 :=
                dv_bound_ne hinst.admissible (i := 0) (j := 1) (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hy0
              have hevH := substituteList_of_eval hinst.hypotheses (rs := [mkLookup a2 (.var x0) a3]) rfl
              rw [hevH] at hpl
              have hevC : mkLookup (mkPush a2 (.var y0) a4) (.var x0) a3 =
                  mkLookup (canonAt M [] (mkPush (scopeApartAux H next Γ).1 (.var (H + Γ.length + 1)) T_new)) (.var x) A_old :=
                (substitutes_of_eval hinst.conclusion (r := mkLookup (mkPush a2 (.var y0) a4) (.var x0) a3) rfl).symm.trans hconclEq
              rw [canonAt_mkPush, canonAt_var] at hevC
              simp only [substEnv, mkLookup, mkPush, Preterm.applyArgs, Preterm.app.injEq,
                Preterm.var.injEq] at hevC
              obtain ⟨⟨⟨_, ⟨⟨_, hGeq⟩, hyEq⟩, _⟩, hxEq⟩, hAeq⟩ := hevC
              subst hxEq; subst hyEq; subst hGeq; subst hAeq
              cases hpl with | cons hp0 _ => exact ⟨hneXY, hx0, hp0⟩
            let sub := rebaseLookupBase hwf hg hhyps hctx hM
              (by simp at hnext; omega) (by simp [scopeBinderCount] at hbound; omega) hΓ.2 p0 hChild.2.2
            have hnTopA : ¬ Preterm.Occurs (H + Γ.length + 1) sub.1 :=
              fun hoc => hnTopG (sub.2.2.down.2.1 _ hoc)
            Sigma.mk sub.1 (Sigma.mk (.theoremApp thereAxIdx
                [.var x, .var (H + Γ.length + 1), (scopeApartAux H next Γ).1, sub.1, T_new] [sub.2.1])
              ⟨sub.2.2.down.1,
                fun v hv => .function (.function (.argument (sub.2.2.down.2.1 v hv))),
                sub.2.2.down.2.2.1,
                check_there hg hChild.2.1 hx_top_bound hChild.1 hG_new_ty sub.2.2.down.1 hT_new_ty
                  hnTopG hnTopA hnTopT sub.2.2.down.2.2.2⟩)
        | [], hchk =>
            False.elim (by
              subst hThere
              obtain ⟨decl, inst, hsig, hinst, hpl, _⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              have h1 := inst_hyps_len hinst (n := 1)
              have h2 := hpl.length_eq
              rw [h1] at h2; simp at h2)
        | _ :: _ :: _, hchk =>
            False.elim (by
              subst hThere
              obtain ⟨decl, inst, hsig, hinst, hpl, _⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              have h1 := inst_hyps_len hinst (n := 1)
              have h2 := hpl.length_eq
              rw [h1] at h2; simp at h2)

/-- Rebase a `lookup` proof over `pushStack (canonAt M [] (scopeApart H Γ)) stack`:
either resolves inside `stack` (returning `.inl` with exact type `A`), or walks down to
`scopeApart H Γ` (returning `.inr` with `A_new` inside `scopeApart H Γ` and `CanonEq A_new A`). -/
def rebaseLookupStack {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    (hg : GroundRegular ctx)
    (hhyps : ∀ h ∈ hyps, WorldHypReady ctx h)
    {H base M : Nat} {Γ : List VExpr}
    (hctx : ∃ k, ctx = pubCtx (base + k))
    (hM : base + 1 ≤ M)
    (hbound : H + Γ.length + scopeBinderCount Γ ≤ base)
    (hΓ : ArenaNDJSON.CtxClosed Γ) :
    ∀ {stack : List (Nat × Preterm)},
      (∀ p ∈ stack, ctx[p.1]? = some (.bound exprSortIdx) ∧
        LHasType ctx p.2 exprSortIdx ∧ ¬ (H + Γ.length + 1 ≤ p.1 ∧ p.1 < base + 1)) →
      ∀ {x : Nat} {A : Preterm} (p : ProofWitness),
      LChecks ctx hyps p (mkLookup (pushStack (canonAt M [] (scopeApart H Γ)) stack) (.var x) A) →
      (Σ p_new : ProofWitness,
        PLift (LChecks ctx hyps p_new (mkLookup (pushStack (scopeApart H Γ) stack) (.var x) A))) ⊕
      (Σ (A_new : Preterm) (p_new : ProofWitness),
        PLift (LHasType ctx A_new exprSortIdx ∧
          (∀ v, Preterm.Occurs v A_new → Preterm.Occurs v (scopeApart H Γ)) ∧
          CanonEq A_new A ∧
          LChecks ctx hyps p_new (mkLookup (pushStack (scopeApart H Γ) stack) (.var x) A_new)))
  | [], _, _, _, p, hchk =>
      let res := rebaseLookupBase hwf hg hhyps hctx hM le_rfl (by omega) hΓ p hchk
      .inr ⟨res.1, res.2.1, res.2.2⟩
  | (y, B) :: rest, hstack, x, A, .hyp _, hchk =>
      False.elim (by
        exact worldHyp_head_ne_lookup (hhyps _ (List.mem_of_getElem? (lchecks_hyp_inv hchk))) rfl)
  | (y, B) :: rest, hstack, x, A, .conversion _ child, hchk =>
      rebaseLookupStack hwf hg hhyps hctx hM hbound hΓ hstack child (lchecks_conv_inv hchk)
  | (y, B) :: rest, hstack, x, A, .theoremApp idx args prems, hchk =>
      have hTop := hstack (y, B) List.mem_cons_self
      have hRest : ∀ p ∈ rest, ctx[p.1]? = some (.bound exprSortIdx) ∧
          LHasType ctx p.2 exprSortIdx ∧ ¬ (H + Γ.length + 1 ≤ p.1 ∧ p.1 < base + 1) :=
        fun p hp => hstack p (List.mem_cons_of_mem _ hp)
      have hGnew_base : LHasType ctx (scopeApart H Γ) scopeSortIdx := by
        obtain ⟨k, rfl⟩ := hctx
        exact scopeApart_hasType_pubCtx (by omega) hΓ
      have hGnew_rest : LHasType ctx (pushStack (scopeApart H Γ) rest) scopeSortIdx :=
        pushStack_hasType hGnew_base (fun p hp => ⟨(hRest p hp).1, (hRest p hp).2.1⟩)
      if hidx : idx = hereAxIdx then
        have hFacts : x = y ∧ A = B ∧
            ¬ Preterm.Occurs y (pushStack (canonAt M [] (scopeApart H Γ)) rest) ∧
            ¬ Preterm.Occurs y B := by
          subst hidx
          obtain ⟨decl, inst, hsig, hinst, _, hconclEq⟩ := lchecks_app_inv hchk
          have hax := eq_axDecl hsig; subst hax
          have hlen := inst_args_len hinst (n := 3)
          rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hlen
          have hfa := hinst.admissible.typed
          rcases hfa with _ | ⟨hf0, _⟩
          cases hf0 with | @bound x0 _ hx0 =>
          have hev : mkLookup (mkPush a1 (.var x0) a2) (.var x0) a2 =
              mkLookup (mkPush (pushStack (canonAt M [] (scopeApart H Γ)) rest) (.var y) B) (.var x) A :=
            (substitutes_of_eval hinst.conclusion (r := mkLookup (mkPush a1 (.var x0) a2) (.var x0) a2) rfl).symm.trans hconclEq
          simp only [mkLookup, mkPush, Preterm.applyArgs, Preterm.app.injEq, Preterm.var.injEq] at hev
          obtain ⟨⟨⟨_, ⟨⟨_, hGeq⟩, hyEq⟩, hBeq⟩, hxEq⟩, hAeq⟩ := hev
          subst hxEq; subst hyEq; subst hGeq; subst hBeq; subst hAeq
          refine ⟨rfl, rfl, ?_, ?_⟩
          · exact dv_not_occurs hinst.admissible (i := 0) (j := 1) (by rfl) (by rfl) hx0
              (by rfl) (by rfl) (by decide)
          · exact dv_not_occurs hinst.admissible (i := 0) (j := 2) (by rfl) (by rfl) hx0
              (by rfl) (by rfl) (by decide)
        have hnGnew : ¬ Preterm.Occurs y (pushStack (scopeApart H Γ) rest) :=
          not_occurs_pushStack_of_canon hΓ hbound hTop.2.2 hFacts.2.2.1
        .inl ⟨.theoremApp hereAxIdx [.var x, pushStack (scopeApart H Γ) rest, A] [],
          ⟨by rw [hFacts.1, hFacts.2.1]; exact check_here hg hTop.1 hGnew_rest hTop.2.1 hnGnew hFacts.2.2.2⟩⟩
      else
        have hThere : idx = thereAxIdx := by
          obtain ⟨decl, inst, hsig, hinst, _, hconclEq⟩ := lchecks_app_inv hchk
          have hhead := headTerm_eq_of_subst hsig hinst (tid := lookupTermIdx) (by rw [hconclEq]; rfl)
          rcases lookup_axiom_idx_cases hsig hhead with h0 | h1
          · exact absurd h0 hidx
          · exact h1
        match prems, hchk with
        | [p0], hchk =>
            have hChild : x ≠ y ∧ ctx[x]? = some (.bound exprSortIdx) ∧ LHasType ctx A exprSortIdx ∧
                ¬ Preterm.Occurs y (pushStack (canonAt M [] (scopeApart H Γ)) rest) ∧
                ¬ Preterm.Occurs y A ∧ ¬ Preterm.Occurs y B ∧
                LChecks ctx hyps p0 (mkLookup (pushStack (canonAt M [] (scopeApart H Γ)) rest) (.var x) A) := by
              subst hThere
              obtain ⟨decl, inst, hsig, hinst, hpl, hconclEq⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              have hlen := inst_args_len hinst (n := 5)
              rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
              have hfa := hinst.admissible.typed
              rcases hfa with _ | ⟨hf0, _ | ⟨hf1, _ | ⟨_, _ | ⟨hf3, _⟩⟩⟩⟩
              cases hf0 with | @bound x0 _ hx0 =>
              cases hf1 with | @bound y0 _ hy0 =>
              have hA0 := fitsBinder_regular_hasType hf3
              have hneXY : x0 ≠ y0 :=
                dv_bound_ne hinst.admissible (i := 0) (j := 1) (by decide) (by rfl) (by rfl) (by rfl) (by rfl) hy0
              have hnG := dv_not_occurs hinst.admissible (i := 1) (j := 2) (by rfl) (by rfl) hy0
                (by rfl) (by rfl) (by decide)
              have hnA := dv_not_occurs hinst.admissible (i := 1) (j := 3) (by rfl) (by rfl) hy0
                (by rfl) (by rfl) (by decide)
              have hnB := dv_not_occurs hinst.admissible (i := 1) (j := 4) (by rfl) (by rfl) hy0
                (by rfl) (by rfl) (by decide)
              have hevH := substituteList_of_eval hinst.hypotheses (rs := [mkLookup a2 (.var x0) a3]) rfl
              rw [hevH] at hpl
              have hevC : mkLookup (mkPush a2 (.var y0) a4) (.var x0) a3 =
                  mkLookup (mkPush (pushStack (canonAt M [] (scopeApart H Γ)) rest) (.var y) B) (.var x) A :=
                (substitutes_of_eval hinst.conclusion (r := mkLookup (mkPush a2 (.var y0) a4) (.var x0) a3) rfl).symm.trans hconclEq
              simp only [mkLookup, mkPush, Preterm.applyArgs, Preterm.app.injEq, Preterm.var.injEq] at hevC
              obtain ⟨⟨⟨_, ⟨⟨_, hGeq⟩, hyEq⟩, hBeq⟩, hxEq⟩, hAeq⟩ := hevC
              subst hxEq; subst hyEq; subst hGeq; subst hBeq; subst hAeq
              cases hpl with | cons hp0 _ => exact ⟨hneXY, hx0, hA0, hnG, hnA, hnB, hp0⟩
            have hnGnew : ¬ Preterm.Occurs y (pushStack (scopeApart H Γ) rest) :=
              not_occurs_pushStack_of_canon hΓ hbound hTop.2.2 hChild.2.2.2.1
            match rebaseLookupStack hwf hg hhyps hctx hM hbound hΓ hRest p0 hChild.2.2.2.2.2.2 with
            | .inl ⟨p_rest, ⟨hp_rest⟩⟩ =>
                .inl ⟨.theoremApp thereAxIdx [.var x, .var y, pushStack (scopeApart H Γ) rest, A, B] [p_rest],
                  ⟨check_there hg hChild.2.1 hTop.1 hChild.1 hGnew_rest hChild.2.2.1 hTop.2.1
                    hnGnew hChild.2.2.2.2.1 hChild.2.2.2.2.2.1 hp_rest⟩⟩
            | .inr ⟨A_new, p_rest, ⟨hA_new, hSub, hCan, hp_rest⟩⟩ =>
                have hnAnew : ¬ Preterm.Occurs y A_new := fun hoc =>
                  not_occurs_scopeApart_of_canon hΓ hbound hTop.2.2
                    (fun hG0 => hChild.2.2.2.1 (occurs_pushStack_iff.mpr (.inl hG0))) (hSub _ hoc)
                .inr ⟨A_new, .theoremApp thereAxIdx [.var x, .var y, pushStack (scopeApart H Γ) rest, A_new, B] [p_rest],
                  ⟨hA_new, hSub, hCan,
                    check_there hg hChild.2.1 hTop.1 hChild.1 hGnew_rest hA_new hTop.2.1
                      hnGnew hnAnew hChild.2.2.2.2.2.1 hp_rest⟩⟩
        | [], hchk =>
            False.elim (by
              subst hThere
              obtain ⟨decl, inst, hsig, hinst, hpl, _⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              have h1 := inst_hyps_len hinst (n := 1)
              have h2 := hpl.length_eq
              rw [h1] at h2; simp at h2)
        | _ :: _ :: _, hchk =>
            False.elim (by
              subst hThere
              obtain ⟨decl, inst, hsig, hinst, hpl, _⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              have h1 := inst_hyps_len hinst (n := 1)
              have h2 := hpl.length_eq
              rw [h1] at h2; simp at h2)

/-- **Checks-preserving base-scope rebase (`rebaseEq`)**:
transforms any checked `ProofWitness` avoiding `[H + Γ.length + 1, base + 1)` whose conclusion is
`mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) a b A` into a `CheckedW` for
`mkEq E n (pushStack (scopeApart H Γ) stack) a b A`. -/
def rebaseEq {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    (hg : GroundRegular ctx)
    (hhyps : ∀ h ∈ hyps, WorldHypReady ctx h)
    {H base M : Nat} {Γ : List VExpr}
    (hctx : ∃ k, ctx = pubCtx (base + k))
    (hM : base + 1 ≤ M)
    (hbound : H + Γ.length + scopeBinderCount Γ ≤ base)
    (hΓ : ArenaNDJSON.CtxClosed Γ) :
    ∀ {stack : List (Nat × Preterm)},
      (∀ p ∈ stack, ctx[p.1]? = some (.bound exprSortIdx) ∧
        LHasType ctx p.2 exprSortIdx ∧ ¬ (H + Γ.length + 1 ≤ p.1 ∧ p.1 < base + 1)) →
      ∀ {E n a b A : Preterm} (pf : ProofWitness),
      ProofAvoids (H + Γ.length + 1) (base + 1) pf →
      LChecks ctx hyps pf (mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) a b A) →
      CheckedW ctx hyps (mkEq E n (pushStack (scopeApart H Γ) stack) a b A)
  | _, _, _, _, _, _, _, .hyp _, _, hchk =>
      False.elim (by
        exact worldHyp_head_ne_eq (hhyps _ (List.mem_of_getElem? (lchecks_hyp_inv hchk))) rfl)
  | stack, hstack, E, n, a, b, A, .conversion _ child, hAvoid, hchk =>
      rebaseEq hwf hg hhyps hctx hM hbound hΓ hstack child hAvoid.of_conv (lchecks_conv_inv hchk)
  | stack, hstack, E, n, a, b, A, .theoremApp idx args prems, hAvoid, hchk =>
      have hGnew_base : LHasType ctx (scopeApart H Γ) scopeSortIdx := by
        obtain ⟨k, rfl⟩ := hctx; exact scopeApart_hasType_pubCtx (by omega) hΓ
      have hGnew : LHasType ctx (pushStack (scopeApart H Γ) stack) scopeSortIdx :=
        pushStack_hasType hGnew_base (fun p hp => ⟨(hstack p hp).1, (hstack p hp).2.1⟩)
      if h61 : idx = varAxIdx then
        match args, prems, hAvoid, hchk,
    (by obtain ⟨_, _, hsig, hinst, _, _⟩ := lchecks_app_inv hchk;
        exact inst_args_len ((eq_axDecl (h61 ▸ hsig)) ▸ hinst) (n := 5) : args.length = 5),
    (by obtain ⟨_, _, hsig, hinst, hpl, _⟩ := lchecks_app_inv hchk;
        exact hpl.length_eq.trans (inst_hyps_len ((eq_axDecl (h61 ▸ hsig)) ▸ hinst) (n := 1)) : prems.length = 1) with
        | [.var x, E0, n0, G0, A0], [p0], hAvoid, hchk, _, _ =>
            have hData : E0 = E ∧ n0 = n ∧ G0 = pushStack (canonAt M [] (scopeApart H Γ)) stack ∧
                a = .var x ∧ b = .var x ∧ A0 = A ∧
                ctx[x]? = some (.bound exprSortIdx) ∧ LHasType ctx E worldSortIdx ∧
                LHasType ctx n numSortIdx ∧ LHasType ctx A exprSortIdx ∧
                LChecks ctx hyps p0 (mkLookup (pushStack (canonAt M [] (scopeApart H Γ)) stack) (.var x) A) := by
              subst h61
              obtain ⟨decl, inst, hsig, hinst, hpl, hconclEq⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              have hfa := hinst.admissible.typed
              rcases hfa with _ | ⟨hf0, _ | ⟨hf1, _ | ⟨hf2, _ | ⟨_, _ | ⟨hf4, _⟩⟩⟩⟩⟩
              cases hf0 with | @bound _ _ hx0 =>
              have hE0 := fitsBinder_regular_hasType hf1
              have hn0 := fitsBinder_regular_hasType hf2
              have hA0 := fitsBinder_regular_hasType hf4
              have hevH := substituteList_of_eval hinst.hypotheses (rs := [mkLookup G0 (.var x) A0]) rfl
              rw [hevH] at hpl
              have hevC : mkEq E0 n0 G0 (.var x) (.var x) A0 =
                  mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) a b A :=
                (substitutes_of_eval hinst.conclusion (r := mkEq E0 n0 G0 (.var x) (.var x) A0) rfl).symm.trans hconclEq
              simp only [mkEq, Preterm.applyArgs, Preterm.app.injEq] at hevC
              obtain ⟨⟨⟨⟨⟨⟨_, hEeq⟩, hneq⟩, hGeq⟩, haeq⟩, hbeq⟩, hAeq⟩ := hevC
              subst hEeq; subst hneq; subst hGeq; subst hAeq
              cases hpl with | cons hp0 _ =>
              exact ⟨rfl, rfl, rfl, haeq.symm, hbeq.symm, rfl, hx0, hE0, hn0, hA0, hp0⟩
            match rebaseLookupStack hwf hg hhyps hctx hM hbound hΓ hstack p0 hData.2.2.2.2.2.2.2.2.2.2 with
            | .inl ⟨p_new, ⟨hp_new⟩⟩ =>
                Sigma.mk 0 (Sigma.mk (.theoremApp varAxIdx [.var x, E, n, pushStack (scopeApart H Γ) stack, A] [p_new])
                  ⟨by
                    rw [hData.2.2.2.1, hData.2.2.2.2.1]
                    simpa [extCtx_zero] using check_var hwf hg hData.2.2.2.2.2.2.1 hData.2.2.2.2.2.2.2.1
                      hData.2.2.2.2.2.2.2.2.1 hGnew hData.2.2.2.2.2.2.2.2.2.1 hp_new⟩)
            | .inr ⟨A_new, p_new, ⟨hA_new, _, hCan, hp_new⟩⟩ =>
                let pfVar := ProofWitness.theoremApp varAxIdx [.var x, E, n, pushStack (scopeApart H Γ) stack, A_new] [p_new]
                have hVar : LChecks ctx hyps pfVar (mkEq E n (pushStack (scopeApart H Γ) stack) (.var x) (.var x) A_new) :=
                  check_var hwf hg hData.2.2.2.2.2.2.1 hData.2.2.2.2.2.2.2.1
                    hData.2.2.2.2.2.2.2.2.1 hGnew hA_new hp_new
                let wAlpha := synthAlphaOfCanonEq (hyps := hyps) hwf hg hA_new hData.2.2.2.2.2.2.2.2.2.1 hCan
                have hxTy : LHasType ctx (.var x) exprSortIdx := .var hData.2.2.2.2.2.2.1
                Sigma.mk wAlpha.1 (Sigma.mk
                  (smartEqAlpha E n (pushStack (scopeApart H Γ) stack) (.var x) (.var x) (.var x) (.var x) A_new A
                    pfVar (.theoremApp alphaReflAxIdx [.var x] []) (.theoremApp alphaReflAxIdx [.var x] []) wAlpha.2.1)
                  ⟨by
                    rw [hData.2.2.2.1, hData.2.2.2.2.1]
                    exact check_smartEqAlpha (hData.2.2.2.2.2.2.2.1.weakenContext _)
                      (hData.2.2.2.2.2.2.2.2.1.weakenContext _) (hGnew.weakenContext _)
                      (hxTy.weakenContext _) (hxTy.weakenContext _) (hxTy.weakenContext _) (hxTy.weakenContext _)
                      (hA_new.weakenContext _) (hData.2.2.2.2.2.2.2.2.2.1.weakenContext _)
                      (hVar.weakenContext _)
                      (check_alphaRefl (hxTy.weakenContext _))
                      (check_alphaRefl (hxTy.weakenContext _))
                      wAlpha.2.2.down⟩)
        | .term _ :: _, _, _, hchk, _, _ =>
            False.elim (by
              subst h61
              obtain ⟨decl, inst, hsig, hinst, _, _⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _⟩
              cases hf0)
        | .app _ _ :: _, _, _, hchk, _, _ =>
            False.elim (by
              subst h61
              obtain ⟨decl, inst, hsig, hinst, _, _⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _⟩
              cases hf0)
      else if h62 : idx = symmAxIdx then
        match args, prems, hAvoid, hchk,
    (by obtain ⟨_, _, hsig, hinst, _, _⟩ := lchecks_app_inv hchk;
        exact inst_args_len ((eq_axDecl (h62 ▸ hsig)) ▸ hinst) (n := 6) : args.length = 6),
    (by obtain ⟨_, _, hsig, hinst, hpl, _⟩ := lchecks_app_inv hchk;
        exact hpl.length_eq.trans (inst_hyps_len ((eq_axDecl (h62 ▸ hsig)) ▸ hinst) (n := 1)) : prems.length = 1) with
        | [E0, n0, G0, a0, b0, A0], [p0], hAvoid, hchk, _, _ =>
            have hD : E0 = E ∧ n0 = n ∧ G0 = pushStack (canonAt M [] (scopeApart H Γ)) stack ∧
                b0 = a ∧ a0 = b ∧ A0 = A ∧
                LHasType ctx E worldSortIdx ∧ LHasType ctx n numSortIdx ∧
                LHasType ctx b exprSortIdx ∧ LHasType ctx a exprSortIdx ∧ LHasType ctx A exprSortIdx ∧
                LChecks ctx hyps p0 (mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) b a A) := by
              subst h62
              obtain ⟨decl, inst, hsig, hinst, hpl, hconclEq⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _ | ⟨hf1, _ | ⟨_, _ | ⟨hf3, _ | ⟨hf4, _ | ⟨hf5, _⟩⟩⟩⟩⟩⟩
              have hevH := substituteList_of_eval hinst.hypotheses (rs := [mkEq E0 n0 G0 a0 b0 A0]) rfl
              rw [hevH] at hpl
              have hevC : mkEq E0 n0 G0 b0 a0 A0 =
                  mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) a b A :=
                (substitutes_of_eval hinst.conclusion (r := mkEq E0 n0 G0 b0 a0 A0) rfl).symm.trans hconclEq
              simp only [mkEq, Preterm.applyArgs, Preterm.app.injEq] at hevC
              obtain ⟨⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hevC
              cases hpl with | cons hp0 _ =>
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fitsBinder_regular_hasType hf0,
                fitsBinder_regular_hasType hf1, fitsBinder_regular_hasType hf3,
                fitsBinder_regular_hasType hf4, fitsBinder_regular_hasType hf5, hp0⟩
            let w0 := rebaseEq hwf hg hhyps hctx hM hbound hΓ hstack p0
              (hAvoid.child (p := p0) List.mem_cons_self) hD.2.2.2.2.2.2.2.2.2.2.2
            Sigma.mk w0.1 (Sigma.mk (.theoremApp symmAxIdx [E, n, pushStack (scopeApart H Γ) stack, b, a, A] [w0.2.1])
              ⟨check_symm (hD.2.2.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.2.2.1.weakenContext _)
                (hGnew.weakenContext _) (hD.2.2.2.2.2.2.2.2.1.weakenContext _)
                (hD.2.2.2.2.2.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.2.2.2.2.2.1.weakenContext _) w0.2.2.down⟩)
      else if h63 : idx = transAxIdx then
        match args, prems, hAvoid, hchk,
    (by obtain ⟨_, _, hsig, hinst, _, _⟩ := lchecks_app_inv hchk;
        exact inst_args_len ((eq_axDecl (h63 ▸ hsig)) ▸ hinst) (n := 7) : args.length = 7),
    (by obtain ⟨_, _, hsig, hinst, hpl, _⟩ := lchecks_app_inv hchk;
        exact hpl.length_eq.trans (inst_hyps_len ((eq_axDecl (h63 ▸ hsig)) ▸ hinst) (n := 2)) : prems.length = 2) with
        | [E0, n0, G0, a0, b0, c0, A0], [p0, p1], hAvoid, hchk, _, _ =>
            have hD : E0 = E ∧ n0 = n ∧ G0 = pushStack (canonAt M [] (scopeApart H Γ)) stack ∧
                a0 = a ∧ c0 = b ∧ A0 = A ∧
                LHasType ctx E worldSortIdx ∧ LHasType ctx n numSortIdx ∧
                LHasType ctx a exprSortIdx ∧ LHasType ctx b0 exprSortIdx ∧
                LHasType ctx b exprSortIdx ∧ LHasType ctx A exprSortIdx ∧
                LChecks ctx hyps p0 (mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) a b0 A) ∧
                LChecks ctx hyps p1 (mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) b0 b A) := by
              subst h63
              obtain ⟨decl, inst, hsig, hinst, hpl, hconclEq⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _ | ⟨hf1, _ | ⟨_, _ | ⟨hf3, _ | ⟨hf4, _ | ⟨hf5, _ | ⟨hf6, _⟩⟩⟩⟩⟩⟩⟩
              have hevH := substituteList_of_eval hinst.hypotheses (rs := [mkEq E0 n0 G0 a0 b0 A0, mkEq E0 n0 G0 b0 c0 A0]) rfl
              rw [hevH] at hpl
              have hevC : mkEq E0 n0 G0 a0 c0 A0 =
                  mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) a b A :=
                (substitutes_of_eval hinst.conclusion (r := mkEq E0 n0 G0 a0 c0 A0) rfl).symm.trans hconclEq
              simp only [mkEq, Preterm.applyArgs, Preterm.app.injEq] at hevC
              obtain ⟨⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hevC
              cases hpl with | cons hp0 hpl1 => cases hpl1 with | cons hp1 _ =>
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fitsBinder_regular_hasType hf0,
                fitsBinder_regular_hasType hf1, fitsBinder_regular_hasType hf3,
                fitsBinder_regular_hasType hf4, fitsBinder_regular_hasType hf5,
                fitsBinder_regular_hasType hf6, hp0, hp1⟩
            let w0 := rebaseEq hwf hg hhyps hctx hM hbound hΓ hstack p0
              (hAvoid.child (p := p0) List.mem_cons_self) hD.2.2.2.2.2.2.2.2.2.2.2.2.1
            let w1 := rebaseEq hwf hg hhyps hctx hM hbound hΓ hstack p1
              (hAvoid.child (p := p1) (List.mem_cons_of_mem _ List.mem_cons_self)) hD.2.2.2.2.2.2.2.2.2.2.2.2.2
            let km := max w0.1 w1.1
            Sigma.mk km (Sigma.mk (.theoremApp transAxIdx [E, n, pushStack (scopeApart H Γ) stack, a, b0, b, A] [w0.2.1, w1.2.1])
              ⟨check_trans (hD.2.2.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.2.2.1.weakenContext _)
                (hGnew.weakenContext _) (hD.2.2.2.2.2.2.2.2.1.weakenContext _)
                (hD.2.2.2.2.2.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.2.2.2.2.2.1.weakenContext _)
                (hD.2.2.2.2.2.2.2.2.2.2.2.1.weakenContext _)
                (extCtx_lchecks_mono (Nat.le_max_left _ _) w0.2.2.down)
                (extCtx_lchecks_mono (Nat.le_max_right _ _) w1.2.2.down)⟩)
      else if h64 : idx = sortEqAxIdx then
        match args, prems, hAvoid, hchk,
    (by obtain ⟨_, _, hsig, hinst, _, _⟩ := lchecks_app_inv hchk;
        exact inst_args_len ((eq_axDecl (h64 ▸ hsig)) ▸ hinst) (n := 5) : args.length = 5),
    (by obtain ⟨_, _, hsig, hinst, hpl, _⟩ := lchecks_app_inv hchk;
        exact hpl.length_eq.trans (inst_hyps_len ((eq_axDecl (h64 ▸ hsig)) ▸ hinst) (n := 1)) : prems.length = 1) with
        | [E0, n0, G0, u0, v0], [p0], hAvoid, hchk, _, _ =>
            have hD : E0 = E ∧ n0 = n ∧ a = mkUniv u0 ∧ b = mkUniv v0 ∧ A = mkUniv (mkSucc u0) ∧
                LHasType ctx E worldSortIdx ∧ LHasType ctx n numSortIdx ∧
                LHasType ctx u0 levelSortIdx ∧ LHasType ctx v0 levelSortIdx ∧
                LChecks ctx hyps p0 (mkEquiv n u0 v0) := by
              subst h64
              obtain ⟨decl, inst, hsig, hinst, hpl, hconclEq⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _ | ⟨hf1, _ | ⟨_, _ | ⟨hf3, _ | ⟨hf4, _⟩⟩⟩⟩⟩
              have hevH := substituteList_of_eval hinst.hypotheses (rs := [mkEquiv n0 u0 v0]) rfl
              rw [hevH] at hpl
              have hevC : mkEq E0 n0 G0 (mkUniv u0) (mkUniv v0) (mkUniv (mkSucc u0)) =
                  mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) a b A :=
                (substitutes_of_eval hinst.conclusion (r := mkEq E0 n0 G0 (mkUniv u0) (mkUniv v0) (mkUniv (mkSucc u0))) rfl).symm.trans hconclEq
              simp only [mkEq, Preterm.applyArgs, Preterm.app.injEq] at hevC
              obtain ⟨⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, _⟩, hae⟩, hbe⟩, hAe⟩ := hevC
              cases hpl with | cons hp0 _ =>
              exact ⟨rfl, rfl, hae.symm, hbe.symm, hAe.symm,
                fitsBinder_regular_hasType hf0, fitsBinder_regular_hasType hf1,
                fitsBinder_regular_hasType hf3, fitsBinder_regular_hasType hf4, hp0⟩
            Sigma.mk 0 (Sigma.mk (.theoremApp sortEqAxIdx [E, n, pushStack (scopeApart H Γ) stack, u0, v0] [p0])
              ⟨by
                rw [hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1]
                simpa [extCtx_zero] using check_sortEq hD.2.2.2.2.2.1 hD.2.2.2.2.2.2.1 hGnew
                  hD.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.2⟩)
      else if h65 : idx = constEqAxIdx then
        match args, prems, hAvoid, hchk,
    (by obtain ⟨_, _, hsig, hinst, _, _⟩ := lchecks_app_inv hchk;
        exact inst_args_len ((eq_axDecl (h65 ▸ hsig)) ▸ hinst) (n := 9) : args.length = 9),
    (by obtain ⟨_, _, hsig, hinst, hpl, _⟩ := lchecks_app_inv hchk;
        exact hpl.length_eq.trans (inst_hyps_len ((eq_axDecl (h65 ▸ hsig)) ▸ hinst) (n := 3)) : prems.length = 3) with
        | [E0, n0, G0, c0, k0, A0, T0, ls1, ls2], [p0, p1, p2], hAvoid, hchk, _, _ =>
            have hD : a = mkConst c0 ls1 ∧ b = mkConst c0 ls2 ∧ A = T0 ∧
                LHasType ctx E worldSortIdx ∧ LHasType ctx n numSortIdx ∧
                LHasType ctx c0 nameSortIdx ∧ LHasType ctx k0 numSortIdx ∧
                LHasType ctx A0 exprSortIdx ∧ LHasType ctx T0 exprSortIdx ∧
                LHasType ctx ls1 levelsSortIdx ∧ LHasType ctx ls2 levelsSortIdx ∧
                LChecks ctx hyps p0 (mkHas E c0 k0 A0) ∧
                LChecks ctx hyps p1 (mkSameLevels n k0 ls1 ls2) ∧
                LChecks ctx hyps p2 (mkInstExpr ls1 A0 T0) := by
              subst h65
              obtain ⟨decl, inst, hsig, hinst, hpl, hconclEq⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _ | ⟨hf1, _ | ⟨_, _ | ⟨hf3, _ | ⟨hf4, _ | ⟨hf5, _ | ⟨hf6, _ | ⟨hf7, _ | ⟨hf8, _⟩⟩⟩⟩⟩⟩⟩⟩⟩
              have hevH := substituteList_of_eval hinst.hypotheses (rs := [mkHas E0 c0 k0 A0, mkSameLevels n0 k0 ls1 ls2, mkInstExpr ls1 A0 T0]) rfl
              rw [hevH] at hpl
              have hevC : mkEq E0 n0 G0 (mkConst c0 ls1) (mkConst c0 ls2) T0 =
                  mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) a b A :=
                (substitutes_of_eval hinst.conclusion (r := mkEq E0 n0 G0 (mkConst c0 ls1) (mkConst c0 ls2) T0) rfl).symm.trans hconclEq
              simp only [mkEq, Preterm.applyArgs, Preterm.app.injEq] at hevC
              obtain ⟨⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, _⟩, hae⟩, hbe⟩, hAe⟩ := hevC
              cases hpl with | cons hp0 hpl1 => cases hpl1 with | cons hp1 hpl2 => cases hpl2 with | cons hp2 _ =>
              exact ⟨hae.symm, hbe.symm, hAe.symm, fitsBinder_regular_hasType hf0,
                fitsBinder_regular_hasType hf1, fitsBinder_regular_hasType hf3,
                fitsBinder_regular_hasType hf4, fitsBinder_regular_hasType hf5,
                fitsBinder_regular_hasType hf6, fitsBinder_regular_hasType hf7,
                fitsBinder_regular_hasType hf8, hp0, hp1, hp2⟩
            Sigma.mk 0 (Sigma.mk (.theoremApp constEqAxIdx [E, n, pushStack (scopeApart H Γ) stack, c0, k0, A0, T0, ls1, ls2] [p0, p1, p2])
              ⟨by
                rw [hD.1, hD.2.1, hD.2.2.1]
                simpa [extCtx_zero] using check_constEq hD.2.2.2.1 hD.2.2.2.2.1 hGnew
                  hD.2.2.2.2.2.1 hD.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.1
                  hD.2.2.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.2.2.1
                  hD.2.2.2.2.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
      else if h66 : idx = appEqAxIdx then
        match args, prems, hAvoid, hchk,
    (by obtain ⟨_, _, hsig, hinst, _, _⟩ := lchecks_app_inv hchk;
        exact inst_args_len ((eq_axDecl (h66 ▸ hsig)) ▸ hinst) (n := 11) : args.length = 11),
    (by obtain ⟨_, _, hsig, hinst, hpl, _⟩ := lchecks_app_inv hchk;
        exact hpl.length_eq.trans (inst_hyps_len ((eq_axDecl (h66 ▸ hsig)) ▸ hinst) (n := 3)) : prems.length = 3) with
        | [.var x, E0, n0, G0, f0, g0, a0, b0, A0, B0, R0], [p0, p1, p2], hAvoid, hchk, _, _ =>
            have hD : a = mkApp f0 a0 ∧ b = mkApp g0 b0 ∧ A = R0 ∧
                ctx[x]? = some (.bound exprSortIdx) ∧
                LHasType ctx E worldSortIdx ∧ LHasType ctx n numSortIdx ∧
                LHasType ctx f0 exprSortIdx ∧ LHasType ctx g0 exprSortIdx ∧
                LHasType ctx a0 exprSortIdx ∧ LHasType ctx b0 exprSortIdx ∧
                LHasType ctx A0 exprSortIdx ∧ LHasType ctx B0 exprSortIdx ∧ LHasType ctx R0 exprSortIdx ∧
                ¬ Preterm.Occurs x (pushStack (canonAt M [] (scopeApart H Γ)) stack) ∧
                ¬ Preterm.Occurs x a0 ∧ ¬ Preterm.Occurs x b0 ∧ ¬ Preterm.Occurs x A0 ∧ ¬ Preterm.Occurs x R0 ∧
                LChecks ctx hyps p0 (mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) f0 g0 (mkPi (.var x) A0 B0)) ∧
                LChecks ctx hyps p1 (mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) a0 b0 A0) ∧
                LChecks ctx hyps p2 (mkSubst (.var x) a0 B0 R0) := by
              subst h66
              obtain ⟨decl, inst, hsig, hinst, hpl, hconclEq⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _ | ⟨hf1, _ | ⟨hf2, _ | ⟨_, _ | ⟨hf4, _ | ⟨hf5, _ | ⟨hf6, _ | ⟨hf7, _ | ⟨hf8, _ | ⟨hf9, _ | ⟨hf10, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
              cases hf0 with | @bound _ _ hx0 =>
              have hevH := substituteList_of_eval hinst.hypotheses (rs := [mkEq E0 n0 G0 f0 g0 (mkPi (.var x) A0 B0), mkEq E0 n0 G0 a0 b0 A0, mkSubst (.var x) a0 B0 R0]) rfl
              rw [hevH] at hpl
              have hevC : mkEq E0 n0 G0 (mkApp f0 a0) (mkApp g0 b0) R0 =
                  mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) a b A :=
                (substitutes_of_eval hinst.conclusion (r := mkEq E0 n0 G0 (mkApp f0 a0) (mkApp g0 b0) R0) rfl).symm.trans hconclEq
              simp only [mkEq, Preterm.applyArgs, Preterm.app.injEq] at hevC
              obtain ⟨⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, hae⟩, hbe⟩, hAe⟩ := hevC
              have hnG := dv_not_occurs hinst.admissible (i := 0) (j := 3) (by rfl) (by rfl) hx0 (by rfl) (by rfl) (by decide)
              have hna := dv_not_occurs hinst.admissible (i := 0) (j := 6) (by rfl) (by rfl) hx0 (by rfl) (by rfl) (by decide)
              have hnb := dv_not_occurs hinst.admissible (i := 0) (j := 7) (by rfl) (by rfl) hx0 (by rfl) (by rfl) (by decide)
              have hnA := dv_not_occurs hinst.admissible (i := 0) (j := 8) (by rfl) (by rfl) hx0 (by rfl) (by rfl) (by decide)
              have hnR := dv_not_occurs hinst.admissible (i := 0) (j := 10) (by rfl) (by rfl) hx0 (by rfl) (by rfl) (by decide)
              cases hpl with | cons hp0 hpl1 => cases hpl1 with | cons hp1 hpl2 => cases hpl2 with | cons hp2 _ =>
              exact ⟨hae.symm, hbe.symm, hAe.symm, hx0,
                fitsBinder_regular_hasType hf1, fitsBinder_regular_hasType hf2,
                fitsBinder_regular_hasType hf4, fitsBinder_regular_hasType hf5,
                fitsBinder_regular_hasType hf6, fitsBinder_regular_hasType hf7,
                fitsBinder_regular_hasType hf8, fitsBinder_regular_hasType hf9,
                fitsBinder_regular_hasType hf10, hnG, hna, hnb, hnA, hnR, hp0, hp1, hp2⟩
            have hxAvoid : ¬ (H + Γ.length + 1 ≤ x ∧ x < base + 1) :=
              hAvoid.args (.var x) List.mem_cons_self x .var
            have hnGnew : ¬ Preterm.Occurs x (pushStack (scopeApart H Γ) stack) :=
              not_occurs_pushStack_of_canon hΓ hbound hxAvoid hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            let w0 := rebaseEq hwf hg hhyps hctx hM hbound hΓ hstack p0
              (hAvoid.child (p := p0) List.mem_cons_self) hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            let w1 := rebaseEq hwf hg hhyps hctx hM hbound hΓ hstack p1
              (hAvoid.child (p := p1) (List.mem_cons_of_mem _ List.mem_cons_self)) hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            let km := max w0.1 w1.1
            have hxK : (extCtx ctx km)[x]? = some (.bound exprSortIdx) := by
              rw [extCtx_getElem?_lt (List.getElem?_eq_some_iff.mp hD.2.2.2.1).1]; exact hD.2.2.2.1
            Sigma.mk km (Sigma.mk (.theoremApp appEqAxIdx
                [.var x, E, n, pushStack (scopeApart H Γ) stack, f0, g0, a0, b0, A0, B0, R0] [w0.2.1, w1.2.1, p2])
              ⟨by
                rw [hD.1, hD.2.1, hD.2.2.1]
                exact check_appEq (extCtx_wellFormed hwf km) (extCtx_groundRegular hg km) hxK
                  (hD.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.1.weakenContext _) (hGnew.weakenContext _)
                  (hD.2.2.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.2.2.1.weakenContext _)
                  (hD.2.2.2.2.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.2.2.2.2.1.weakenContext _)
                  (hD.2.2.2.2.2.2.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.2.2.2.2.2.2.1.weakenContext _)
                  (hD.2.2.2.2.2.2.2.2.2.2.2.2.1.weakenContext _)
                  hnGnew hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  (extCtx_lchecks_mono (Nat.le_max_left _ _) w0.2.2.down)
                  (extCtx_lchecks_mono (Nat.le_max_right _ _) w1.2.2.down)
                  (hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.weakenContext _)⟩)
        | .term _ :: _, _, _, hchk, _, _ =>
            False.elim (by
              subst h66
              obtain ⟨decl, inst, hsig, hinst, _, _⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _⟩
              cases hf0)
        | .app _ _ :: _, _, _, hchk, _, _ =>
            False.elim (by
              subst h66
              obtain ⟨decl, inst, hsig, hinst, _, _⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _⟩
              cases hf0)
      else if h67 : idx = lamEqAxIdx then
        match args, prems, hAvoid, hchk,
    (by obtain ⟨_, _, hsig, hinst, _, _⟩ := lchecks_app_inv hchk;
        exact inst_args_len ((eq_axDecl (h67 ▸ hsig)) ▸ hinst) (n := 10) : args.length = 10),
    (by obtain ⟨_, _, hsig, hinst, hpl, _⟩ := lchecks_app_inv hchk;
        exact hpl.length_eq.trans (inst_hyps_len ((eq_axDecl (h67 ▸ hsig)) ▸ hinst) (n := 2)) : prems.length = 2) with
        | [.var x, E0, n0, G0, A0, C0, b0, d0, B0, u0], [p0, p1], hAvoid, hchk, _, _ =>
            have hD : a = mkLam (.var x) A0 b0 ∧ b = mkLam (.var x) C0 d0 ∧ A = mkPi (.var x) A0 B0 ∧
                ctx[x]? = some (.bound exprSortIdx) ∧
                LHasType ctx E worldSortIdx ∧ LHasType ctx n numSortIdx ∧
                LHasType ctx A0 exprSortIdx ∧ LHasType ctx C0 exprSortIdx ∧
                LHasType ctx b0 exprSortIdx ∧ LHasType ctx d0 exprSortIdx ∧
                LHasType ctx B0 exprSortIdx ∧ LHasType ctx u0 levelSortIdx ∧
                ¬ Preterm.Occurs x (pushStack (canonAt M [] (scopeApart H Γ)) stack) ∧
                ¬ Preterm.Occurs x A0 ∧ ¬ Preterm.Occurs x C0 ∧
                LChecks ctx hyps p0 (mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) A0 C0 (mkUniv u0)) ∧
                LChecks ctx hyps p1 (mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) ((x, A0) :: stack)) b0 d0 B0) := by
              subst h67
              obtain ⟨decl, inst, hsig, hinst, hpl, hconclEq⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _ | ⟨hf1, _ | ⟨hf2, _ | ⟨_, _ | ⟨hf4, _ | ⟨hf5, _ | ⟨hf6, _ | ⟨hf7, _ | ⟨hf8, _ | ⟨hf9, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
              cases hf0 with | @bound _ _ hx0 =>
              have hevH := substituteList_of_eval hinst.hypotheses (rs := [mkEq E0 n0 G0 A0 C0 (mkUniv u0), mkEq E0 n0 (mkPush G0 (.var x) A0) b0 d0 B0]) rfl
              rw [hevH] at hpl
              have hevC : mkEq E0 n0 G0 (mkLam (.var x) A0 b0) (mkLam (.var x) C0 d0) (mkPi (.var x) A0 B0) =
                  mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) a b A :=
                (substitutes_of_eval hinst.conclusion (r := mkEq E0 n0 G0 (mkLam (.var x) A0 b0) (mkLam (.var x) C0 d0) (mkPi (.var x) A0 B0)) rfl).symm.trans hconclEq
              simp only [mkEq, Preterm.applyArgs, Preterm.app.injEq] at hevC
              obtain ⟨⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, hae⟩, hbe⟩, hAe⟩ := hevC
              have hnG := dv_not_occurs hinst.admissible (i := 0) (j := 3) (by rfl) (by rfl) hx0 (by rfl) (by rfl) (by decide)
              have hnA := dv_not_occurs hinst.admissible (i := 0) (j := 4) (by rfl) (by rfl) hx0 (by rfl) (by rfl) (by decide)
              have hnC := dv_not_occurs hinst.admissible (i := 0) (j := 5) (by rfl) (by rfl) hx0 (by rfl) (by rfl) (by decide)
              cases hpl with | cons hp0 hpl1 => cases hpl1 with | cons hp1 _ =>
              exact ⟨hae.symm, hbe.symm, hAe.symm, hx0,
                fitsBinder_regular_hasType hf1, fitsBinder_regular_hasType hf2,
                fitsBinder_regular_hasType hf4, fitsBinder_regular_hasType hf5,
                fitsBinder_regular_hasType hf6, fitsBinder_regular_hasType hf7,
                fitsBinder_regular_hasType hf8, fitsBinder_regular_hasType hf9,
                hnG, hnA, hnC, hp0, hp1⟩
            have hxAvoid : ¬ (H + Γ.length + 1 ≤ x ∧ x < base + 1) :=
              hAvoid.args (.var x) List.mem_cons_self x .var
            have hnGnew : ¬ Preterm.Occurs x (pushStack (scopeApart H Γ) stack) :=
              not_occurs_pushStack_of_canon hΓ hbound hxAvoid hD.2.2.2.2.2.2.2.2.2.2.2.2.1
            have hstack' : ∀ p ∈ (x, A0) :: stack, ctx[p.1]? = some (.bound exprSortIdx) ∧
                LHasType ctx p.2 exprSortIdx ∧ ¬ (H + Γ.length + 1 ≤ p.1 ∧ p.1 < base + 1) := by
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hrest
              · exact ⟨hD.2.2.2.1, hD.2.2.2.2.2.2.1, hxAvoid⟩
              · exact hstack p hrest
            let w0 := rebaseEq hwf hg hhyps hctx hM hbound hΓ hstack p0
              (hAvoid.child (p := p0) List.mem_cons_self) hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            let w1 := rebaseEq hwf hg hhyps hctx hM hbound hΓ hstack' p1
              (hAvoid.child (p := p1) (List.mem_cons_of_mem _ List.mem_cons_self)) hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            let km := max w0.1 w1.1
            have hxK : (extCtx ctx km)[x]? = some (.bound exprSortIdx) := by
              rw [extCtx_getElem?_lt (List.getElem?_eq_some_iff.mp hD.2.2.2.1).1]; exact hD.2.2.2.1
            Sigma.mk km (Sigma.mk (.theoremApp lamEqAxIdx
                [.var x, E, n, pushStack (scopeApart H Γ) stack, A0, C0, b0, d0, B0, u0] [w0.2.1, w1.2.1])
              ⟨by
                rw [hD.1, hD.2.1, hD.2.2.1]
                exact check_lamEq (extCtx_wellFormed hwf km) (extCtx_groundRegular hg km) hxK
                  (hD.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.1.weakenContext _) (hGnew.weakenContext _)
                  (hD.2.2.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.2.2.1.weakenContext _)
                  (hD.2.2.2.2.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.2.2.2.2.1.weakenContext _)
                  (hD.2.2.2.2.2.2.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.2.2.2.2.2.2.1.weakenContext _)
                  hnGnew hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  (extCtx_lchecks_mono (Nat.le_max_left _ _) w0.2.2.down)
                  (extCtx_lchecks_mono (Nat.le_max_right _ _) w1.2.2.down)⟩)
        | .term _ :: _, _, _, hchk, _, _ =>
            False.elim (by
              subst h67
              obtain ⟨decl, inst, hsig, hinst, _, _⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _⟩
              cases hf0)
        | .app _ _ :: _, _, _, hchk, _, _ =>
            False.elim (by
              subst h67
              obtain ⟨decl, inst, hsig, hinst, _, _⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _⟩
              cases hf0)
      else if h68 : idx = piEqAxIdx then
        match args, prems, hAvoid, hchk,
    (by obtain ⟨_, _, hsig, hinst, _, _⟩ := lchecks_app_inv hchk;
        exact inst_args_len ((eq_axDecl (h68 ▸ hsig)) ▸ hinst) (n := 10) : args.length = 10),
    (by obtain ⟨_, _, hsig, hinst, hpl, _⟩ := lchecks_app_inv hchk;
        exact hpl.length_eq.trans (inst_hyps_len ((eq_axDecl (h68 ▸ hsig)) ▸ hinst) (n := 2)) : prems.length = 2) with
        | [.var x, E0, n0, G0, A0, C0, b0, d0, u0, v0], [p0, p1], hAvoid, hchk, _, _ =>
            have hD : a = mkPi (.var x) A0 b0 ∧ b = mkPi (.var x) C0 d0 ∧ A = mkUniv (mkImax u0 v0) ∧
                ctx[x]? = some (.bound exprSortIdx) ∧
                LHasType ctx E worldSortIdx ∧ LHasType ctx n numSortIdx ∧
                LHasType ctx A0 exprSortIdx ∧ LHasType ctx C0 exprSortIdx ∧
                LHasType ctx b0 exprSortIdx ∧ LHasType ctx d0 exprSortIdx ∧
                LHasType ctx u0 levelSortIdx ∧ LHasType ctx v0 levelSortIdx ∧
                ¬ Preterm.Occurs x (pushStack (canonAt M [] (scopeApart H Γ)) stack) ∧
                ¬ Preterm.Occurs x A0 ∧ ¬ Preterm.Occurs x C0 ∧
                LChecks ctx hyps p0 (mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) A0 C0 (mkUniv u0)) ∧
                LChecks ctx hyps p1 (mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) ((x, A0) :: stack)) b0 d0 (mkUniv v0)) := by
              subst h68
              obtain ⟨decl, inst, hsig, hinst, hpl, hconclEq⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _ | ⟨hf1, _ | ⟨hf2, _ | ⟨_, _ | ⟨hf4, _ | ⟨hf5, _ | ⟨hf6, _ | ⟨hf7, _ | ⟨hf8, _ | ⟨hf9, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
              cases hf0 with | @bound _ _ hx0 =>
              have hevH := substituteList_of_eval hinst.hypotheses (rs := [mkEq E0 n0 G0 A0 C0 (mkUniv u0), mkEq E0 n0 (mkPush G0 (.var x) A0) b0 d0 (mkUniv v0)]) rfl
              rw [hevH] at hpl
              have hevC : mkEq E0 n0 G0 (mkPi (.var x) A0 b0) (mkPi (.var x) C0 d0) (mkUniv (mkImax u0 v0)) =
                  mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) a b A :=
                (substitutes_of_eval hinst.conclusion (r := mkEq E0 n0 G0 (mkPi (.var x) A0 b0) (mkPi (.var x) C0 d0) (mkUniv (mkImax u0 v0))) rfl).symm.trans hconclEq
              simp only [mkEq, Preterm.applyArgs, Preterm.app.injEq] at hevC
              obtain ⟨⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, hae⟩, hbe⟩, hAe⟩ := hevC
              have hnG := dv_not_occurs hinst.admissible (i := 0) (j := 3) (by rfl) (by rfl) hx0 (by rfl) (by rfl) (by decide)
              have hnA := dv_not_occurs hinst.admissible (i := 0) (j := 4) (by rfl) (by rfl) hx0 (by rfl) (by rfl) (by decide)
              have hnC := dv_not_occurs hinst.admissible (i := 0) (j := 5) (by rfl) (by rfl) hx0 (by rfl) (by rfl) (by decide)
              cases hpl with | cons hp0 hpl1 => cases hpl1 with | cons hp1 _ =>
              exact ⟨hae.symm, hbe.symm, hAe.symm, hx0,
                fitsBinder_regular_hasType hf1, fitsBinder_regular_hasType hf2,
                fitsBinder_regular_hasType hf4, fitsBinder_regular_hasType hf5,
                fitsBinder_regular_hasType hf6, fitsBinder_regular_hasType hf7,
                fitsBinder_regular_hasType hf8, fitsBinder_regular_hasType hf9,
                hnG, hnA, hnC, hp0, hp1⟩
            have hxAvoid : ¬ (H + Γ.length + 1 ≤ x ∧ x < base + 1) :=
              hAvoid.args (.var x) List.mem_cons_self x .var
            have hnGnew : ¬ Preterm.Occurs x (pushStack (scopeApart H Γ) stack) :=
              not_occurs_pushStack_of_canon hΓ hbound hxAvoid hD.2.2.2.2.2.2.2.2.2.2.2.2.1
            have hstack' : ∀ p ∈ (x, A0) :: stack, ctx[p.1]? = some (.bound exprSortIdx) ∧
                LHasType ctx p.2 exprSortIdx ∧ ¬ (H + Γ.length + 1 ≤ p.1 ∧ p.1 < base + 1) := by
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hrest
              · exact ⟨hD.2.2.2.1, hD.2.2.2.2.2.2.1, hxAvoid⟩
              · exact hstack p hrest
            let w0 := rebaseEq hwf hg hhyps hctx hM hbound hΓ hstack p0
              (hAvoid.child (p := p0) List.mem_cons_self) hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            let w1 := rebaseEq hwf hg hhyps hctx hM hbound hΓ hstack' p1
              (hAvoid.child (p := p1) (List.mem_cons_of_mem _ List.mem_cons_self)) hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            let km := max w0.1 w1.1
            have hxK : (extCtx ctx km)[x]? = some (.bound exprSortIdx) := by
              rw [extCtx_getElem?_lt (List.getElem?_eq_some_iff.mp hD.2.2.2.1).1]; exact hD.2.2.2.1
            Sigma.mk km (Sigma.mk (.theoremApp piEqAxIdx
                [.var x, E, n, pushStack (scopeApart H Γ) stack, A0, C0, b0, d0, u0, v0] [w0.2.1, w1.2.1])
              ⟨by
                rw [hD.1, hD.2.1, hD.2.2.1]
                exact check_piEq (extCtx_wellFormed hwf km) (extCtx_groundRegular hg km) hxK
                  (hD.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.1.weakenContext _) (hGnew.weakenContext _)
                  (hD.2.2.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.2.2.1.weakenContext _)
                  (hD.2.2.2.2.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.2.2.2.2.1.weakenContext _)
                  (hD.2.2.2.2.2.2.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.2.2.2.2.2.2.1.weakenContext _)
                  hnGnew hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  (extCtx_lchecks_mono (Nat.le_max_left _ _) w0.2.2.down)
                  (extCtx_lchecks_mono (Nat.le_max_right _ _) w1.2.2.down)⟩)
        | .term _ :: _, _, _, hchk, _, _ =>
            False.elim (by
              subst h68
              obtain ⟨decl, inst, hsig, hinst, _, _⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _⟩
              cases hf0)
        | .app _ _ :: _, _, _, hchk, _, _ =>
            False.elim (by
              subst h68
              obtain ⟨decl, inst, hsig, hinst, _, _⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _⟩
              cases hf0)
      else if h69 : idx = convAxIdx then
        match args, prems, hAvoid, hchk,
    (by obtain ⟨_, _, hsig, hinst, _, _⟩ := lchecks_app_inv hchk;
        exact inst_args_len ((eq_axDecl (h69 ▸ hsig)) ▸ hinst) (n := 8) : args.length = 8),
    (by obtain ⟨_, _, hsig, hinst, hpl, _⟩ := lchecks_app_inv hchk;
        exact hpl.length_eq.trans (inst_hyps_len ((eq_axDecl (h69 ▸ hsig)) ▸ hinst) (n := 2)) : prems.length = 2) with
        | [E0, n0, G0, A0, B0, a0, b0, u0], [p0, p1], hAvoid, hchk, _, _ =>
            have hD : a0 = a ∧ b0 = b ∧ B0 = A ∧
                LHasType ctx E worldSortIdx ∧ LHasType ctx n numSortIdx ∧
                LHasType ctx A0 exprSortIdx ∧ LHasType ctx A exprSortIdx ∧
                LHasType ctx a exprSortIdx ∧ LHasType ctx b exprSortIdx ∧
                LHasType ctx u0 levelSortIdx ∧
                LChecks ctx hyps p0 (mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) A0 A (mkUniv u0)) ∧
                LChecks ctx hyps p1 (mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) a b A0) := by
              subst h69
              obtain ⟨decl, inst, hsig, hinst, hpl, hconclEq⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _ | ⟨hf1, _ | ⟨_, _ | ⟨hf3, _ | ⟨hf4, _ | ⟨hf5, _ | ⟨hf6, _ | ⟨hf7, _⟩⟩⟩⟩⟩⟩⟩⟩
              have hevH := substituteList_of_eval hinst.hypotheses (rs := [mkEq E0 n0 G0 A0 B0 (mkUniv u0), mkEq E0 n0 G0 a0 b0 A0]) rfl
              rw [hevH] at hpl
              have hevC : mkEq E0 n0 G0 a0 b0 B0 =
                  mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) a b A :=
                (substitutes_of_eval hinst.conclusion (r := mkEq E0 n0 G0 a0 b0 B0) rfl).symm.trans hconclEq
              simp only [mkEq, Preterm.applyArgs, Preterm.app.injEq] at hevC
              obtain ⟨⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hevC
              cases hpl with | cons hp0 hpl1 => cases hpl1 with | cons hp1 _ =>
              exact ⟨rfl, rfl, rfl, fitsBinder_regular_hasType hf0, fitsBinder_regular_hasType hf1,
                fitsBinder_regular_hasType hf3, fitsBinder_regular_hasType hf4,
                fitsBinder_regular_hasType hf5, fitsBinder_regular_hasType hf6,
                fitsBinder_regular_hasType hf7, hp0, hp1⟩
            let w0 := rebaseEq hwf hg hhyps hctx hM hbound hΓ hstack p0
              (hAvoid.child (p := p0) List.mem_cons_self) hD.2.2.2.2.2.2.2.2.2.2.1
            let w1 := rebaseEq hwf hg hhyps hctx hM hbound hΓ hstack p1
              (hAvoid.child (p := p1) (List.mem_cons_of_mem _ List.mem_cons_self)) hD.2.2.2.2.2.2.2.2.2.2.2
            let km := max w0.1 w1.1
            Sigma.mk km (Sigma.mk (.theoremApp convAxIdx [E, n, pushStack (scopeApart H Γ) stack, A0, A, a, b, u0] [w0.2.1, w1.2.1])
              ⟨check_conv (hD.2.2.2.1.weakenContext _) (hD.2.2.2.2.1.weakenContext _)
                (hGnew.weakenContext _) (hD.2.2.2.2.2.1.weakenContext _)
                (hD.2.2.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.2.2.1.weakenContext _)
                (hD.2.2.2.2.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.2.2.2.2.1.weakenContext _)
                (extCtx_lchecks_mono (Nat.le_max_left _ _) w0.2.2.down)
                (extCtx_lchecks_mono (Nat.le_max_right _ _) w1.2.2.down)⟩)
      else if h70 : idx = betaAxIdx then
        match args, prems, hAvoid, hchk,
    (by obtain ⟨_, _, hsig, hinst, _, _⟩ := lchecks_app_inv hchk;
        exact inst_args_len ((eq_axDecl (h70 ▸ hsig)) ▸ hinst) (n := 10) : args.length = 10),
    (by obtain ⟨_, _, hsig, hinst, hpl, _⟩ := lchecks_app_inv hchk;
        exact hpl.length_eq.trans (inst_hyps_len ((eq_axDecl (h70 ▸ hsig)) ▸ hinst) (n := 4)) : prems.length = 4) with
        | [.var x, E0, n0, G0, A0, a0, b0, B0, r0, T0], [p0, p1, p2, p3], hAvoid, hchk, _, _ =>
            have hD : a = mkApp (mkLam (.var x) A0 b0) a0 ∧ b = r0 ∧ A = T0 ∧
                ctx[x]? = some (.bound exprSortIdx) ∧
                LHasType ctx E worldSortIdx ∧ LHasType ctx n numSortIdx ∧
                LHasType ctx A0 exprSortIdx ∧ LHasType ctx a0 exprSortIdx ∧
                LHasType ctx b0 exprSortIdx ∧ LHasType ctx B0 exprSortIdx ∧
                LHasType ctx r0 exprSortIdx ∧ LHasType ctx T0 exprSortIdx ∧
                ¬ Preterm.Occurs x (pushStack (canonAt M [] (scopeApart H Γ)) stack) ∧
                ¬ Preterm.Occurs x A0 ∧ ¬ Preterm.Occurs x a0 ∧ ¬ Preterm.Occurs x r0 ∧ ¬ Preterm.Occurs x T0 ∧
                LChecks ctx hyps p0 (mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) ((x, A0) :: stack)) b0 b0 B0) ∧
                LChecks ctx hyps p1 (mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) a0 a0 A0) ∧
                LChecks ctx hyps p2 (mkSubst (.var x) a0 b0 r0) ∧
                LChecks ctx hyps p3 (mkSubst (.var x) a0 B0 T0) := by
              subst h70
              obtain ⟨decl, inst, hsig, hinst, hpl, hconclEq⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _ | ⟨hf1, _ | ⟨hf2, _ | ⟨_, _ | ⟨hf4, _ | ⟨hf5, _ | ⟨hf6, _ | ⟨hf7, _ | ⟨hf8, _ | ⟨hf9, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
              cases hf0 with | @bound _ _ hx0 =>
              have hevH := substituteList_of_eval hinst.hypotheses (rs := [mkEq E0 n0 (mkPush G0 (.var x) A0) b0 b0 B0, mkEq E0 n0 G0 a0 a0 A0, mkSubst (.var x) a0 b0 r0, mkSubst (.var x) a0 B0 T0]) rfl
              rw [hevH] at hpl
              have hevC : mkEq E0 n0 G0 (mkApp (mkLam (.var x) A0 b0) a0) r0 T0 =
                  mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) a b A :=
                (substitutes_of_eval hinst.conclusion (r := mkEq E0 n0 G0 (mkApp (mkLam (.var x) A0 b0) a0) r0 T0) rfl).symm.trans hconclEq
              simp only [mkEq, Preterm.applyArgs, Preterm.app.injEq] at hevC
              obtain ⟨⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, hae⟩, hbe⟩, hAe⟩ := hevC
              have hnG := dv_not_occurs hinst.admissible (i := 0) (j := 3) (by rfl) (by rfl) hx0 (by rfl) (by rfl) (by decide)
              have hnA := dv_not_occurs hinst.admissible (i := 0) (j := 4) (by rfl) (by rfl) hx0 (by rfl) (by rfl) (by decide)
              have hna := dv_not_occurs hinst.admissible (i := 0) (j := 5) (by rfl) (by rfl) hx0 (by rfl) (by rfl) (by decide)
              have hnr := dv_not_occurs hinst.admissible (i := 0) (j := 8) (by rfl) (by rfl) hx0 (by rfl) (by rfl) (by decide)
              have hnT := dv_not_occurs hinst.admissible (i := 0) (j := 9) (by rfl) (by rfl) hx0 (by rfl) (by rfl) (by decide)
              cases hpl with | cons hp0 hpl1 => cases hpl1 with | cons hp1 hpl2 => cases hpl2 with | cons hp2 hpl3 => cases hpl3 with | cons hp3 _ =>
              exact ⟨hae.symm, hbe.symm, hAe.symm, hx0,
                fitsBinder_regular_hasType hf1, fitsBinder_regular_hasType hf2,
                fitsBinder_regular_hasType hf4, fitsBinder_regular_hasType hf5,
                fitsBinder_regular_hasType hf6, fitsBinder_regular_hasType hf7,
                fitsBinder_regular_hasType hf8, fitsBinder_regular_hasType hf9,
                hnG, hnA, hna, hnr, hnT, hp0, hp1, hp2, hp3⟩
            have hxAvoid : ¬ (H + Γ.length + 1 ≤ x ∧ x < base + 1) :=
              hAvoid.args (.var x) List.mem_cons_self x .var
            have hnGnew : ¬ Preterm.Occurs x (pushStack (scopeApart H Γ) stack) :=
              not_occurs_pushStack_of_canon hΓ hbound hxAvoid hD.2.2.2.2.2.2.2.2.2.2.2.2.1
            have hstack' : ∀ p ∈ (x, A0) :: stack, ctx[p.1]? = some (.bound exprSortIdx) ∧
                LHasType ctx p.2 exprSortIdx ∧ ¬ (H + Γ.length + 1 ≤ p.1 ∧ p.1 < base + 1) := by
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hrest
              · exact ⟨hD.2.2.2.1, hD.2.2.2.2.2.2.1, hxAvoid⟩
              · exact hstack p hrest
            let w0 := rebaseEq hwf hg hhyps hctx hM hbound hΓ hstack' p0
              (hAvoid.child (p := p0) List.mem_cons_self) hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            let w1 := rebaseEq hwf hg hhyps hctx hM hbound hΓ hstack p1
              (hAvoid.child (p := p1) (List.mem_cons_of_mem _ List.mem_cons_self)) hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            let km := max w0.1 w1.1
            have hxK : (extCtx ctx km)[x]? = some (.bound exprSortIdx) := by
              rw [extCtx_getElem?_lt (List.getElem?_eq_some_iff.mp hD.2.2.2.1).1]; exact hD.2.2.2.1
            Sigma.mk km (Sigma.mk (.theoremApp betaAxIdx
                [.var x, E, n, pushStack (scopeApart H Γ) stack, A0, a0, b0, B0, r0, T0] [w0.2.1, w1.2.1, p2, p3])
              ⟨by
                rw [hD.1, hD.2.1, hD.2.2.1]
                exact check_beta (extCtx_wellFormed hwf km) (extCtx_groundRegular hg km) hxK
                  (hD.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.1.weakenContext _) (hGnew.weakenContext _)
                  (hD.2.2.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.2.2.1.weakenContext _)
                  (hD.2.2.2.2.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.2.2.2.2.1.weakenContext _)
                  (hD.2.2.2.2.2.2.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.2.2.2.2.2.2.1.weakenContext _)
                  hnGnew hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  (extCtx_lchecks_mono (Nat.le_max_left _ _) w0.2.2.down)
                  (extCtx_lchecks_mono (Nat.le_max_right _ _) w1.2.2.down)
                  (hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.weakenContext _)
                  (hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.weakenContext _)⟩)
        | .term _ :: _, _, _, hchk, _, _ =>
            False.elim (by
              subst h70
              obtain ⟨decl, inst, hsig, hinst, _, _⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _⟩
              cases hf0)
        | .app _ _ :: _, _, _, hchk, _, _ =>
            False.elim (by
              subst h70
              obtain ⟨decl, inst, hsig, hinst, _, _⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _⟩
              cases hf0)
      else if h71 : idx = etaAxIdx then
        match args, prems, hAvoid, hchk,
    (by obtain ⟨_, _, hsig, hinst, _, _⟩ := lchecks_app_inv hchk;
        exact inst_args_len ((eq_axDecl (h71 ▸ hsig)) ▸ hinst) (n := 7) : args.length = 7),
    (by obtain ⟨_, _, hsig, hinst, hpl, _⟩ := lchecks_app_inv hchk;
        exact hpl.length_eq.trans (inst_hyps_len ((eq_axDecl (h71 ▸ hsig)) ▸ hinst) (n := 1)) : prems.length = 1) with
        | [.var x, E0, n0, G0, A0, f0, B0], [p0], hAvoid, hchk, _, _ =>
            have hD : a = mkLam (.var x) A0 (mkApp f0 (.var x)) ∧ b = f0 ∧ A = mkPi (.var x) A0 B0 ∧
                ctx[x]? = some (.bound exprSortIdx) ∧
                LHasType ctx E worldSortIdx ∧ LHasType ctx n numSortIdx ∧
                LHasType ctx A0 exprSortIdx ∧ LHasType ctx f0 exprSortIdx ∧ LHasType ctx B0 exprSortIdx ∧
                ¬ Preterm.Occurs x A0 ∧ ¬ Preterm.Occurs x f0 ∧
                LChecks ctx hyps p0 (mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) f0 f0 (mkPi (.var x) A0 B0)) := by
              subst h71
              obtain ⟨decl, inst, hsig, hinst, hpl, hconclEq⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _ | ⟨hf1, _ | ⟨hf2, _ | ⟨_, _ | ⟨hf4, _ | ⟨hf5, _ | ⟨hf6, _⟩⟩⟩⟩⟩⟩⟩
              cases hf0 with | @bound _ _ hx0 =>
              have hevH := substituteList_of_eval hinst.hypotheses (rs := [mkEq E0 n0 G0 f0 f0 (mkPi (.var x) A0 B0)]) rfl
              rw [hevH] at hpl
              have hevC : mkEq E0 n0 G0 (mkLam (.var x) A0 (mkApp f0 (.var x))) f0 (mkPi (.var x) A0 B0) =
                  mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) a b A :=
                (substitutes_of_eval hinst.conclusion (r := mkEq E0 n0 G0 (mkLam (.var x) A0 (mkApp f0 (.var x))) f0 (mkPi (.var x) A0 B0)) rfl).symm.trans hconclEq
              simp only [mkEq, Preterm.applyArgs, Preterm.app.injEq] at hevC
              obtain ⟨⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, hae⟩, hbe⟩, hAe⟩ := hevC
              have hnA := dv_not_occurs hinst.admissible (i := 0) (j := 4) (by rfl) (by rfl) hx0 (by rfl) (by rfl) (by decide)
              have hnf := dv_not_occurs hinst.admissible (i := 0) (j := 5) (by rfl) (by rfl) hx0 (by rfl) (by rfl) (by decide)
              cases hpl with | cons hp0 _ =>
              exact ⟨hae.symm, hbe.symm, hAe.symm, hx0,
                fitsBinder_regular_hasType hf1, fitsBinder_regular_hasType hf2,
                fitsBinder_regular_hasType hf4, fitsBinder_regular_hasType hf5,
                fitsBinder_regular_hasType hf6, hnA, hnf, hp0⟩
            let w0 := rebaseEq hwf hg hhyps hctx hM hbound hΓ hstack p0
              (hAvoid.child (p := p0) List.mem_cons_self) hD.2.2.2.2.2.2.2.2.2.2.2
            have hxK : (extCtx ctx w0.1)[x]? = some (.bound exprSortIdx) := by
              rw [extCtx_getElem?_lt (List.getElem?_eq_some_iff.mp hD.2.2.2.1).1]; exact hD.2.2.2.1
            Sigma.mk w0.1 (Sigma.mk (.theoremApp etaAxIdx
                [.var x, E, n, pushStack (scopeApart H Γ) stack, A0, f0, B0] [w0.2.1])
              ⟨by
                rw [hD.1, hD.2.1, hD.2.2.1]
                exact check_eta (extCtx_wellFormed hwf w0.1) (extCtx_groundRegular hg w0.1) hxK
                  (hD.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.1.weakenContext _) (hGnew.weakenContext _)
                  (hD.2.2.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.2.2.1.weakenContext _)
                  (hD.2.2.2.2.2.2.2.2.1.weakenContext _)
                  hD.2.2.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.2.2.1 w0.2.2.down⟩)
        | .term _ :: _, _, _, hchk, _, _ =>
            False.elim (by
              subst h71
              obtain ⟨decl, inst, hsig, hinst, _, _⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _⟩
              cases hf0)
        | .app _ _ :: _, _, _, hchk, _, _ =>
            False.elim (by
              subst h71
              obtain ⟨decl, inst, hsig, hinst, _, _⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _⟩
              cases hf0)
      else if h72 : idx = proofIrrelAxIdx then
        match args, prems, hAvoid, hchk,
    (by obtain ⟨_, _, hsig, hinst, _, _⟩ := lchecks_app_inv hchk;
        exact inst_args_len ((eq_axDecl (h72 ▸ hsig)) ▸ hinst) (n := 6) : args.length = 6),
    (by obtain ⟨_, _, hsig, hinst, hpl, _⟩ := lchecks_app_inv hchk;
        exact hpl.length_eq.trans (inst_hyps_len ((eq_axDecl (h72 ▸ hsig)) ▸ hinst) (n := 3)) : prems.length = 3) with
        | [E0, n0, G0, p0_, h0_, k0_], [p0, p1, p2], hAvoid, hchk, _, _ =>
            have hD : h0_ = a ∧ k0_ = b ∧ p0_ = A ∧
                LHasType ctx E worldSortIdx ∧ LHasType ctx n numSortIdx ∧
                LHasType ctx A exprSortIdx ∧ LHasType ctx a exprSortIdx ∧ LHasType ctx b exprSortIdx ∧
                LChecks ctx hyps p0 (mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) A A (mkUniv (.term baseTermIdx))) ∧
                LChecks ctx hyps p1 (mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) a a A) ∧
                LChecks ctx hyps p2 (mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) b b A) := by
              subst h72
              obtain ⟨decl, inst, hsig, hinst, hpl, hconclEq⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _ | ⟨hf1, _ | ⟨_, _ | ⟨hf3, _ | ⟨hf4, _ | ⟨hf5, _⟩⟩⟩⟩⟩⟩
              have hevH := substituteList_of_eval hinst.hypotheses (rs := [mkEq E0 n0 G0 p0_ p0_ (mkUniv (.term baseTermIdx)), mkEq E0 n0 G0 h0_ h0_ p0_, mkEq E0 n0 G0 k0_ k0_ p0_]) rfl
              rw [hevH] at hpl
              have hevC : mkEq E0 n0 G0 h0_ k0_ p0_ =
                  mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) a b A :=
                (substitutes_of_eval hinst.conclusion (r := mkEq E0 n0 G0 h0_ k0_ p0_) rfl).symm.trans hconclEq
              simp only [mkEq, Preterm.applyArgs, Preterm.app.injEq] at hevC
              obtain ⟨⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hevC
              cases hpl with | cons hp0 hpl1 => cases hpl1 with | cons hp1 hpl2 => cases hpl2 with | cons hp2 _ =>
              exact ⟨rfl, rfl, rfl, fitsBinder_regular_hasType hf0, fitsBinder_regular_hasType hf1,
                fitsBinder_regular_hasType hf3, fitsBinder_regular_hasType hf4,
                fitsBinder_regular_hasType hf5, hp0, hp1, hp2⟩
            let w0 := rebaseEq hwf hg hhyps hctx hM hbound hΓ hstack p0
              (hAvoid.child (p := p0) List.mem_cons_self) hD.2.2.2.2.2.2.2.2.1
            let w1 := rebaseEq hwf hg hhyps hctx hM hbound hΓ hstack p1
              (hAvoid.child (p := p1) (List.mem_cons_of_mem _ List.mem_cons_self)) hD.2.2.2.2.2.2.2.2.2.1
            let w2 := rebaseEq hwf hg hhyps hctx hM hbound hΓ hstack p2
              (hAvoid.child (p := p2) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hD.2.2.2.2.2.2.2.2.2.2
            let km := max w0.1 (max w1.1 w2.1)
            Sigma.mk km (Sigma.mk (.theoremApp proofIrrelAxIdx
                [E, n, pushStack (scopeApart H Γ) stack, A, a, b] [w0.2.1, w1.2.1, w2.2.1])
              ⟨check_proofIrrel (hD.2.2.2.1.weakenContext _) (hD.2.2.2.2.1.weakenContext _)
                (hGnew.weakenContext _) (hD.2.2.2.2.2.1.weakenContext _)
                (hD.2.2.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.2.2.1.weakenContext _)
                (extCtx_lchecks_mono (by omega) w0.2.2.down)
                (extCtx_lchecks_mono (by omega) w1.2.2.down)
                (extCtx_lchecks_mono (by omega) w2.2.2.down)⟩)
      else if h73 : idx = extraAxIdx then
        match args, prems, hAvoid, hchk,
    (by obtain ⟨_, _, hsig, hinst, _, _⟩ := lchecks_app_inv hchk;
        exact inst_args_len ((eq_axDecl (h73 ▸ hsig)) ▸ hinst) (n := 11) : args.length = 11),
    (by obtain ⟨_, _, hsig, hinst, hpl, _⟩ := lchecks_app_inv hchk;
        exact hpl.length_eq.trans (inst_hyps_len ((eq_axDecl (h73 ▸ hsig)) ▸ hinst) (n := 5)) : prems.length = 5) with
        | [E0, n0, G0, k0, a0, b0, T0, l0, r0, A0, ls0], [p0, p1, p2, p3, p4], hAvoid, hchk, _, _ =>
            have hD : l0 = a ∧ r0 = b ∧ A0 = A ∧
                LHasType ctx E worldSortIdx ∧ LHasType ctx n numSortIdx ∧
                LHasType ctx k0 numSortIdx ∧ LHasType ctx a0 exprSortIdx ∧
                LHasType ctx b0 exprSortIdx ∧ LHasType ctx T0 exprSortIdx ∧
                LHasType ctx a exprSortIdx ∧ LHasType ctx b exprSortIdx ∧
                LHasType ctx A exprSortIdx ∧ LHasType ctx ls0 levelsSortIdx ∧
                LChecks ctx hyps p0 (mkEquation E k0 a0 b0 T0) ∧
                LChecks ctx hyps p1 (mkSameLevels n k0 ls0 ls0) ∧
                LChecks ctx hyps p2 (mkInstExpr ls0 a0 a) ∧
                LChecks ctx hyps p3 (mkInstExpr ls0 b0 b) ∧
                LChecks ctx hyps p4 (mkInstExpr ls0 T0 A) := by
              subst h73
              obtain ⟨decl, inst, hsig, hinst, hpl, hconclEq⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _ | ⟨hf1, _ | ⟨_, _ | ⟨hf3, _ | ⟨hf4, _ | ⟨hf5, _ | ⟨hf6, _ | ⟨hf7, _ | ⟨hf8, _ | ⟨hf9, _ | ⟨hf10, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
              have hevH := substituteList_of_eval hinst.hypotheses (rs := [mkEquation E0 k0 a0 b0 T0, mkSameLevels n0 k0 ls0 ls0, mkInstExpr ls0 a0 l0, mkInstExpr ls0 b0 r0, mkInstExpr ls0 T0 A0]) rfl
              rw [hevH] at hpl
              have hevC : mkEq E0 n0 G0 l0 r0 A0 =
                  mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) a b A :=
                (substitutes_of_eval hinst.conclusion (r := mkEq E0 n0 G0 l0 r0 A0) rfl).symm.trans hconclEq
              simp only [mkEq, Preterm.applyArgs, Preterm.app.injEq] at hevC
              obtain ⟨⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, _⟩, rfl⟩, rfl⟩, rfl⟩ := hevC
              cases hpl with | cons hp0 hpl1 => cases hpl1 with | cons hp1 hpl2 => cases hpl2 with | cons hp2 hpl3 => cases hpl3 with | cons hp3 hpl4 => cases hpl4 with | cons hp4 _ =>
              exact ⟨rfl, rfl, rfl, fitsBinder_regular_hasType hf0, fitsBinder_regular_hasType hf1,
                fitsBinder_regular_hasType hf3, fitsBinder_regular_hasType hf4,
                fitsBinder_regular_hasType hf5, fitsBinder_regular_hasType hf6,
                fitsBinder_regular_hasType hf7, fitsBinder_regular_hasType hf8,
                fitsBinder_regular_hasType hf9, fitsBinder_regular_hasType hf10,
                hp0, hp1, hp2, hp3, hp4⟩
            Sigma.mk 0 (Sigma.mk (.theoremApp extraAxIdx
                [E, n, pushStack (scopeApart H Γ) stack, k0, a0, b0, T0, a, b, A, ls0] [p0, p1, p2, p3, p4])
              ⟨by
                simpa [extCtx_zero] using check_extra hD.2.2.2.1 hD.2.2.2.2.1 hGnew
                  hD.2.2.2.2.2.1 hD.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.1
                  hD.2.2.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.2.2.2.1
                  hD.2.2.2.2.2.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
      else
        have h81 : idx = eqAlphaAxIdx := by
          obtain ⟨decl, inst, hsig, hinst, _, hconclEq⟩ := lchecks_app_inv hchk
          have hhead := headTerm_eq_of_subst hsig hinst (tid := eqTermIdx) (by rw [hconclEq]; rfl)
          rcases eq_axiom_idx_cases hsig hhead with h | h | h | h | h | h | h | h | h | h | h | h | h | h
          · exact absurd h h61
          · exact absurd h h62
          · exact absurd h h63
          · exact absurd h h64
          · exact absurd h h65
          · exact absurd h h66
          · exact absurd h h67
          · exact absurd h h68
          · exact absurd h h69
          · exact absurd h h70
          · exact absurd h h71
          · exact absurd h h72
          · exact absurd h h73
          · exact h
        match args, prems, hAvoid, hchk,
            (by obtain ⟨_, _, hsig, hinst, _, _⟩ := lchecks_app_inv hchk;
                exact inst_args_len ((eq_axDecl (h81 ▸ hsig)) ▸ hinst) (n := 9) : args.length = 9),
            (by obtain ⟨_, _, hsig, hinst, hpl, _⟩ := lchecks_app_inv hchk;
                exact hpl.length_eq.trans (inst_hyps_len ((eq_axDecl (h81 ▸ hsig)) ▸ hinst) (n := 4)) : prems.length = 4) with
        | [E0, n0, G0, a0, b0, a1, b1, A0, B0], [p0, p1, p2, p3], hAvoid, hchk, _, _ =>
            have hD : a1 = a ∧ b1 = b ∧ B0 = A ∧
                LHasType ctx E worldSortIdx ∧ LHasType ctx n numSortIdx ∧
                LHasType ctx a0 exprSortIdx ∧ LHasType ctx b0 exprSortIdx ∧
                LHasType ctx a exprSortIdx ∧ LHasType ctx b exprSortIdx ∧
                LHasType ctx A0 exprSortIdx ∧ LHasType ctx A exprSortIdx ∧
                LChecks ctx hyps p0 (mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) a0 b0 A0) ∧
                LChecks ctx hyps p1 (mkAlpha a0 a) ∧
                LChecks ctx hyps p2 (mkAlpha b0 b) ∧
                LChecks ctx hyps p3 (mkAlpha A0 A) := by
              subst h81
              obtain ⟨decl, inst, hsig, hinst, hpl, hconclEq⟩ := lchecks_app_inv hchk
              have hax := eq_axDecl hsig; subst hax
              rcases hinst.admissible.typed with _ | ⟨hf0, _ | ⟨hf1, _ | ⟨_, _ | ⟨hf3, _ | ⟨hf4, _ | ⟨hf5, _ | ⟨hf6, _ | ⟨hf7, _ | ⟨hf8, _⟩⟩⟩⟩⟩⟩⟩⟩⟩
              have hevH := substituteList_of_eval hinst.hypotheses (rs := [mkEq E0 n0 G0 a0 b0 A0, mkAlpha a0 a1, mkAlpha b0 b1, mkAlpha A0 B0]) rfl
              rw [hevH] at hpl
              have hevC : mkEq E0 n0 G0 a1 b1 B0 =
                  mkEq E n (pushStack (canonAt M [] (scopeApart H Γ)) stack) a b A :=
                (substitutes_of_eval hinst.conclusion (r := mkEq E0 n0 G0 a1 b1 B0) rfl).symm.trans hconclEq
              simp only [mkEq, Preterm.applyArgs, Preterm.app.injEq] at hevC
              obtain ⟨⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hevC
              cases hpl with | cons hp0 hpl1 => cases hpl1 with | cons hp1 hpl2 => cases hpl2 with | cons hp2 hpl3 => cases hpl3 with | cons hp3 _ =>
              exact ⟨rfl, rfl, rfl, fitsBinder_regular_hasType hf0, fitsBinder_regular_hasType hf1,
                fitsBinder_regular_hasType hf3, fitsBinder_regular_hasType hf4,
                fitsBinder_regular_hasType hf5, fitsBinder_regular_hasType hf6,
                fitsBinder_regular_hasType hf7, fitsBinder_regular_hasType hf8,
                hp0, hp1, hp2, hp3⟩
            let w0 := rebaseEq hwf hg hhyps hctx hM hbound hΓ hstack p0
              (hAvoid.child (p := p0) List.mem_cons_self) hD.2.2.2.2.2.2.2.2.2.2.2.1
            Sigma.mk w0.1 (Sigma.mk (.theoremApp eqAlphaAxIdx
                [E, n, pushStack (scopeApart H Γ) stack, a0, b0, a, b, A0, A] [w0.2.1, p1, p2, p3])
              ⟨check_eqAlpha (hD.2.2.2.1.weakenContext _) (hD.2.2.2.2.1.weakenContext _)
                (hGnew.weakenContext _) (hD.2.2.2.2.2.1.weakenContext _)
                (hD.2.2.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.2.2.1.weakenContext _)
                (hD.2.2.2.2.2.2.2.2.1.weakenContext _) (hD.2.2.2.2.2.2.2.2.2.1.weakenContext _)
                (hD.2.2.2.2.2.2.2.2.2.2.1.weakenContext _) w0.2.2.down
                (hD.2.2.2.2.2.2.2.2.2.2.2.2.1.weakenContext _)
                (hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1.weakenContext _)
                (hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.weakenContext _)⟩)

/-! ## Section 5: Total Scoped Wrapper (`compileViaTMapInScope`, `compileViaTMapDummiesInScope`) -/

theorem pubCtx_append_replicate_bound (H n : Nat) :
    pubCtx H ++ (List.replicate n exprSortIdx).map Binder.bound = pubCtx (H + n) := by
  simp only [pubCtx, List.map_replicate, List.cons_append, ← List.replicate_add]

theorem worldHypReady_pubCtx_mono {n₁ n₂ : Nat} (hle : n₁ ≤ n₂) {f : Preterm}
    (hf : WorldHypReady (pubCtx n₁) f) : WorldHypReady (pubCtx n₂) f := by
  have heq : pubCtx n₁ ++ List.replicate (n₂ - n₁) (.bound exprSortIdx) = pubCtx n₂ := by
    rw [pubCtx_append_dummies, show n₁ + (n₂ - n₁) = n₂ by omega]
  rw [← heq]
  exact hf.weakenContext _

/-- **Total verified scoped Lean→MM0 wrapper**:
transports `deriv : LeanHypothetical.Derives env U (leanSeq Γ (eqJ l r A))` ONCE through
`LeanToMM0TMap.leanToMM0TMap`, runs `derivFromToAlphaDerivAux` + `elimAlphaDeriv`, shifts
dummies out of `[H + Γ.length + 1, base]`, rebases the base scope onto `scopeApart H Γ`,
and aligns `(l, r, A)` to produce a `CheckedW` for `judgmentApartInScope U H Γ l r A`. -/
def compileViaTMapInScope
    {env : VEnv} {U H base : Nat} {hs : List Term}
    (hreadyH : ∀ f ∈ hs, WorldHypReady (pubCtx H) f)
    {Γ : List VExpr} {l r A : VExpr}
    (hΓ : ArenaNDJSON.CtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hbound : scopeJudgmentBound H Γ l r A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq Γ (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    CheckedW (pubCtx base) hs (judgmentApartInScope U H Γ l r A) :=
  let tmap := leanToMM0TMap env U H hs hreadyH
  let c := ofCtx H Γ
  let dGSLT : DerivFrom (G_LeanAlpha (hypsJOfFacts H hs hreadyH)) (emptyFrame S_world)
      (fun _ => PEmpty) (tmap.transJ c (eqJ l r A)) :=
    tmap.transport (restrictCited deriv hAll) c
  let D := base - (H + Γ.length)
  have hBaseEq : H + Γ.length + D = base := by
    simp only [scopeJudgmentBound] at hbound; omega
  have htr : tmap.transJ c (eqJ l r A) =
      mkClaimJ (Γ := c.extraCtx ++ exprCtx H)
        (tEq (tNum U) c.scopeTerm (c.encExpr l) (c.encExpr r) (c.encExpr A)) :=
    c.inst_openJ_eqJ U l r A
  have hdsAllow : ∀ d ∈ List.replicate (Γ.length + D) exprSortIdx, DummyAllowedVal leanAlphaTheory d := by
    intro d hd
    rw [(List.mem_replicate.mp hd).2]
    exact (leanAlpha_dummyAllowed_iff exprSortIdx).mpr rfl
  have hCtxEq : pubCtx H ++ (List.replicate (Γ.length + D) exprSortIdx).map Binder.bound = pubCtx base := by
    rw [pubCtx_append_replicate_bound, show H + (Γ.length + D) = base by omega]
  have hGty : LHasType (pubCtx base) (scopeApart H Γ) scopeSortIdx :=
    scopeApart_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hΓ
  have hlty : LHasType (pubCtx base) (exprApartInScope H Γ l) exprSortIdx :=
    exprApartInScope_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hl
  have hrty : LHasType (pubCtx base) (exprApartInScope H Γ r) exprSortIdx :=
    exprApartInScope_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hr
  have hAty : LHasType (pubCtx base) (exprApartInScope H Γ A) exprSortIdx :=
    exprApartInScope_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hA
  have hconclTy : LHasType (pubCtx base) (judgmentApartInScope U H Γ l r A) claimHead.val.val :=
    hasType_applyArgs_of_fits td_eq
      (.cons (.regular (pubCtx_world_typed base))
        (.cons (.regular (hasType_num U))
          (.cons (.regular hGty)
            (.cons (.regular hlty)
              (.cons (.regular hrty)
                (.cons (.regular hAty) .nil))))))
  have hhypsTyped : ∀ h ∈ hs, ∃ s, Preterm.HasType leanAlphaTheory.termSignature (pubCtx H) h [] s :=
    fun h hm => ⟨claimSortIdx, derives_hasType_claim_of_worldHyp (hreadyH h hm)⟩
  have hhypsBelow : ∀ h ∈ hs, Preterm.VarsBelow (pubCtx H).length h :=
    fun h hm => (derives_hasType_claim_of_worldHyp (hreadyH h hm)).varsBelow
  have hrenInj : ∀ s₁ s₂ (v₁ : Var (c.extraCtx ++ exprCtx H) s₁) (v₂ : Var (c.extraCtx ++ exprCtx H) s₂),
      sameVar (renOfCtxToExt H D Γ s₁ v₁) (renOfCtxToExt H D Γ s₂ v₂) = true → sameVar v₁ v₂ = true := by
    intro s₁ s₂ v₁ v₂ h
    simp only [renOfCtxToExt] at h
    rw [sameVar_weakenBy] at h
    have hgo : ∀ {Δ₁ Δ₂ : Ctx (mm0Sig leanAlphaTheory)} (he : Δ₁ = Δ₂)
        (w₁ : Var (Δ₁ ++ exprCtx H) s₁) (w₂ : Var (Δ₁ ++ exprCtx H) s₂),
        sameVar ((congrArg (fun ctx => Var (ctx ++ exprCtx H) s₁) he) ▸ w₁)
          ((congrArg (fun ctx => Var (ctx ++ exprCtx H) s₂) he) ▸ w₂) = true →
        sameVar w₁ w₂ = true := by
      intro _ _ he _ _ hw; subst he; exact hw
    exact hgo (ofCtx_extraCtx H Γ) v₁ v₂ h
  have hrenTail : ∀ s (v : Var (exprCtx H) s),
      renOfCtxToExt H D Γ s (weakenBy (S := mm0Sig leanAlphaTheory) c.extraCtx s v) =
        weakenBy (S := mm0Sig leanAlphaTheory) (exprCtx D) s
          (weakenBy (S := mm0Sig leanAlphaTheory) (exprCtx Γ.length) s v) := by
    intro s v
    simp only [renOfCtxToExt]
    congr 1
    have hgo : ∀ {Δ₁ Δ₂ : Ctx (mm0Sig leanAlphaTheory)} (he : Δ₁ = Δ₂),
        (congrArg (fun ctx => Var (ctx ++ exprCtx H) s) he) ▸
          (weakenBy (S := mm0Sig leanAlphaTheory) Δ₁ s v) =
          weakenBy (S := mm0Sig leanAlphaTheory) Δ₂ s v := by
      intro _ _ he; subst he; rfl
    exact hgo (ofCtx_extraCtx H Γ)
  let ad0 : AlphaDeriv leanAlphaTheory (pubCtx H ++ (List.replicate (Γ.length + D) exprSortIdx).map Binder.bound)
      hs (judgmentApartInScope U H Γ l r A) :=
    derivFromToAlphaDerivAux leanAlphaTheory_tableWF leanAlphaTheory_binderSortsNonFree
      (pubCtx_ground H) (pubCtxReading H) regBijective_world (fun () => rfl)
      regOf_world (pubCtx_regOf_spec H) hhypsBelow hhypsTyped (hypsJOfFacts_forall2 H hs hreadyH)
      dGSLT claimHead c.extraCtx
      (tEq (tNum U) c.scopeTerm (c.encExpr l) (c.encExpr r) (c.encExpr A)) htr
      (List.replicate (Γ.length + D) exprSortIdx)
      (exprCtx D ++ (exprCtx Γ.length ++ exprCtx H))
      (envPubScope H Γ.length D) (varOfPubScope H Γ.length D)
      (fun s v => weakenBy (S := mm0Sig leanAlphaTheory) (exprCtx D) s
        (weakenBy (S := mm0Sig leanAlphaTheory) (exprCtx Γ.length) s v))
      (renOfCtxToExt H D Γ)
      (varOfPubScope_spec H Γ.length D) hdsAllow
      (hCtxEq.symm ▸ pubCtx_wf base)
      (hCtxEq.symm ▸ hBaseEq.symm ▸ pubCtxScopeReading H Γ.length D)
      (readsTerm_envPub_to_envPubScope H Γ.length D)
      hrenInj hrenTail
      (judgmentApartInScope U H Γ l r A)
      (hCtxEq.symm ▸ hconclTy)
      (readsTerm_judgmentApartInScope U H D hΓ hl hr hA)
  let ad : AlphaDeriv leanAlphaTheory (pubCtx base) hs (judgmentApartInScope U H Γ l r A) :=
    hCtxEq ▸ ad0
  have hreadyBase : ∀ f ∈ hs, WorldHypReady (pubCtx base) f := fun f hf =>
    worldHypReady_pubCtx_mono (by simp [scopeJudgmentBound] at hbound; omega) (hreadyH f hf)
  let w := elimAlphaDeriv (pubCtx_wf base) (pubCtx_ground base) hreadyBase ad 0 (extCtx_zero _).symm
  let eq0 := w.asEq
  let M := eq0.1
  let r0 := eq0.2.2 M le_rfl
  have hM : base + 1 ≤ M := by
    have h0 := eq0.2.1.down
    simpa [extCtx_zero, pubCtx] using h0
  let k1 := r0.1
  let S := H + Γ.length + 1
  have hr0_pub : LChecks (pubCtx (base + k1)) hs r0.2.1
      (mkEq world (num U) (canonAt M [] (scopeApart H Γ))
        (canonAt M [] (exprApartInScope H Γ l))
        (canonAt M [] (exprApartInScope H Γ r))
        (canonAt M [] (exprApartInScope H Γ A))) := by
    have hEqCtx : extCtx (extCtx (pubCtx base) 0) k1 = pubCtx (base + k1) := by
      rw [extCtx_zero, extCtx, pubCtx_append_dummies]
    exact lchecks_ctx_eq hEqCtx r0.2.2.down
  have hhypsS : ∀ h ∈ hs, Preterm.VarsBelow S h := fun h hm =>
    have hhb : Preterm.VarsBelow (H + 1) h := by simpa [pubCtx] using hhypsBelow h hm
    varsBelow_mono (by omega) hhb
  let pfShift := shiftProof (shiftVar S D) r0.2.1
  have hShiftEq : renameVars (shiftVar S D)
      (mkEq world (num U) (canonAt M [] (scopeApart H Γ))
        (canonAt M [] (exprApartInScope H Γ l))
        (canonAt M [] (exprApartInScope H Γ r))
        (canonAt M [] (exprApartInScope H Γ A))) =
      mkEq world (num U) (canonAt (M + D) [] (scopeApart H Γ))
        (canonAt (M + D) [] (exprApartInScope H Γ l))
        (canonAt (M + D) [] (exprApartInScope H Γ r))
        (canonAt (M + D) [] (exprApartInScope H Γ A)) := by
    have hW : renameVars (shiftVar S D) world = world := by
      simp [world, renameVars, shiftVar_lt (by omega : 0 < S)]
    have hN : renameVars (shiftVar S D) (num U) = num U :=
      renameVars_id_of_eq fun v hv => absurd ((occurs_iff_pretermOccurs v _).mpr hv)
        (not_occurs_of_allVarsIn_ge (allVarsIn_num 0 0 U) (Nat.zero_le v))
    have hG := renameVars_shiftVar_canonAt (S := S) (D := D) M [] (scopeApart H Γ)
      (by omega) (fun _ h => by simp at h) (scopeApart_freeVarsBelow hΓ)
    have hL := renameVars_shiftVar_canonAt (S := S) (D := D) M [] (exprApartInScope H Γ l)
      (by omega) (fun _ h => by simp at h) (exprApartInScope_freeVarsBelow hl)
    have hR := renameVars_shiftVar_canonAt (S := S) (D := D) M [] (exprApartInScope H Γ r)
      (by omega) (fun _ h => by simp at h) (exprApartInScope_freeVarsBelow hr)
    have hT := renameVars_shiftVar_canonAt (S := S) (D := D) M [] (exprApartInScope H Γ A)
      (by omega) (fun _ h => by simp at h) (exprApartInScope_freeVarsBelow hA)
    simp only [mkEq, Preterm.applyArgs, renameVars, hW, hN, hG, hL, hR, hT, List.map_nil]
  let kShift := k1 + D
  have hShiftChk : LChecks (pubCtx (base + kShift)) hs pfShift
      (mkEq world (num U) (canonAt (M + D) [] (scopeApart H Γ))
        (canonAt (M + D) [] (exprApartInScope H Γ l))
        (canonAt (M + D) [] (exprApartInScope H Γ r))
        (canonAt (M + D) [] (exprApartInScope H Γ A))) := by
    have h := shiftProof_checks (S := S) (D := D) (n := base + k1) (by omega) hhypsS hr0_pub
    rw [hShiftEq, show base + k1 + D = base + kShift by omega] at h
    exact h
  have hShiftAvoid : ProofAvoids (H + Γ.length + 1) (base + 1) pfShift := by
    have h := shiftProof_avoids S D r0.2.1
    have hsd : S + D = base + 1 := by simp only [S]; omega
    rwa [hsd] at h
  have hreadyShift : ∀ f ∈ hs, WorldHypReady (pubCtx (base + kShift)) f := fun f hf =>
    worldHypReady_pubCtx_mono (by simp [scopeJudgmentBound] at hbound; omega) (hreadyH f hf)
  let wReb := rebaseEq (pubCtx_wf (base + kShift)) (pubCtx_ground (base + kShift)) hreadyShift
    ⟨kShift, rfl⟩ (by omega) (by simp [scopeJudgmentBound] at hbound; omega) hΓ
    (stack := []) (fun _ h => by simp at h) pfShift hShiftAvoid hShiftChk
  -- Align `(canonAt (M + D) [] tl, tr, tA)` back to `(tl, tr, tA)` keeping `scopeApart H Γ` untouched
  let maxDepth := max (binderDepthOf (exprApartInScope H Γ l))
    (max (binderDepthOf (exprApartInScope H Γ r)) (binderDepthOf (exprApartInScope H Γ A)))
  let kTot := max (kShift + wReb.1) ((M + D) - base + maxDepth)
  have hRebTot : LChecks (extCtx (pubCtx base) kTot) hs wReb.2.1
      (mkEq world (num U) (scopeApart H Γ)
        (canonAt (M + D) [] (exprApartInScope H Γ l))
        (canonAt (M + D) [] (exprApartInScope H Γ r))
        (canonAt (M + D) [] (exprApartInScope H Γ A))) := by
    have h0 : LChecks (extCtx (pubCtx base) (kShift + wReb.1)) hs wReb.2.1
        (mkEq world (num U) (scopeApart H Γ)
          (canonAt (M + D) [] (exprApartInScope H Γ l))
          (canonAt (M + D) [] (exprApartInScope H Γ r))
          (canonAt (M + D) [] (exprApartInScope H Γ A))) := by
      have h1 := wReb.2.2.down
      have hEq : extCtx (pubCtx (base + kShift)) wReb.1 = extCtx (pubCtx base) (kShift + wReb.1) := by
        rw [extCtx, extCtx, pubCtx_append_dummies, pubCtx_append_dummies, Nat.add_assoc]
      exact lchecks_ctx_eq hEq h1
    exact extCtx_lchecks_mono (by simp only [kTot]; exact Nat.le_max_left _ _) h0
  have hlc : LHasType (extCtx (pubCtx base) kTot) (canonAt (M + D) [] (exprApartInScope H Γ l)) exprSortIdx :=
    canonAt_hasType_expr (d := M + D) (k := kTot) (env := []) (pubCtx_wf base)
      (by simp [pubCtx]; omega) (fun _ h => by simp at h) (fun _ h => by simp at h)
      (by simp [pubCtx, kTot, maxDepth]; omega) hlty
  have hrc : LHasType (extCtx (pubCtx base) kTot) (canonAt (M + D) [] (exprApartInScope H Γ r)) exprSortIdx :=
    canonAt_hasType_expr (d := M + D) (k := kTot) (env := []) (pubCtx_wf base)
      (by simp [pubCtx]; omega) (fun _ h => by simp at h) (fun _ h => by simp at h)
      (by simp [pubCtx, kTot, maxDepth]; omega) hrty
  have hAc : LHasType (extCtx (pubCtx base) kTot) (canonAt (M + D) [] (exprApartInScope H Γ A)) exprSortIdx :=
    canonAt_hasType_expr (d := M + D) (k := kTot) (env := []) (pubCtx_wf base)
      (by simp [pubCtx]; omega) (fun _ h => by simp at h) (fun _ h => by simp at h)
      (by simp [pubCtx, kTot, maxDepth]; omega) hAty
  let wAlign := eqAlignWitness (extCtx_wellFormed (pubCtx_wf base) kTot)
    (extCtx_groundRegular (pubCtx_ground base) kTot)
    ((pubCtx_world_typed base).weakenContext _) ((hasType_num U).weakenContext _) (hGty.weakenContext _)
    hlc hrc hAc (hlty.weakenContext _) (hrty.weakenContext _) (hAty.weakenContext _)
    (canonEq_canonAt_self_expr (pubCtx_wf base) (varsBelow_mono (by simp [pubCtx]; omega) hlty.varsBelow) hlty)
    (canonEq_canonAt_self_expr (pubCtx_wf base) (varsBelow_mono (by simp [pubCtx]; omega) hrty.varsBelow) hrty)
    (canonEq_canonAt_self_expr (pubCtx_wf base) (varsBelow_mono (by simp [pubCtx]; omega) hAty.varsBelow) hAty)
    wReb.2.1 hRebTot
  Sigma.mk (kTot + wAlign.1) (Sigma.mk wAlign.2.1
    ⟨lchecks_ctx_eq (extCtx_add (pubCtx base) kTot wAlign.1) wAlign.2.2.down⟩)

/-- Executable scoped compiler returning `(compactedProof, numDummies)`. -/
def compileViaTMapDummiesInScope
    {env : VEnv} {U H base : Nat} {hs : List Term}
    (hreadyH : ∀ f ∈ hs, WorldHypReady (pubCtx H) f)
    {Γ : List VExpr} {l r A : VExpr}
    (hΓ : ArenaNDJSON.CtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hbound : scopeJudgmentBound H Γ l r A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq Γ (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    Kernel.ProofWitness × Nat :=
  let res := compileViaTMapInScope hreadyH hΓ hl hr hA hbound deriv hAll
  DummyCompaction.compactProofWitness (pubCtx base).length res.2.1

/-- Soundness (`ProofWitness.Checks`) of `compileViaTMapDummiesInScope` at `pubCtx (base + numDummies)`. -/
theorem compileViaTMapInScope_checks
    {env : VEnv} {U H base : Nat} {hs : List Term}
    (hreadyH : ∀ f ∈ hs, WorldHypReady (pubCtx H) f)
    {Γ : List VExpr} {l r A : VExpr}
    (hΓ : ArenaNDJSON.CtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hbound : scopeJudgmentBound H Γ l r A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq Γ (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    let (pf, numDummies) := compileViaTMapDummiesInScope hreadyH hΓ hl hr hA hbound deriv hAll
    LChecks (pubCtx (base + numDummies)) hs pf (judgmentApartInScope U H Γ l r A) := by
  dsimp only [compileViaTMapDummiesInScope]
  set res := compileViaTMapInScope hreadyH hΓ hl hr hA hbound deriv hAll
  have hregDeps : ∀ (i sr : Nat) (deps : Finset Nat),
      (pubCtx base)[i]? = some (Binder.regular sr deps) → ∀ d ∈ deps, d < (pubCtx base).length := by
    intro i sr deps hi d hd
    cases i with
    | zero =>
        simp only [pubCtx, List.getElem?_cons_zero, Option.some.injEq] at hi
        cases hi; exact absurd hd (Finset.notMem_empty d)
    | succ j =>
        simp only [pubCtx, List.getElem?_cons_succ, List.getElem?_replicate] at hi
        split at hi <;> cases hi
  have hhypsVB : ∀ h ∈ hs, Preterm.VarsBelow (pubCtx base).length h := fun h hm =>
    (derives_hasType_claim_of_worldHyp
      (worldHypReady_pubCtx_mono (by simp [scopeJudgmentBound] at hbound; omega) (hreadyH h hm))).varsBelow
  have hconclVB : Preterm.VarsBelow (pubCtx base).length (judgmentApartInScope U H Γ l r A) :=
    (hasType_applyArgs_of_fits td_eq
      (.cons (.regular (pubCtx_world_typed base))
        (.cons (.regular (hasType_num U))
          (.cons (.regular (scopeApart_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hΓ))
            (.cons (.regular (exprApartInScope_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hl))
              (.cons (.regular (exprApartInScope_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hr))
                (.cons (.regular (exprApartInScope_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hA)) .nil))))))).varsBelow
  have hchk0 : Kernel.ProofWitness.Checks leanAlphaTheory.termSignature (fun _ => none)
      leanAlphaTheory.theoremSignature (DummyCompaction.extCtxS (pubCtx base) exprSortIdx res.1)
      hs res.2.1 (judgmentApartInScope U H Γ l r A) := by
    simpa [extCtx, DummyCompaction.extCtxS] using res.2.2.down
  have hcmp := DummyCompaction.compactProofWitness_checks hregDeps hhypsVB hconclVB hchk0
  simpa [LChecks, DummyCompaction.extCtxS, pubCtx_append_dummies] using hcmp

/-- Executable `ProofWitness.check = true` guarantee for `compileViaTMapDummiesInScope`. -/
theorem compileViaTMapInScope_check_eq_true
    {env : VEnv} {U H base : Nat} {hs : List Term}
    (hreadyH : ∀ f ∈ hs, WorldHypReady (pubCtx H) f)
    {Γ : List VExpr} {l r A : VExpr}
    (hΓ : ArenaNDJSON.CtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hbound : scopeJudgmentBound H Γ l r A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq Γ (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    let (pf, numDummies) := compileViaTMapDummiesInScope hreadyH hΓ hl hr hA hbound deriv hAll
    Kernel.ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
      leanAlphaTheory.theoremSignature (pubCtx (base + numDummies)) hs pf
      (judgmentApartInScope U H Γ l r A) = true := by
  have h := compileViaTMapInScope_checks hreadyH hΓ hl hr hA hbound deriv hAll
  exact (Kernel.ProofWitness.check_iff leanAlphaTheory.termSignature (fun _ => none)
    leanAlphaTheory.theoremSignature _ hs _ (judgmentApartInScope U H Γ l r A)).mpr h

/-- Literal derivability in `leanAlphaTheory` (`GSLTQuotient.Literal`). -/
theorem compileViaTMapInScope_derives
    {env : VEnv} {U H base : Nat} {hs : List Term}
    (hreadyH : ∀ f ∈ hs, WorldHypReady (pubCtx H) f)
    {Γ : List VExpr} {l r A : VExpr}
    (hΓ : ArenaNDJSON.CtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hbound : scopeJudgmentBound H Γ l r A ≤ base)
    (deriv : LeanHypothetical.Derives env U (leanSeq Γ (eqJ l r A)))
    (hAll : AllCitedInFacts hs deriv) :
    GSLTQuotient.Literal leanAlphaTheory (pubCtx base) hs (judgmentApartInScope U H Γ l r A) := by
  set res := compileViaTMapInScope hreadyH hΓ hl hr hA hbound deriv hAll
  have hder : LDerives (pubCtx base ++ (List.replicate res.1 exprSortIdx).map Binder.bound) hs
      (judgmentApartInScope U H Γ l r A) := by
    simpa [extCtx, List.map_replicate] using res.toDerives
  exact (GSLTQuotient.literal_iff leanAlphaTheory_tableWF (pubCtx_wf base)
    (fun h hm => (derives_hasType_claim_of_worldHyp
      (worldHypReady_pubCtx_mono (by simp [scopeJudgmentBound] at hbound; omega) (hreadyH h hm))).varsBelow)
    (hasType_applyArgs_of_fits td_eq
      (.cons (.regular (pubCtx_world_typed base))
        (.cons (.regular (hasType_num U))
          (.cons (.regular (scopeApart_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hΓ))
            (.cons (.regular (exprApartInScope_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hl))
              (.cons (.regular (exprApartInScope_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hr))
                (.cons (.regular (exprApartInScope_hasType_pubCtx (by simp [scopeJudgmentBound] at hbound; omega) hA)) .nil))))))).varsBelow).mpr
    ⟨List.replicate res.1 exprSortIdx, fun d hd => by
      rw [(List.mem_replicate.mp hd).2]; exact (leanAlpha_dummyAllowed_iff exprSortIdx).mpr rfl, hder⟩

#print axioms compileViaTMapInScope
#print axioms compileViaTMapInScope_checks
#print axioms compileViaTMapInScope_check_eq_true
#print axioms compileViaTMapInScope_derives

end Mettapedia.Languages.MM0.LeanLogic.ScopeRebase
