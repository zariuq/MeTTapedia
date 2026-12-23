module

public import Mettapedia.Logic.SaturatedModels.OrderedCompletionReflected

/-!
# Direct Zero-Trust Reflected Ordered-Completion, Extra-Variable Min-Const Normalization,
# and Σ₀-Definable Subalgebra Infinitude

Extends `OrderedCompletionReflected` with pure mathematical theorems enabling **direct,
hint-free reflected certification** of arbitrary finite KBO/LPO ordered completions:

1. **Minimum-Constant Ground Normalization for Extra-Variable Equations**:
   `IsMinConst O cMin`, proved for both KBO (`kbo_isMinConst`) and LPO (`lpo_isMinConst`),
   giving `notRootReducibleByMin`, `isNormalBoolMin_sound`, `normGroundMin_sound`, and
   `checkGroundDirectDiseq_sound` — exact and sound even when equations contain extra
   variables on both sides (such as `m(X2, X2) = m(m(X1, X1), m(X0, X0))`).
2. **Active-Direction Critical-Pair Pruning & Direct Open-Rewriting Joinability**:
   `activeSymEqs`, `activeExtendedCriticalPairs`, `orientedRules`, `normOpen`,
   `checkDirectJoin`, and `verifyOrderedModelDirect_sound`. Every pruned orientation has an
   unsatisfiable ordering constraint `gtC`, and every open rewrite step uses only strictly
   oriented rules, yielding `Confluent (GroundOrderedStep E O) ∧ Nonempty (TermModel E) ∧
   Models (E₀ ++ D₀) (TermModel E)` with ZERO trusted producer hints.
3. **Σ₀-Definable Original-Subalgebra Infinitude (`origSubalgebra_infinite_of_sigma0_ray`)**:
   If a `checkPumpingRayMin`-certified infinite ray over an extended signature `σ' ⊇ σ₀`
   uses an original function symbol `pf = inc.mapFunc pf₀` and has its base `c0` and every
   sibling `sibs i` (`i ≠ pos`) ground-joinable in `TermModel E` to lifted `σ₀`-terms,
   then the **`Σ₀`-generated subalgebra** `OrigGeneratedCarrier inc (TermModel E)` is
   **necessarily infinite** — even when the original theory also admits finite models!
4. **Generic `Fin`-Indexed Signatures (`DynSig`) & Computable Admissibility Builders**:
   `mkKBOSpec?`, `mkLPOSpec?`, `checkMinConstKBO`, and `checkMinConstLPO`, allowing any
   concrete finite signature and KBO/LPO specification to be validated with zero guessed
   orientation metadata.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.OrderedDirect

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.LP.ClauseModels
open Mettapedia.Logic.Relation
open Mettapedia.Logic.SaturatedModels
open Mettapedia.Logic.SaturatedModels.Ordered
open Mettapedia.Logic.SaturatedModels.TermOrders
open Mettapedia.Logic.SaturatedModels.OrderedCompletion
open Mettapedia.Logic.SaturatedModels.OrderedReflected
open _root_.Relation (ReflTransGen)

section DirectOps

variable {σ : LPSignature}

/-! ## Section 1: Minimum-Constant Extra-Variable Normalization & Normal-Form Checker -/

/-- A constant `cMin` is minimum in `O` if every ground term is either `.const cMin` or strictly larger. -/
def IsMinConst (O : TotalGroundOrder σ) (cMin : σ.constants) : Prop :=
  ∀ g : GroundTerm σ, g = .const cMin ∨ O.lt (.const cMin) g

/-- Under any LPO, a constant with strictly smallest precedence among all symbols is minimum. -/
theorem lpo_isMinConst (spec : LPOSpec σ) (cMin : σ.constants)
    (hmin : ∀ s : SymId σ, s ≠ .inl cMin → spec.prec (.inl cMin) < spec.prec s) :
    IsMinConst spec.toTotalGroundOrder cMin := by
  intro g
  cases g with
  | const d =>
      by_cases h : d = cMin
      · exact Or.inl (congrArg GroundTerm.const h)
      · right
        show lpoGroundGt spec (.const d) (.const cMin)
        unfold lpoGroundGt
        exact hmin (.inl d) (fun heq => h (Sum.inl.inj heq))
  | app f as =>
      right
      show lpoGroundGt spec (.app f as) (.const cMin)
      unfold lpoGroundGt
      right
      exact hmin (.inr f) (by intro h; cases h)

/-- Under any KBO, a constant of weight `w0` with strictly smallest precedence among all symbols is minimum. -/
theorem kbo_isMinConst (spec : KBOSpec σ) (cMin : σ.constants)
    (hw : spec.symWeight (.inl cMin) = spec.w0)
    (hmin : ∀ s : SymId σ, s ≠ .inl cMin → spec.prec (.inl cMin) < spec.prec s) :
    IsMinConst spec.toTotalGroundOrder cMin := by
  intro g
  have hge := spec.w0_le_groundWeight g
  cases g with
  | const d =>
      by_cases h : d = cMin
      · exact Or.inl (congrArg GroundTerm.const h)
      · right
        show kboGroundGt spec (.const d) (.const cMin)
        unfold kboGroundGt
        simp only [KBOSpec.groundWeight] at hge ⊢
        rw [hw]
        by_cases hgt : spec.w0 < spec.symWeight (.inl d)
        · exact Or.inl hgt
        · right
          exact ⟨by omega, hmin (.inl d) (fun heq => h (Sum.inl.inj heq))⟩
  | app f as =>
      right
      show kboGroundGt spec (.app f as) (.const cMin)
      unfold kboGroundGt
      simp only [KBOSpec.groundWeight] at hge ⊢
      rw [hw]
      by_cases hgt : spec.w0 < spec.symWeight (.inr f) + ∑ i, spec.groundWeight (as i)
      · exact Or.inl hgt
      · right
        exact ⟨by omega, hmin (.inr f) (by intro h; cases h)⟩

/-- Context monotonicity extended to reflexive-or-strict comparison on `Fin n → GroundTerm σ`. -/
private theorem groundTerm_app_le_of_args_le (O : TotalGroundOrder σ)
    (f : σ.functionSymbols) (as bs : Fin (σ.functionArity f) → GroundTerm σ)
    (hle : ∀ i, as i = bs i ∨ O.lt (as i) (bs i)) :
    GroundTerm.app f as = GroundTerm.app f bs ∨ O.lt (.app f as) (.app f bs) := by
  suffices h : ∀ k : ℕ, k ≤ σ.functionArity f →
      let cur : Fin (σ.functionArity f) → GroundTerm σ := fun i => if i.val < k then bs i else as i
      GroundTerm.app f as = GroundTerm.app f cur ∨ O.lt (.app f as) (.app f cur) by
    have hfull := h (σ.functionArity f) le_rfl
    have heq : (fun i : Fin (σ.functionArity f) => if i.val < σ.functionArity f then bs i else as i) = bs := by
      funext i; simp [i.isLt]
    simpa [heq] using hfull
  intro k hk
  induction k with
  | zero =>
      left; simp
  | succ m ih =>
      have ih' := ih (by omega)
      let curM : Fin (σ.functionArity f) → GroundTerm σ := fun i => if i.val < m then bs i else as i
      let curS : Fin (σ.functionArity f) → GroundTerm σ := fun i => if i.val < m + 1 then bs i else as i
      let pos : Fin (σ.functionArity f) := ⟨m, hk⟩
      have hupd : Function.update curM pos (bs pos) = curS := by
        funext i
        by_cases hi : i = pos
        · subst hi; simp [curS, pos]
        · have hne : i.val ≠ m := fun heq => hi (Fin.ext heq)
          simp only [Function.update_of_ne hi, curM, curS]
          have hiff : (i.val < m) ↔ (i.val < m + 1) := by omega
          simp [hiff]
      have hcurM_pos : curM pos = as pos := by simp [curM, pos]
      have hstep : GroundTerm.app f curM = GroundTerm.app f curS ∨ O.lt (.app f curM) (.app f curS) := by
        rcases hle pos with heq | hlt
        · left; congr 1; rw [← hupd, ← heq, ← hcurM_pos, Function.update_eq_self]
        · right
          have hctx : GroundCtx.fill (.app f curM pos .hole) (as pos) = .app f curM := by
            simp [GroundCtx.fill, ← hcurM_pos]
          have hctx2 : GroundCtx.fill (.app f curM pos .hole) (bs pos) = .app f curS := by
            simp [GroundCtx.fill, hupd]
          rw [← hctx, ← hctx2]
          exact O.ctx_mono (.app f curM pos .hole) hlt
      rcases ih' with heq1 | hlt1
      · rwa [heq1]
      · rcases hstep with heq2 | hlt2
        · right; rwa [← heq2]
        · right; exact O.trans hlt1 hlt2

/-- Pointwise monotonicity of `Grounding.groundTerm` under any `TotalGroundOrder`. -/
theorem groundTerm_le_of_pointwise (O : TotalGroundOrder σ)
    {γ₁ γ₂ : Grounding σ} (hle : ∀ x, γ₁ x = γ₂ x ∨ O.lt (γ₁ x) (γ₂ x)) :
    ∀ t : Term σ, γ₁.groundTerm t = γ₂.groundTerm t ∨ O.lt (γ₁.groundTerm t) (γ₂.groundTerm t)
  | .var x => hle x
  | .const _ => Or.inl rfl
  | .app f ts =>
      groundTerm_app_le_of_args_le O f _ _ fun i => groundTerm_le_of_pointwise O hle (ts i)

/-- Evaluate a term under ground environment `env`, substituting `.const cMin` for any unbound variable. -/
def applyGroundEnvMin [DecidableEq σ.vars] (cMin : σ.constants)
    (env : List (σ.vars × GroundTerm σ)) : Term σ → GroundTerm σ
  | .var x => (envLookup env x).getD (.const cMin)
  | .const c => .const c
  | .app f ts => .app f fun i => applyGroundEnvMin cMin env (ts i)

/-- The grounding induced by `(cMin, env)`. -/
def groundingOfEnvMin [DecidableEq σ.vars] (cMin : σ.constants)
    (env : List (σ.vars × GroundTerm σ)) : Grounding σ :=
  fun x => (envLookup env x).getD (.const cMin)

theorem applyGroundEnvMin_eq_groundTerm [DecidableEq σ.vars] (cMin : σ.constants)
    (env : List (σ.vars × GroundTerm σ)) (t : Term σ) :
    applyGroundEnvMin cMin env t = (groundingOfEnvMin cMin env).groundTerm t := by
  induction t with
  | var _ => rfl
  | const _ => rfl
  | app f ts ih =>
      simp only [applyGroundEnvMin, Grounding.groundTerm]
      congr 1; funext i; exact ih i

/-- Exact root non-reducibility checker using `cMin` for extra variables:
    sound EVEN when `eq.right` has variables absent from `eq.left`! -/
def notRootReducibleByMin [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (gtBool : GroundTerm σ → GroundTerm σ → Bool) (cMin : σ.constants)
    (eq : Equation σ) (u : GroundTerm σ) : Bool :=
  match matchGroundAux eq.left u [] with
  | none => true
  | some env => !gtBool u (applyGroundEnvMin cMin env eq.right)

/-- Computable ground normal-form checker using `cMin` for extra-variable equations. -/
def isNormalBoolMin [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (E : List (Equation σ)) (gtBool : GroundTerm σ → GroundTerm σ → Bool) (cMin : σ.constants) :
    GroundTerm σ → Bool
  | .const c => (symEqsList E).all fun eq => notRootReducibleByMin gtBool cMin eq (.const c)
  | .app f as =>
      ((symEqsList E).all fun eq => notRootReducibleByMin gtBool cMin eq (.app f as)) &&
      (List.finRange _).all fun i => isNormalBoolMin E gtBool cMin (as i)

theorem notRootReducibleByMin_sound
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {O : TotalGroundOrder σ} {gtBool : GroundTerm σ → GroundTerm σ → Bool}
    (hgt : ∀ u v, gtBool u v = true ↔ O.lt v u)
    {cMin : σ.constants} (hmin : IsMinConst O cMin)
    {eq : Equation σ} {u : GroundTerm σ}
    (hok : notRootReducibleByMin gtBool cMin eq u = true)
    (γ : Grounding σ) (hu : γ.groundTerm eq.left = u) :
    ¬ O.lt (γ.groundTerm eq.right) u := by
  obtain ⟨env, hmatch, hagr, _, _⟩ :=
    matchGroundAux_complete eq.left u [] hu (fun _ _ h => by cases h)
  simp only [notRootReducibleByMin, hmatch, Bool.not_eq_true'] at hok
  have hle_pt : ∀ x, groundingOfEnvMin cMin env x = γ x ∨ O.lt (groundingOfEnvMin cMin env x) (γ x) := by
    intro x
    unfold groundingOfEnvMin
    cases hl : envLookup env x with
    | none => exact (hmin (γ x)).imp Eq.symm id
    | some g => exact Or.inl (hagr x g hl).symm
  have hle_rhs := groundTerm_le_of_pointwise O hle_pt eq.right
  rw [← applyGroundEnvMin_eq_groundTerm] at hle_rhs
  intro hlt
  have hlt_min : O.lt (applyGroundEnvMin cMin env eq.right) u := by
    rcases hle_rhs with heq | hlt2
    · rwa [heq]
    · exact O.trans hlt2 hlt
  exact Bool.noConfusion (((hgt u _).mpr hlt_min).symm.trans hok)

theorem isNormalBoolMin_sound
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {E : List (Equation σ)} {O : TotalGroundOrder σ}
    {gtBool : GroundTerm σ → GroundTerm σ → Bool}
    (hgt : ∀ u v, gtBool u v = true ↔ O.lt v u)
    {cMin : σ.constants} (hmin : IsMinConst O cMin)
    {t : GroundTerm σ} (hnorm : isNormalBoolMin E gtBool cMin t = true) :
    IsNormal (GroundOrderedStep {e | e ∈ E} O) t := by
  intro v ⟨eq, heq, γ, c, hlt, ht, hv⟩
  clear hv
  have hmem : eq ∈ symEqsList E := (mem_symEqsList_iff E eq).mpr heq
  induction c generalizing t with
  | hole =>
      simp only [GroundCtx.fill_hole] at ht
      have hall : ∀ e ∈ symEqsList E, notRootReducibleByMin gtBool cMin e t = true := by
        cases t with
        | const _ => exact List.all_eq_true.mp hnorm
        | app _ _ =>
            simp only [isNormalBoolMin, Bool.and_eq_true] at hnorm
            exact List.all_eq_true.mp hnorm.1
      exact notRootReducibleByMin_sound hgt hmin (hall eq hmem) γ ht.symm (ht ▸ hlt)
  | app f args pos inner ih =>
      simp only [GroundCtx.fill] at ht
      subst ht
      simp only [isNormalBoolMin, Bool.and_eq_true, List.all_eq_true] at hnorm
      have hsub := hnorm.2 pos (List.mem_finRange pos)
      simp only [Function.update_self] at hsub
      exact ih hsub rfl

/-- Try one root ground-ordered step using an equation from `eqs`, binding extra vars to `cMin`. -/
def gstepRootMin [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (gtBool : GroundTerm σ → GroundTerm σ → Bool) (cMin : σ.constants) :
    List (Equation σ) → GroundTerm σ → Option (GroundTerm σ)
  | [], _ => none
  | eq :: rest, t =>
      match matchGroundAux eq.left t [] with
      | some env =>
          let r := applyGroundEnvMin cMin env eq.right
          if gtBool t r then some r else gstepRootMin gtBool cMin rest t
      | none => gstepRootMin gtBool cMin rest t

private theorem matchGroundAux_sound_ext
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (cMin : σ.constants) :
    ∀ (pat : Term σ) (t : GroundTerm σ) (acc env : List (σ.vars × GroundTerm σ)),
      matchGroundAux pat t acc = some env →
      (∀ x g, envLookup acc x = some g → envLookup env x = some g) ∧
      (∀ x, varOccurs x pat → ∃ g, envLookup env x = some g) ∧
      applyGroundEnvMin cMin env pat = t := by
  intro pat
  induction pat with
  | var x =>
      intro t acc env hm
      simp only [matchGroundAux] at hm
      cases hl : envLookup acc x with
      | none =>
          rw [hl] at hm; cases hm
          refine ⟨fun y g hy => ?_, fun y hy => ?_, by simp [applyGroundEnvMin, envLookup]⟩
          · have hne : x ≠ y := fun h => by subst h; rw [hl] at hy; cases hy
            simp [envLookup, hne, hy]
          · simp [varOccurs] at hy; subst hy; exact ⟨t, by simp [envLookup]⟩
      | some g0 =>
          rw [hl] at hm
          by_cases hge : gtermEq g0 t = true
          · simp only [hge, ↓reduceIte, Option.some.injEq] at hm
            subst hm
            have hg0 : g0 = t := gtermEq_iff.mp hge
            subst hg0
            refine ⟨fun _ _ h => h, fun y hy => ?_, by simp [applyGroundEnvMin, hl]⟩
            simp [varOccurs] at hy; subst hy; exact ⟨g0, hl⟩
          · simp [hge] at hm
  | const c =>
      intro t acc env hm
      cases t with
      | const d =>
          simp only [matchGroundAux] at hm
          by_cases hcd : c = d
          · subst hcd; simp only [↓reduceIte, Option.some.injEq] at hm; subst hm
            exact ⟨fun _ _ h => h, (fun _ hx => by cases hx), rfl⟩
          · simp [hcd] at hm
      | app _ _ => simp [matchGroundAux] at hm
  | app f ts ih =>
      intro t acc env hm
      cases t with
      | const _ => simp [matchGroundAux] at hm
      | app g as =>
          simp only [matchGroundAux] at hm
          by_cases hf : f = g
          · subst hf
            simp only [↓reduceDIte] at hm
            have hfold : ∀ (idxs : List (Fin (σ.functionArity f))) (e0 e1 : List (σ.vars × GroundTerm σ)),
                idxs.foldlM (fun acc' i => matchGroundAux (ts i) (as i) acc') e0 = some e1 →
                (∀ x g, envLookup e0 x = some g → envLookup e1 x = some g) ∧
                (∀ i ∈ idxs,
                  (∀ x, varOccurs x (ts i) → ∃ g, envLookup e1 x = some g) ∧
                  applyGroundEnvMin cMin e1 (ts i) = as i) := by
              intro idxs
              induction idxs with
              | nil =>
                  intro e0 e1 h0
                  simp only [List.foldlM_nil, pure, Option.some.injEq] at h0
                  subst h0
                  exact ⟨fun _ _ h => h, fun _ h => by cases h⟩
              | cons hd tl ihtl =>
                  intro e0 e1 h0
                  simp only [List.foldlM_cons] at h0
                  cases h1 : matchGroundAux (ts hd) (as hd) e0 with
                  | none => rw [h1] at h0; cases h0
                  | some mid =>
                      rw [h1] at h0
                      obtain ⟨hext1, hdom1, happ1⟩ := ih hd (as hd) e0 mid h1
                      obtain ⟨hext2, htl⟩ := ihtl mid e1 h0
                      refine ⟨fun x g hx => hext2 x g (hext1 x g hx), fun i hi => ?_⟩
                      rcases List.mem_cons.mp hi with rfl | hmem
                      · refine ⟨fun x hx => ?_, ?_⟩
                        · obtain ⟨g, hg⟩ := hdom1 x hx; exact ⟨g, hext2 x g hg⟩
                        · have hmono : ∀ p : Term σ,
                              (∀ x, varOccurs x p → ∃ g, envLookup mid x = some g) →
                              applyGroundEnvMin cMin e1 p = applyGroundEnvMin cMin mid p := by
                            intro p
                            induction p with
                            | var y =>
                                intro hy
                                obtain ⟨g, hg⟩ := hy y rfl
                                simp [applyGroundEnvMin, hg, hext2 y g hg]
                            | const _ => intro _; rfl
                            | app h' ps' ihp =>
                                intro hp
                                simp only [applyGroundEnvMin]
                                congr 1; funext j; exact ihp j fun x hx => hp x ⟨j, hx⟩
                          rw [hmono _ hdom1, happ1]
                      · exact htl i hmem
            obtain ⟨hext, hargs⟩ := hfold (List.finRange _) acc env hm
            refine ⟨hext, fun x ⟨i, hi⟩ => (hargs i (List.mem_finRange i)).1 x hi, ?_⟩
            simp only [applyGroundEnvMin]
            congr 1; funext i; exact (hargs i (List.mem_finRange i)).2
          · simp [hf] at hm

theorem gstepRootMin_sound [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {E : List (Equation σ)} {O : TotalGroundOrder σ}
    {gtBool : GroundTerm σ → GroundTerm σ → Bool}
    (hgt : ∀ u v, gtBool u v = true ↔ O.lt v u)
    (cMin : σ.constants) :
    ∀ {eqs : List (Equation σ)}, (∀ e ∈ eqs, e ∈ symEqs {x | x ∈ E}) → ∀ {t u : GroundTerm σ},
      gstepRootMin gtBool cMin eqs t = some u → GroundOrderedStep {x | x ∈ E} O t u
  | [], _, _, _, h => by cases h
  | eq :: rest, hsub, t, u, h => by
      simp only [gstepRootMin] at h
      cases hm : matchGroundAux eq.left t [] with
      | none =>
          rw [hm] at h
          exact gstepRootMin_sound hgt cMin (fun e he => hsub e (List.mem_cons_of_mem _ he)) h
      | some env =>
          rw [hm] at h
          by_cases hgtB : gtBool t (applyGroundEnvMin cMin env eq.right) = true
          · simp only [hgtB, ↓reduceIte, Option.some.injEq] at h
            subst h
            have heqL := (matchGroundAux_sound_ext cMin eq.left t [] env hm).2.2
            rw [applyGroundEnvMin_eq_groundTerm] at heqL
            have hlt : O.lt ((groundingOfEnvMin cMin env).groundTerm eq.right)
                ((groundingOfEnvMin cMin env).groundTerm eq.left) := by
              rw [heqL, ← applyGroundEnvMin_eq_groundTerm]
              exact (hgt t _).mp hgtB
            exact ⟨eq, hsub eq List.mem_cons_self, groundingOfEnvMin cMin env, .hole, hlt,
              heqL.symm, applyGroundEnvMin_eq_groundTerm cMin env eq.right⟩
          · simp only [hgtB, Bool.false_eq_true, ↓reduceIte] at h
            exact gstepRootMin_sound hgt cMin (fun e he => hsub e (List.mem_cons_of_mem _ he)) h

/-- Perform one outermost ground-ordered rewrite step under `symEqsList E` (pure structural recursion!). -/
def gstepMin [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (E : List (Equation σ)) (gtBool : GroundTerm σ → GroundTerm σ → Bool) (cMin : σ.constants) :
    GroundTerm σ → Option (GroundTerm σ)
  | .const c => gstepRootMin gtBool cMin (symEqsList E) (.const c)
  | .app f as =>
      match gstepRootMin gtBool cMin (symEqsList E) (.app f as) with
      | some u => some u
      | none =>
          (List.finRange (σ.functionArity f)).findSome? fun i =>
            (gstepMin E gtBool cMin (as i)).map fun u => .app f (Function.update as i u)

theorem gstepMin_sound [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {E : List (Equation σ)} {O : TotalGroundOrder σ}
    {gtBool : GroundTerm σ → GroundTerm σ → Bool}
    (hgt : ∀ u v, gtBool u v = true ↔ O.lt v u)
    (cMin : σ.constants) :
    ∀ {t u : GroundTerm σ}, gstepMin E gtBool cMin t = some u → GroundOrderedStep {x | x ∈ E} O t u
  | .const c, u, h =>
      gstepRootMin_sound hgt cMin (fun e he => (mem_symEqsList_iff E e).mp he) h
  | .app f as, u, h => by
      simp only [gstepMin] at h
      cases hr : gstepRootMin gtBool cMin (symEqsList E) (.app f as) with
      | some w =>
          rw [hr] at h; cases h
          exact gstepRootMin_sound hgt cMin (fun e he => (mem_symEqsList_iff E e).mp he) hr
      | none =>
          rw [hr] at h
          obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some h
          cases hs : gstepMin E gtBool cMin (as i) with
          | none => rw [hs] at hi; cases hi
          | some v =>
              rw [hs] at hi; simp only [Option.map_some, Option.some.injEq] at hi
              subst hi
              have hstep := gstepMin_sound hgt cMin hs
              have h1 : GroundCtx.fill (.app f as i .hole) (as i) = .app f as := by
                simp [GroundCtx.fill]
              have h2 : GroundCtx.fill (.app f as i .hole) v = .app f (Function.update as i v) := by
                simp [GroundCtx.fill]
              rw [← h1, ← h2]
              exact hstep.ctx (.app f as i .hole)

/-- Fuel-bounded ground-ordered normalization using `cMin` for extra-variable equations. -/
def normGroundMin [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (E : List (Equation σ)) (gtBool : GroundTerm σ → GroundTerm σ → Bool) (cMin : σ.constants) :
    ℕ → GroundTerm σ → GroundTerm σ
  | 0, t => t
  | fuel + 1, t =>
      match gstepMin E gtBool cMin t with
      | some u => normGroundMin E gtBool cMin fuel u
      | none => t

theorem normGroundMin_sound [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {E : List (Equation σ)} {O : TotalGroundOrder σ}
    {gtBool : GroundTerm σ → GroundTerm σ → Bool}
    (hgt : ∀ u v, gtBool u v = true ↔ O.lt v u)
    (cMin : σ.constants) :
    ∀ (fuel : ℕ) (t : GroundTerm σ),
      GroundOrderedSteps {x | x ∈ E} O t (normGroundMin E gtBool cMin fuel t)
  | 0, _ => .refl
  | fuel + 1, t => by
      simp only [normGroundMin]
      cases hs : gstepMin E gtBool cMin t with
      | none => exact .refl
      | some u => exact ReflTransGen.head (gstepMin_sound hgt cMin hs) (normGroundMin_sound hgt cMin fuel u)

/-- Direct reflected ground-disequality checker: normalizes both sides, certifies normality, and checks distinctness. -/
def checkGroundDirectDiseq [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (E : List (Equation σ)) (gtBool : GroundTerm σ → GroundTerm σ → Bool) (cMin : σ.constants)
    (fuel : ℕ) (s t : GroundTerm σ) : Bool :=
  let u := normGroundMin E gtBool cMin fuel s
  let v := normGroundMin E gtBool cMin fuel t
  isNormalBoolMin E gtBool cMin u &&
  isNormalBoolMin E gtBool cMin v &&
  !gtermEq u v

theorem checkGroundDirectDiseq_sound
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {E : List (Equation σ)} {O : TotalGroundOrder σ}
    {gtBool : GroundTerm σ → GroundTerm σ → Bool}
    (hgt : ∀ u v, gtBool u v = true ↔ O.lt v u)
    {cMin : σ.constants} (hmin : IsMinConst O cMin)
    {fuel : ℕ} {s t : GroundTerm σ}
    (hok : checkGroundDirectDiseq E gtBool cMin fuel s t = true) :
    ∃ u v : GroundTerm σ,
      GroundOrderedSteps {x | x ∈ E} O s u ∧
      GroundOrderedSteps {x | x ∈ E} O t v ∧
      IsNormal (GroundOrderedStep {x | x ∈ E} O) u ∧
      IsNormal (GroundOrderedStep {x | x ∈ E} O) v ∧
      u ≠ v := by
  simp only [checkGroundDirectDiseq, Bool.and_eq_true, Bool.not_eq_true'] at hok
  refine ⟨normGroundMin E gtBool cMin fuel s, normGroundMin E gtBool cMin fuel t,
    normGroundMin_sound hgt cMin fuel s, normGroundMin_sound hgt cMin fuel t,
    isNormalBoolMin_sound hgt hmin hok.1.1, isNormalBoolMin_sound hgt hmin hok.1.2, ?_⟩
  intro heq
  exact Bool.noConfusion ((gtermEq_iff.mpr heq).symm.trans hok.2)

/-- Direct reflected ground-joinability checker (proves `⟦u⟧ = ⟦v⟧` in `TermModel E`). -/
def checkGroundJoinMin [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (E : List (Equation σ)) (gtBool : GroundTerm σ → GroundTerm σ → Bool) (cMin : σ.constants)
    (fuel : ℕ) (s t : GroundTerm σ) : Bool :=
  gtermEq (normGroundMin E gtBool cMin fuel s) (normGroundMin E gtBool cMin fuel t)

theorem checkGroundJoinMin_sound
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {E : List (Equation σ)} {O : TotalGroundOrder σ}
    {gtBool : GroundTerm σ → GroundTerm σ → Bool}
    (hgt : ∀ u v, gtBool u v = true ↔ O.lt v u)
    (cMin : σ.constants) {fuel : ℕ} {s t : GroundTerm σ}
    (hok : checkGroundJoinMin E gtBool cMin fuel s t = true) :
    GroundCongruent {x | x ∈ E} s t := by
  have heq : normGroundMin E gtBool cMin fuel s = normGroundMin E gtBool cMin fuel t :=
    gtermEq_iff.mp hok
  have hs := (normGroundMin_sound (E := E) hgt cMin fuel s).groundCongruent
  have ht := (normGroundMin_sound (E := E) hgt cMin fuel t).groundCongruent
  rw [heq] at hs
  exact hs.trans ht.symm

/-! ## Section 2: Active-Direction Pruning & Direct Open-Rewriting Joinability -/

/-- Open pattern matching of `pat` against open term `t` accumulating bindings in `acc`. -/
def openEnvLookup [DecidableEq σ.vars] (env : List (σ.vars × Term σ)) (x : σ.vars) : Option (Term σ) :=
  match env with
  | [] => none
  | (y, v) :: rest => if y = x then some v else openEnvLookup rest x

/-- Open pattern matching via pure structural recursion on `pat` with `List.finRange.foldlM`. -/
def matchOpenAux [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] :
    Term σ → Term σ → List (σ.vars × Term σ) → Option (List (σ.vars × Term σ))
  | .var x, t, acc =>
      match openEnvLookup acc x with
      | none => some ((x, t) :: acc)
      | some u => if termEq u t then some acc else none
  | .const c, .const d, acc => if c = d then some acc else none
  | .app f ts, .app g us, acc =>
      if h : f = g then
        (List.finRange _).foldlM (fun acc' i => matchOpenAux (ts i) (us (h ▸ i)) acc') acc
      else none
  | _, _, _ => none

private theorem substLookup_eq_openEnvLookup [DecidableEq σ.vars] (env : List (σ.vars × Term σ))
    {x : σ.vars} {v : Term σ} (h : openEnvLookup env x = some v) :
    substLookup env x = v := by
  induction env with
  | nil => cases h
  | cons hd tl ih =>
      rcases hd with ⟨y, u⟩
      simp only [openEnvLookup, substLookup] at h ⊢
      split_ifs at h ⊢ with hxy
      · cases h; rfl
      · exact ih h

private theorem matchOpenAux_sound
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] :
    ∀ (pat t : Term σ) (acc env : List (σ.vars × Term σ)),
      matchOpenAux pat t acc = some env →
      (∀ x v, openEnvLookup acc x = some v → openEnvLookup env x = some v) ∧
      (∀ x, varOccurs x pat → ∃ v, openEnvLookup env x = some v) ∧
      (substOfList env).applyTerm pat = t := by
  intro pat
  induction pat with
  | var x =>
      intro t acc env hm
      simp only [matchOpenAux] at hm
      cases hl : openEnvLookup acc x with
      | none =>
          rw [hl] at hm; cases hm
          refine ⟨fun y v hy => ?_, fun y hy => ?_, by simp [Subst.applyTerm, substOfList, substLookup]⟩
          · have hne : x ≠ y := fun h => by subst h; rw [hl] at hy; cases hy
            simp [openEnvLookup, hne, hy]
          · simp [varOccurs] at hy; subst hy; exact ⟨t, by simp [openEnvLookup]⟩
      | some u =>
          rw [hl] at hm
          by_cases heq : termEq u t = true
          · simp only [heq, ↓reduceIte, Option.some.injEq] at hm
            subst hm
            have hut : u = t := termEq_iff.mp heq
            subst hut
            refine ⟨fun _ _ h => h, fun y hy => ?_, ?_⟩
            · simp [varOccurs] at hy; subst hy; exact ⟨u, hl⟩
            · simp [Subst.applyTerm, substOfList, substLookup_eq_openEnvLookup acc hl]
          · simp [heq] at hm
  | const c =>
      intro t acc env hm
      cases t with
      | const d =>
          simp only [matchOpenAux] at hm
          by_cases hcd : c = d
          · subst hcd; simp only [↓reduceIte, Option.some.injEq] at hm; subst hm
            exact ⟨fun _ _ h => h, (fun _ hx => by cases hx), rfl⟩
          · simp [hcd] at hm
      | var _ | app _ _ => simp [matchOpenAux] at hm
  | app f ts ih =>
      intro t acc env hm
      cases t with
      | var _ | const _ => simp [matchOpenAux] at hm
      | app g us =>
          simp only [matchOpenAux] at hm
          by_cases hf : f = g
          · subst hf
            simp only [↓reduceDIte] at hm
            have hfold : ∀ (idxs : List (Fin (σ.functionArity f))) (e0 e1 : List (σ.vars × Term σ)),
                idxs.foldlM (fun acc' i => matchOpenAux (ts i) (us i) acc') e0 = some e1 →
                (∀ x v, openEnvLookup e0 x = some v → openEnvLookup e1 x = some v) ∧
                (∀ i ∈ idxs,
                  (∀ x, varOccurs x (ts i) → ∃ v, openEnvLookup e1 x = some v) ∧
                  (substOfList e1).applyTerm (ts i) = us i) := by
              intro idxs
              induction idxs with
              | nil =>
                  intro e0 e1 h0
                  simp only [List.foldlM_nil, pure, Option.some.injEq] at h0
                  subst h0
                  exact ⟨fun _ _ h => h, fun _ h => by cases h⟩
              | cons hd tl ihtl =>
                  intro e0 e1 h0
                  simp only [List.foldlM_cons] at h0
                  cases h1 : matchOpenAux (ts hd) (us hd) e0 with
                  | none => rw [h1] at h0; cases h0
                  | some mid =>
                      rw [h1] at h0
                      obtain ⟨hext1, hdom1, happ1⟩ := ih hd (us hd) e0 mid h1
                      obtain ⟨hext2, htl⟩ := ihtl mid e1 h0
                      refine ⟨fun x v hx => hext2 x v (hext1 x v hx), fun i hi => ?_⟩
                      rcases List.mem_cons.mp hi with rfl | hmem
                      · refine ⟨fun x hx => ?_, ?_⟩
                        · obtain ⟨v, hv⟩ := hdom1 x hx; exact ⟨v, hext2 x v hv⟩
                        · have hmono : ∀ p : Term σ,
                              (∀ x, varOccurs x p → ∃ v, openEnvLookup mid x = some v) →
                              (substOfList e1).applyTerm p = (substOfList mid).applyTerm p := by
                            intro p
                            induction p with
                            | var y =>
                                intro hy
                                obtain ⟨v, hv⟩ := hy y rfl
                                simp [Subst.applyTerm, substOfList,
                                  substLookup_eq_openEnvLookup mid hv,
                                  substLookup_eq_openEnvLookup e1 (hext2 y v hv)]
                            | const _ => intro _; rfl
                            | app h' ps' ihp =>
                                intro hp
                                simp only [Subst.applyTerm]
                                congr 1; funext j; exact ihp j fun x hx => hp x ⟨j, hx⟩
                          rw [hmono _ hdom1, happ1]
                      · exact htl i hmem
            obtain ⟨hext, hargs⟩ := hfold (List.finRange _) acc env hm
            refine ⟨hext, fun x ⟨i, hi⟩ => (hargs i (List.mem_finRange i)).1 x hi, ?_⟩
            simp only [Subst.applyTerm]
            congr 1; funext i; exact (hargs i (List.mem_finRange i)).2
          · simp [hf] at hm

/-- Strictly oriented rewrite rules extracted from `E`: every `(l, r)` has `gtOpenBool l r = true`. -/
def orientedRules (E : List (Equation σ)) (gtOpenBool : Term σ → Term σ → Bool) : List (Equation σ) :=
  (symEqsList E).filter fun eq => gtOpenBool eq.left eq.right

/-- Active equation orientations (pruning strictly reversed rules `gtOpenBool eq.right eq.left = true`). -/
def activeSymEqs (E : List (Equation σ)) (gtOpenBool : Term σ → Term σ → Bool) : List (Equation σ) :=
  (symEqsList E).filter fun eq => !gtOpenBool eq.right eq.left

/-- Active extended critical pairs (only over `activeSymEqs E gtOpenBool`). -/
def activeExtendedCriticalPairs
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (DVS : DisjointVarSplit σ.vars) (E : List (Equation σ))
    (gtOpenBool : Term σ → Term σ → Bool) : List (ExtCP σ) :=
  let actE := activeSymEqs E gtOpenBool
  actE.flatMap fun eq₁ =>
    (nonVarPositions eq₁.left).flatMap fun ⟨tc, sub⟩ =>
      actE.filterMap fun eq₂ =>
        let eq₁L := renameEq DVS.left eq₁
        let tcL := renameContext DVS.left tc
        let subL := renameTerm DVS.left sub
        let eq₂R := renameEq DVS.right eq₂
        match unifyTotalStructural [(subL, eq₂R.left)] with
        | none => none
        | some μ =>
            some {
              lhs := μ.applyTerm eq₁L.right
              rhs := μ.applyTerm (tcL.fill eq₂R.right)
              gtC := [
                (μ.applyTerm eq₁L.left, μ.applyTerm eq₁L.right),
                (μ.applyTerm eq₂R.left, μ.applyTerm eq₂R.right)
              ]
            }

/-- Try one root open-rewrite step using strictly oriented `rules`. -/
def openStepRoot [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] :
    List (Equation σ) → Term σ → Option (Term σ)
  | [], _ => none
  | eq :: rest, t =>
      match matchOpenAux eq.left t [] with
      | some env => some ((substOfList env).applyTerm eq.right)
      | none => openStepRoot rest t

/-- Perform one outermost open-rewrite step using strictly oriented `rules` (pure structural recursion!). -/
def openStep [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (rules : List (Equation σ)) : Term σ → Option (Term σ)
  | .var _ => none
  | .const c => openStepRoot rules (.const c)
  | .app f ts =>
      match openStepRoot rules (.app f ts) with
      | some u => some u
      | none =>
          (List.finRange (σ.functionArity f)).findSome? fun i =>
            (openStep rules (ts i)).map fun u => .app f (Function.update ts i u)

theorem openStepRoot_sound [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {E : List (Equation σ)} {O : TotalGroundOrder σ}
    {rules : List (Equation σ)}
    (hrules : ∀ r ∈ rules, r ∈ symEqs {e | e ∈ E} ∧ ∀ γ : Grounding σ, O.lt (γ.groundTerm r.right) (γ.groundTerm r.left))
    {s t : Term σ} (hs : openStepRoot rules s = some t) (γ : Grounding σ) :
    GroundOrderedStep {e | e ∈ E} O (γ.groundTerm s) (γ.groundTerm t) := by
  induction rules with
  | nil => cases hs
  | cons eq rest ih =>
      simp only [openStepRoot] at hs
      cases hm : matchOpenAux eq.left s [] with
      | none =>
          rw [hm] at hs
          exact ih (fun r hr => hrules r (List.mem_cons_of_mem _ hr)) hs
      | some env =>
          rw [hm] at hs; cases hs
          have hmatch := (matchOpenAux_sound eq.left s [] env hm).2.2
          have ⟨hmem, hord⟩ := hrules eq List.mem_cons_self
          have hlt := hord (compSubst γ (substOfList env))
          rw [← hmatch, groundTerm_applyTerm, groundTerm_applyTerm]
          exact ⟨eq, hmem, compSubst γ (substOfList env), .hole, hlt, rfl, rfl⟩

theorem openStep_sound [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {E : List (Equation σ)} {O : TotalGroundOrder σ}
    {rules : List (Equation σ)}
    (hrules : ∀ r ∈ rules, r ∈ symEqs {e | e ∈ E} ∧ ∀ γ : Grounding σ, O.lt (γ.groundTerm r.right) (γ.groundTerm r.left)) :
    ∀ {s t : Term σ}, openStep rules s = some t → ∀ γ : Grounding σ,
      GroundOrderedStep {e | e ∈ E} O (γ.groundTerm s) (γ.groundTerm t)
  | .var _, _, h, _ => by cases h
  | .const c, t, h, γ => openStepRoot_sound hrules h γ
  | .app f ts, t, h, γ => by
      simp only [openStep] at h
      cases hr : openStepRoot rules (.app f ts) with
      | some u =>
          rw [hr] at h; cases h
          exact openStepRoot_sound hrules hr γ
      | none =>
          rw [hr] at h
          obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some h
          cases hst : openStep rules (ts i) with
          | none => rw [hst] at hi; cases hi
          | some v =>
              rw [hst] at hi; simp only [Option.map_some, Option.some.injEq] at hi
              subst hi
              have hstep := openStep_sound hrules hst γ
              let argsG : Fin (σ.functionArity f) → GroundTerm σ := fun j => γ.groundTerm (ts j)
              have h1 : GroundCtx.fill (.app f argsG i .hole) (γ.groundTerm (ts i)) =
                  γ.groundTerm (.app f ts) := by
                simp [GroundCtx.fill, argsG, Grounding.groundTerm]
              have h2 : GroundCtx.fill (.app f argsG i .hole) (γ.groundTerm v) =
                  γ.groundTerm (.app f (Function.update ts i v)) := by
                simp only [GroundCtx.fill, Grounding.groundTerm, argsG]
                congr 1; funext j
                by_cases hj : j = i
                · subst hj; simp
                · simp [Function.update_of_ne hj]
              rw [← h1, ← h2]
              exact hstep.ctx (.app f argsG i .hole)

/-- Fuel-bounded open-term normalization under strictly oriented `rules`. -/
def normOpen [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (rules : List (Equation σ)) : ℕ → Term σ → Term σ
  | 0, s => s
  | fuel + 1, s =>
      match openStep rules s with
      | some u => normOpen rules fuel u
      | none => s

theorem normOpen_sound [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {E : List (Equation σ)} {O : TotalGroundOrder σ}
    {rules : List (Equation σ)}
    (hrules : ∀ r ∈ rules, r ∈ symEqs {e | e ∈ E} ∧ ∀ γ : Grounding σ, O.lt (γ.groundTerm r.right) (γ.groundTerm r.left)) :
    ∀ (fuel : ℕ) (s : Term σ) (γ : Grounding σ),
      GroundOrderedSteps {e | e ∈ E} O (γ.groundTerm s) (γ.groundTerm (normOpen rules fuel s))
  | 0, _, _ => .refl
  | fuel + 1, s, γ => by
      simp only [normOpen]
      cases hs : openStep rules s with
      | none => exact .refl
      | some u =>
          exact ReflTransGen.head (openStep_sound hrules hs γ) (normOpen_sound hrules fuel u γ)

/-- Direct open-term joinability checker via strictly oriented rules. -/
def checkDirectJoin [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (rules : List (Equation σ)) (fuel : ℕ) (s t : Term σ) : Bool :=
  termEq s t || termEq (normOpen rules fuel s) (normOpen rules fuel t)

theorem checkDirectJoin_sound [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {E : List (Equation σ)} {O : TotalGroundOrder σ}
    {rules : List (Equation σ)}
    (hrules : ∀ r ∈ rules, r ∈ symEqs {e | e ∈ E} ∧ ∀ γ : Grounding σ, O.lt (γ.groundTerm r.right) (γ.groundTerm r.left))
    {fuel : ℕ} {s t : Term σ} (hok : checkDirectJoin rules fuel s t = true) (γ : Grounding σ) :
    GroundOrderedJoin {e | e ∈ E} O (γ.groundTerm s) (γ.groundTerm t) := by
  simp only [checkDirectJoin, Bool.or_eq_true, termEq_iff] at hok
  rcases hok with rfl | heq
  · exact ⟨γ.groundTerm s, .refl, .refl⟩
  · refine ⟨γ.groundTerm (normOpen rules fuel s), normOpen_sound hrules fuel s γ, ?_⟩
    rw [heq]
    exact normOpen_sound hrules fuel t γ

/-- **Unified Hint-Free Direct Reflected Ordered-Completion Verifier**:
    Checks ALL of:
    1. Every active extended critical pair of `E` joins directly via strictly oriented rules,
    2. Every original open equation `eq ∈ E₀` (lifted via `inc`) joins directly,
    3. Every original ground disequality `(s, t) ∈ D₀` (lifted via `inc`) normalizes to distinct
       certified ground normal forms using `cMin` for extra-variable safety. -/
def verifyOrderedModelDirect
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {σ₀ : LPSignature}
    (inc : SigInclusion σ₀ σ) (DVS : DisjointVarSplit σ.vars)
    (E : List (Equation σ))
    (gtGroundBool : GroundTerm σ → GroundTerm σ → Bool)
    (gtOpenBool : Term σ → Term σ → Bool)
    (cMin : σ.constants)
    (E₀ : List (Equation σ₀)) (D₀ : List (GroundTerm σ₀ × GroundTerm σ₀))
    (fuel : ℕ) : Bool :=
  let orules := orientedRules E gtOpenBool
  (activeExtendedCriticalPairs DVS E gtOpenBool).all (fun cp =>
    checkDirectJoin orules fuel cp.lhs cp.rhs) &&
  E₀.all (fun eq =>
    checkDirectJoin orules fuel (inc.liftTerm eq.left) (inc.liftTerm eq.right)) &&
  D₀.all (fun d =>
    checkGroundDirectDiseq E gtGroundBool cMin fuel (inc.liftGround d.1) (inc.liftGround d.2))

/-- **Main Hint-Free Soundness Theorem (`verifyOrderedModelDirect_sound`)**:
    If `verifyOrderedModelDirect` returns `true`, then `GroundOrderedStep E O` is
    **universally ground-confluent** AND the `σ₀`-reduct of `TermModel E` is a **nonempty model
    of ALL original clauses `E₀ ++ D₀`**! -/
theorem verifyOrderedModelDirect_sound
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {σ₀ : LPSignature}
    (inc : SigInclusion σ₀ σ) (hvar_inj : Function.Injective inc.mapVar)
    (DVS : DisjointVarSplit σ.vars)
    (E : List (Equation σ)) (O : ReductionOrder σ)
    {gtGroundBool : GroundTerm σ → GroundTerm σ → Bool}
    (hgtG : ∀ u v, gtGroundBool u v = true ↔ O.groundOrder.lt v u)
    {gtOpenBool : Term σ → Term σ → Bool}
    (hgtO : ∀ s t, gtOpenBool s t = true → ∀ γ : Grounding σ, O.groundOrder.lt (γ.groundTerm t) (γ.groundTerm s))
    {cMin : σ.constants} (hmin : IsMinConst O.groundOrder cMin)
    (E₀ : List (Equation σ₀)) (D₀ : List (GroundTerm σ₀ × GroundTerm σ₀))
    (fuel : ℕ)
    (hok : verifyOrderedModelDirect inc DVS E gtGroundBool gtOpenBool cMin E₀ D₀ fuel = true) :
    let _ := termModelEqStructure {e | e ∈ E}
    let _ := inc.reductStructure (TermModel {e | e ∈ E})
    Confluent (GroundOrderedStep {e | e ∈ E} O.groundOrder) ∧
    Nonempty (TermModel {e | e ∈ E}) ∧
    Models (E₀.map (fun eq => [Lit.pos (.inr (eq.left, eq.right))]) ++
            D₀.map (fun d => [Lit.neg (.inr (d.1.toTerm, d.2.toTerm))]))
      (TermModel {e | e ∈ E}) := by
  classical
  simp only [verifyOrderedModelDirect, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨hcpBool, hposBool⟩, hnegBool⟩ := hok
  have horules : ∀ r ∈ orientedRules E gtOpenBool,
      r ∈ symEqs {e | e ∈ E} ∧ ∀ γ : Grounding σ, O.groundOrder.lt (γ.groundTerm r.right) (γ.groundTerm r.left) := by
    intro r hr
    simp only [orientedRules, List.mem_filter] at hr
    exact ⟨(mem_symEqsList_iff E r).mp hr.1, hgtO r.left r.right hr.2⟩
  -- 1. Universal ground confluence via `orderedConfluent_of_overlaps` (pruned directions are infeasible!).
  have hconf : Confluent (GroundOrderedStep {e | e ∈ E} O.groundOrder) := by
    refine orderedConfluent_of_overlaps (E := {e | e ∈ E}) (O := O.groundOrder) ?_
    intro eq₁ h₁ eq₂ h₂ tc subpat γ₁ γ₂ hnv hlhs hsub hlt₁ hlt₂
    have h₁list : eq₁ ∈ symEqsList E := (mem_symEqsList_iff E eq₁).mpr h₁
    have h₂list : eq₂ ∈ symEqsList E := (mem_symEqsList_iff E eq₂).mpr h₂
    have h₁act : eq₁ ∈ activeSymEqs E gtOpenBool := by
      simp only [activeSymEqs, List.mem_filter, Bool.not_eq_true']
      refine ⟨h₁list, ?_⟩
      cases hrev : gtOpenBool eq₁.right eq₁.left with
      | false => rfl
      | true => exact False.elim (O.groundOrder.irrefl _ (O.groundOrder.trans hlt₁ (hgtO _ _ hrev γ₁)))
    have h₂act : eq₂ ∈ activeSymEqs E gtOpenBool := by
      simp only [activeSymEqs, List.mem_filter, Bool.not_eq_true']
      refine ⟨h₂list, ?_⟩
      cases hrev : gtOpenBool eq₂.right eq₂.left with
      | false => rfl
      | true => exact False.elim (O.groundOrder.irrefl _ (O.groundOrder.trans hlt₂ (hgtO _ _ hrev γ₂)))
    obtain ⟨tc', hpos_mem, _, htc'_gfill⟩ := exists_mem_nonVarPositions_of_fill hnv hlhs
    let d₀ : GroundTerm σ := γ₁.groundTerm eq₁.left
    let γ : Grounding σ := combineGroundings DVS γ₁ γ₂ d₀
    have hγL : (fun x => γ (DVS.left x)) = γ₁ := funext (combineGroundings_left DVS γ₁ γ₂ d₀)
    have hγR : (fun y => γ (DVS.right y)) = γ₂ := funext (combineGroundings_right DVS γ₁ γ₂ d₀)
    let eq₁L := renameEq DVS.left eq₁
    let tcL := renameContext DVS.left tc'
    let subL := renameTerm DVS.left subpat
    let eq₂R := renameEq DVS.right eq₂
    have hunif : Unifies (groundingToSubst γ) [(subL, eq₂R.left)] := by
      intro p hp
      simp only [List.mem_singleton] at hp; subst hp
      rw [groundingToSubst_applyTerm, groundingToSubst_applyTerm]
      congr 1
      calc γ.groundTerm subL
          = γ₁.groundTerm subpat := by simp only [subL]; rw [groundTerm_renameTerm, hγL]
        _ = γ₂.groundTerm eq₂.left := hsub
        _ = γ.groundTerm eq₂R.left := by simp only [eq₂R, renameEq]; rw [groundTerm_renameTerm, hγR]
    obtain ⟨μ, hμ⟩ := unifyTotal_complete ⟨groundingToSubst γ, hunif⟩
    have hμS : unifyTotalStructural [(subL, eq₂R.left)] = some μ := by
      rwa [unifyTotalStructural_eq_unifyTotal]
    obtain ⟨ρ, hρ⟩ := unifyTotal_mgu [(subL, eq₂R.left)] μ hμ (groundingToSubst γ) hunif
    let δ : Grounding σ := compSubst (fun _ => d₀) ρ
    have hδμ : ∀ v : σ.vars, δ.groundTerm (μ v) = γ v := fun v => by
      have h1 : (γ v).toTerm = ρ.applyTerm (μ v) := hρ v
      have h2 := congrArg (Grounding.groundTerm (fun _ => d₀ : Grounding σ)) h1
      exact (groundTerm_applyTerm (fun _ => d₀ : Grounding σ) ρ (μ v)).symm.trans
        (h2.symm.trans (groundTerm_toTerm (fun _ => d₀ : Grounding σ) (γ v)))
    have hδ_apply : ∀ t : Term σ, δ.groundTerm (μ.applyTerm t) = γ.groundTerm t := fun t => by
      rw [groundTerm_applyTerm]; exact congrArg (fun (g : Grounding σ) => g.groundTerm t) (funext hδμ)
    let cp : ExtCP σ := {
      lhs := μ.applyTerm eq₁L.right
      rhs := μ.applyTerm (tcL.fill eq₂R.right)
      gtC := [(μ.applyTerm eq₁L.left, μ.applyTerm eq₁L.right),
              (μ.applyTerm eq₂R.left, μ.applyTerm eq₂R.right)]
    }
    have hcp_mem : cp ∈ activeExtendedCriticalPairs DVS E gtOpenBool := by
      simp only [activeExtendedCriticalPairs, List.mem_flatMap, List.mem_filterMap]
      exact ⟨eq₁, h₁act, (tc', subpat), hpos_mem, eq₂, h₂act, by simp only [subL, eq₂R, hμS]; rfl⟩
    have hjoin := checkDirectJoin_sound horules (hcpBool cp hcp_mem) δ
    have hL : δ.groundTerm cp.lhs = γ₁.groundTerm eq₁.right := by
      simp only [cp, hδ_apply, eq₁L, renameEq, groundTerm_renameTerm, hγL]
    have hR : δ.groundTerm cp.rhs = (groundContext γ₁ tc).fill (γ₂.groundTerm eq₂.right) := by
      calc δ.groundTerm cp.rhs
          = γ.groundTerm (tcL.fill eq₂R.right) := hδ_apply _
        _ = (groundContext γ tcL).fill (γ.groundTerm eq₂R.right) := (groundContext_fill γ tcL _).symm
        _ = (groundContext γ₁ tc').fill (γ₂.groundTerm eq₂.right) := by
              simp only [tcL, eq₂R, renameEq]
              rw [groundContext_renameContext, hγL, groundTerm_renameTerm, hγR]
        _ = (groundContext γ₁ tc).fill (γ₂.groundTerm eq₂.right) := htc'_gfill γ₁ _
    rwa [hL, hR] at hjoin
  -- 2. Nonempty & Models `E₀ ++ D₀` via `inc.reductStructure`.
  let _ := termModelEqStructure {e | e ∈ E}
  let _ := inc.reductStructure (TermModel {e | e ∈ E})
  let m₀ : TermModel {e | e ∈ E} := ⟦.const cMin⟧
  refine ⟨hconf, ⟨m₀⟩, ?_⟩
  intro cl hcl ρ
  let ρ' : σ.vars → TermModel {e | e ∈ E} := fun v =>
    if h : ∃ x, inc.mapVar x = v then ρ (Classical.choose h) else m₀
  have hρ_agree : ∀ x, ρ' (inc.mapVar x) = ρ x := fun x => by
    dsimp [ρ']
    split_ifs with hex
    · rw [hvar_inj (Classical.choose_spec hex)]
    · exact absurd ⟨x, rfl⟩ hex
  simp only [List.mem_append, List.mem_map] at hcl
  rcases hcl with ⟨eq, heq, rfl⟩ | ⟨⟨s, t⟩, hd, rfl⟩
  · refine ⟨Lit.pos (.inr (eq.left, eq.right)), List.mem_singleton_self _, ?_⟩
    show @realizeTerm σ₀ (TermModel {e | e ∈ E}) (inc.reductStructure _) ρ eq.left =
         @realizeTerm σ₀ (TermModel {e | e ∈ E}) (inc.reductStructure _) ρ eq.right
    rw [inc.realizeTerm_reduct _ ρ ρ' hρ_agree eq.left,
        inc.realizeTerm_reduct _ ρ ρ' hρ_agree eq.right]
    choose rep hrep using fun x => Quotient.exists_rep (ρ' x)
    have hρ'eq : ρ' = fun x => (⟦rep x⟧ : TermModel {e | e ∈ E}) := funext fun x => (hrep x).symm
    rw [hρ'eq]
    change @realizeTerm σ (TermModel {e | e ∈ E}) (termModelStructure (empty_respects _)) _ _ =
           @realizeTerm σ (TermModel {e | e ∈ E}) (termModelStructure (empty_respects _)) _ _
    rw [realizeTerm_termModel (empty_respects _) rep _, realizeTerm_termModel (empty_respects _) rep _]
    obtain ⟨w, hw1, hw2⟩ := checkDirectJoin_sound horules (hposBool eq heq) rep
    exact Quotient.sound (hw1.groundCongruent.trans hw2.groundCongruent.symm)
  · refine ⟨Lit.neg (.inr (s.toTerm, t.toTerm)), List.mem_singleton_self _, ?_⟩
    show @realizeTerm σ₀ (TermModel {e | e ∈ E}) (inc.reductStructure _) ρ s.toTerm ≠
         @realizeTerm σ₀ (TermModel {e | e ∈ E}) (inc.reductStructure _) ρ t.toTerm
    rw [inc.realizeGround_reduct _ ρ ρ' s, inc.realizeGround_reduct _ ρ ρ' t]
    have hgeval : ∀ g : GroundTerm σ,
        @realizeTerm σ (TermModel {e | e ∈ E}) (termModelEqStructure _) ρ' g.toTerm = ⟦g⟧ := by
      intro g
      choose rep hrep using fun x => Quotient.exists_rep (ρ' x)
      have hρ'eq : ρ' = fun x => (⟦rep x⟧ : TermModel {e | e ∈ E}) := funext fun x => (hrep x).symm
      rw [hρ'eq]
      change @realizeTerm σ (TermModel {e | e ∈ E}) (termModelStructure (empty_respects _)) _ _ = _
      rw [realizeTerm_termModel (empty_respects _) rep _]
      exact congrArg (Quotient.mk _) (groundTerm_toTerm rep g)
    rw [hgeval, hgeval]
    obtain ⟨u, v, hsu, htv, hu, hv, hne⟩ := checkGroundDirectDiseq_sound hgtG hmin (hnegBool (s, t) hd)
    intro hq
    exact ordered_not_groundCongruent_of_distinct_normalForms hconf hsu htv hu hv hne (Quotient.exact hq)

/-! ## Section 3: Min-Const State-Tracking Pumping Ray & Σ₀-Definable Original-Subalgebra Infinitude -/

/-- Abstract value of a ground term in the pumping-ray language: either an exact ground term
    or a pumped iterate `(oneStepCtx pf sibs pos).iter (k + 1) c0` (`k ≥ 0`). -/
inductive RayVal (σ : LPSignature) where
  | exact : GroundTerm σ → RayVal σ
  | pumped : RayVal σ

/-- Compute `groundTermSize` structurally (kernel-fast, using `finSum`). -/
def gtermSizeFast : GroundTerm σ → ℕ
  | .const _ => 1
  | .app _ as => 1 + finSum fun i => gtermSizeFast (as i)

theorem gtermSizeFast_eq : ∀ g : GroundTerm σ, gtermSizeFast g = groundTermSize g
  | .const _ => rfl
  | .app f as => by
      simp only [gtermSizeFast, groundTermSize, finSum_eq_finsetSum]
      congr 1; exact Finset.sum_congr rfl fun i _ => gtermSizeFast_eq (as i)

private theorem groundTermSize_pos : ∀ g : GroundTerm σ, 0 < groundTermSize g
  | .const _ => by simp [groundTermSize]
  | .app _ _ => by simp [groundTermSize]

private theorem groundTermSize_iter_gt (pf : σ.functionSymbols)
    (sibs : Fin (σ.functionArity pf) → GroundTerm σ) (pos : Fin (σ.functionArity pf))
    (c0 : GroundTerm σ) (k : ℕ) :
    groundTermSize c0 < groundTermSize ((oneStepCtx pf sibs pos).iter (k + 1) c0) := by
  induction k with
  | zero =>
      simp only [GroundCtx.iter, oneStepCtx, GroundCtx.fill, groundTermSize]
      have hmem : groundTermSize (Function.update sibs pos c0 pos) ≤
          ∑ i, groundTermSize (Function.update sibs pos c0 i) :=
        Finset.single_le_sum (f := fun i => groundTermSize (Function.update sibs pos c0 i))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ pos)
      simp only [Function.update_self] at hmem
      omega
  | succ m ih =>
      change groundTermSize c0 <
        1 + ∑ i, groundTermSize (Function.update sibs pos ((oneStepCtx pf sibs pos).iter (m + 1) c0) i)
      have hmem : groundTermSize (Function.update sibs pos ((oneStepCtx pf sibs pos).iter (m + 1) c0) pos) ≤
          ∑ i, groundTermSize (Function.update sibs pos ((oneStepCtx pf sibs pos).iter (m + 1) c0) i) :=
        Finset.single_le_sum
          (f := fun i => groundTermSize (Function.update sibs pos ((oneStepCtx pf sibs pos).iter (m + 1) c0) i))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ pos)
      simp only [Function.update_self] at hmem
      omega

/-- Lookup a variable's abstract ray value in `env`. -/
def rayEnvLookup [DecidableEq σ.vars] (env : List (σ.vars × RayVal σ)) (x : σ.vars) : Option (RayVal σ) :=
  match env with
  | [] => none
  | (y, v) :: rest => if y = x then some v else rayEnvLookup rest x

/-- Check whether ground term `g` realizes abstract `RayVal`. -/
def RayVal.matches (c0 : GroundTerm σ) (pf : σ.functionSymbols)
    (sibs : Fin (σ.functionArity pf) → GroundTerm σ) (pos : Fin (σ.functionArity pf))
    (g : GroundTerm σ) : RayVal σ → Prop
  | .exact g' => g = g'
  | .pumped => ∃ k : ℕ, g = (oneStepCtx pf sibs pos).iter (k + 1) c0

/-- Compatibility of two `RayVal` bindings for the same repeated variable (sound over-approximation,
    catching nonlinear variable conflicts like `m(x, x)` against `m(a, pumped)`!). -/
def rayValCompat [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (c0 : GroundTerm σ) : RayVal σ → RayVal σ → Bool
  | .exact g1, .exact g2 => gtermEq g1 g2
  | .exact g, .pumped => decide (gtermSizeFast c0 < gtermSizeFast g)
  | .pumped, .exact g => decide (gtermSizeFast c0 < gtermSizeFast g)
  | .pumped, .pumped => true

theorem rayValCompat_complete [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {c0 : GroundTerm σ} {pf : σ.functionSymbols}
    {sibs : Fin (σ.functionArity pf) → GroundTerm σ} {pos : Fin (σ.functionArity pf)}
    {g : GroundTerm σ} {v1 v2 : RayVal σ}
    (h1 : v1.matches c0 pf sibs pos g) (h2 : v2.matches c0 pf sibs pos g) :
    rayValCompat c0 v1 v2 = true := by
  cases v1 with
  | exact g1 =>
      cases v2 with
      | exact g2 =>
          simp only [RayVal.matches] at h1 h2
          simp [rayValCompat, gtermEq_iff, h1.symm.trans h2]
      | pumped =>
          simp only [RayVal.matches] at h1 h2
          obtain ⟨k, hk⟩ := h2
          simp only [rayValCompat, decide_eq_true_eq, gtermSizeFast_eq]
          rw [← h1, hk]
          exact groundTermSize_iter_gt pf sibs pos c0 k
  | pumped =>
      cases v2 with
      | exact g2 =>
          simp only [RayVal.matches] at h1 h2
          obtain ⟨k, hk⟩ := h1
          simp only [rayValCompat, decide_eq_true_eq, gtermSizeFast_eq]
          rw [← h2, hk]
          exact groundTermSize_iter_gt pf sibs pos c0 k
      | pumped => rfl

/-- Nonlinear state-tracking pattern matcher against the pumping ray `(c0, pf, sibs, pos)`.
    Returns all consistent abstract variable environments (empty list ⇒ provably NO match!). -/
def mayMatchRayEnv [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (c0 : GroundTerm σ) (pf : σ.functionSymbols)
    (sibs : Fin (σ.functionArity pf) → GroundTerm σ) (pos : Fin (σ.functionArity pf)) :
    Term σ → RayVal σ → List (σ.vars × RayVal σ) → List (List (σ.vars × RayVal σ))
  | .var x, target, env =>
      match rayEnvLookup env x with
      | none => [(x, target) :: env]
      | some v => if rayValCompat c0 v target then [env] else []
  | .const c, .exact (.const d), env => if c = d then [env] else []
  | .const _, _, _ => []
  | .app f args, .exact (.app g gs), env =>
      if h : f = g then
        (List.finRange _).foldl (fun envs i =>
          envs.flatMap fun e => mayMatchRayEnv c0 pf sibs pos (args i) (.exact (gs (h ▸ i))) e) [env]
      else []
  | .app f args, .pumped, env =>
      if h : f = pf then
        (List.finRange _).foldl (fun envs i =>
          envs.flatMap fun e =>
            if i = h ▸ pos then
              mayMatchRayEnv c0 pf sibs pos (args i) (.exact c0) e ++
              mayMatchRayEnv c0 pf sibs pos (args i) .pumped e
            else
              mayMatchRayEnv c0 pf sibs pos (args i) (.exact (sibs (h.symm ▸ i))) e) [env]
      else []
  | .app _ _, .exact (.const _), _ => []

def RayEnvAgrees [DecidableEq σ.vars] (c0 : GroundTerm σ) (pf : σ.functionSymbols)
    (sibs : Fin (σ.functionArity pf) → GroundTerm σ) (pos : Fin (σ.functionArity pf))
    (γ : Grounding σ) (env : List (σ.vars × RayVal σ)) : Prop :=
  ∀ x v, rayEnvLookup env x = some v → v.matches c0 pf sibs pos (γ x)

theorem mayMatchRayEnv_complete
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {c0 : GroundTerm σ} {pf : σ.functionSymbols}
    {sibs : Fin (σ.functionArity pf) → GroundTerm σ} {pos : Fin (σ.functionArity pf)}
    {γ : Grounding σ} :
    ∀ (pat : Term σ) (target : RayVal σ) (env : List (σ.vars × RayVal σ)),
      target.matches c0 pf sibs pos (γ.groundTerm pat) →
      RayEnvAgrees c0 pf sibs pos γ env →
      ∃ env' ∈ mayMatchRayEnv c0 pf sibs pos pat target env, RayEnvAgrees c0 pf sibs pos γ env'
  | .var x, target, env, hm, hagr => by
      simp only [mayMatchRayEnv]
      cases hl : rayEnvLookup env x with
      | none =>
          refine ⟨(x, target) :: env, List.mem_singleton_self _, ?_⟩
          intro y v hy
          simp only [rayEnvLookup] at hy
          split_ifs at hy with hxy
          · cases hy; subst hxy; exact hm
          · exact hagr y v hy
      | some v =>
          have hcompat : rayValCompat c0 v target = true :=
            rayValCompat_complete (hagr x v hl) hm
          simp only [hcompat, ↓reduceIte]
          exact ⟨env, List.mem_singleton_self _, hagr⟩
  | .const c, .exact (.const d), env, hm, hagr => by
      simp only [RayVal.matches, Grounding.groundTerm, GroundTerm.const.injEq] at hm
      subst hm
      exact ⟨env, by simp [mayMatchRayEnv], hagr⟩
  | .const c, .exact (.app _ _), _, hm, _ => by cases hm
  | .const c, .pumped, _, hm, _ => by
      obtain ⟨k, hk⟩ := hm
      simp only [GroundCtx.iter, oneStepCtx, GroundCtx.fill, Grounding.groundTerm] at hk
      cases hk
  | .app _ _, .exact (.const _), _, hm, _ => by cases hm
  | .app f args, .exact (.app g gs), env, hm, hagr => by
      simp only [RayVal.matches, Grounding.groundTerm, GroundTerm.app.injEq] at hm
      obtain ⟨rfl, hargs⟩ := hm
      have hargs' : ∀ i, γ.groundTerm (args i) = gs i := fun i => congrFun (eq_of_heq hargs) i
      simp only [mayMatchRayEnv, ↓reduceDIte]
      suffices hfold : ∀ (idxs : List (Fin (σ.functionArity f))) (envs : List (List (σ.vars × RayVal σ))),
          (∃ e ∈ envs, RayEnvAgrees c0 pf sibs pos γ e) →
          ∃ e' ∈ idxs.foldl (fun es i => es.flatMap fun e =>
            mayMatchRayEnv c0 pf sibs pos (args i) (.exact (gs i)) e) envs,
            RayEnvAgrees c0 pf sibs pos γ e' by
        exact hfold (List.finRange _) [env] ⟨env, List.mem_singleton_self _, hagr⟩
      intro idxs
      induction idxs with
      | nil => intro _ h; exact h
      | cons hd tl ih =>
          intro envs ⟨e, he, hagre⟩
          obtain ⟨em, hem, hagrm⟩ :=
            mayMatchRayEnv_complete (args hd) (.exact (gs hd)) e (hargs' hd) hagre
          exact ih _ ⟨em, List.mem_flatMap.mpr ⟨e, he, hem⟩, hagrm⟩
  | .app f args, .pumped, env, hm, hagr => by
      obtain ⟨k, hk⟩ := hm
      simp only [GroundCtx.iter, oneStepCtx, GroundCtx.fill, Grounding.groundTerm,
        GroundTerm.app.injEq] at hk
      obtain ⟨rfl, hargs⟩ := hk
      have hargs' : ∀ i, γ.groundTerm (args i) =
          Function.update sibs pos ((oneStepCtx f sibs pos).iter k c0) i :=
        fun i => congrFun (eq_of_heq hargs) i
      simp only [mayMatchRayEnv, ↓reduceDIte]
      suffices hfold : ∀ (idxs : List (Fin (σ.functionArity f))) (envs : List (List (σ.vars × RayVal σ))),
          (∃ e ∈ envs, RayEnvAgrees c0 f sibs pos γ e) →
          ∃ e' ∈ idxs.foldl (fun es i => es.flatMap fun e =>
            if i = pos then
              mayMatchRayEnv c0 f sibs pos (args i) (.exact c0) e ++
              mayMatchRayEnv c0 f sibs pos (args i) .pumped e
            else
              mayMatchRayEnv c0 f sibs pos (args i) (.exact (sibs i)) e) envs,
            RayEnvAgrees c0 f sibs pos γ e' by
        exact hfold (List.finRange _) [env] ⟨env, List.mem_singleton_self _, hagr⟩
      intro idxs
      induction idxs with
      | nil => intro _ h; exact h
      | cons hd tl ih =>
          intro envs ⟨e, he, hagre⟩
          have hstep : ∃ em ∈ (if hd = pos then
                mayMatchRayEnv c0 f sibs pos (args hd) (.exact c0) e ++
                mayMatchRayEnv c0 f sibs pos (args hd) .pumped e
              else
                mayMatchRayEnv c0 f sibs pos (args hd) (.exact (sibs hd)) e),
              RayEnvAgrees c0 f sibs pos γ em := by
            by_cases hpos : hd = pos
            · subst hpos
              simp only [↓reduceIte, List.mem_append]
              have harg := hargs' hd
              simp only [Function.update_self] at harg
              cases k with
              | zero =>
                  obtain ⟨em, hem, hagrm⟩ :=
                    mayMatchRayEnv_complete (args hd) (.exact c0) e harg hagre
                  exact ⟨em, Or.inl hem, hagrm⟩
              | succ m =>
                  obtain ⟨em, hem, hagrm⟩ :=
                    mayMatchRayEnv_complete (args hd) .pumped e ⟨m, harg⟩ hagre
                  exact ⟨em, Or.inr hem, hagrm⟩
            · simp only [hpos, ↓reduceIte]
              have harg := hargs' hd
              simp only [Function.update_of_ne hpos] at harg
              exact mayMatchRayEnv_complete (args hd) (.exact (sibs hd)) e harg hagre
          obtain ⟨em, hem, hagrm⟩ := hstep
          exact ih _ ⟨em, List.mem_flatMap.mpr ⟨e, he, hem⟩, hagrm⟩

/-- Pumping-ray infinitude checker using `isNormalBoolMin` AND nonlinear state-tracking `mayMatchRayEnv`!
    Handles BOTH extra-variable equations AND nonlinear rules like `m(x, x) = x`! -/
def checkPumpingRayMin [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (E : List (Equation σ))
    (gtGroundBool : GroundTerm σ → GroundTerm σ → Bool)
    (gtOpenBool : Term σ → Term σ → Bool)
    (cMin : σ.constants)
    (c0 : GroundTerm σ) (pf : σ.functionSymbols)
    (sibs : Fin (σ.functionArity pf) → GroundTerm σ) (pos : Fin (σ.functionArity pf)) : Bool :=
  isNormalBoolMin E gtGroundBool cMin c0 &&
  ((List.finRange _).all fun i => decide (i = pos) || isNormalBoolMin E gtGroundBool cMin (sibs i)) &&
  ((symEqsList E).all fun eq =>
    gtOpenBool eq.right eq.left || (mayMatchRayEnv c0 pf sibs pos eq.left .pumped []).isEmpty)

/-- Every iterate `(oneStepCtx pf sibs pos).iter k c0` is a normal form when `checkPumpingRayMin` accepts. -/
theorem checkPumpingRayMin_normal
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {E : List (Equation σ)} {O : ReductionOrder σ}
    {gtGroundBool : GroundTerm σ → GroundTerm σ → Bool}
    {gtOpenBool : Term σ → Term σ → Bool}
    (hgtG : ∀ u v, gtGroundBool u v = true ↔ O.groundOrder.lt v u)
    (hgtO : ∀ s t, gtOpenBool s t = true → ∀ γ : Grounding σ, O.groundOrder.lt (γ.groundTerm t) (γ.groundTerm s))
    {cMin : σ.constants} (hmin : IsMinConst O.groundOrder cMin)
    {c0 : GroundTerm σ} {pf : σ.functionSymbols}
    {sibs : Fin (σ.functionArity pf) → GroundTerm σ} {pos : Fin (σ.functionArity pf)}
    (hok : checkPumpingRayMin E gtGroundBool gtOpenBool cMin c0 pf sibs pos = true) :
    ∀ k : ℕ, IsNormal (GroundOrderedStep {e | e ∈ E} O.groundOrder) ((oneStepCtx pf sibs pos).iter k c0) := by
  simp only [checkPumpingRayMin, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.isEmpty_iff] at hok
  obtain ⟨⟨hc0_norm, hsibs_norm⟩, havoid⟩ := hok
  intro k
  induction k with
  | zero => exact isNormalBoolMin_sound hgtG hmin hc0_norm
  | succ m ih =>
      intro v ⟨eq, heq, γ, ctx, hlt, hu, _⟩
      have hmem : eq ∈ symEqsList E := (mem_symEqsList_iff E eq).mpr heq
      cases ctx with
      | hole =>
          simp only [GroundCtx.fill_hole] at hu
          rcases havoid eq hmem with hrev | hno
          · exact O.groundOrder.irrefl _ (O.groundOrder.trans hlt (hgtO eq.right eq.left hrev γ))
          · obtain ⟨env', henv', _⟩ :=
              mayMatchRayEnv_complete (c0 := c0) (pf := pf) (sibs := sibs) (pos := pos) (γ := γ)
                eq.left .pumped [] ⟨m, hu.symm⟩ (fun _ _ h => by cases h)
            rw [hno] at henv'; cases henv'
      | app f args p inner =>
          simp only [GroundCtx.iter, oneStepCtx, GroundCtx.fill, GroundTerm.app.injEq] at hu
          obtain ⟨rfl, hargs⟩ := hu
          have hargs' := eq_of_heq hargs
          have hp := congrFun hargs' p
          simp only [Function.update_self] at hp
          by_cases hpeq : p = pos
          · subst hpeq
            simp only [Function.update_self] at hp
            exact ih (inner.fill (γ.groundTerm eq.right)) ⟨eq, heq, γ, inner, hlt, hp, rfl⟩
          · simp only [Function.update_of_ne hpeq] at hp
            have hsn := (hsibs_norm p (List.mem_finRange p)).resolve_left hpeq
            exact isNormalBoolMin_sound hgtG hmin hsn (inner.fill (γ.groundTerm eq.right))
              ⟨eq, heq, γ, inner, hlt, hp, rfl⟩

theorem checkPumpingRayMin_infinite
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {E : List (Equation σ)} {O : ReductionOrder σ}
    {gtGroundBool : GroundTerm σ → GroundTerm σ → Bool}
    {gtOpenBool : Term σ → Term σ → Bool}
    (hgtG : ∀ u v, gtGroundBool u v = true ↔ O.groundOrder.lt v u)
    (hgtO : ∀ s t, gtOpenBool s t = true → ∀ γ : Grounding σ, O.groundOrder.lt (γ.groundTerm t) (γ.groundTerm s))
    {cMin : σ.constants} (hmin : IsMinConst O.groundOrder cMin)
    (hconf : Confluent (GroundOrderedStep {e | e ∈ E} O.groundOrder))
    {c0 : GroundTerm σ} {pf : σ.functionSymbols}
    {sibs : Fin (σ.functionArity pf) → GroundTerm σ} {pos : Fin (σ.functionArity pf)}
    (hok : checkPumpingRayMin E gtGroundBool gtOpenBool cMin c0 pf sibs pos = true) :
    Infinite (TermModel {e | e ∈ E}) :=
  ordered_infinite_termModel_of_pumping_ray hconf (oneStepCtx pf sibs pos) (by intro h; cases h) c0
    (checkPumpingRayMin_normal hgtG hgtO hmin hok)

/-- Check that a pumping ray over extended signature `σ` has its base and all siblings
    ground-joinable in `TermModel E` to lifted original-signature (`σ₀`) ground terms. -/
def checkSigma0RayDef
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {σ₀ : LPSignature} (inc : SigInclusion σ₀ σ)
    (E : List (Equation σ)) (gtGroundBool : GroundTerm σ → GroundTerm σ → Bool) (cMin : σ.constants)
    (fuel : ℕ)
    (c0 : GroundTerm σ) (pf₀ : σ₀.functionSymbols)
    (sibs : Fin (σ.functionArity (inc.mapFunc pf₀)) → GroundTerm σ)
    (pos : Fin (σ.functionArity (inc.mapFunc pf₀)))
    (g0 : GroundTerm σ₀)
    (gsibs : Fin (σ₀.functionArity pf₀) → GroundTerm σ₀) : Bool :=
  checkGroundJoinMin E gtGroundBool cMin fuel (inc.liftGround g0) c0 &&
  (List.finRange (σ.functionArity (inc.mapFunc pf₀))).all fun i =>
    decide (i = pos) ||
    checkGroundJoinMin E gtGroundBool cMin fuel (inc.liftGround (gsibs ((inc.mapFunc_arity pf₀) ▸ i))) (sibs i)

private theorem evalGroundTerm_termModel (E : Set (Equation σ)) (g : GroundTerm σ) :
    @evalGroundTerm σ (TermModel E) (termModelEqStructure E) g = ⟦g⟧ := by
  let _ := termModelEqStructure E
  rw [evalGroundTerm_eq_realizeTerm (fun _ => (⟦g⟧ : TermModel E)) g]
  change @realizeTerm σ (TermModel E) (termModelStructure (empty_respects E))
      (fun _ => (⟦g⟧ : TermModel E)) g.toTerm = ⟦g⟧
  rw [realizeTerm_termModel (empty_respects E) (fun _ => g) g.toTerm]
  exact congrArg (Quotient.mk _) (groundTerm_toTerm (fun _ => g) g)

/-- **Σ₀-Definable Pumping Ray Infinitude Theorem (`origSubalgebra_infinite_of_sigma0_ray`)**:
    If `checkPumpingRayMin` certifies an infinite ray on `pf = inc.mapFunc pf₀` AND
    `checkSigma0RayDef` certifies that its base `c0` and every sibling `sibs i` (`i ≠ pos`)
    are equal in `TermModel E` to lifted `σ₀`-ground terms, then the **`Σ₀`-generated
    subalgebra** `OrigGeneratedCarrier inc (TermModel E)` is **NECESSARILY INFINITE**! -/
theorem origSubalgebra_infinite_of_sigma0_ray
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    {σ₀ : LPSignature} (inc : SigInclusion σ₀ σ)
    {E : List (Equation σ)} {O : ReductionOrder σ}
    {gtGroundBool : GroundTerm σ → GroundTerm σ → Bool}
    {gtOpenBool : Term σ → Term σ → Bool}
    (hgtG : ∀ u v, gtGroundBool u v = true ↔ O.groundOrder.lt v u)
    (hgtO : ∀ s t, gtOpenBool s t = true → ∀ γ : Grounding σ, O.groundOrder.lt (γ.groundTerm t) (γ.groundTerm s))
    {cMin : σ.constants} (hmin : IsMinConst O.groundOrder cMin)
    (hconf : Confluent (GroundOrderedStep {e | e ∈ E} O.groundOrder))
    {fuel : ℕ} {c0 : GroundTerm σ} {pf₀ : σ₀.functionSymbols}
    {sibs : Fin (σ.functionArity (inc.mapFunc pf₀)) → GroundTerm σ}
    {pos : Fin (σ.functionArity (inc.mapFunc pf₀))}
    {g0 : GroundTerm σ₀} {gsibs : Fin (σ₀.functionArity pf₀) → GroundTerm σ₀}
    (hray : checkPumpingRayMin E gtGroundBool gtOpenBool cMin c0 (inc.mapFunc pf₀) sibs pos = true)
    (hdef : checkSigma0RayDef inc E gtGroundBool cMin fuel c0 pf₀ sibs pos g0 gsibs = true) :
    let _ := termModelEqStructure {e | e ∈ E}
    Infinite ↥(@OrigGeneratedCarrier σ₀ σ inc (TermModel {e | e ∈ E}) (termModelEqStructure {e | e ∈ E})) := by
  let _ := termModelEqStructure {e | e ∈ E}
  simp only [checkSigma0RayDef, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hdef
  obtain ⟨hg0_join, hgsibs_join⟩ := hdef
  have hnorm := checkPumpingRayMin_normal hgtG hgtO hmin hray
  -- Construct the lifted `σ₀`-ray directly!
  let pos₀ : Fin (σ₀.functionArity pf₀) := (inc.mapFunc_arity pf₀) ▸ pos
  let rayOrig : ℕ → GroundTerm σ₀ := fun k =>
    Nat.rec g0 (fun _ prev => .app pf₀ (Function.update gsibs pos₀ prev)) k
  have hcong : ∀ k : ℕ, GroundCongruent {e | e ∈ E}
      (inc.liftGround (rayOrig k)) ((oneStepCtx (inc.mapFunc pf₀) sibs pos).iter k c0) := by
    intro k
    induction k with
    | zero => exact checkGroundJoinMin_sound hgtG cMin hg0_join
    | succ m ih =>
        simp only [rayOrig, GroundCtx.iter, oneStepCtx, GroundCtx.fill, SigInclusion.liftGround]
        refine GroundCongruent.app (inc.mapFunc pf₀) fun i => ?_
        by_cases hi : i = pos
        · subst hi
          have hcast : ((inc.mapFunc_arity pf₀) ▸ i) = pos₀ := rfl
          rw [hcast, Function.update_self, Function.update_self]
          exact ih
        · have hne0 : ((inc.mapFunc_arity pf₀) ▸ i) ≠ pos₀ := by
            intro heq; apply hi
            have := congrArg (fun j => (inc.mapFunc_arity pf₀).symm ▸ j) heq
            simpa [pos₀] using this
          rw [Function.update_of_ne hne0, Function.update_of_ne hi]
          have hj := (hgsibs_join i (List.mem_finRange i)).resolve_left hi
          exact checkGroundJoinMin_sound hgtG cMin hj
  -- Inject `ℕ` into `OrigGeneratedCarrier` via `k ↦ ⟦inc.liftGround (rayOrig k)⟧`!
  let embed : ℕ → ↥(@OrigGeneratedCarrier σ₀ σ inc (TermModel {e | e ∈ E}) (termModelEqStructure {e | e ∈ E})) :=
    fun k => ⟨⟦(oneStepCtx (inc.mapFunc pf₀) sibs pos).iter k c0⟧,
      ⟨rayOrig k, by
        rw [evalGroundTerm_termModel]
        exact Quotient.sound (hcong k)⟩⟩
  have hinj : Function.Injective embed := by
    intro i j hij
    have hval : (⟦(oneStepCtx (inc.mapFunc pf₀) sibs pos).iter i c0⟧ : TermModel {e | e ∈ E}) =
        ⟦(oneStepCtx (inc.mapFunc pf₀) sibs pos).iter j c0⟧ := congrArg Subtype.val hij
    by_contra hne
    exact ordered_normal_neq_of_confluent hconf (hnorm i) (hnorm j)
      (fun heq => hne (GroundCtx.iter_injective (by intro h; cases h) c0 heq)) hval
  exact Infinite.of_injective embed hinj

end DirectOps

/-! ## Section 4: Generic `Fin`-Indexed Signatures (`DynSig`) & Computable Admissibility Builders -/

/-- Generic finite first-order equational signature with `nc` constants and `nf` function symbols. -/
abbrev DynSig (nc nf : ℕ) (arities : Fin nf → ℕ) : LPSignature.{0, 0, 0, 0} where
  constants := Fin nc
  vars := ℕ
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := Fin nf
  functionArity := arities

/-- Enumerate all symbol IDs of `DynSig nc nf arities`. -/
def dynAllSyms (nc nf : ℕ) (arities : Fin nf → ℕ) : List (SymId (DynSig nc nf arities)) :=
  (List.finRange nc).map Sum.inl ++ (List.finRange nf).map Sum.inr

theorem mem_dynAllSyms {nc nf : ℕ} {arities : Fin nf → ℕ} (s : SymId (DynSig nc nf arities)) :
    s ∈ dynAllSyms nc nf arities := by
  cases s with
  | inl c => exact List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩)
  | inr f => exact List.mem_append_right _ (List.mem_map.mpr ⟨f, List.mem_finRange f, rfl⟩)

/-- Computable injectivity check for a symbol precedence function on `DynSig`. -/
def checkPrecInj {nc nf : ℕ} {arities : Fin nf → ℕ}
    (prec : SymId (DynSig nc nf arities) → ℕ) : Bool :=
  let syms := dynAllSyms nc nf arities
  syms.all fun s₁ => syms.all fun s₂ => decide (s₁ = s₂) || decide (prec s₁ ≠ prec s₂)

theorem checkPrecInj_sound {nc nf : ℕ} {arities : Fin nf → ℕ}
    {prec : SymId (DynSig nc nf arities) → ℕ} (h : checkPrecInj prec = true) :
    Function.Injective prec := by
  intro s₁ s₂ heq
  simp only [checkPrecInj, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h s₁ (mem_dynAllSyms s₁) s₂ (mem_dynAllSyms s₂) with hEq | hNe
  · exact hEq
  · exact absurd heq hNe

/-- Computable KBO admissibility check on `DynSig`. -/
def checkKBOAdmissible {nc nf : ℕ} {arities : Fin nf → ℕ}
    (w0 : ℕ) (symWeight prec : SymId (DynSig nc nf arities) → ℕ) : Bool :=
  decide (0 < w0) &&
  checkPrecInj prec &&
  ((List.finRange nc).all fun c => decide (w0 ≤ symWeight (.inl c))) &&
  ((List.finRange nf).all fun f => decide (arities f ≠ 0) || decide (w0 ≤ symWeight (.inr f))) &&
  ((List.finRange nf).all fun f =>
    decide (arities f ≠ 1) || decide (symWeight (.inr f) ≠ 0) ||
    ((dynAllSyms nc nf arities).all fun s => decide (s = .inr f) || decide (prec s < prec (.inr f))))

/-- Construct a verified `KBOSpec (DynSig nc nf arities)` from computable parameters. -/
def mkKBOSpec? {nc nf : ℕ} {arities : Fin nf → ℕ}
    (w0 : ℕ) (symWeight prec : SymId (DynSig nc nf arities) → ℕ) :
    Option (KBOSpec (DynSig nc nf arities)) :=
  if h : checkKBOAdmissible w0 symWeight prec = true then
    some {
      w0 := w0
      hw0 := by
        simp only [checkKBOAdmissible, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1.1.1.1
      symWeight := symWeight
      prec := prec
      prec_inj := by
        simp only [checkKBOAdmissible, Bool.and_eq_true] at h
        exact checkPrecInj_sound h.1.1.1.2
      const_weight := fun c => by
        simp only [checkKBOAdmissible, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
        exact h.1.1.2 c (List.mem_finRange c)
      nullary_weight := fun f har => by
        simp only [checkKBOAdmissible, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
          decide_eq_true_eq] at h
        exact (h.1.2 f (List.mem_finRange f)).resolve_left (not_not.mpr har)
      unary_zero_max := fun f har hw s hne => by
        simp only [checkKBOAdmissible, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
          decide_eq_true_eq] at h
        have har' : arities f = 1 := har
        have hf := (h.2 f (List.mem_finRange f)).resolve_left (by simp [har', hw])
        exact (hf s (mem_dynAllSyms s)).resolve_left hne
    }
  else none

/-- Construct a verified `LPOSpec (DynSig nc nf arities)` from computable precedence. -/
def mkLPOSpec? {nc nf : ℕ} {arities : Fin nf → ℕ}
    (prec : SymId (DynSig nc nf arities) → ℕ) :
    Option (LPOSpec (DynSig nc nf arities)) :=
  if h : checkPrecInj prec = true then
    some { prec := prec, prec_inj := checkPrecInj_sound h }
  else none

/-- Computable minimum-constant check for `LPOSpec` on `DynSig`. -/
def checkMinConstLPO {nc nf : ℕ} {arities : Fin nf → ℕ}
    (spec : LPOSpec (DynSig nc nf arities)) (cMin : Fin nc) : Bool :=
  (dynAllSyms nc nf arities).all fun s => decide (s = .inl cMin) || decide (spec.prec (.inl cMin) < spec.prec s)

theorem checkMinConstLPO_sound {nc nf : ℕ} {arities : Fin nf → ℕ}
    (spec : LPOSpec (DynSig nc nf arities)) (cMin : Fin nc)
    (h : checkMinConstLPO spec cMin = true) :
    IsMinConst spec.toTotalGroundOrder cMin := by
  apply lpo_isMinConst
  intro s hne
  simp only [checkMinConstLPO, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact (h s (mem_dynAllSyms s)).resolve_left hne

/-- Computable minimum-constant check for `KBOSpec` on `DynSig`. -/
def checkMinConstKBO {nc nf : ℕ} {arities : Fin nf → ℕ}
    (spec : KBOSpec (DynSig nc nf arities)) (cMin : Fin nc) : Bool :=
  decide (spec.symWeight (.inl cMin) = spec.w0) &&
  (dynAllSyms nc nf arities).all fun s => decide (s = .inl cMin) || decide (spec.prec (.inl cMin) < spec.prec s)

theorem checkMinConstKBO_sound {nc nf : ℕ} {arities : Fin nf → ℕ}
    (spec : KBOSpec (DynSig nc nf arities)) (cMin : Fin nc)
    (h : checkMinConstKBO spec cMin = true) :
    IsMinConst spec.toTotalGroundOrder cMin := by
  simp only [checkMinConstKBO, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  exact kbo_isMinConst spec cMin h.1 fun s hne => (h.2 s (mem_dynAllSyms s)).resolve_left hne

#print axioms verifyOrderedModelDirect_sound
#print axioms checkPumpingRayMin_infinite
#print axioms origSubalgebra_infinite_of_sigma0_ray
#print axioms checkMinConstLPO_sound
#print axioms checkMinConstKBO_sound

end Mettapedia.Logic.SaturatedModels.OrderedDirect
