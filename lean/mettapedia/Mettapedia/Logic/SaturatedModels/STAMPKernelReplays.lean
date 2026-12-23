module

public import Mettapedia.Logic.SaturatedModels.OrderedCompletionCert
public import Mathlib.Data.Fintype.Card

/-!
# Lean-Kernel Replays on Real STAMP Problems

This module provides end-to-end Lean-kernel replays instantiating
`OrderedCompletion.historyFree_ordered_model_reduct`, `TermOrders.kboGt`, and
`TermOrders.lpoGt` on real problems from the Janota–Rawson–Schulz STAMP corpus:

1. **STAMP `477_1426` (`InfiniteOnly` theorem, kernel-verified on both halves)**:
   - Equation 477: `∀ X Y, m(Y, m(X, m(Y, m(Y, Y)))) = X`.
   - Negated equation 1426: `a ≠ m(m(a, a), m(a, m(a, a)))`.
   - Model half (`stamp_477_1426_certified_model`): instantiates
     `historyFree_ordered_model_reduct` with exact Vampire KBO (`m > a`, unit weights),
     verifying all extended critical pairs and ground separation of `a` from
     `m(m(a, a), m(a, m(a, a)))`.
   - Finite-impossibility half (`stamp_477_1426_no_finite_model`): proves by finite
     bijectivity (`F_y(G_y(x)) = x ⇒ G_y(F_y(x)) = x`) that every finite magma satisfying
     equation 477 also satisfies equation 1426.
   - Combined `InfiniteOnly` theorem (`stamp_477_1426_infinite_only`): `TermModel` is a
     certified infinite model of `477_1426`, and no finite model exists.

2. **JRS PAAR 2026 Figure 1 (`118_274`, all 16 duplicating LPO rules + extended signature)**:
   - Exact signature inclusion `{m, a, b} ↪ {m, f0, f1, a, b, f2, f3, f4}`.
   - Exact LPO precedence `m > f1 > f0 > f4 > f3 > f2 > b > a` strictly orienting all
     16 rules including the duplicating rule `m(X, X) → f0(f0(X, X), X)` (outside KBO).
   - Kernel proof that the original open axiom `X = m(Y, m(m(X, Y), Y))` is ground-joinable
     in two steps (`r15` + `r9`) under `LPOClosure`.

3. **Unoriented STAMP family (`481_1488`, `3161_*`, `1523_*`, `2132_*`) under `LPOClosure`**:
   - Kernel proof that the unoriented extra-variable equation `m(X0, X0) = m(X1, X1)`
     coexisting with the Vampire naming rule `m(X0, X0) → sF1` (`m > sF1`) is
     ground-joinable under `LPOClosure` via two oriented reductions to `sF1`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.STAMPKernelReplays

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.LP.ClauseModels
open Mettapedia.Logic.Relation
open Mettapedia.Logic.SaturatedModels
open Mettapedia.Logic.SaturatedModels.Ordered
open Mettapedia.Logic.SaturatedModels.TermOrders
open Mettapedia.Logic.SaturatedModels.OrderedCompletion

/-! ## 1. STAMP `477_1426`: End-to-End Lean-Kernel `InfiniteOnly` Theorem -/

section Stamp477_1426

inductive Const477 where
  | a
  deriving DecidableEq

inductive Func477 where
  | m
  deriving DecidableEq

abbrev sig477 : LPSignature where
  constants := Const477
  vars := ℕ
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := Func477
  functionArity := fun _ => 2

def mulT477 (s t : Term sig477) : Term sig477 :=
  .app Func477.m ![s, t]

def mulG477 (s t : GroundTerm sig477) : GroundTerm sig477 :=
  .app Func477.m ![s, t]

def idIncl477 : SigInclusion sig477 sig477 where
  mapConst := id
  mapFunc := id
  mapFunc_arity _ := rfl
  mapVar := id

def kbo477 : KBOSpec sig477 where
  w0 := 1
  hw0 := Nat.zero_lt_one
  symWeight _ := 1
  prec
    | .inl .a => 0
    | .inr .m => 1
  prec_inj := by
    intro x y h
    rcases x with cx | fx <;> rcases y with cy | fy
    · cases cx; cases cy; rfl
    · cases cx; cases fy; simp at h
    · cases fx; cases cy; simp at h
    · cases fx; cases fy; rfl
  const_weight _ := le_rfl
  nullary_weight f h := by cases f; cases h
  unary_zero_max f h := by cases f; cases h

/-- Equation 477 oriented LHS → RHS: `m(Y, m(X, m(Y, m(Y, Y)))) = X`. -/
def eq477 : Equation sig477 :=
  ⟨mulT477 (.var 1) (mulT477 (.var 0) (mulT477 (.var 1) (mulT477 (.var 1) (.var 1)))), .var 0⟩

/-- Negated equation 1426 RHS ground term: `m(m(a, a), m(a, m(a, a)))`. -/
def goalRhs477 : GroundTerm sig477 :=
  mulG477 (mulG477 (.const .a) (.const .a))
    (mulG477 (.const .a) (mulG477 (.const .a) (.const .a)))

/-- `eq477` is strictly oriented left-to-right by `kbo477`. -/
theorem eq477_kbo_oriented : kboGt kbo477 eq477.left eq477.right := by
  have hw : kbo477.termWeight eq477.right < kbo477.termWeight eq477.left := by
    simp only [eq477, mulT477, KBOSpec.termWeight, kbo477, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    omega
  have hv : ∀ v : ℕ, varCount v eq477.right ≤ varCount v eq477.left := by
    intro v
    simp only [eq477, mulT477, varCount, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    omega
  unfold kboGt
  exact ⟨hv, Or.inl hw⟩

private def tsize477 : Term sig477 → ℕ
  | .var _ => 1
  | .const _ => 1
  | .app _ args => 1 + tsize477 (args 0) + tsize477 (args 1)

private theorem tsize477_mul (u v : Term sig477) :
    tsize477 (mulT477 u v) = 1 + tsize477 u + tsize477 v := by
  simp [mulT477, tsize477]

private def gsize477 : GroundTerm sig477 → ℕ
  | .const _ => 1
  | .app _ args => 1 + gsize477 (args 0) + gsize477 (args 1)

private theorem gsize477_mul (u v : GroundTerm sig477) :
    gsize477 (mulG477 u v) = 1 + gsize477 u + gsize477 v := by
  simp [mulG477, gsize477]

private theorem gsize477_pos (t : GroundTerm sig477) : 1 ≤ gsize477 t := by
  cases t with
  | const _ => simp [gsize477]
  | app f args =>
      cases f; simp only [gsize477]
      omega

private theorem groundTerm_mulT477 (γ : Grounding sig477) (s t : Term sig477) :
    γ.groundTerm (mulT477 s t) = mulG477 (γ.groundTerm s) (γ.groundTerm t) := by
  simp only [mulT477, mulG477, Grounding.groundTerm]
  congr 1; funext i; fin_cases i <;> rfl

private theorem eq477_left_ground_size (γ : Grounding sig477) :
    9 ≤ gsize477 (γ.groundTerm eq477.left) := by
  have hx := gsize477_pos (γ 0)
  have hy := gsize477_pos (γ 1)
  have hL : γ.groundTerm eq477.left =
      mulG477 (γ 1) (mulG477 (γ 0) (mulG477 (γ 1) (mulG477 (γ 1) (γ 1)))) := by
    simp only [eq477, groundTerm_mulT477, Grounding.groundTerm]
  rw [hL]
  simp only [gsize477_mul]
  omega

private theorem eq477_rev_impossible (γ : Grounding sig477)
    (hlt : kbo477.toTotalGroundOrder.lt (γ.groundTerm eq477.left) (γ.groundTerm eq477.right)) :
    False := by
  have hfwd : kbo477.toTotalGroundOrder.lt (γ.groundTerm eq477.right) (γ.groundTerm eq477.left) :=
    kboGt_ground_subst kbo477 eq477_kbo_oriented γ
  exact kbo477.toTotalGroundOrder.asymm hlt hfwd

private theorem normal_of_size_le_8 {t : GroundTerm sig477} (ht : gsize477 t ≤ 8) :
    IsNormal (GroundOrderedStep {e | e ∈ [eq477]} kbo477.toTotalGroundOrder) t := by
  rintro v ⟨eq, heq, γ, c, hlt, hu, _⟩
  rcases heq with h | h
  · simp only [Set.mem_ofPred_eq, List.mem_singleton] at h; subst h
    have hge : 9 ≤ gsize477 (c.fill (γ.groundTerm eq477.left)) := by
      have hmono : ∀ (ctx : GroundCtx sig477) (s : GroundTerm sig477),
          gsize477 s ≤ gsize477 (ctx.fill s) := by
        intro ctx s
        induction ctx with
        | hole => simp [GroundCtx.fill]
        | app f args pos inner ih =>
            cases f; simp only [GroundCtx.fill, gsize477]
            fin_cases pos
            · have h0 : Function.update args 0 (inner.fill s) 0 = inner.fill s := Function.update_self ..
              change gsize477 s ≤ 1 + gsize477 (Function.update args 0 (inner.fill s) 0) +
                gsize477 (Function.update args 0 (inner.fill s) 1)
              rw [h0]; omega
            · have h1 : Function.update args 1 (inner.fill s) 1 = inner.fill s := Function.update_self ..
              change gsize477 s ≤ 1 + gsize477 (Function.update args 1 (inner.fill s) 0) +
                gsize477 (Function.update args 1 (inner.fill s) 1)
              rw [h1]; omega
      exact le_trans (eq477_left_ground_size γ) (hmono c _)
    rw [← hu] at hge; omega
  · simp only [Set.mem_ofPred_eq, List.mem_singleton] at h
    have hl : eq.left = eq477.right := congrArg Equation.right h
    have hr : eq.right = eq477.left := congrArg Equation.left h
    rw [hl, hr] at hlt
    exact eq477_rev_impossible γ hlt

theorem normal_a_477 :
    IsNormal (GroundOrderedStep {e | e ∈ [eq477]} kbo477.toTotalGroundOrder) (.const .a) :=
  normal_of_size_le_8 (by decide)

theorem normal_goalRhs477 :
    IsNormal (GroundOrderedStep {e | e ∈ [eq477]} kbo477.toTotalGroundOrder) goalRhs477 := by
  rintro v ⟨eq, heq, γ, c, hlt, hu, _⟩
  rcases heq with h | h
  · simp only [Set.mem_ofPred_eq, List.mem_singleton] at h; subst h
    cases c with
    | hole =>
        simp only [GroundCtx.fill_hole] at hu
        have hL : γ.groundTerm eq477.left =
            mulG477 (γ 1) (mulG477 (γ 0) (mulG477 (γ 1) (mulG477 (γ 1) (γ 1)))) := by
          simp only [eq477, groundTerm_mulT477, Grounding.groundTerm]
        rw [hL, goalRhs477] at hu
        simp only [mulG477, GroundTerm.app.injEq, heq_eq_eq, true_and] at hu
        have h1 : mulG477 (.const .a) (.const .a) = γ 1 := by
          simpa [mulG477] using congrFun hu (0 : Fin 2)
        have h2 : mulG477 (.const .a) (mulG477 (.const .a) (.const .a)) =
            mulG477 (γ 0) (mulG477 (γ 1) (mulG477 (γ 1) (γ 1))) := by
          simpa [mulG477] using congrFun hu (1 : Fin 2)
        have hsz := congrArg gsize477 h2
        rw [← h1] at hsz
        have hx := gsize477_pos (γ 0)
        simp only [gsize477_mul, gsize477] at hsz
        omega
    | app f args pos inner =>
        cases f
        simp only [GroundCtx.fill, goalRhs477, mulG477, GroundTerm.app.injEq, heq_eq_eq, true_and] at hu
        fin_cases pos
        · have hsub : mulG477 (.const .a) (.const .a) = inner.fill (γ.groundTerm eq477.left) := by
            simpa [mulG477, Function.update_self] using congrFun hu (0 : Fin 2)
          exact normal_of_size_le_8 (t := mulG477 (.const .a) (.const .a)) (by simp [gsize477_mul, gsize477])
            (inner.fill (γ.groundTerm eq477.right)) ⟨eq477, Or.inl (by simp), γ, inner, hlt, hsub, rfl⟩
        · have hsub : mulG477 (.const .a) (mulG477 (.const .a) (.const .a)) =
              inner.fill (γ.groundTerm eq477.left) := by
            simpa [mulG477, Function.update_self] using congrFun hu (1 : Fin 2)
          exact normal_of_size_le_8 (t := mulG477 (.const .a) (mulG477 (.const .a) (.const .a)))
            (by simp [gsize477_mul, gsize477])
            (inner.fill (γ.groundTerm eq477.right)) ⟨eq477, Or.inl (by simp), γ, inner, hlt, hsub, rfl⟩
  · simp only [Set.mem_ofPred_eq, List.mem_singleton] at h
    have hl : eq.left = eq477.right := congrArg Equation.right h
    have hr : eq.right = eq477.left := congrArg Equation.left h
    rw [hl, hr] at hlt
    exact eq477_rev_impossible γ hlt

private theorem kboClosure_eq477_inst
    {eqC gtC : List (Term sig477 × Term sig477)} (x y : Term sig477) :
    KBOClosure kbo477 eqC gtC
      (mulT477 y (mulT477 x (mulT477 y (mulT477 y y)))) x := by
  have hinner : KBOClosure kbo477 eqC gtC (mulT477 x (mulT477 y (mulT477 y y))) x :=
    KBOClosure.subterm_eq (σ := sig477) Func477.m ![x, mulT477 y (mulT477 y y)] (0 : Fin 2) (.refl _)
  exact KBOClosure.subterm_gt (σ := sig477) Func477.m
    ![y, mulT477 x (mulT477 y (mulT477 y y))] (1 : Fin 2) hinner

private theorem apply_mulT477 (μ : Subst sig477) (s t : Term sig477) :
    μ.applyTerm (mulT477 s t) = mulT477 (μ.applyTerm s) (μ.applyTerm t) := by
  simp only [mulT477, Subst.applyTerm]
  congr 1; funext i; fin_cases i <;> rfl

private theorem rename_mulT477 (ρ : ℕ → ℕ) (s t : Term sig477) :
    renameTerm ρ (mulT477 s t) = mulT477 (renameTerm ρ s) (renameTerm ρ t) := by
  simp only [mulT477, renameTerm]
  congr 1; funext i; fin_cases i <;> rfl

private theorem mulT477_inj {a b c d : Term sig477} (h : mulT477 a b = mulT477 c d) :
    a = c ∧ b = d := by
  simp only [mulT477, Term.app.injEq, heq_eq_eq, true_and] at h
  exact ⟨by simpa using congrFun h (0 : Fin 2),
         by simpa using congrFun h (1 : Fin 2)⟩

/-- Exact list of the 4 non-variable subterms of `eq477.left`:
    root, `[1]`, `[1, 1]`, `[1, 1, 1]`. -/
private theorem eq477_nonVarPositions_mem {tc : FirstOrderRewriting.Context sig477} {sub : Term sig477}
    (h : (tc, sub) ∈ nonVarPositions eq477.left) :
    (tc = .hole ∧ sub = eq477.left) ∨
    sub = mulT477 (.var 0) (mulT477 (.var 1) (mulT477 (.var 1) (.var 1))) ∨
    sub = mulT477 (.var 1) (mulT477 (.var 1) (.var 1)) ∨
    sub = mulT477 (.var 1) (.var 1) := by
  have hstep : ∀ (a b : Term sig477) (c : FirstOrderRewriting.Context sig477) (s : Term sig477),
      (c, s) ∈ nonVarPositions (mulT477 a b) →
      (c = .hole ∧ s = mulT477 a b) ∨
      (∃ c', (c', s) ∈ nonVarPositions a) ∨
      (∃ c', (c', s) ∈ nonVarPositions b) := by
    intro a b c s hs
    simp only [mulT477, nonVarPositions, List.mem_cons, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and] at hs
    rcases hs with h0 | ⟨i, ⟨c', s'⟩, hmem, hmk⟩
    · cases h0; exact Or.inl ⟨rfl, rfl⟩
    · cases hmk; fin_cases i
      · exact Or.inr (Or.inl ⟨c', hmem⟩)
      · exact Or.inr (Or.inr ⟨c', hmem⟩)
  rcases hstep _ _ tc sub h with hroot | ⟨c', hvar⟩ | ⟨c1, h1⟩
  · exact Or.inl hroot
  · simp [nonVarPositions] at hvar
  · rcases hstep _ _ c1 sub h1 with ⟨_, rfl⟩ | ⟨c', hvar⟩ | ⟨c2, h2⟩
    · exact Or.inr (Or.inl rfl)
    · simp [nonVarPositions] at hvar
    · rcases hstep _ _ c2 sub h2 with ⟨_, rfl⟩ | ⟨c', hvar⟩ | ⟨c3, h3⟩
      · exact Or.inr (Or.inr (Or.inl rfl))
      · simp [nonVarPositions] at hvar
      · rcases hstep _ _ c3 sub h3 with ⟨_, rfl⟩ | ⟨c', hvar⟩ | ⟨c', hvar⟩
        · exact Or.inr (Or.inr (Or.inr rfl))
        · simp [nonVarPositions] at hvar
        · simp [nonVarPositions] at hvar

/-- Every extended critical pair of `[eq477]` is ground-joinable:
    - Any CP using the flipped orientation `eq477.right → eq477.left` has an infeasible `gtC`.
    - Forward-forward root overlap gives `cp.lhs = cp.rhs` (`GJ.refl`).
    - All three proper non-variable overlaps fail unification by a term-size occurs-check. -/
theorem eq477_all_cps_gj :
    ∀ cp ∈ extendedCriticalPairs natDisjointVarSplit [eq477],
      GJ {e | e ∈ [eq477]} kbo477.toReductionOrder (KBOClosure kbo477)
        [] cp.gtC cp.lhs cp.rhs := by
  intro cp hcp
  simp only [extendedCriticalPairs, List.mem_flatMap, List.mem_filterMap] at hcp
  obtain ⟨eq₁, heq₁, ⟨tc, sub⟩, hpos, eq₂, heq₂, hres⟩ := hcp
  simp only [symEqsList, List.mem_append, List.mem_map, List.mem_singleton] at heq₁ heq₂
  have hmem_pair : ∀ eq : Equation sig477,
      (eq = eq477 ∨ ∃ a, a = eq477 ∧ { left := a.right, right := a.left } = eq) →
      eq = eq477 ∨ eq = ⟨eq477.right, eq477.left⟩ := by
    rintro eq (rfl | ⟨_, rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hmem_pair eq₁ heq₁ with rfl | rfl
  · rcases hmem_pair eq₂ heq₂ with rfl | rfl
    · -- Both forward: `eq₁ = eq477`, `eq₂ = eq477`.
      split at hres
      · cases hres
      · rename_i μ hu
        have hsound := unifyTotal_sound _ μ hu
        have hpair := hsound _ (List.mem_cons_self ..)
        simp only [Option.some.injEq] at hres
        subst hres
        rcases eq477_nonVarPositions_mem hpos with ⟨rfl, rfl⟩ | rfl | rfl | rfl
        · -- Root overlap
          have heqM : mulT477 (μ (natDisjointVarSplit.left 1))
                (mulT477 (μ (natDisjointVarSplit.left 0))
                  (mulT477 (μ (natDisjointVarSplit.left 1))
                    (mulT477 (μ (natDisjointVarSplit.left 1)) (μ (natDisjointVarSplit.left 1))))) =
              mulT477 (μ (natDisjointVarSplit.right 1))
                (mulT477 (μ (natDisjointVarSplit.right 0))
                  (mulT477 (μ (natDisjointVarSplit.right 1))
                    (mulT477 (μ (natDisjointVarSplit.right 1)) (μ (natDisjointVarSplit.right 1))))) := by
            simpa [eq477, renameEq, rename_mulT477, apply_mulT477, renameTerm, Subst.applyTerm] using hpair
          have h0 : μ (natDisjointVarSplit.left 0) = μ (natDisjointVarSplit.right 0) :=
            (mulT477_inj (mulT477_inj heqM).2).1
          have hcp_eq : μ.applyTerm (renameEq natDisjointVarSplit.left eq477).right =
              μ.applyTerm ((renameContext natDisjointVarSplit.left .hole).fill
                (renameEq natDisjointVarSplit.right eq477).right) := by
            simpa [eq477, renameEq, renameTerm, renameContext, FirstOrderRewriting.Context.fill,
              Subst.applyTerm] using h0
          rw [hcp_eq]
          exact .refl _ _ _
        · -- Position `[1]`
          have heqM : mulT477 (μ (natDisjointVarSplit.left 0))
                (mulT477 (μ (natDisjointVarSplit.left 1))
                  (mulT477 (μ (natDisjointVarSplit.left 1)) (μ (natDisjointVarSplit.left 1)))) =
              mulT477 (μ (natDisjointVarSplit.right 1))
                (mulT477 (μ (natDisjointVarSplit.right 0))
                  (mulT477 (μ (natDisjointVarSplit.right 1))
                    (mulT477 (μ (natDisjointVarSplit.right 1)) (μ (natDisjointVarSplit.right 1))))) := by
            simpa [eq477, renameEq, rename_mulT477, apply_mulT477, renameTerm, Subst.applyTerm] using hpair
          have ⟨_, hrest⟩ := mulT477_inj heqM
          have ⟨_, hrest2⟩ := mulT477_inj hrest
          have ⟨hy, hcontra⟩ := mulT477_inj hrest2
          have hsz := congrArg tsize477 hcontra
          rw [hy, tsize477_mul] at hsz
          omega
        · -- Position `[1, 1]`
          have heqM : mulT477 (μ (natDisjointVarSplit.left 1))
                (mulT477 (μ (natDisjointVarSplit.left 1)) (μ (natDisjointVarSplit.left 1))) =
              mulT477 (μ (natDisjointVarSplit.right 1))
                (mulT477 (μ (natDisjointVarSplit.right 0))
                  (mulT477 (μ (natDisjointVarSplit.right 1))
                    (mulT477 (μ (natDisjointVarSplit.right 1)) (μ (natDisjointVarSplit.right 1))))) := by
            simpa [eq477, renameEq, rename_mulT477, apply_mulT477, renameTerm, Subst.applyTerm] using hpair
          have ⟨hy, hrest⟩ := mulT477_inj heqM
          have ⟨_, hcontra⟩ := mulT477_inj hrest
          have hsz := congrArg tsize477 hcontra
          rw [hy, tsize477_mul, tsize477_mul] at hsz
          omega
        · -- Position `[1, 1, 1]`
          have heqM : mulT477 (μ (natDisjointVarSplit.left 1)) (μ (natDisjointVarSplit.left 1)) =
              mulT477 (μ (natDisjointVarSplit.right 1))
                (mulT477 (μ (natDisjointVarSplit.right 0))
                  (mulT477 (μ (natDisjointVarSplit.right 1))
                    (mulT477 (μ (natDisjointVarSplit.right 1)) (μ (natDisjointVarSplit.right 1))))) := by
            simpa [eq477, renameEq, rename_mulT477, apply_mulT477, renameTerm, Subst.applyTerm] using hpair
          have ⟨hy, hcontra⟩ := mulT477_inj heqM
          have hsz := congrArg tsize477 hcontra
          rw [hy, tsize477_mul, tsize477_mul, tsize477_mul] at hsz
          omega
    · -- `eq₂` is flipped (`eq477.right → eq477.left`): second constraint in `cp.gtC` is infeasible!
      split at hres
      · cases hres
      · rename_i μ _
        simp only [Option.some.injEq] at hres
        subst hres
        let eqFlip : Equation sig477 := ⟨eq477.right, eq477.left⟩
        let gtList :=
          [(μ.applyTerm (renameEq natDisjointVarSplit.left eq477).left,
            μ.applyTerm (renameEq natDisjointVarSplit.left eq477).right),
           (μ.applyTerm (renameEq natDisjointVarSplit.right eqFlip).left,
            μ.applyTerm (renameEq natDisjointVarSplit.right eqFlip).right)]
        have hstep1 : KBOClosure kbo477 [] gtList
            (μ.applyTerm (renameEq natDisjointVarSplit.right eqFlip).left)
            (μ.applyTerm (renameEq natDisjointVarSplit.right eqFlip).right) :=
          .base (by simp [gtList])
        have hstep2 : KBOClosure kbo477 [] gtList
            (μ.applyTerm (renameEq natDisjointVarSplit.right eqFlip).right)
            (μ.applyTerm (renameEq natDisjointVarSplit.right eqFlip).left) := by
          simpa only [eqFlip, renameEq, eq477, rename_mulT477, apply_mulT477, renameTerm,
            Subst.applyTerm] using
            kboClosure_eq477_inst (eqC := []) (gtC := gtList)
              (μ (natDisjointVarSplit.right 0)) (μ (natDisjointVarSplit.right 1))
        exact GJ.infeasible _ (KBOClosure.trans hstep1 hstep2)
  · -- `eq₁` is flipped (`eq477.right = .var 0`): `nonVarPositions (.var 0)` is EMPTY!
    simp [eq477, nonVarPositions] at hpos

/-- Open input axiom `eq477` is ground-joinable in 1 oriented step. -/
theorem eq477_open_axiom_gj :
    GJ {e | e ∈ [eq477]} kbo477.toReductionOrder (KBOClosure kbo477)
      [] [] eq477.left eq477.right := by
  have hL : (Subst.id sig477).applyTerm eq477.left = eq477.left := Subst.applyTerm_id _
  have hR : (Subst.id sig477).applyTerm eq477.right = eq477.right := Subst.applyTerm_id _
  change GJ {e | e ∈ [eq477]} kbo477.toReductionOrder (KBOClosure kbo477) [] []
    (FirstOrderRewriting.Context.hole.fill eq477.left) eq477.right
  rw [← hL]
  refine GJ.stepL (E := {e | e ∈ [eq477]}) (O := kbo477.toReductionOrder)
    (cls := KBOClosure kbo477) eq477 (Or.inl (by simp)) (Subst.id sig477) .hole ?_ ?_
  · rw [hL, hR]
    exact kboClosure_eq477_inst (.var 0) (.var 1)
  · rw [FirstOrderRewriting.Context.fill, hR]
    exact .refl _ _ _

/-- **Certified Model Half for STAMP `477_1426`**:
    `TermModel {e | e ∈ [eq477]}` is a nonempty model of the exact STAMP `477_1426` CNF. -/
theorem stamp_477_1426_certified_model :
    let _ := termModelEqStructure {e | e ∈ [eq477]}
    let _ := idIncl477.reductStructure (TermModel {e | e ∈ [eq477]})
    Nonempty (TermModel {e | e ∈ [eq477]}) ∧
    Models [[Lit.pos (.inr (eq477.left, eq477.right))],
            [Lit.neg (.inr ((GroundTerm.const Const477.a).toTerm, goalRhs477.toTerm))]]
      (TermModel {e | e ∈ [eq477]}) := by
  have hlift_t : ∀ t : Term sig477, idIncl477.liftTerm t = t := by
    intro t
    induction t with
    | var _ => rfl
    | const _ => rfl
    | app f ts ih =>
        simp only [SigInclusion.liftTerm, idIncl477, id_eq]
        congr 1; funext i; exact ih i
  have hlift_g : ∀ g : GroundTerm sig477, idIncl477.liftGround g = g := by
    intro g
    induction g with
    | const _ => rfl
    | app f args ih =>
        simp only [SigInclusion.liftGround, idIncl477, id_eq]
        congr 1; funext i; exact ih i
  simpa only [List.map_cons, List.map_nil, List.nil_append, List.cons_append] using
    historyFree_ordered_model_reduct idIncl477 Function.injective_id
      natDisjointVarSplit [eq477] kbo477.toReductionOrder (kboClosureSound kbo477)
      eq477_all_cps_gj [eq477] [(.const .a, goalRhs477)]
      (by
        intro eq heq; simp only [List.mem_singleton] at heq; subst heq
        rw [hlift_t, hlift_t]; exact eq477_open_axiom_gj)
      (by
        intro d hd; simp only [List.mem_singleton] at hd; subst hd
        rw [hlift_g, hlift_g]
        exact ⟨.const .a, goalRhs477, .refl, .refl, normal_a_477, normal_goalRhs477, by
          intro h; cases h⟩)
      ⟨.const .a⟩

private theorem realize_mulT477 {D : Type} [S : (language sig477).Structure D]
    (ρ : ℕ → D) (s t : Term sig477) :
    realizeTerm ρ (mulT477 s t) =
      S.funMap (FunctionSymbol.function Func477.m) ![realizeTerm ρ s, realizeTerm ρ t] := by
  simp only [mulT477, realizeTerm]
  congr 1; funext i; fin_cases i <;> rfl

/-- **Finite-Impossibility Half for STAMP `477_1426`**:
    No finite `(language sig477).Structure D` can model `477_1426`.
    Proof via finite inverse-rotation: for fixed `y`, `F_y(x) = m(y, x)` and
    `G_y(x) = m(x, m(y, m(y, y)))` satisfy `F_y(G_y(x)) = x` by eq 477, hence
    `G_y(F_y(x)) = x` on any finite carrier `D`; setting `y = x = a₀` yields eq 1426! -/
theorem stamp_477_1426_no_finite_model (D : Type) [Finite D] [S : (language sig477).Structure D] :
    ¬ Models [[Lit.pos (.inr (eq477.left, eq477.right))],
              [Lit.neg (.inr ((GroundTerm.const Const477.a).toTerm, goalRhs477.toTerm))]] D := by
  intro hM
  let op : D → D → D := fun u v => S.funMap (FunctionSymbol.function Func477.m) ![u, v]
  have h477 : ∀ x y : D, op y (op x (op y (op y y))) = x := by
    intro x y
    let ρ : ℕ → D := fun n => if n = 0 then x else y
    have hcl := hM [Lit.pos (.inr (eq477.left, eq477.right))] (by simp) ρ
    rcases hcl with ⟨l, hl, htrue⟩
    simp only [List.mem_singleton] at hl; subst hl
    simp only [TrueAt, Holds, eq477, realize_mulT477] at htrue
    simpa only [op, realizeTerm, ρ, ↓reduceIte, Nat.one_ne_zero] using htrue
  let a₀ : D := S.funMap (FunctionSymbol.constant Const477.a) Fin.elim0
  let F : D → D := fun z => op a₀ z
  let G : D → D := fun z => op z (op a₀ (op a₀ a₀))
  have hFG : ∀ z : D, F (G z) = z := fun z => h477 z a₀
  have hF_surj : Function.Surjective F := fun z => ⟨G z, hFG z⟩
  have hF_inj : Function.Injective F := Finite.injective_iff_surjective.mpr hF_surj
  have hGF : ∀ z : D, G (F z) = z := fun z => hF_inj (by rw [hFG])
  have h1426 : G (F a₀) = a₀ := hGF a₀
  have hneg := hM [Lit.neg (.inr ((GroundTerm.const Const477.a).toTerm, goalRhs477.toTerm))]
    (by simp) (fun _ => a₀)
  rcases hneg with ⟨l, hl, htrue⟩
  simp only [List.mem_singleton] at hl; subst hl
  simp only [TrueAt, Holds] at htrue
  apply htrue
  have hgoal_eval :
      realizeTerm (fun _ : ℕ => a₀) goalRhs477.toTerm = G (F a₀) := by
    have hto : ∀ u v : GroundTerm sig477,
        (mulG477 u v).toTerm = mulT477 u.toTerm v.toTerm := by
      intro u v; simp only [mulG477, mulT477, GroundTerm.toTerm]
      congr 1; funext i; fin_cases i <;> rfl
    simp only [goalRhs477, hto, realize_mulT477]
    rfl
  rw [hgoal_eval]
  simpa only [GroundTerm.toTerm, realizeTerm, a₀] using h1426.symm

/-- **Combined Kernel-Certified `InfiniteOnly` Theorem for STAMP `477_1426`**:
    1. `TermModel {e | e ∈ [eq477]}` is a certified infinite model of `477_1426`.
    2. Every model of `477_1426` is infinite (no finite model exists). -/
theorem stamp_477_1426_infinite_only :
    let _ := termModelEqStructure {e | e ∈ [eq477]}
    let _ := idIncl477.reductStructure (TermModel {e | e ∈ [eq477]})
    Infinite (TermModel {e | e ∈ [eq477]}) ∧
    Models [[Lit.pos (.inr (eq477.left, eq477.right))],
            [Lit.neg (.inr ((GroundTerm.const Const477.a).toTerm, goalRhs477.toTerm))]]
      (TermModel {e | e ∈ [eq477]}) ∧
    (∀ (D : Type) [Finite D] [(language sig477).Structure D],
      ¬ Models [[Lit.pos (.inr (eq477.left, eq477.right))],
                [Lit.neg (.inr ((GroundTerm.const Const477.a).toTerm, goalRhs477.toTerm))]] D) := by
  have ⟨_, hmod⟩ := stamp_477_1426_certified_model
  refine ⟨?_, hmod, fun D _ _ => stamp_477_1426_no_finite_model D⟩
  refine not_finite_iff_infinite.mp ?_
  intro hfin
  let _ := termModelEqStructure {e | e ∈ [eq477]}
  let _ := idIncl477.reductStructure (TermModel {e | e ∈ [eq477]})
  exact stamp_477_1426_no_finite_model (TermModel {e | e ∈ [eq477]}) hmod

end Stamp477_1426

/-! ## 2. JRS PAAR 2026 Figure 1 (`118_274`): All 16 Duplicating LPO Rules + Signature Extension -/

section Fig1_118_274

inductive Fig1OrigConst where | a | b deriving DecidableEq
inductive Fig1OrigFunc where | m deriving DecidableEq

abbrev fig1OrigSig : LPSignature where
  constants := Fig1OrigConst
  vars := ℕ
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := Fig1OrigFunc
  functionArity := fun _ => 2

inductive Fig1ExtConst where | a | b | f2 | f3 | f4 deriving DecidableEq
inductive Fig1ExtFunc where | m | f0 | f1 deriving DecidableEq

abbrev fig1ExtSig : LPSignature where
  constants := Fig1ExtConst
  vars := ℕ
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := Fig1ExtFunc
  functionArity := fun _ => 2

def fig1Incl : SigInclusion fig1OrigSig fig1ExtSig where
  mapConst
    | .a => .a
    | .b => .b
  mapFunc
    | .m => .m
  mapFunc_arity f := by cases f; rfl
  mapVar := id

def fig1FullLPO : LPOSpec fig1ExtSig where
  prec
    | .inl .a  => 0
    | .inl .b  => 1
    | .inl .f2 => 2
    | .inl .f3 => 3
    | .inl .f4 => 4
    | .inr .f0 => 5
    | .inr .f1 => 6
    | .inr .m  => 7
  prec_inj := by
    intro x y h
    rcases x with cx | fx <;> rcases y with cy | fy
    · cases cx <;> cases cy <;> simp at h ⊢
    · cases cx <;> cases fy <;> simp at h
    · cases fx <;> cases cy <;> simp at h
    · cases fx <;> cases fy <;> simp at h ⊢

def fm (s t : Term fig1ExtSig) : Term fig1ExtSig := .app .m ![s, t]
def ff0 (s t : Term fig1ExtSig) : Term fig1ExtSig := .app .f0 ![s, t]
def ff1 (s t : Term fig1ExtSig) : Term fig1ExtSig := .app .f1 ![s, t]

/-- All 16 rules of JRS PAAR 2026 Figure 1 for `118 ∧ ¬274`. -/
def fig1Rules : List (Equation fig1ExtSig) :=
  [ ⟨fm (.const .f4) (.const .b), ff0 (.const .f3) (.const .b)⟩,                          -- r1
    ⟨fm (.const .f2) (.const .f4), ff0 (.const .b) (.const .f4)⟩,                         -- r2
    ⟨fm (.const .b) (.const .a), .const .f2⟩,                                             -- r3
    ⟨ff0 (ff0 (ff0 (.var 0) (.var 0)) (.var 0)) (.var 0), .var 0⟩,                        -- r4
    ⟨fm (.const .f2) (.const .a), ff0 (.const .b) (.const .a)⟩,                           -- r5
    ⟨fm (.const .f3) (.const .b), .const .f4⟩,                                            -- r6
    ⟨ff0 (.const .f2) (.const .b), .const .f4⟩,                                           -- r7
    ⟨ff1 (.var 1) (.var 0), .var 0⟩,                                                      -- r8
    ⟨fm (.var 1) (ff0 (.var 0) (.var 1)), .var 0⟩,                                        -- r9
    ⟨fm (.const .f2) (.const .b), .const .f3⟩,                                            -- r10
    ⟨ff0 (.var 0) (ff0 (.var 0) (.var 0)), .var 0⟩,                                       -- r11
    ⟨fm (ff0 (.var 0) (.var 1)) (.var 1), ff0 (fm (.var 0) (.var 1)) (.var 1)⟩,           -- r12
    ⟨fm (.var 0) (ff0 (.var 0) (.var 1)), ff0 (.var 1) (ff0 (.var 0) (.var 1))⟩,          -- r13
    ⟨fm (.const .b) (.const .f4), .const .f2⟩,                                            -- r14
    ⟨fm (fm (.var 0) (.var 1)) (.var 1), ff0 (.var 0) (.var 1)⟩,                          -- r15
    ⟨fm (.var 0) (.var 0), ff0 (ff0 (.var 0) (.var 0)) (.var 0)⟩ ]                        -- r16 (duplicating!)

private theorem lpo_sub0 (f : Fig1ExtFunc) (s t : Term fig1ExtSig) :
    lpoGt fig1FullLPO (.app f ![s, t]) s := by
  cases s with
  | var _ => unfold lpoGt; exact ⟨(0 : Fin 2), Or.inl rfl⟩
  | const _ => unfold lpoGt; exact Or.inl ⟨(0 : Fin 2), Or.inl rfl⟩
  | app _ _ => unfold lpoGt; exact Or.inl ⟨(0 : Fin 2), Or.inl rfl⟩

private theorem lpo_sub1 (f : Fig1ExtFunc) (s t : Term fig1ExtSig) :
    lpoGt fig1FullLPO (.app f ![s, t]) t := by
  cases t with
  | var _ => unfold lpoGt; exact ⟨(1 : Fin 2), Or.inl rfl⟩
  | const _ => unfold lpoGt; exact Or.inl ⟨(1 : Fin 2), Or.inl rfl⟩
  | app _ _ => unfold lpoGt; exact Or.inl ⟨(1 : Fin 2), Or.inl rfl⟩

private theorem lpo_app_const (f : Fig1ExtFunc) (s t : Term fig1ExtSig) (c : Fig1ExtConst)
    (hp : fig1FullLPO.prec (.inl c) < fig1FullLPO.prec (.inr f)) :
    lpoGt fig1FullLPO (.app f ![s, t]) (.const c) := by
  unfold lpoGt; exact Or.inr hp

/-- **Every single one of the 16 rules of JRS PAAR 2026 Figure 1 is strictly oriented by
    `fig1FullLPO`** (including rule 16 `m(X, X) → f0(f0(X, X), X)`, which no KBO can orient!). -/
theorem fig1_all_16_rules_lpo_oriented :
    ∀ eq ∈ fig1Rules, lpoGt fig1FullLPO eq.left eq.right := by
  intro eq heq
  simp only [fig1Rules, List.mem_cons, List.not_mem_nil, or_false] at heq
  rcases heq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- r1: m(f4, b) > f0(f3, b)
    unfold fm ff0 lpoGt; refine Or.inr (Or.inl ⟨by decide, fun j => ?_⟩)
    fin_cases j
    · exact lpo_app_const .m _ _ .f3 (by decide)
    · exact lpo_sub1 .m _ _
  · -- r2: m(f2, f4) > f0(b, f4)
    unfold fm ff0 lpoGt; refine Or.inr (Or.inl ⟨by decide, fun j => ?_⟩)
    fin_cases j
    · exact lpo_app_const .m _ _ .b (by decide)
    · exact lpo_sub1 .m _ _
  · -- r3: m(b, a) > f2
    exact lpo_app_const .m _ _ .f2 (by decide)
  · -- r4: f0(f0(f0(x,x),x),x) > x
    exact lpo_sub1 .f0 _ _
  · -- r5: m(f2, a) > f0(b, a)
    unfold fm ff0 lpoGt; refine Or.inr (Or.inl ⟨by decide, fun j => ?_⟩)
    fin_cases j
    · exact lpo_app_const .m _ _ .b (by decide)
    · exact lpo_sub1 .m _ _
  · -- r6: m(f3, b) > f4
    exact lpo_app_const .m _ _ .f4 (by decide)
  · -- r7: f0(f2, b) > f4
    exact lpo_app_const .f0 _ _ .f4 (by decide)
  · -- r8: f1(y, x) > x
    exact lpo_sub1 .f1 _ _
  · -- r9: m(y, f0(x, y)) > x
    unfold fm ff0 lpoGt
    exact ⟨(1 : Fin 2), Or.inr (lpo_sub0 .f0 _ _)⟩
  · -- r10: m(f2, b) > f3
    exact lpo_app_const .m _ _ .f3 (by decide)
  · -- r11: f0(x, f0(x, x)) > x
    exact lpo_sub0 .f0 _ _
  · -- r12: m(f0(x, y), y) > f0(m(x, y), y)
    unfold fm ff0 lpoGt; refine Or.inr (Or.inl ⟨by decide, fun j => ?_⟩)
    fin_cases j
    · unfold lpoGt
      refine Or.inr (Or.inr ⟨rfl, ⟨(0 : Fin 2), fun k hk => absurd hk (Fin.not_lt_zero k),
        lpo_sub0 .f0 _ _⟩, fun k => ?_⟩)
      fin_cases k
      · unfold lpoGt; exact ⟨(0 : Fin 2), Or.inr (lpo_sub0 .f0 _ _)⟩
      · exact lpo_sub1 .m _ _
    · exact lpo_sub1 .m _ _
  · -- r13: m(x, f0(x, y)) > f0(y, f0(x, y))
    unfold fm ff0 lpoGt; refine Or.inr (Or.inl ⟨by decide, fun j => ?_⟩)
    fin_cases j
    · unfold lpoGt; exact ⟨(1 : Fin 2), Or.inr (lpo_sub1 .f0 _ _)⟩
    · exact lpo_sub1 .m _ _
  · -- r14: m(b, f4) > f2
    exact lpo_app_const .m _ _ .f2 (by decide)
  · -- r15: m(m(x, y), y) > f0(x, y)
    unfold fm ff0 lpoGt; refine Or.inr (Or.inl ⟨by decide, fun j => ?_⟩)
    fin_cases j
    · unfold lpoGt; exact ⟨(0 : Fin 2), Or.inr (lpo_sub0 .m _ _)⟩
    · exact lpo_sub1 .m _ _
  · -- r16: m(x, x) > f0(f0(x, x), x)  [DUPLICATING — outside KBO!]
    have hx : lpoGt fig1FullLPO (fm (.var 0) (.var 0)) (.var 0) := lpo_sub0 .m _ _
    have hf0 : lpoGt fig1FullLPO (fm (.var 0) (.var 0)) (ff0 (.var 0) (.var 0)) := by
      unfold fm ff0 lpoGt; refine Or.inr (Or.inl ⟨by decide, fun j => ?_⟩)
      fin_cases j <;> exact hx
    unfold fm ff0 lpoGt; refine Or.inr (Or.inl ⟨by decide, fun j => ?_⟩)
    fin_cases j
    · exact hf0
    · exact hx

private theorem fig1_liftTerm_m (s t : Term fig1OrigSig) :
    fig1Incl.liftTerm (.app .m ![s, t]) = fm (fig1Incl.liftTerm s) (fig1Incl.liftTerm t) := by
  simp only [SigInclusion.liftTerm, fig1Incl, fm]
  congr 1; funext i; fin_cases i <;> rfl

/-- Original equation 118 lifted into `fig1ExtSig`: `m(Y, m(m(X, Y), Y)) = X` is ground-joinable
    in 2 oriented LPO steps (`r15` at child 1, then `r9` at root) under `LPOClosure`! -/
theorem fig1_orig_axiom_118_gj :
    GJ {e | e ∈ fig1Rules} fig1FullLPO.toReductionOrder (LPOClosure fig1FullLPO) [] []
      (fig1Incl.liftTerm (.app .m ![.var 1, .app .m ![.app .m ![.var 0, .var 1], .var 1]]))
      (fig1Incl.liftTerm (.var 0)) := by
  let r15 : Equation fig1ExtSig := ⟨fm (fm (.var 0) (.var 1)) (.var 1), ff0 (.var 0) (.var 1)⟩
  let r9 : Equation fig1ExtSig := ⟨fm (.var 1) (ff0 (.var 0) (.var 1)), .var 0⟩
  have hr15 : r15 ∈ fig1Rules := by simp [fig1Rules, r15]
  have hr9 : r9 ∈ fig1Rules := by simp [fig1Rules, r9]
  let ctx1 : FirstOrderRewriting.Context fig1ExtSig :=
    .app .m ![.var 1, .var 0] (1 : Fin 2) .hole
  have hfill1 : ctx1.fill ((Subst.id fig1ExtSig).applyTerm r15.left) =
      fig1Incl.liftTerm (.app .m ![.var 1, .app .m ![.app .m ![.var 0, .var 1], .var 1]]) := by
    rw [fig1_liftTerm_m, fig1_liftTerm_m, fig1_liftTerm_m]
    simp only [ctx1, FirstOrderRewriting.Context.fill, Subst.applyTerm_id, r15, fm,
      SigInclusion.liftTerm, fig1Incl, id_eq]
    congr 1; funext i; fin_cases i <;> rfl
  rw [← hfill1]
  refine GJ.stepL (E := {e | e ∈ fig1Rules}) (O := fig1FullLPO.toReductionOrder)
    (cls := LPOClosure fig1FullLPO) r15 (Or.inl hr15) (Subst.id fig1ExtSig) ctx1 ?_ ?_
  · rw [Subst.applyTerm_id, Subst.applyTerm_id]
    exact .order (fig1_all_16_rules_lpo_oriented r15 hr15)
  · have hfill2 : ctx1.fill ((Subst.id fig1ExtSig).applyTerm r15.right) =
        FirstOrderRewriting.Context.hole.fill ((Subst.id fig1ExtSig).applyTerm r9.left) := by
      simp only [ctx1, FirstOrderRewriting.Context.fill, Subst.applyTerm_id, r15, r9, fm, ff0]
      congr 1; funext i; fin_cases i <;> rfl
    rw [hfill2]
    refine GJ.stepL (E := {e | e ∈ fig1Rules}) (O := fig1FullLPO.toReductionOrder)
      (cls := LPOClosure fig1FullLPO) r9 (Or.inl hr9) (Subst.id fig1ExtSig) .hole ?_ ?_
    · rw [Subst.applyTerm_id, Subst.applyTerm_id]
      exact .order (fig1_all_16_rules_lpo_oriented r9 hr9)
    · simp only [FirstOrderRewriting.Context.fill, Subst.applyTerm_id, r9, SigInclusion.liftTerm,
        fig1Incl, id_eq]
      exact .refl _ _ _

end Fig1_118_274

/-! ## 3. Live Unoriented STAMP Pattern (`481_*`, `3161_*`, `1523_*`, `2132_*`) under `LPOClosure` -/

section Stamp481_UnorientedLPO

inductive Const481 where | sF0 | sF1 | sF2 | a | b | sF3 deriving DecidableEq
inductive Func481 where | m deriving DecidableEq

abbrev sig481 : LPSignature where
  constants := Const481
  vars := ℕ
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := Func481
  functionArity := fun _ => 2

/-- Exact Vampire 5.0.1 LPO precedence for `481_1488`: `m > sF3 > b > a > sF2 > sF1 > sF0`. -/
def lpo481 : LPOSpec sig481 where
  prec
    | .inl .sF0 => 0
    | .inl .sF1 => 1
    | .inl .sF2 => 2
    | .inl .a   => 3
    | .inl .b   => 4
    | .inl .sF3 => 5
    | .inr .m   => 6
  prec_inj := by
    intro x y h
    rcases x with cx | fx <;> rcases y with cy | fy
    · cases cx <;> cases cy <;> simp at h ⊢
    · cases fy; cases cx <;> simp at h
    · cases fx; cases cy <;> simp at h
    · cases fx; cases fy; rfl

def eq481_u25 : Equation sig481 := ⟨.app .m ![.var 0, .var 0], .const .sF1⟩
def eq481_u11 : Equation sig481 := ⟨.app .m ![.var 0, .var 0], .app .m ![.var 1, .var 1]⟩

/-- The unoriented extra-variable equation `u11: m(X0, X0) = m(X1, X1)` is ground-joinable
    under `LPOClosure lpo481` in two oriented steps using `u25: m(X0, X0) → sF1`! -/
theorem stamp_481_unoriented_diag_lpo_gj :
    GJ ({eq481_u25, eq481_u11} : Set (Equation sig481))
      lpo481.toReductionOrder (LPOClosure lpo481) [] []
      eq481_u11.left eq481_u11.right := by
  have hgt : ∀ v : ℕ, lpoGt lpo481 (.app .m ![.var v, .var v]) (.const .sF1) := by
    intro v; unfold lpoGt; exact Or.inr (by decide)
  have h1L : (Subst.id sig481).applyTerm eq481_u25.left = eq481_u11.left := Subst.applyTerm_id _
  change GJ ({eq481_u25, eq481_u11} : Set (Equation sig481))
    lpo481.toReductionOrder (LPOClosure lpo481) [] []
    (FirstOrderRewriting.Context.hole.fill eq481_u11.left) eq481_u11.right
  rw [← h1L]
  refine GJ.stepL (E := {eq481_u25, eq481_u11}) (O := lpo481.toReductionOrder)
    (cls := LPOClosure lpo481) eq481_u25 (Or.inl (by simp)) (Subst.id sig481) .hole ?_ ?_
  · rw [Subst.applyTerm_id, Subst.applyTerm_id]; exact .order (hgt 0)
  · let σ1 : Subst sig481 := fun _ => .var 1
    have h2R : σ1.applyTerm eq481_u25.left = eq481_u11.right := by
      simp only [eq481_u25, eq481_u11, Subst.applyTerm, σ1]
      congr 1; funext i; fin_cases i <;> rfl
    change GJ ({eq481_u25, eq481_u11} : Set (Equation sig481))
      lpo481.toReductionOrder (LPOClosure lpo481) [] [] _
      (FirstOrderRewriting.Context.hole.fill eq481_u11.right)
    rw [← h2R]
    refine GJ.stepR (E := {eq481_u25, eq481_u11}) (O := lpo481.toReductionOrder)
      (cls := LPOClosure lpo481) eq481_u25 (Or.inl (by simp)) σ1 .hole ?_ ?_
    · rw [h2R]; simp only [eq481_u25, Subst.applyTerm]; exact .order (hgt 1)
    · simp only [FirstOrderRewriting.Context.fill, Subst.applyTerm, eq481_u25]
      exact .refl _ _ _

end Stamp481_UnorientedLPO

end Mettapedia.Logic.SaturatedModels.STAMPKernelReplays
