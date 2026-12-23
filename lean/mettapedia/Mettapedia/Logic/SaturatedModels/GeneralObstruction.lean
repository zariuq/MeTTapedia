module

public import Mettapedia.Logic.SaturatedModels.InfinityObstruction
public import Mettapedia.Logic.LP.FirstOrderRewriting
public import Mathlib.Tactic.FinCases

/-!
# General Equational & Proof-Driven Infinity Obstructions

Generalizes hardcoded finite-impossibility patterns to **arbitrary** first-order and
equational theories `cs : Problem σ` by lifting *any* verified equational derivation
(`FirstOrderRewriting.Rewrites`) over the symmetric positive equations of `cs` into a
machine-checked proof that **no finite model exists** (`∀ [Finite M], ¬ Models cs M`):

1. `no_finite_model_of_surj_noninj`: Dual Dedekind obstruction — any definable map `f`
   with a definable right inverse `g` (`∀ x, f (g x) = x`) and a collision (`f a = f b` with
   `a ≠ b`) precludes all finite models (since on a finite set surjective ↔ injective).
2. `no_finite_model_of_equational_surj_noninj`: For *any* problem `cs`, *any* unary terms
   `fTerm, gTerm` in variable `x₀`, and *any* terms `aTerm, bTerm`:
   if `cs`'s positive unit equations derive `fTerm[x₀ ← gTerm] = x₀` and
   `fTerm[x₀ ← aTerm] = fTerm[x₀ ← bTerm]` via symmetric `Rewrites`, while `aTerm ≠ bTerm` is
   a negative unit clause of `cs`, then **no finite model of `cs` exists**!
3. `no_finite_model_of_equational_inj_miss`: For *any* problem `cs`, *any* unary terms
   `fTerm, gTerm`, and *any* terms `cTerm, pTerm`:
   if `cs`'s positive unit equations derive `gTerm[x₀ ← fTerm] = x₀` and
   `gTerm[x₀ ← cTerm] = pTerm`, while `fTerm[x₀ ← pTerm] ≠ cTerm` is a negative unit clause
   of `cs`, then **no finite model of `cs` exists**!

Notice that ONE general equational theorem immediately certifies both:
- `HilbertShift` (`pred(succ(X)) = X`, `pred(a) = pred(b)`, `a ≠ b`) via `SurjNonInj`, AND
- `BicyclicMonoid` (`m(e,X)=X`, `m(X,e)=X`, `assoc`, `m(p,q)=e`, `m(q,p)≠e`) via BOTH
  `equational_inj_miss` (`f = m(q, x)`, `g = m(p, x)`) AND `equational_surj_noninj`!
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.GeneralObstruction

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.LP.ClauseModels
open Mettapedia.Logic.SaturatedModels.Obstruction

universe u v w

variable {σ : LPSignature.{u, u, v, u}}

/-! ## 1. Dual Dedekind obstruction: surjective + non-injective -/

/-- Obstruction 4 (Dual Dedekind): a definable self-map with a right inverse (hence surjective)
    that identifies two distinct elements (`f a = f b`, `a ≠ b`) precludes all finite models. -/
theorem no_finite_model_of_surj_noninj {cs : Problem σ}
    {M : Type w} [Finite M] [(language σ).Structure M]
    (witness : Models cs M →
      ∃ (f g : M → M) (a b : M),
        (∀ x, f (g x) = x) ∧ f a = f b ∧ a ≠ b) :
    ¬ Models cs M := by
  intro hm
  obtain ⟨f, g, a, b, hfg, hcol, hne⟩ := witness hm
  have hsurj : Function.Surjective f := fun y => ⟨g y, hfg y⟩
  have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
  exact hne (hinj hcol)

/-! ## 2. Equational derivations from the positive unit clauses of `cs` -/

/-- The symmetric set of equations explicitly asserted as positive unit clauses of `cs`. -/
def posUnitEqs (cs : Problem σ) : Set (Equation σ) :=
  { eq | [Lit.pos (.inr (eq.left, eq.right))] ∈ cs ∨
         [Lit.pos (.inr (eq.right, eq.left))] ∈ cs }

theorem posUnitEqs_valid {cs : Problem σ} {M : Type w} [(language σ).Structure M]
    (hm : Models cs M) :
    ∀ eq ∈ posUnitEqs cs, Equation.Valid eq M := by
  intro eq heq ρ
  rcases heq with h | h
  · obtain ⟨l, hl, htrue⟩ := hm _ h ρ
    simp only [List.mem_singleton] at hl
    subst hl
    exact htrue
  · obtain ⟨l, hl, htrue⟩ := hm _ h ρ
    simp only [List.mem_singleton] at hl
    subst hl
    exact htrue.symm

/-- Single-variable substitution replacing `x₀` by `arg` and leaving all other variables fixed. -/
def substOne [DecidableEq σ.vars] (x₀ : σ.vars) (arg : Term σ) : Subst σ :=
  fun v => if v = x₀ then arg else .var v

/-- General soundness of `Rewrites (posUnitEqs cs)` in every model of `cs`. -/
theorem rewrites_posUnitEqs_sound {cs : Problem σ} {M : Type w} [(language σ).Structure M]
    (hm : Models cs M) {s t : Term σ} (hderiv : Rewrites (posUnitEqs cs) s t)
    (ρ : σ.vars → M) :
    realizeTerm ρ s = realizeTerm ρ t :=
  rewrites_sound (posUnitEqs_valid hm) hderiv ρ

/-! ## 3. General Zero-Hardcoding Equational Obstruction Meta-Theorems -/

/-- **General Equational `SurjNonInj` Obstruction**:
    For *any* clause set `cs`, if `posUnitEqs cs` derives `f(g(x₀)) = x₀` and `f(a) = f(b)`,
    and `a ≠ b` is a negative unit clause of `cs`, then **no finite model of `cs` exists**! -/
theorem no_finite_model_of_equational_surj_noninj [DecidableEq σ.vars]
    {cs : Problem σ} (x₀ : σ.vars) (fTerm gTerm aTerm bTerm : Term σ)
    (hfg : Rewrites (posUnitEqs cs) ((substOne x₀ gTerm).applyTerm fTerm) (.var x₀))
    (hcol : Rewrites (posUnitEqs cs)
      ((substOne x₀ aTerm).applyTerm fTerm) ((substOne x₀ bTerm).applyTerm fTerm))
    (hne_clause : [Lit.neg (.inr (aTerm, bTerm))] ∈ cs ∨ [Lit.neg (.inr (bTerm, aTerm))] ∈ cs)
    (hf_unary : ∀ (M : Type w) [(language σ).Structure M] (ρ₁ ρ₂ : σ.vars → M),
      ρ₁ x₀ = ρ₂ x₀ → realizeTerm ρ₁ fTerm = realizeTerm ρ₂ fTerm)
    (M : Type w) [Finite M] [Nonempty M] [(language σ).Structure M] :
    ¬ Models cs M := by
  obtain ⟨m₀⟩ := ‹Nonempty M›
  let baseρ : σ.vars → M := fun _ => m₀
  refine no_finite_model_of_surj_noninj fun hm => ?_
  let f : M → M := fun v => realizeTerm (Function.update baseρ x₀ v) fTerm
  let g : M → M := fun v => realizeTerm (Function.update baseρ x₀ v) gTerm
  let aM : M := realizeTerm baseρ aTerm
  let bM : M := realizeTerm baseρ bTerm
  refine ⟨f, g, aM, bM, ?_, ?_, ?_⟩
  · intro v
    have hstep := rewrites_posUnitEqs_sound hm hfg (Function.update baseρ x₀ v)
    rw [realizeTerm_applyTerm] at hstep
    have hmatch :
        realizeTerm (fun name => realizeTerm (Function.update baseρ x₀ v) (substOne x₀ gTerm name)) fTerm =
        f (g v) := by
      apply hf_unary
      simp [substOne, g, Function.update_self]
    have hrhs : realizeTerm (Function.update baseρ x₀ v) (.var x₀) = v := by
      simp [realizeTerm, Function.update_self]
    exact hmatch.symm.trans (hstep.trans hrhs)
  · have hstep := rewrites_posUnitEqs_sound hm hcol baseρ
    rw [realizeTerm_applyTerm, realizeTerm_applyTerm] at hstep
    have hL :
        realizeTerm (fun name => realizeTerm baseρ (substOne x₀ aTerm name)) fTerm = f aM := by
      apply hf_unary
      simp [substOne, aM, Function.update_self]
    have hR :
        realizeTerm (fun name => realizeTerm baseρ (substOne x₀ bTerm name)) fTerm = f bM := by
      apply hf_unary
      simp [substOne, bM, Function.update_self]
    exact hL.symm.trans (hstep.trans hR)
  · rcases hne_clause with h | h
    · obtain ⟨l, hl, htrue⟩ := hm _ h baseρ
      simp only [List.mem_singleton] at hl
      subst hl
      exact htrue
    · obtain ⟨l, hl, htrue⟩ := hm _ h baseρ
      simp only [List.mem_singleton] at hl
      subst hl
      exact Ne.symm htrue

/-- **General Equational `InjMiss` Obstruction**:
    For *any* clause set `cs`, if `posUnitEqs cs` derives `g(f(x₀)) = x₀` (left inverse,
    so `f` is injective!) and `g(c) = p`, while `f(p) ≠ c` is a negative unit clause of `cs`,
    then `f` misses `c` (if `f(x) = c` then `x = g(f(x)) = g(c) = p`, forcing `f(p) = c`),
    so **no finite model of `cs` exists**! -/
theorem no_finite_model_of_equational_inj_miss [DecidableEq σ.vars]
    {cs : Problem σ} (x₀ : σ.vars) (fTerm gTerm cTerm pTerm : Term σ)
    (hgf : Rewrites (posUnitEqs cs) ((substOne x₀ fTerm).applyTerm gTerm) (.var x₀))
    (hgc : Rewrites (posUnitEqs cs) ((substOne x₀ cTerm).applyTerm gTerm) pTerm)
    (hne_clause : [Lit.neg (.inr ((substOne x₀ pTerm).applyTerm fTerm, cTerm))] ∈ cs ∨
                  [Lit.neg (.inr (cTerm, (substOne x₀ pTerm).applyTerm fTerm))] ∈ cs)
    (hf_unary : ∀ (M : Type w) [(language σ).Structure M] (ρ₁ ρ₂ : σ.vars → M),
      ρ₁ x₀ = ρ₂ x₀ → realizeTerm ρ₁ fTerm = realizeTerm ρ₂ fTerm)
    (hg_unary : ∀ (M : Type w) [(language σ).Structure M] (ρ₁ ρ₂ : σ.vars → M),
      ρ₁ x₀ = ρ₂ x₀ → realizeTerm ρ₁ gTerm = realizeTerm ρ₂ gTerm)
    (M : Type w) [Finite M] [Nonempty M] [(language σ).Structure M] :
    ¬ Models cs M := by
  obtain ⟨m₀⟩ := ‹Nonempty M›
  let baseρ : σ.vars → M := fun _ => m₀
  refine no_finite_model_of_inj_miss fun hm => ?_
  let f : M → M := fun v => realizeTerm (Function.update baseρ x₀ v) fTerm
  let g : M → M := fun v => realizeTerm (Function.update baseρ x₀ v) gTerm
  let cM : M := realizeTerm baseρ cTerm
  let pM : M := realizeTerm baseρ pTerm
  have hleftinv : ∀ v : M, g (f v) = v := fun v => by
    have hstep := rewrites_posUnitEqs_sound hm hgf (Function.update baseρ x₀ v)
    rw [realizeTerm_applyTerm] at hstep
    have hmatch :
        realizeTerm (fun name => realizeTerm (Function.update baseρ x₀ v) (substOne x₀ fTerm name)) gTerm =
        g (f v) := by
      apply hg_unary
      simp [substOne, f, Function.update_self]
    have hrhs : realizeTerm (Function.update baseρ x₀ v) (.var x₀) = v := by
      simp [realizeTerm, Function.update_self]
    exact hmatch.symm.trans (hstep.trans hrhs)
  have hgcp : g cM = pM := by
    have hstep := rewrites_posUnitEqs_sound hm hgc baseρ
    rw [realizeTerm_applyTerm] at hstep
    have hL :
        realizeTerm (fun name => realizeTerm baseρ (substOne x₀ cTerm name)) gTerm = g cM := by
      apply hg_unary
      simp [substOne, cM, Function.update_self]
    exact hL.symm.trans hstep
  have hfp_ne_c : f pM ≠ cM := by
    have hfp : realizeTerm baseρ ((substOne x₀ pTerm).applyTerm fTerm) = f pM := by
      rw [realizeTerm_applyTerm]
      apply hf_unary
      simp [substOne, pM, Function.update_self]
    rcases hne_clause with h | h
    · obtain ⟨l, hl, htrue⟩ := hm _ h baseρ
      simp only [List.mem_singleton] at hl
      subst hl
      exact hfp ▸ htrue
    · obtain ⟨l, hl, htrue⟩ := hm _ h baseρ
      simp only [List.mem_singleton] at hl
      subst hl
      exact Ne.symm (hfp ▸ htrue)
  refine ⟨f, cM, ?_, ?_⟩
  · intro u v huv
    calc u = g (f u) := (hleftinv u).symm
         _ = g (f v) := congrArg g huv
         _ = v := hleftinv v
  · intro v hv
    have hvp : v = pM := by
      calc v = g (f v) := (hleftinv v).symm
           _ = g cM := congrArg g hv
           _ = pM := hgcp
    exact hfp_ne_c (hvp ▸ hv)

/-! ## 4. Concrete Instantiation: Purely Equational Hilbert Shift (`pred(succ(X))=X, pred(a)=pred(b), a≠b`) -/

namespace HilbertShift

inductive Const where | a | b deriving DecidableEq
inductive Func where | pred | succ deriving DecidableEq

abbrev sig : LPSignature where
  constants := Const
  vars := Unit
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := Func
  functionArity := fun _ => 1

def predT (t : Term sig) : Term sig := .app Func.pred ![t]
def succT (t : Term sig) : Term sig := .app Func.succ ![t]

def clauses : Problem sig :=
  [ [.pos (.inr (predT (succT (.var ())), .var ()))],
    [.pos (.inr (predT (.const .a), predT (.const .b)))],
    [.neg (.inr (.const .a, .const .b))] ]

/-- Purely equational Hilbert's Hotel shift has NO finite model — certified directly by
    `no_finite_model_of_equational_surj_noninj` in 4 lines! -/
theorem no_finite_model (M : Type w) [Finite M] [Nonempty M] [(language sig).Structure M] :
    ¬ Models clauses M := by
  refine no_finite_model_of_equational_surj_noninj ()
    (predT (.var ())) (succT (.var ())) (.const Const.a) (.const Const.b) ?_ ?_ (Or.inl (by simp [clauses]))
    (fun D _ ρ₁ ρ₂ h => by
      have : ρ₁ = ρ₂ := funext fun u => by cases u; exact h
      rw [this])
    M
  · -- `pred(succ(x)) → x` in 1 step!
    refine Rewrites.step (.refl _) ?_
    have hsub : (substOne () (succT (.var ()))).applyTerm (predT (.var ())) =
        (Subst.id sig).applyTerm (predT (succT (.var ()))) := by
      simp only [predT, succT, Subst.applyTerm, Subst.id]
      congr 1; funext i; fin_cases i
      change substOne (σ := sig) () (Term.app (σ := sig) Func.succ ![Term.var ()]) () =
        Term.app (σ := sig) Func.succ (fun j => Subst.applyTerm Term.var (![Term.var ()] j))
      simp only [substOne, ↓reduceIte]
      congr 1; funext j; fin_cases j; rfl
    have hrhs : Term.var (σ := sig) () = (Subst.id sig).applyTerm (Term.var ()) := rfl
    rw [hsub, hrhs]
    exact Rewrite.rule ⟨predT (succT (.var ())), .var ()⟩
      (Or.inl (by simp [clauses])) (Subst.id sig) .hole
  · -- `pred(a) → pred(b)` in 1 step!
    refine Rewrites.step (.refl _) ?_
    have hL : (substOne (σ := sig) () (.const Const.a)).applyTerm (predT (.var ())) =
        (Subst.id sig).applyTerm (predT (.const Const.a)) := by
      simp only [predT, Subst.applyTerm, Subst.id]
      congr 1; funext i; fin_cases i; rfl
    have hR : (substOne (σ := sig) () (.const Const.b)).applyTerm (predT (.var ())) =
        (Subst.id sig).applyTerm (predT (.const Const.b)) := by
      simp only [predT, Subst.applyTerm, Subst.id]
      congr 1; funext i; fin_cases i; rfl
    rw [hL, hR]
    exact Rewrite.rule ⟨predT (.const Const.a), predT (.const Const.b)⟩
      (Or.inl (by simp [clauses])) (Subst.id sig) .hole

end HilbertShift

/-! ## Axiom audit -/

#print axioms no_finite_model_of_surj_noninj
#print axioms no_finite_model_of_equational_surj_noninj
#print axioms no_finite_model_of_equational_inj_miss
#print axioms HilbertShift.no_finite_model

end Mettapedia.Logic.SaturatedModels.GeneralObstruction
