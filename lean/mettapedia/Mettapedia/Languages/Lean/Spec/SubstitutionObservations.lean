module

public import Mettapedia.Languages.Lean.Spec.TelescopeBeta

/-!
# Detecting syntactic dependence by two substitutions

Any distinct arguments distinguish a body which reads its bound variable.
The observation is structural equality of the resulting expressions. No
normalization is involved. The separating pair can therefore be chosen
independently of the type of the binder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Expr

theorem liftN_injective (n k : Nat) : Function.Injective (fun e : Expr => e.liftN n k) := by
  induction n with
  | zero =>
    intro x y same
    simpa only [liftN_zero] using same
  | succ n ih =>
    intro x y same
    have lower := congrArg (fun e : Expr => e.inst x k) same
    exact ih (by simpa only [inst_liftN_gap _ x n k k (Nat.le_refl k) (Nat.le_add_right k n)] using lower)

theorem inst_eq_iff_unused {a b : Expr} (different : a ≠ b) (e : Expr) (k : Nat) :
    e.inst a k = e.inst b k ↔ e.hasLooseBVar k = false := by
  induction e generalizing k with
  | bvar i =>
    by_cases same : i = k
    · subst i
      rw [inst_bvar_self,inst_bvar_self]
      have apart : a.liftN k ≠ b.liftN k := fun eq => different (liftN_injective k 0 eq)
      simp [apart,hasLooseBVar]
    · simp [inst_bvar,hasLooseBVar,same]
  | app _ _ l r | lam _ _ l r | forallE _ _ l r =>
    simp only [inst,hasLooseBVar,app.injEq,lam.injEq,forallE.injEq,l,r,Bool.or_eq_false_iff]
  | letE _ _ _ x y z =>
    simp only [inst,hasLooseBVar,letE.injEq,x,y,z,Bool.or_eq_false_iff,and_assoc]
  | proj _ _ _ ih => simp only [inst,hasLooseBVar,proj.injEq,ih,true_and]
  | sort | lit | const => simp [inst,hasLooseBVar]

theorem substAll_depends {a b : Expr} (different : a ≠ b) (e : Expr) (σ : List Expr) (n k : Nat) :
    e.substAll (a :: σ) n k ≠ e.substAll (b :: σ) n k ↔
      (e.substAll σ n (k+1)).hasLooseBVar k = true := by
  rw [substAll_cons,substAll_cons,ne_eq,inst_eq_iff_unused different,Bool.not_eq_false]

theorem observes_under_projection (name : Lean.Name) :
    (lam (.bvar 0) (.proj name 3 (.bvar 1))).inst (.sort .zero) ≠
    (lam (.bvar 0) (.proj name 3 (.bvar 1))).inst (.sort (.succ .zero)) := by
  rw [ne_eq,inst_eq_iff_unused (by intro eq; cases eq)]
  intro eq
  cases eq

theorem local_binder_unchanged (a b : Expr) :
    (lam (.sort .zero) (.bvar 0)).inst a = (lam (.sort .zero) (.bvar 0)).inst b := by
  rfl

end Mettapedia.Languages.Lean.Spec.Expr

