module

public import Mettapedia.Languages.Lean.ConLecheModel.Upstream.Translate
public import ConLeche.Model.RuleEqsSound

/-!
# The translation and con-leche's operations on terms

con-leche reads a recursor's computation rules off the recursor's own type (`ConLeche.iotaEqOf`),
with its own operations on terms: peeling `∀`s (`stripPis`, `piTele`), reading application
spines (`getAppFn`, `getAppArgs`, `mkAppN`), lifting loose bound variables (`liftLooseBVars`)
and dropping unused ones (`dropVars`). This module states how each meets the translation of the
specification's operations (`liftN`, `forallTel`, `lamTel`, `appN`, `bvarsFrom`), so that the
reading of a translated recursor can be computed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel.Upstream

open Lean4Lean
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Expr

/-- con-leche's terms. -/
abbrev CExpr := ConLeche.Expr

/-! ## con-leche's operations -/

theorem piTele_foldr (b : CExpr) : ∀ ds : List CExpr,
    ConLeche.Expr.piTele (ds.foldr .forallE b) = (ds.length + b.piTele.1, b.piTele.2)
  | [] => by simp
  | d :: ds => by
    simp only [List.foldr_cons, ConLeche.Expr.piTele, piTele_foldr b ds, List.length_cons]
    congr 1
    omega

theorem piTele_of_not_forall {b : CExpr} (h : ∀ A B, b ≠ .forallE A B) : b.piTele = (0, b) := by
  cases b with
  | forallE A B => exact absurd rfl (h A B)
  | _ => rfl

theorem getAppFn_mkAppN : ∀ (f : CExpr) (as : List CExpr), (f.mkAppN as).getAppFn = f.getAppFn
  | _, [] => rfl
  | f, a :: as => by
    simp only [ConLeche.Expr.mkAppN]
    rw [getAppFn_mkAppN (.app f a) as]
    rfl

theorem getAppArgs_mkAppN : ∀ (f : CExpr) (as : List CExpr),
    (f.mkAppN as).getAppArgs = f.getAppArgs ++ as
  | f, [] => by simp [ConLeche.Expr.mkAppN]
  | f, a :: as => by
    simp only [ConLeche.Expr.mkAppN]
    rw [getAppArgs_mkAppN (.app f a) as]
    simp [ConLeche.Expr.getAppArgs]

theorem mkAppN_append : ∀ (f : CExpr) (as bs : List CExpr),
    f.mkAppN (as ++ bs) = (f.mkAppN as).mkAppN bs
  | _, [], _ => rfl
  | f, a :: as, bs => mkAppN_append (.app f a) as bs

/-- Instantiating the lowest variable of a term lifted past it drops one lift. -/
theorem instantiate1_liftLooseBVars (v : CExpr) : ∀ (e : CExpr) (n c : Nat),
    (e.liftLooseBVars (n + 1) c).instantiate1 v c = e.liftLooseBVars n c
  | .bvar i, n, c => by
    by_cases h : i ≥ c
    · simp only [ConLeche.Expr.liftLooseBVars, h, ite_true, ConLeche.Expr.instantiate1]
      have h1 : i + (n + 1) ≠ c := by omega
      have h2 : i + (n + 1) > c := by omega
      simp only [h1, h2, ite_false, ite_true]
      congr 1
    · simp only [ConLeche.Expr.liftLooseBVars, h, ite_false, ConLeche.Expr.instantiate1]
      have h1 : i ≠ c := by omega
      have h2 : ¬ i > c := by omega
      simp [h1, h2]
  | .fvar i ty, _, _ => rfl
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .app f a, n, c => by
    simp only [ConLeche.Expr.liftLooseBVars, ConLeche.Expr.instantiate1,
      instantiate1_liftLooseBVars v f, instantiate1_liftLooseBVars v a]
  | .lam A b, n, c => by
    simp only [ConLeche.Expr.liftLooseBVars, ConLeche.Expr.instantiate1,
      instantiate1_liftLooseBVars v A, instantiate1_liftLooseBVars v b]
  | .forallE A b, n, c => by
    simp only [ConLeche.Expr.liftLooseBVars, ConLeche.Expr.instantiate1,
      instantiate1_liftLooseBVars v A, instantiate1_liftLooseBVars v b]
  | .letE A x b, n, c => by
    simp only [ConLeche.Expr.liftLooseBVars, ConLeche.Expr.instantiate1,
      instantiate1_liftLooseBVars v A, instantiate1_liftLooseBVars v x,
      instantiate1_liftLooseBVars v b]
  | .lit _, _, _ => rfl
  | .proj s i e, n, c => by
    simp only [ConLeche.Expr.liftLooseBVars, ConLeche.Expr.instantiate1,
      instantiate1_liftLooseBVars v e]

theorem liftLooseBVars_zero : ∀ (e : CExpr) (c : Nat), e.liftLooseBVars 0 c = e
  | .bvar i, c => by by_cases h : i ≥ c <;> simp [ConLeche.Expr.liftLooseBVars, h]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, c => by
    simp only [ConLeche.Expr.liftLooseBVars, liftLooseBVars_zero f, liftLooseBVars_zero a]
  | .lam A b, c => by
    simp only [ConLeche.Expr.liftLooseBVars, liftLooseBVars_zero A, liftLooseBVars_zero b]
  | .forallE A b, c => by
    simp only [ConLeche.Expr.liftLooseBVars, liftLooseBVars_zero A, liftLooseBVars_zero b]
  | .letE A x b, c => by
    simp only [ConLeche.Expr.liftLooseBVars, liftLooseBVars_zero A, liftLooseBVars_zero x,
      liftLooseBVars_zero b]
  | .proj s i e, c => by simp only [ConLeche.Expr.liftLooseBVars, liftLooseBVars_zero e]

/-- Dropping `n` variables a term was lifted past. -/
theorem dropVars_liftLooseBVars (e : CExpr) : ∀ n a : Nat,
    (e.liftLooseBVars (n + a) 0).dropVars n = e.liftLooseBVars a 0
  | 0, a => by simp [ConLeche.Expr.dropVars]
  | n + 1, a => by
    simp only [ConLeche.Expr.dropVars]
    rw [show n + 1 + a = (n + a) + 1 by omega, instantiate1_liftLooseBVars]
    exact dropVars_liftLooseBVars e n a

theorem dropVars_liftLooseBVars_self (e : CExpr) (n : Nat) :
    (e.liftLooseBVars n 0).dropVars n = e := by
  have h := dropVars_liftLooseBVars e n 0
  rwa [Nat.add_zero, liftLooseBVars_zero] at h

/-! ## The translation of the specification's operations -/

/-- A translated string literal has no loose bound variable to lift. -/
theorem charListExpr_liftLooseBVars (n c : Nat) :
    ∀ cs : List Char, (charListExpr cs).liftLooseBVars n c = charListExpr cs
  | [] => rfl
  | x :: cs => by
    simp only [charListExpr, ConLeche.Expr.liftLooseBVars, charListExpr_liftLooseBVars n c cs]

theorem strExpr_liftLooseBVars (s : String) (n c : Nat) :
    (strExpr s).liftLooseBVars n c = strExpr s := by
  simp only [strExpr, ConLeche.Expr.liftLooseBVars, charListExpr_liftLooseBVars]


theorem expr_liftN (n : Nat) : ∀ (e : Expr) (k : Nat),
    expr (e.liftN n k) = (expr e).liftLooseBVars n k
  | .bvar i, k => by
    by_cases h : i < k
    · have h' : ¬ i ≥ k := by omega
      simp only [Expr.liftN, expr, ConLeche.Expr.liftLooseBVars, liftVar, h, h', ite_true,
        ite_false]
    · have h' : i ≥ k := by omega
      simp only [Expr.liftN, expr, ConLeche.Expr.liftLooseBVars, liftVar, h, h', ite_true,
        ite_false]
      congr 1
      omega
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, k => by simp only [Expr.liftN, expr, expr_liftN n f, expr_liftN n a,
      ConLeche.Expr.liftLooseBVars]
  | .lam A b, k => by simp only [Expr.liftN, expr, expr_liftN n A, expr_liftN n b,
      ConLeche.Expr.liftLooseBVars]
  | .forallE A b, k => by simp only [Expr.liftN, expr, expr_liftN n A, expr_liftN n b,
      ConLeche.Expr.liftLooseBVars]
  | .letE A v b, k => by simp only [Expr.liftN, expr, expr_liftN n A, expr_liftN n v,
      expr_liftN n b, ConLeche.Expr.liftLooseBVars]
  | .lit (.natVal _), _ => rfl
  | .lit (.strVal s), k => (strExpr_liftLooseBVars s n k).symm
  | .proj s i e, k => by simp only [Expr.liftN, expr, expr_liftN n e,
      ConLeche.Expr.liftLooseBVars]

theorem expr_forallTel : ∀ (Δ : List Expr) (B : Expr),
    expr (forallTel Δ B) = (Δ.map expr).foldr .forallE (expr B)
  | [], _ => rfl
  | A :: Δ, B => by
    simp only [forallTel, List.map_cons, List.foldr_cons]
    rw [← expr_forallTel Δ B]
    rfl

theorem expr_lamTel : ∀ (Δ : List Expr) (b : Expr),
    expr (lamTel Δ b) = (Δ.map expr).foldr .lam (expr b)
  | [], _ => rfl
  | A :: Δ, b => by
    simp only [lamTel, List.map_cons, List.foldr_cons]
    rw [← expr_lamTel Δ b]
    rfl

theorem expr_appN : ∀ (f : Expr) (as : List Expr),
    expr (f.appN as) = (expr f).mkAppN (as.map expr)
  | _, [] => rfl
  | f, a :: as => by
    simp only [Expr.appN, List.map_cons, ConLeche.Expr.mkAppN]
    rw [expr_appN (f.app a) as]
    rfl

theorem map_expr_bvarsFrom (k : Nat) : ∀ n : Nat,
    (bvarsFrom k n).map expr = (List.range n).map fun i => ConLeche.Expr.bvar (k + n - 1 - i)
  | 0 => rfl
  | n + 1 => by
    rw [bvarsFrom, List.map_cons, map_expr_bvarsFrom k n, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.cons.injEq]
    constructor
    · show ConLeche.Expr.bvar (k + n) = ConLeche.Expr.bvar (k + (n + 1) - 1 - 0)
      congr 1
    · apply List.map_congr_left
      intro i hi
      simp only [List.mem_range] at hi
      show ConLeche.Expr.bvar (k + n - 1 - i) = ConLeche.Expr.bvar (k + (n + 1) - 1 - (i + 1))
      congr 1
      omega

end Mettapedia.Languages.Lean.ConLecheModel.Upstream
