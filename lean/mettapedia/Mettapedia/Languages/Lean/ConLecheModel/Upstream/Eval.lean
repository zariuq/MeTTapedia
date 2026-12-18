module

public import Mettapedia.Languages.Lean.ConLecheModel.Upstream.Translate
public import Mettapedia.Languages.Lean.ConLecheModel.CoreSoundness

/-!
# The two readings of a term agree

con-leche reads its terms as sets (`ConLeche.Expr.eval`), and so does the lean4lean reading of
`CoreSoundness` (`VModel.eval`). Both are built from the same operations of `ConLeche.SetModel`:
`univ` for a sort, `app` for an application, `lamV` and `piV` for an abstraction and a product.
So a con-leche model, read as a model of lean4lean's constants (`toVModel`), gives every
erasable term of the specification the same set under both readings (`eval_expr`), when the
universe parameters are read by position (`assign`) and the bound variables from a list (`env`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel.Upstream

open Lean4Lean
open ConLeche ConLeche.SetTheory ConLeche.SetModel
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.ConLecheModel

universe u

variable {V : Type u} [SetTheory V]

/-- A con-leche model, read as an interpretation of lean4lean's constants. -/
def toVModel (model : ConLeche.Name → List Nat → V) : VModel V where
  const c ls := model (name c) ls

/-- The values `ns` of the universe parameters `paramNames n`, read by name. -/
abbrev assign (n : Nat) (ns : List Nat) : ConLeche.LevelParam → Nat :=
  ConLeche.Level.assign (paramNames n) ns

/-- The bound variables `ρ`, innermost first, read by index. -/
noncomputable def env (ρ : List V) : ConLeche.BVarIdx → V := fun i => ρ.getD i SetTheory.empty

/-! ## Universe levels -/

private theorem assign_range' : ∀ (m s : Nat) (vs : List Nat), vs.length = m → ∀ i,
    ConLeche.Level.assign ((List.range' s m).map paramName) vs (paramName i) =
      if s ≤ i then vs.getD (i - s) 0 else 0
  | 0, s, vs, hv, i => by
    obtain rfl := List.length_eq_zero_iff.mp hv
    simp [ConLeche.Level.assign]
  | m + 1, s, v :: vs, hv, i => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hv
    rw [List.range'_succ, List.map_cons]
    simp only [ConLeche.Level.assign]
    by_cases h : s = i
    · subst h
      simp
    · have hne : paramName s ≠ paramName i := fun e => h (paramName_injective e)
      simp only [hne, ite_false]
      rw [assign_range' m (s + 1) vs hv i]
      by_cases hle : s + 1 ≤ i
      · have hs : s ≤ i := by omega
        simp only [hle, hs, ite_true]
        have : i - s = (i - (s + 1)) + 1 := by omega
        rw [this]
        rfl
      · have hs : ¬ s ≤ i := by omega
        simp only [hle, hs, ite_false]

/-- The values `ns` of the universe parameters `paramNamesAt k n`, read by name. -/
abbrev assignAt (k n : Nat) (ns : List Nat) : ConLeche.LevelParam → Nat :=
  ConLeche.Level.assign (paramNamesAt k n) ns

theorem assignAt_paramName {k n : Nat} {ns : List Nat} (hn : ns.length = n) (i : Nat) :
    assignAt k n ns (paramName (i + k)) = ns.getD i 0 := by
  have h := assign_range' n k ns hn (i + k)
  have hr : paramNamesAt k n = (List.range' k n).map paramName := by
    simp only [paramNamesAt, List.range'_eq_map_range, List.map_map]
    exact List.map_congr_left fun j _ => by simp [Nat.add_comm]
  rw [assignAt, hr, h]
  simp

theorem assign_paramName {n : Nat} {ns : List Nat} (hn : ns.length = n) (i : Nat) :
    assign n ns (paramName i) = ns.getD i 0 :=
  assignAt_paramName (k := 0) hn i

theorem levelAt_eval {k n : Nat} {ns : List Nat} (hn : ns.length = n) :
    ∀ l : VLevel, ConLeche.Level.eval (assignAt k n ns) (levelAt k l) = l.eval ns
  | .zero => rfl
  | .succ l => by simp [levelAt, ConLeche.Level.eval, VLevel.eval, levelAt_eval hn l]
  | .max a b => by
    simp [levelAt, ConLeche.Level.eval, VLevel.eval, levelAt_eval hn a, levelAt_eval hn b]
  | .imax a b => by
    simp only [levelAt, ConLeche.Level.eval, VLevel.eval, levelAt_eval hn a, levelAt_eval hn b,
      VModel.nat_imax_eq_ite]
  | .param i => by simp [levelAt, ConLeche.Level.eval, VLevel.eval, assignAt_paramName hn]

theorem levelsAt_eval {k n : Nat} {ns : List Nat} (hn : ns.length = n) (ls : List VLevel) :
    (ls.map (levelAt k)).map (ConLeche.Level.eval (assignAt k n ns)) = ls.map (VLevel.eval ns) := by
  rw [List.map_map]
  exact List.map_congr_left fun l _ => levelAt_eval hn l

theorem level_eval {n : Nat} {ns : List Nat} (hn : ns.length = n) (l : VLevel) :
    ConLeche.Level.eval (assign n ns) (level l) = l.eval ns := by
  rw [← levelAt_zero]; exact levelAt_eval (k := 0) hn l

/-! ## Terms -/

theorem push_env (x : V) (ρ : List V) : ConLeche.push x (env ρ) = env (x :: ρ) := by
  funext i
  cases i <;> rfl

/-- **The two readings agree** on every term with an erasure, its universe parameters named from
position `k` on. -/
theorem eval_exprAt (model : ConLeche.Name → List Nat → V) {k n : Nat} {ns : List Nat}
    (hn : ns.length = n) (σ : Nat → V) :
    ∀ (e : Spec.Expr) {v : VExpr}, toV e = some v → ∀ ρ : List V,
      ConLeche.Expr.eval model (assignAt k n ns) σ (env ρ) (exprAt k e) =
        (toVModel model).eval ns ρ v
  | .bvar i, v, h, ρ => by
    simp only [toV, Option.some.injEq] at h
    subst h
    rfl
  | .sort l, v, h, ρ => by
    simp only [toV, Option.some.injEq] at h
    subst h
    simp [exprAt, ConLeche.Expr.eval, VModel.eval, levelAt_eval hn]
  | .const c us, v, h, ρ => by
    simp only [toV, Option.some.injEq] at h
    subst h
    simp only [exprAt, ConLeche.Expr.eval, VModel.eval, toVModel]
    rw [levelsAt_eval hn]
  | .app f a, v, h, ρ => by
    obtain ⟨vf, va, hf, ha, rfl⟩ := toV_bind2 h
    simp only [exprAt, ConLeche.Expr.eval, VModel.eval]
    rw [eval_exprAt model hn σ f hf ρ, eval_exprAt model hn σ a ha ρ]
  | .lam A b, v, h, ρ => by
    obtain ⟨vA, vb, hA, hb, rfl⟩ := toV_bind2 h
    simp only [exprAt, ConLeche.Expr.eval, VModel.eval]
    rw [eval_exprAt model hn σ A hA ρ]
    congr 1
    funext x
    rw [push_env, eval_exprAt model hn σ b hb (x :: ρ)]
  | .forallE A b, v, h, ρ => by
    obtain ⟨vA, vb, hA, hb, rfl⟩ := toV_bind2 h
    simp only [exprAt, ConLeche.Expr.eval, VModel.eval]
    rw [eval_exprAt model hn σ A hA ρ]
    congr 1
    funext x
    rw [push_env, eval_exprAt model hn σ b hb (x :: ρ)]
  | .letE .., _, h, _ => by simp [toV] at h
  | .lit _, _, h, _ => by simp [toV] at h
  | .proj .., _, h, _ => by simp [toV] at h

/-- A closed term read at no bound variable, its universe parameters named from position `k`. -/
theorem eval_exprAt_closed (model : ConLeche.Name → List Nat → V) {k n : Nat} {ns : List Nat}
    (hn : ns.length = n) {e : Spec.Expr} {v : VExpr} (h : toV e = some v) :
    ConLeche.Expr.eval model (assignAt k n ns) σ₀ ρ₀ (exprAt k e) = (toVModel model).eval ns [] v := by
  have : (ρ₀ : ConLeche.BVarIdx → V) = env [] := by
    funext i
    simp [ρ₀, env]
  rw [this]
  exact eval_exprAt model hn σ₀ e h []

/-- **The two readings agree** on every term with an erasure. -/
theorem eval_expr (model : ConLeche.Name → List Nat → V) {n : Nat} {ns : List Nat}
    (hn : ns.length = n) (σ : Nat → V) (e : Spec.Expr) {v : VExpr} (h : toV e = some v)
    (ρ : List V) :
    ConLeche.Expr.eval model (assign n ns) σ (env ρ) (expr e) = (toVModel model).eval ns ρ v := by
  rw [← exprAt_zero]; exact eval_exprAt (k := 0) model hn σ e h ρ

/-- A closed term read at no bound variable. -/
theorem eval_expr_closed (model : ConLeche.Name → List Nat → V) {n : Nat} {ns : List Nat}
    (hn : ns.length = n) {e : Spec.Expr} {v : VExpr} (h : toV e = some v) :
    ConLeche.Expr.eval model (assign n ns) σ₀ ρ₀ (expr e) = (toVModel model).eval ns [] v := by
  rw [← exprAt_zero]; exact eval_exprAt_closed (k := 0) model hn h

end Mettapedia.Languages.Lean.ConLecheModel.Upstream
