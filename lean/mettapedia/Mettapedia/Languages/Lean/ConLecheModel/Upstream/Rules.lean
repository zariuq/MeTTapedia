module

public import Mettapedia.Languages.Lean.ConLecheModel.Upstream.Iota
public import Mettapedia.Languages.Lean.ConLecheModel.Upstream.Clauses
public import ConLeche.Semantics.EvalTele

/-!
# A rule con-leche reads is an equation of lean4lean

con-leche states a computation rule under its binders (`ConLeche.ForallBinders`): at all values of
the binders, the left side denotes what the rule's right side, applied to the binders, denotes.
lean4lean states the same rule as one equation between two closed abstractions over the binders.

* `forallBinders_iff`: a statement under binders is a statement about every list of values that
  fits the binders, each a member of its binder's type at the values before it.
* `eval_lamTel_congr`: two abstractions over the same binders are equal when their bodies agree at
  all fitting values.
* `eval_mkAppN_vars`: a closed abstraction over the binders, applied to the binders, denotes its
  body.
* `iota_holds`: so con-leche's clause for a generated rule gives lean4lean's equation for it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel.Upstream

open Lean4Lean
open ConLeche.SetTheory ConLeche.SetModel
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Expr
open Mettapedia.Languages.Lean.ConLecheModel

universe u

variable {V : Type u} [ConLeche.SetTheory V]
variable (model : ConLeche.Name → List Nat → V) (φ : ConLeche.LevelParam → Nat)

/-- The binders `ds`, read from `ρ`, are fitted by the values `xs`: each value is a member of its
binder's type at the values before it. -/
def Fits : List CExpr → (ConLeche.BVarIdx → V) → List V → Prop
  | [], _, [] => True
  | d :: ds, ρ, x :: xs =>
    x ∈ˢ ConLeche.Expr.eval model φ ConLeche.σ₀ ρ d ∧ Fits ds (ConLeche.push x ρ) xs
  | _, _, _ => False

theorem forallBinders_iff (P : (ConLeche.BVarIdx → V) → Prop) :
    ∀ (ds : List CExpr) (ρ : ConLeche.BVarIdx → V),
      ConLeche.ForallBinders V model φ ds ρ P ↔
        ∀ xs : List V, Fits model φ ds ρ xs → P (ConLeche.Sem.pushList xs ρ)
  | [], ρ => by
    constructor
    · intro h xs hf
      cases xs with
      | nil => exact h
      | cons => exact hf.elim
    · intro h
      exact h [] trivial
  | d :: ds, ρ => by
    simp only [ConLeche.ForallBinders]
    constructor
    · intro h xs hf
      cases xs with
      | nil => exact hf.elim
      | cons x xs =>
        exact (forallBinders_iff P ds (ConLeche.push x ρ)).mp (h x hf.1) xs hf.2
    · intro h x hx
      exact (forallBinders_iff P ds (ConLeche.push x ρ)).mpr fun xs hf => h (x :: xs) ⟨hx, hf⟩

theorem pushList_env (xs ρ : List V) : ConLeche.Sem.pushList xs (env ρ) = env (xs.reverse ++ ρ) := by
  induction xs generalizing ρ with
  | nil => rfl
  | cons x xs ih =>
    simp only [ConLeche.Sem.pushList, push_env, ih, List.reverse_cons, List.append_assoc,
      List.singleton_append]

theorem rho0_env : (ConLeche.ρ₀ : ConLeche.BVarIdx → V) = env [] := by
  funext i
  simp [ConLeche.ρ₀, env]

theorem Fits.length {ds : List CExpr} {ρ : ConLeche.BVarIdx → V} {xs : List V}
    (h : Fits model φ ds ρ xs) : xs.length = ds.length := by
  induction ds generalizing ρ xs with
  | nil => cases xs with
    | nil => rfl
    | cons => exact h.elim
  | cons d ds ih => cases xs with
    | nil => exact h.elim
    | cons x xs => simp [ih h.2]

/-- **Abstractions agree when their bodies do** at all fitting values. -/
theorem eval_lamTel_congr :
    ∀ (bs : List Expr) (L R : Expr) (ρ : ConLeche.BVarIdx → V),
      (∀ xs : List V, Fits model φ (bs.map expr) ρ xs →
        ConLeche.Expr.eval model φ ConLeche.σ₀ (ConLeche.Sem.pushList xs ρ) (expr L) =
          ConLeche.Expr.eval model φ ConLeche.σ₀ (ConLeche.Sem.pushList xs ρ) (expr R)) →
      ConLeche.Expr.eval model φ ConLeche.σ₀ ρ (expr (lamTel bs L)) =
        ConLeche.Expr.eval model φ ConLeche.σ₀ ρ (expr (lamTel bs R))
  | [], L, R, ρ, h => h [] trivial
  | b :: bs, L, R, ρ, h => by
    simp only [lamTel, expr, ConLeche.Expr.eval]
    apply lamV_congr
    intro x hx
    exact eval_lamTel_congr bs L R (ConLeche.push x ρ) fun xs hf => h (x :: xs) ⟨hx, hf⟩

/-- The variables of `n` binders, outermost first. -/
def vars (n : Nat) : List CExpr := (List.range n).map fun j => .bvar (n - 1 - j)

theorem eval_vars (xs : List V) (ρ : ConLeche.BVarIdx → V) :
    (vars xs.length).map (ConLeche.Expr.eval model φ ConLeche.σ₀ (ConLeche.Sem.pushList xs ρ)) = xs := by
  induction xs generalizing ρ with
  | nil => rfl
  | cons x xs ih =>
    have h := ih (ConLeche.push x ρ)
    apply List.ext_getElem
    · simp [vars]
    · intro j h1 h2
      simp only [vars, List.length_cons, List.getElem_map, List.getElem_range] at h1 h2 ⊢
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, ConLeche.Expr.eval]
        have : ∀ (ys : List V) (ρ' : ConLeche.BVarIdx → V) (k : Nat),
            ConLeche.Sem.pushList ys ρ' (ys.length + k) = ρ' k := by
          intro ys
          induction ys with
          | nil => intro ρ' k; simp [ConLeche.Sem.pushList]
          | cons y ys ihy =>
            intro ρ' k
            simp only [ConLeche.Sem.pushList, List.length_cons]
            rw [show ys.length + 1 + k = ys.length + (k + 1) by omega, ihy]
            rfl
        rw [show xs.length + 1 - 1 - 0 = xs.length + 0 by omega]
        simp only [ConLeche.Sem.pushList]
        rw [this]
        rfl
      | succ j =>
        simp only [List.getElem_cons_succ]
        have hj := congrArg (·[j]?) h
        simp only [vars, List.getElem?_map, List.getElem?_range (by simpa using h2)] at hj
        simp only [Option.map_some, List.getElem?_eq_getElem (by simpa using h2)] at hj
        rw [← Option.some.inj hj]
        simp only [ConLeche.Sem.pushList]
        congr 2
        omega

theorem eval_mkAppN_foldl (f : CExpr) (as : List CExpr) (ρ : ConLeche.BVarIdx → V) :
    ConLeche.Expr.eval model φ ConLeche.σ₀ ρ (f.mkAppN as) =
      (as.map (ConLeche.Expr.eval model φ ConLeche.σ₀ ρ)).foldl ConLeche.SetTheory.app
        (ConLeche.Expr.eval model φ ConLeche.σ₀ ρ f) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih =>
    simp only [ConLeche.Expr.mkAppN, List.map_cons, List.foldl_cons]
    rw [ih]
    rfl

/-- **A closed abstraction applied to its binders' values denotes its body.** -/
theorem eval_lamTel_apply :
    ∀ (bs : List Expr) (R : Expr) (ρ : ConLeche.BVarIdx → V) (xs : List V),
      Fits model φ (bs.map expr) ρ xs →
      xs.foldl ConLeche.SetTheory.app (ConLeche.Expr.eval model φ ConLeche.σ₀ ρ (expr (lamTel bs R))) =
        ConLeche.Expr.eval model φ ConLeche.σ₀ (ConLeche.Sem.pushList xs ρ) (expr R)
  | [], R, ρ, [], _ => rfl
  | [], _, _, _ :: _, h => h.elim
  | _ :: _, _, _, [], h => h.elim
  | b :: bs, R, ρ, x :: xs, h => by
    simp only [List.foldl_cons, lamTel, expr, ConLeche.Expr.eval]
    rw [app_lamV h.1]
    exact eval_lamTel_apply bs R (ConLeche.push x ρ) xs h.2

/-! ## A rule under its binders is an equation of abstractions -/

/-- **A rule stated under its binders is an equation between abstractions over them**: if at
every value list fitting the binders the left side denotes what the right side's closed
abstraction, applied to the binders, denotes, the two abstractions agree. -/
theorem lamTel_eq_of_rule {bs : List Expr} {L R : Expr}
    (hall : ∀ xs : List V, Fits model φ (bs.map expr) ConLeche.ρ₀ xs →
      ConLeche.Expr.eval model φ ConLeche.σ₀ (ConLeche.Sem.pushList xs ConLeche.ρ₀) (expr L) =
        ConLeche.Expr.eval model φ ConLeche.σ₀ (ConLeche.Sem.pushList xs ConLeche.ρ₀)
          ((expr (lamTel bs R)).mkAppN (vars bs.length)))
    (hT : ∀ ρl : List V, ConLeche.Expr.eval model φ ConLeche.σ₀ (env ρl) (expr (lamTel bs R)) =
      ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ (expr (lamTel bs R))) :
    ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ (expr (lamTel bs L)) =
      ConLeche.Expr.eval model φ ConLeche.σ₀ ConLeche.ρ₀ (expr (lamTel bs R)) := by
  apply eval_lamTel_congr
  intro xs hf
  rw [hall xs hf, eval_mkAppN_foldl, rho0_env, pushList_env, hT, ← pushList_env, ← rho0_env,
    show bs.length = xs.length by rw [Fits.length model _ hf]; simp, eval_vars]
  exact eval_lamTel_apply model _ _ _ ConLeche.ρ₀ xs hf

/-! ## A generated rule holds -/

theorem rule_vars (a b : Nat) :
    (List.range a).map (fun j => ConLeche.Expr.bvar (a + b - 1 - j)) ++
        (List.range b).map (fun j => ConLeche.Expr.bvar (b - 1 - j)) = vars (a + b) := by
  simp only [vars]
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  simp only [Function.comp_def, List.mem_range] at hj ⊢
  congr 1
  omega

theorem recRules_getElem? (D : InductDecl) {d i m : Nat} {c : Constructor}
    (hi : (D.ctors.zipIdx.filter fun p => decide (p.1.1 = d))[i]? = some ((d, c), m)) :
    (Block.recRules D d)[i]? = some ⟨c.name, c.fields.length, (D.iotaRule m d c).rhs⟩ := by
  simp only [Block.recRules, List.getElem?_map, hi, Option.map_some]

/-- **A generated computation rule holds in a con-leche model** whose clause for the recursor
holds: lean4lean's equation for the rule, read through `toVModel`. -/
theorem iota_holds {D : InductDecl} {u : Bool} {d i m : Nat} {c : Constructor}
    (hd : d < D.ntypes)
    (hi : (D.ctors.zipIdx.filter fun p => decide (p.1.1 = d))[i]? = some ((d, c), m))
    (hret : c.ret.length = (D.indicesOf d).length)
    (hmod : ConLeche.ModelOf model (blockConst (Block.recInfo D u d)))
    {vl vr : VExpr} (hl : toV (D.iotaRule m d c).lhs = some vl)
    (hr : toV (D.iotaRule m d c).rhs = some vr) (hclosed : vr.ClosedN 0)
    (ns : List Nat) (hns : ns.length = D.recUvars) :
    (toVModel model).eval ns [] vl = (toVModel model).eval ns [] vr := by
  rw [← eval_expr_closed model hns hl, ← eval_expr_closed model hns hr]
  have hrec := (hmod ns (by
    simp [blockConst, Block.recInfo, constVal, paramNames_length, hns,
      ConLeche.ConstantInfo.toConstantVal])).2
  simp only [blockConst, Block.recInfo, ConLeche.ConstantInfo.toConstantVal] at hrec
  have hrl := hrec i (rule ⟨c.name, c.fields.length, (D.iotaRule m d c).rhs⟩)
    (by rw [List.getElem?_map, recRules_getElem? D hi]; rfl)
  have hall := hrl _ (iotaEqOf_recInfo D hd hi hret)
  rw [forallBinders_iff] at hall
  simp only [constVal, paramNames] at hall
  have hφ : ConLeche.Level.assign ((List.range D.recUvars).map paramName) ns =
      assign D.recUvars ns := rfl
  have hlen : D.nparams + D.ntypes + D.nminors + c.fields.length = (D.ruleBinders c).length := by
    simp [InductDecl.ruleBinders_length]
  rw [hφ, rule_vars, hlen] at hall
  -- the closed right side reads alike at every list of bound values
  have hT : ∀ ρl : List V, ConLeche.Expr.eval model (assign D.recUvars ns) ConLeche.σ₀ (env ρl)
      (expr (D.iotaRule m d c).rhs) = ConLeche.Expr.eval model (assign D.recUvars ns)
        ConLeche.σ₀ ConLeche.ρ₀ (expr (D.iotaRule m d c).rhs) := by
    intro ρl
    rw [eval_expr model hns _ _ hr ρl, eval_expr_closed model hns hr,
      VModel.eval_closed _ _ _ hclosed]
  simp only [InductDecl.iotaRule] at hall hT ⊢
  exact lamTel_eq_of_rule model _ hall hT

end Mettapedia.Languages.Lean.ConLecheModel.Upstream
