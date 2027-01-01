module

public import Mettapedia.Languages.Lean.Spec.ClosureLayout
public import Mettapedia.Languages.Lean.Spec.InferenceView

/-!
# Reading a compact row at an arbitrary binder depth

The residual shift applies only to variables outside the row.
Packing a closure eliminates these residual references from its
code. It therefore permits any outer shift. For a lambda, the formal
argument occupies a distinct position before the captured row.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Closures

open NatWeakHead OpenTerms Lean4Lean

variable {V : Type}

theorem finite_read (e : Expr) (row : List Expr) (delta k : Nat) :
    e.substAll row delta k = esubst ((lookup row delta).liftAt k) e := by
  induction e generalizing k with
  | bvar i =>
    rw [Expr.substAll_bvar,esubst,Subst.liftAt]
    by_cases small : i < k
    · simp [small]
    simp only [small,↓reduceIte,lookup]
    by_cases inRow : i - k < row.length
    · rw [List.getElem?_eq_getElem inRow]
      rfl
    · rw [List.getElem?_eq_none (by omega : row.length ≤ i-k)]
      simp only [Option.map_none,Option.getD_none,Expr.liftN_bvar, Nat.not_lt_zero,↓reduceIte]
      congr 1; omega
  | sort | lit | const => rfl
  | app _ _ l r => simp only [Expr.substAll,esubst,l,r]
  | lam _ _ l r | forallE _ _ l r =>
    simp only [Expr.substAll,esubst,l,r,Subst.liftAt_succ]
  | letE _ _ _ a b c =>
    simp only [Expr.substAll,esubst,a,b,c,Subst.liftAt_succ]
  | proj _ _ _ ih => simp only [Expr.substAll,esubst,ih]

theorem row_read (draw : V → Expr) (e : Expr) (env : Nat → V) (delta : Nat) :
    (body e).substAll (((slots e).map env).map draw) delta = esubst (draw ∘ env) e := by
  rw [finite_read,Subst.liftAt_zero,body,retarget]
  intro i h
  have found := List.getElem?_idxOf ((member ..).mpr h)
  simp only [lookup,position,List.getElem?_map,found,Option.map_some,Option.getD_some,
    Function.comp_apply]

/-- Open a compact closure for a body which is still below a binder. -/
def captures (e : Expr) := (outer (uses e)).dedup

def abstractBody (e : Expr) := ren (up (position (captures e))) e

theorem captured (e : Expr) (i : Nat) :
    i ∈ captures e ↔ e.hasLooseBVar (i+1) = true := by
  rw [captures,List.mem_dedup,mem_outer,uses_iff]

theorem beneath (draw : V → Expr) (e : Expr) (env : Nat → V) (delta : Nat) :
    (abstractBody e).substAll (((captures e).map env).map draw) delta 1 =
      esubst (Subst.lift (draw ∘ env)) e := by
  rw [finite_read,abstractBody,retarget]
  intro i h
  cases i with
  | zero => rfl
  | succ i =>
    have found := List.getElem?_idxOf ((captured e i).mpr h)
    change ((lookup _ delta).liftAt 1 (position (captures e) i + 1)) = _
    rw [← Subst.liftAt_succ,Subst.liftAt_zero]
    simp only [Subst.lift,lookup,position,List.getElem?_map,found,Option.map_some,
      Option.getD_some,Function.comp_apply]

/-- Applying the closure is a row extension. This also accounts for a
let bound directly to a value, with no extra variable name. -/
theorem enter (draw : V → Expr) (e : Expr) (env : Nat → V) (arg : V) (delta : Nat) :
    (abstractBody e).substAll ((arg :: (captures e).map env).map draw) delta =
      (esubst (Subst.lift (draw ∘ env)) e).inst (draw arg) := by
  rw [inst_lift_cons,finite_read,Subst.liftAt_zero,abstractBody,retarget]
  intro i h
  cases i with
  | zero => rfl
  | succ i =>
    have found := List.getElem?_idxOf ((captured e i).mpr h)
    simp only [up,position,lookup,List.map_cons,List.getElem?_cons_succ,
      List.getElem?_map,found,Option.map_some,Option.getD_some,Subst.cons,Function.comp_apply]

variable (ext : Bool) (E : Env) (U : Nat) (safety : DefinitionSafety)
    (fuel : Nat) (Γ : List LocalDecl)

def inferClosure (draw : V → Expr) (cl : Closure V) : Option Expr :=
  ExpressionView.atPlace ext E U safety
    (ExpressionView.delayed ExpressionView.syntaxTree) fuel Γ
    (.delayed cl.code (cl.row.map draw) 0 0)

theorem infer_read (draw : V → Expr) (e : Expr) (env : Nat → V) :
    inferClosure ext E U safety fuel Γ draw (capture e env) =
      infer ext E U safety fuel Γ (esubst (draw ∘ env) e) := by
  rw [inferClosure,capture,ExpressionView.infer_place]
  exact congrArg _ (row_read draw e env 0)

theorem checked {pg : ProjGuardPolicy} {eqs : Equation → Prop} {A : Expr}
    (draw : V → Expr) (e : Expr) (env : Nat → V)
    (found : inferClosure ext E U safety fuel Γ draw (capture e env) = some A) :
    TypedHasType ext pg E eqs U safety Γ (esubst (draw ∘ env) e) A := by
  rw [infer_read] at found
  exact infer_sound found

end Mettapedia.Languages.Lean.Spec.Closures
