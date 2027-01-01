module

public import Mettapedia.Languages.Lean.Spec.ClosureReadback

/-!
# Typed environments for Lean closures

A captured value can be any expression of the declared type in the
receiving context. For a local definition it must also agree with the
declared value. The proof transports all three expressions of a typed
comparison at once, under any further binders. It uses weakening and
instantiation of the full judgment, including projections.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Closures

open NatWeakHead

def image (σ : Subst) : LocalDecl → LocalDecl
  | .cdecl A => .cdecl (esubst σ A)
  | .ldecl A v => .ldecl (esubst σ A) (esubst σ v)

/-- Install an environment behind an arbitrary dependent prefix. -/
def target (σ : Subst) (Δ : List LocalDecl) : List LocalDecl → List LocalDecl
  | [] => Δ
  | d :: ds => image (σ.liftAt ds.length) d :: target σ Δ ds

theorem install (e : Expr) (σ : Subst) (a : Expr) (k : Nat) :
    (esubst (σ.liftAt (k+1)) e).inst a k = esubst ((σ.cons a).liftAt k) e := by
  induction e generalizing k with
  | bvar i =>
    simp only [esubst,Subst.liftAt]
    by_cases below : i < k
    · rw [ite_eq_left (by omega),ite_eq_left below,Expr.inst_bvar_lt below]
    by_cases equal : i = k
    · subst i
      rw [ite_eq_left (by omega),ite_eq_right below,Expr.inst_bvar_self,Nat.sub_self]
      rfl
    rw [ite_eq_right (by omega),ite_eq_right below,
      Expr.inst_liftN_gap _ _ k 0 k (by omega) (by omega)]
    rw [show i - k = i - (k+1) + 1 from by omega]
    rfl
  | sort | lit | const => rfl
  | app _ _ l r => simp only [esubst,Expr.inst,l,r]
  | lam _ _ l r | forallE _ _ l r =>
    simp only [esubst,Expr.inst,Subst.liftAt_succ,l,r]
  | letE _ _ _ l m r =>
    simp only [esubst,Expr.inst,Subst.liftAt_succ,l,m,r]
  | proj _ _ _ ih => simp only [esubst,Expr.inst,ih]

theorem declaration (d : LocalDecl) (σ : Subst) (a : Expr) (k : Nat) :
    (image (σ.liftAt (k+1)) d).inst a k = image ((σ.cons a).liftAt k) d := by
  cases d <;> simp only [image,LocalDecl.inst,install]

theorem prepend (front Γ extra : List LocalDecl) :
    LiftCtx extra.length front.length (front ++ Γ)
      (target (Subst.shift extra.length) (extra ++ Γ) front) := by
  induction front with
  | nil => exact .zero extra rfl
  | cons d ds ih =>
    have eq (k : Nat) : image ((Subst.shift extra.length).liftAt k) d =
        d.liftN extra.length k := by
      cases d <;> simp only [image,LocalDecl.liftN,liftN_eq_esubst]
    rw [target,eq]
    exact .succ ih

theorem consume (front Δ : List LocalDecl) (d : LocalDecl) (σ : Subst) (a : Expr) :
    InstCtx Δ (image σ d) a front.length (target σ Δ (front ++ [d]))
      (target (σ.cons a) Δ front) := by
  induction front with
  | nil =>
    simp only [List.nil_append,List.length_nil,target,Subst.liftAt_zero]
    exact .zero
  | cons decl ds ih =>
    have step := InstCtx.succ (d := image (σ.liftAt (ds.length+1)) decl) ih
    rw [declaration] at step
    simp only [List.cons_append,target,List.length_append,List.length_singleton]
    exact step

/-- The suffix can already be in scope. Newly supplied declarations
are interpreted in order, from the outside inward. -/
inductive Supplies (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (U : Nat) (safety : DefinitionSafety) : List LocalDecl → List LocalDecl → Subst → Prop where
  | lift (Γ extra : List LocalDecl) :
      Supplies ext pg E eqs U safety Γ (extra ++ Γ) (Subst.shift extra.length)
  | bind {Γ Δ σ d a} : Supplies ext pg E eqs U safety Γ Δ σ →
      SubstFits ext pg E eqs U safety Δ a (image σ d) →
      Supplies ext pg E eqs U safety (d :: Γ) Δ (σ.cons a)

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ Δ : List LocalDecl} {σ : Subst}
    (closed : EnvClosed E eqs)

include closed in
theorem Supplies.under_prefix (env : Supplies ext pg E eqs U safety Γ Δ σ)
    (front : List LocalDecl) {x y T : Expr}
    (ok : TypedDefEq ext pg E eqs U safety (front ++ Γ) x y T) :
    TypedDefEq ext pg E eqs U safety (target σ Δ front)
      (esubst (σ.liftAt front.length) x) (esubst (σ.liftAt front.length) y)
      (esubst (σ.liftAt front.length) T) := by
  induction env generalizing front with
  | lift Γ extra =>
    simpa only [liftN_eq_esubst] using ok.weakN closed (prepend front Γ extra)
  | @bind Γ Δ σ d a _ fit ih =>
    have body := ih (front ++ [d]) (by simpa using ok)
    have result := TypedDefEq.instN closed fit body (consume front Δ d σ a)
    simpa only [List.length_append,List.length_singleton,install] using result

include closed in
theorem Supplies.apply (env : Supplies ext pg E eqs U safety Γ Δ σ) {x y T : Expr}
    (ok : TypedDefEq ext pg E eqs U safety Γ x y T) :
    TypedDefEq ext pg E eqs U safety Δ (esubst σ x) (esubst σ y) (esubst σ T) := by
  simpa only [target,List.length_nil,Subst.liftAt_zero] using env.under_prefix closed [] ok

include closed in
theorem Supplies.captured (env : Supplies ext pg E eqs U safety Γ Δ σ) {x y T : Expr}
    (ok : TypedDefEq ext pg E eqs U safety Γ x y T) :
    TypedDefEq ext pg E eqs U safety Δ ((capture x σ).read id) ((capture y σ).read id)
      ((capture T σ).read id) := by
  simpa only [read_capture,Function.id_comp] using env.apply closed ok

end Mettapedia.Languages.Lean.Spec.Closures
