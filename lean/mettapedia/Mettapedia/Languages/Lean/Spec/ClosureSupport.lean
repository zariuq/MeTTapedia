module

public import Mettapedia.Languages.Lean.Spec.OpenRenaming
public import Mettapedia.Languages.Lean.Spec.ExpressionSupport
public import Mathlib.Data.List.Dedup

/-!
# Exact observations of an open Lean closure

An environment maps surrounding binders to the expressions read from
their values. A key need only read occurrences that escape the body.
The equalities here compare syntax, including binder domains, local
values and projection receivers. A subsequent reduction can make
further distinctions unobservable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Closures

open NatWeakHead OpenTerms

/-- Substitution through an unbounded environment. -/
def Agree (e : Expr) (σ τ : Subst) :=
  ∀ i, e.hasLooseBVar i = true → σ i = τ i

private theorem under (e : Expr) (σ τ : Subst) :
    Agree e σ.lift τ.lift ↔ ∀ i, e.hasLooseBVar (i+1) = true → σ i = τ i := by
  constructor
  · intro h i used
    exact Expr.liftN_injective 1 0 (h (i+1) used)
  · intro h i used
    cases i with
    | zero => rfl
    | succ i => exact congrArg Expr.lift (h i used)

/-- Both directions hold without a length condition or an assumption
about any unused value in either environment. -/
theorem read_iff (e : Expr) (σ τ : Subst) :
    esubst σ e = esubst τ e ↔ Agree e σ τ := by
  induction e generalizing σ τ with
  | bvar i => simp [esubst,Agree,Expr.hasLooseBVar]
  | app f a ihf iha =>
    simp only [esubst,Expr.app.injEq,ihf,iha,Agree,Expr.hasLooseBVar,
      Bool.or_eq_true,or_imp,forall_and]
  | forallE A b ihA ihb | lam A b ihA ihb =>
    simp only [esubst,Expr.forallE.injEq,Expr.lam.injEq,ihA,ihb,under]
    simp only [Agree,Expr.hasLooseBVar,Bool.or_eq_true,or_imp,forall_and]
  | letE A v b ihA ihv ihb =>
    simp only [esubst,Expr.letE.injEq,ihA,ihv,ihb,under]
    simp only [Agree,Expr.hasLooseBVar,Bool.or_eq_true,or_imp,forall_and,and_assoc]
  | proj _ _ s ih => simp only [esubst,Expr.proj.injEq,true_and,ih,Agree,Expr.hasLooseBVar]
  | sort | lit | const => simp [esubst,Agree,Expr.hasLooseBVar]

/-- Retargeting can even identify variables when the corresponding
values are equal. -/
theorem retarget (e : Expr) (ρ : Nat → Nat) (σ τ : Subst) :
    esubst τ (ren ρ e) = esubst σ e ↔
      ∀ i, e.hasLooseBVar i = true → τ (ρ i) = σ i := by
  rw [ren,esubst_comp,read_iff]
  rfl

/-- Observe the newly bound variable locally and strip it from
the dependencies returned to the enclosing term. -/
def outer : List Nat → List Nat
  | [] => []
  | 0 :: xs => outer xs
  | (i+1) :: xs => i :: outer xs

theorem mem_outer (i : Nat) (xs : List Nat) : i ∈ outer xs ↔ i+1 ∈ xs := by
  induction xs with
  | nil => simp [outer]
  | cons j xs ih => cases j <;> simp [outer,ih]

theorem outer_map (ρ : Nat → Nat) (xs : List Nat) :
    outer (xs.map (up ρ)) = (outer xs).map ρ := by
  induction xs with
  | nil => rfl
  | cons i xs ih => cases i <;> simp [up,outer,ih]

def uses : Expr → List Nat
  | .bvar i => [i]
  | .app f x => uses f ++ uses x
  | .lam A b | .forallE A b => uses A ++ outer (uses b)
  | .letE A v b => uses A ++ uses v ++ outer (uses b)
  | .proj _ _ s => uses s
  | .sort _ | .lit _ | .const _ _ => []

theorem uses_iff (e : Expr) (i : Nat) : i ∈ uses e ↔ e.hasLooseBVar i = true := by
  induction e generalizing i <;>
    simp_all only [uses,Expr.hasLooseBVar,List.mem_singleton,beq_iff_eq,
      List.mem_append,mem_outer,Bool.or_eq_true,List.not_mem_nil,Bool.false_eq_true]
  exact eq_comm

theorem uses_ren (ρ : Nat → Nat) (e : Expr) :
    uses (ren ρ e) = (uses e).map ρ := by
  induction e generalizing ρ with
  | bvar | sort | const | lit => rfl
  | app _ _ l r => simp only [app,uses,l,r,List.map_append]
  | proj _ _ _ ih => simp only [proj,uses,ih]
  | lam _ _ l r | forallE _ _ l r =>
    simp only [lam,pi,uses,l,r,List.map_append,outer_map]
  | letE _ _ _ a b c =>
    simp only [letE,uses,a,b,c,List.map_append,outer_map]

/-- Order by occurrence in the body, independently of the numerical
positions in the caller's context. Each live position occurs once. -/
def slots (e : Expr) := (uses e).dedup

theorem member (e : Expr) (i : Nat) : i ∈ slots e ↔ e.hasLooseBVar i = true := by
  rw [slots,List.mem_dedup,uses_iff]

theorem distinct (e : Expr) : (slots e).Nodup := List.nodup_dedup _

theorem slots_read (e : Expr) (σ τ : Subst) :
    esubst σ e = esubst τ e ↔ (slots e).map σ = (slots e).map τ := by
  simp only [read_iff,Agree,List.map_inj_left,member]

/-- A uniformly sufficient projection of the environment contains
every position requested by the closure. -/
theorem necessary (e : Expr) (keys : List Nat)
    (protects : ∀ σ τ : Subst, keys.map σ = keys.map τ → esubst σ e = esubst τ e) :
    slots e ⊆ keys := by
  intro i live
  by_contra miss
  let σ : Subst := fun _ => .bvar 0
  let τ : Subst := fun j => .bvar (if i = j then 1 else 0)
  have eq := protects σ τ (List.map_congr_left fun j used => by
    have ne : i ≠ j := by rintro rfl; contradiction
    simp [σ,τ,ne])
  have impossible := (read_iff ..).mp eq i ((member ..).mp live)
  simp [σ,τ] at impossible

end Mettapedia.Languages.Lean.Spec.Closures
