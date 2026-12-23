module

public import Mettapedia.Languages.Lean.Spec.ProductArguments

/-!
# Replacing independent local type formers by their heads

Each family variable has a type in the parameter context. Adding
the variables in declaration order weakens those types across the
earlier family variables. The corresponding terms are consequently
typed in the common parameter context before any family is visible
as a local.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ProductFormation

open Lean4Lean (VLevel)
open _root_.Lean (Name)

variable {E F : Env} {eqs more : Equation → Prop} {U V i : Nat} {Γ Δ : List LocalDecl}
    {d : LocalDecl} {u : VLevel} {e x y A B C D : Expr} {ls : List VLevel}

open Expr

variable {base localTypes values before terms args : List Expr} {arg : Expr}

theorem appliedToLocals (closed : EnvClosed E eqs)
    (fn : Judges E eqs U Γ x x (forallTel terms B)) :
    let actual := (x.liftN terms.length).appN (bvarsFrom 0 terms.length)
    Judges E eqs U (terms.reverse.map .cdecl ++ Γ) actual actual B := by
  induction terms generalizing Γ x with
  | nil => simpa only [List.length_nil,List.reverse_nil,List.map_nil,List.nil_append,
      bvarsFrom_zero,appN_nil,liftN_zero,forallTel_nil] using fn
  | cons D terms ih =>
    have step := GenericPair.at_variable closed (A := D) (B := forallTel terms B) fn
    have result := ih step
    simp only [Expr.lift,show ∀ x a, (app x a).liftN terms.length 0 =
      app (x.liftN terms.length) (a.liftN terms.length) from fun _ _ => rfl,
      liftN_liftN_merge x 1 terms.length 0 0 (Nat.le_refl _) (by decide),liftN_bvar,
      Nat.lt_irrefl,ite_false,Nat.zero_add,show 1+terms.length = terms.length+1 by omega] at result
    simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.singleton_append,List.length_cons,bvarsFrom_succ,Nat.zero_add,appN_cons]
      using result

theorem fillGap (e : Expr) (values : List Expr) (k : Nat) :
    (e.liftN values.length k).substAll values 0 k = e := by
  induction e generalizing k with
  | bvar i =>
    rw [liftN_bvar]
    by_cases small : i < k
    · rw [ite_eq_left small,substAll_bvar,ite_eq_left small]
    · rw [ite_eq_right small,substAll_bvar,ite_eq_right (by omega : ¬ i + values.length < k),
        List.getElem?_eq_none (by omega : values.length ≤ i + values.length - k)]
      simp
  | app _ _ a b | lam _ _ a b | forallE _ _ a b => simp only [liftN,substAll,a,b]
  | letE _ _ _ a v b => simp only [liftN,substAll,a,v,b]
  | proj _ _ _ step => simp only [liftN,substAll,step]
  | sort | const | lit => rfl

def independent : List Expr → List Expr
  | [] => []
  | A :: types => A.liftN types.length :: independent types

theorem independent_size (types : List Expr) : (independent types).length = types.length := by
  induction types <;> simp [independent, *]

theorem simultaneous (typed : List.Forall₂
    (fun A x => Judges E eqs U (base.map .cdecl) x x A) localTypes values) :
    Filling E eqs U base (independent localTypes) values := by
  induction typed with
  | nil => exact .empty
  | cons head _ ih =>
    have len := ih.size
    rw [independent_size] at len
    rw [independent,len]
    exact .next ih (by rwa [fillGap])

theorem lookup (atIndex : terms[i]? = some A) :
    LocalTyLookup ((independent terms ++ base).map .cdecl) i (A.liftN terms.length) := by
  induction terms generalizing i with
  | nil => cases atIndex
  | cons d terms ih =>
    cases i with
    | zero =>
      cases Option.some.inj atIndex
      have result := LocalTyLookup.zeroC (ty := A.liftN terms.length)
        (Γ := (independent terms ++ base).map .cdecl)
      rw [Expr.lift,liftN_liftN_merge A _ 1 0 0 (Nat.le_refl _) (Nat.zero_le _)] at result
      exact result
    | succ i =>
      have result := LocalTyLookup.succ (d := .cdecl (d.liftN terms.length)) (ih atIndex)
      rw [Expr.lift,liftN_liftN_merge A _ 1 0 0 (Nat.le_refl _) (Nat.zero_le _)] at result
      exact result

end Mettapedia.Languages.Lean.Spec.ProductFormation
