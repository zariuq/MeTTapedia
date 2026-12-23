module

public import Mettapedia.Languages.Lean.Spec.ProductHeaders

/-!
# Replacing local type formers below recursive-field binders

A position in the local context counts family variables from the
inside. A position in the declaration counts them from the outside.
The conversion between these orders selects the actual member.
The same result covers earlier container applications.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ProductFormation

open Lean4Lean (VLevel)
open _root_.Lean (Name)

variable {E F : Env} {eqs more : Equation → Prop} {U V i : Nat} {Γ Δ : List LocalDecl}
    {d : LocalDecl} {u : VLevel} {e x y A B C D : Expr} {ls : List VLevel}

open Expr

variable {decl : InductDecl} {terms : List Expr}

@[simp] theorem values_length (d : InductDecl) : (values d).length = d.ntypes := by
  simp [values,InductDecl.ntypes]

@[simp] theorem locals_length (d : InductDecl) : (locals d).length = d.ntypes := by
  simp [locals,independent_size,parameters,InductDecl.ntypes]

theorem arguments_shift (k n : Nat) :
    (bvarsFrom 0 n).map (fun x => x.liftN k) = bvarsFrom k n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bvarsFrom_succ,List.map_cons,ih,bvarsFrom_succ,liftN_bvar,ite_eq_right (Nat.not_lt_zero _),
      Nat.zero_add,Nat.add_comm]

theorem family_shift (d : InductDecl) (i k : Nat) :
    (d.typeApp i 0 []).liftN k = d.typeApp i k [] := by
  unfold InductDecl.typeApp
  cases d.containerOf i with
  | none => simp only [List.append_nil,liftN_appN,liftN,arguments_shift]
  | some C =>
    simp only [List.append_nil,liftN_appN,liftN,List.map_map,Function.comp_def,liftN_zero]

theorem family_appended (d : InductDecl) (i k : Nat) (args : List Expr) :
    (d.typeApp i k []).appN args = d.typeApp i k args := by
  unfold InductDecl.typeApp
  cases d.containerOf i <;> simp only [List.append_nil,appN_append]

def recoverAt (d : InductDecl) (levels : List VLevel) (k : Nat) (e : Expr) :=
  (e.instL levels).substAll (values d) 0 k

def recoverDomains (d : InductDecl) (levels : List VLevel) (k : Nat) (as : List Expr) :=
  domains (values d) k (as.map (Expr.instL levels))

theorem recover_app (d : InductDecl) (levels : List VLevel) (k : Nat) (e : Expr) (args : List Expr) :
    recoverAt d levels k (e.appN args) =
      (recoverAt d levels k e).appN (args.map (recoverAt d levels k)) := by
  induction args generalizing e with
  | nil => rfl
  | cons _ _ ih => rw [appN_cons,ih];rfl

theorem recover_head (levels : List VLevel) (k : Nat) (inside : i < decl.ntypes) :
    recoverAt decl levels k (.bvar (k + (decl.ntypes - 1 - i))) = decl.typeApp i k [] := by
  rw [recoverAt,Expr.instL,substAll_bvar,ite_eq_right (by omega),Nat.add_sub_cancel_left,
    at_family decl i inside,Option.map_some,Option.getD_some,family_shift]

theorem recover_applied (levels : List VLevel) (k : Nat) (inside : i < decl.ntypes)
    (indices : List Expr) :
    recoverAt decl levels k ((Expr.bvar (k + (decl.ntypes - 1 - i))).appN indices) =
      decl.typeApp i k (indices.map (recoverAt decl levels k)) := by
  rw [recover_app,recover_head _ _ inside,family_appended]

theorem recover_forall (d : InductDecl) (levels : List VLevel) (k : Nat) (ds : List Expr) (B : Expr) :
    recoverAt d levels k (Expr.forallTel ds B) = Expr.forallTel (recoverDomains d levels k ds)
      (recoverAt d levels (k+ds.length) B) := by
  induction ds generalizing k with
  | nil => rfl
  | cons _ ds ih =>
    change Expr.forallE _ (recoverAt d levels (k+1) (Expr.forallTel ds B)) = _
    rw [ih,show k+1+ds.length = k+(ds.length+1) by omega]
    rfl

theorem fill_indices (d : InductDecl) (n k : Nat) (indices : List Expr) :
    domains (values d) (n+k) (liftTel (n+d.ntypes) k indices) = liftTel n k indices := by
  induction indices generalizing k with
  | nil => rfl
  | cons a rest ih =>
    rw [liftTel_cons,domains,liftTel_cons,show n+k+1 = n+(k+1) by omega,ih]
    have close := fillGap (a.liftN n k) (values d) (n+k)
    rw [values_length,liftN_liftN_merge _ _ _ _ _ (by omega) (by omega)] at close
    rw [close]

theorem mentions_universes (levels : List VLevel) (args : List Expr) (k : Nat)
    (ns : List Name) (e : Expr) :
    ((e.instL levels).substAll args 0 k).mentions ns = (e.substAll args 0 k).mentions ns := by
  induction e generalizing k with
  | app _ _ a b | lam _ _ a b | forallE _ _ a b => simp only [instL,substAll,mentions,a,b]
  | letE _ _ _ a v b => simp only [instL,substAll,mentions,a,v,b]
  | proj _ _ _ step => simp only [instL,substAll,mentions,step]
  | _ => rfl

end Mettapedia.Languages.Lean.Spec.ProductFormation
