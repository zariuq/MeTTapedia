module

public import Mettapedia.Languages.Lean.Spec.RecursorProducts

/-!
# A recursive field with arguments of its own

A field can be a function returning an element of a mutual family.
Traversing its binders once applies the field to those arguments.
Abstracting the result with products gives the inductive hypothesis.
Abstracting with lambdas gives the recursive call. In the latter
context the method binders must already have been inserted.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.RecursiveApplication

open Expr RecursorProducts

inductive Form
  | hypothesis
  | call

def Form.bind : Form → Expr → Expr → Expr
  | .hypothesis => .forallE
  | .call => .lam

def Form.binders : Form → List Expr → Expr → Expr
  | .hypothesis => forallTel
  | .call => lamTel

/-- Indices are in the scope at the end of the field's own telescope.
The operator and field start in the surrounding context. -/
def build (form : Form) : List Expr → List Expr → Expr → Expr → Expr
  | [], indices, a, op => .app (op.appN indices) a
  | w :: ws, indices, a, op =>
      form.bind w (build form ws indices (fresh a) (op.liftN 1))

theorem telescope (form : Form) (ws indices : List Expr) (a op : Expr) :
    build form ws indices a op = form.binders ws
      (.app ((op.liftN ws.length).appN indices) (applied ws.length a)) := by
  induction ws generalizing a op with
  | nil => cases form <;> simp [build,applied,Form.binders,liftN_zero,lamTel,forallTel]
  | cons w ws ih =>
    rw [build,ih,one_more,liftN_liftN_merge _ _ _ _ _ (by decide) (by decide),Nat.add_comm 1]
    cases form <;> rfl

theorem across (n k m : Nat) :
    (bvarsFrom k m).map (fun x => x.liftN n) = bvarsFrom (n+k) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [bvarsFrom_succ,bvarsFrom_succ,List.map_cons,ih,liftN_bvar,ite_eq_right (Nat.not_lt_zero _),
      show k+m+n = n+k+m by omega]

theorem recursor (d : InductDecl) (nf j n : Nat) :
    (d.recHead nf 0 j).liftN n = d.recHead nf n j := by
  unfold InductDecl.recHead InductDecl.recConst
  rw [liftN_appN,List.map_append,List.map_append,across,across,across]
  simp only [Nat.zero_add,Nat.add_assoc]
  rfl

/-- A new block sits between the parameters and the constructor
fields. A later field remains later even when there are no indices. -/
def domains (d : InductDecl) (block nf pos : Nat) (ws : List Expr) :=
  liftTel (nf - pos) 0 (liftTel block pos (ws.map d.toRec))

def arguments (d : InductDecl) (block nf pos arity : Nat) (indices : List Expr) :=
  indices.map fun i => ((d.toRec i).liftN block (arity + pos)).liftN (nf - pos) arity

theorem arity (d : InductDecl) (block nf pos : Nat) (ws : List Expr) :
    (domains d block nf pos ws).length = ws.length := by
  simp [domains,length_liftTel]

theorem hypothesis (d : InductDecl) (nf pos j : Nat) (ws indices : List Expr) :
    build .hypothesis (domains d d.ntypes nf pos ws)
      (arguments d d.ntypes nf pos ws.length indices)
      (.bvar (nf - 1 - pos)) (.bvar (nf + (d.ntypes - 1 - j))) =
        d.ihType nf (pos,ws,j,indices) := by
  rw [telescope,arity,applied,liftN_bvar,liftN_bvar]
  simp only [ite_eq_right (Nat.not_lt_zero _),InductDecl.ihType,List.length_map,arguments,
    List.map_map,Function.comp_def]
  rw [Nat.add_comm (nf + _),← Nat.add_assoc, Nat.add_comm (nf - 1 - pos)]
  rfl

theorem call (d : InductDecl) (nf pos j : Nat) (ws indices : List Expr) :
    build .call (domains d (d.ntypes + d.nminors) nf pos ws)
      (arguments d (d.ntypes + d.nminors) nf pos ws.length indices)
      (.bvar (nf - 1 - pos)) (d.recHead nf 0 j) =
        d.ihValue nf (pos,ws,j,indices) := by
  rw [telescope,arity,recursor,applied,liftN_bvar,ite_eq_right (Nat.not_lt_zero _)]
  simp only [InductDecl.ihValue,List.length_map,arguments,List.map_map,Function.comp_def]
  rw [Nat.add_comm (nf - 1 - pos)]
  rfl

theorem interchange (w : Expr) (ws is : List Expr) (a op : Expr) :
    build .hypothesis (w :: ws) is a op ≠ build .call (w :: ws) is a op := by
  nofun

end Mettapedia.Languages.Lean.Spec.RecursiveApplication
