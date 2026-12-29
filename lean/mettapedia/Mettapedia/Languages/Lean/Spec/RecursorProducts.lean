module

public import Mettapedia.Languages.Lean.Spec.InductDecl

/-!
# Products in the construction of a recursor

A single traversal of a dependent list of indices builds the telescope
for a motive or for the major argument of a recursor. Each step applies
the family and the eventual answer to the newest index. A terminal step
either returns the target sort or applies the motive to the major.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.RecursorProducts

open Lean4Lean Expr

inductive Target
  | universeOf (u : VLevel)
  | result

def fresh (s : Expr) := Expr.app (s.liftN 1) (.bvar 0)

def Target.body (q : Expr) : Target → Expr
  | .universeOf u => .sort u
  | .result => fresh q

def build (target : Target) : List Expr → Expr → Expr → Expr
  | [], s, q => .forallE s (target.body q)
  | a :: xs, s, q => .forallE a (build target xs (fresh s) (fresh q))

def applied (n : Nat) (s : Expr) := appN (s.liftN n) (bvarsFrom 0 n)

theorem one_more (s : Expr) (n : Nat) : applied n (fresh s) = applied (n+1) s := by
  unfold applied fresh
  rw [liftN, liftN_liftN_merge _ _ _ _ _ (by decide) (by decide), Nat.add_comm 1 n,
    liftN_bvar,ite_eq_right (Nat.not_lt_zero _),bvarsFrom_succ,appN_cons]

theorem products (target : Target) (xs : List Expr) (s q : Expr) :
    build target xs s q =
      forallTel xs (.forallE (applied xs.length s) (target.body (applied xs.length q))) := by
  induction xs generalizing s q with
  | nil => simp [build,applied,liftN_zero]
  | cons a xs ih => rw [build,ih,one_more,one_more,List.length_cons,forallTel]

theorem shifted (k n : Nat) :
    (bvarsFrom 0 n).map (fun a => a.liftN k) = bvarsFrom k n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bvarsFrom_succ,bvarsFrom_succ,List.map_cons,liftN_bvar,
      ite_eq_right (Nat.not_lt_zero _),Nat.zero_add,Nat.add_comm n k,ih]

theorem final_application (i n : Nat) :
    fresh (applied n (.bvar i)) =
      .app (appN (.bvar (1 + n + i)) (bvarsFrom 1 n)) (.bvar 0) := by
  unfold fresh applied
  rw [liftN_appN, shifted, liftN_bvar, liftN_bvar,
    ite_eq_right (Nat.not_lt_zero _),ite_eq_right (Nat.not_lt_zero _)]
  rw [show i + n + 1 = 1 + n + i by omega]

/-- At the parameters, before any motive or method is introduced. -/
def base (d : InductDecl) (j : Nat) := d.toRec (d.typeApp j 0 [])

theorem under_indices (d : InductDecl) (j k n : Nat) :
    applied n ((base d j).liftN k) = d.toRec (d.typeApp j (k + n) (bvarsFrom 0 n)) := by
  unfold applied base InductDecl.toRec
  rw [liftN_liftN_merge _ k n 0 0 (by decide) (Nat.zero_le _),← instL_liftN]
  unfold InductDecl.typeApp
  cases d.containerOf j with
  | none =>
    simp only [List.append_nil,liftN_appN,shifted,appN_append,instL_appN,map_instL_bvarsFrom]
    rfl
  | some container =>
    simp only [List.append_nil,liftN_appN,List.map_map,Function.comp_def,liftN_zero,
      appN_append,instL_appN,map_instL_bvarsFrom]
    rfl

def indices (d : InductDecl) (j : Nat) := (d.indicesOf j).map d.toRec

def destination (d : InductDecl) : VLevel := if d.largeElim then .param 0 else .zero

theorem motive (d : InductDecl) (j : Nat) :
    build (.universeOf (destination d)) (indices d j) (base d j) (base d j) = d.motiveType j := by
  have reached := under_indices d j 0 (indices d j).length
  rw [liftN_zero,Nat.zero_add] at reached
  rw [products,reached,Target.body]
  unfold destination InductDecl.motiveType InductDecl.elimSort
  split <;> rfl

def movedIndices (d : InductDecl) (j : Nat) :=
  liftTel (d.ntypes + d.nminors) 0 (indices d j)

def major (d : InductDecl) (j : Nat) :=
  build .result (movedIndices d j) ((base d j).liftN (d.ntypes + d.nminors))
    (.bvar (d.nminors + (d.ntypes - 1 - j)))

theorem recursor (d : InductDecl) (j : Nat) :
    forallTel (d.params.map d.toRec) (forallTel d.motives (forallTel d.minors (major d j))) =
      d.recType j := by
  rw [major,products,under_indices,Target.body,final_application]
  let n := (indices d j).length
  have size : (movedIndices d j).length = n := length_liftTel ..
  rw [size, show d.ntypes + d.nminors + n = n + d.nminors + d.ntypes by omega,
    ← Nat.add_assoc (1+n) d.nminors]
  rfl


/-- Supply actual indices, including terms mentioning the bound
arguments of a recursive field. A container already carries its
parameters, whereas a newly defined type uses local parameters. -/
theorem at_indices (d : InductDecl) (j k : Nat) (is : List Expr) :
    d.toRec (d.typeApp j k is) = appN ((base d j).liftN k) (is.map d.toRec) := by
  unfold base InductDecl.toRec
  rw [← instL_liftN]
  unfold InductDecl.typeApp
  cases d.containerOf j with
  | none =>
    simp only [List.append_nil,liftN_appN,shifted,appN_append,instL_appN]
    rfl
  | some container =>
    simp only [List.append_nil,liftN_appN,List.map_map,Function.comp_def,liftN_zero,
      appN_append,instL_appN]
    rfl

theorem at_fields (d : InductDecl) (j k : Nat) (xs is : List Expr) :
    d.toRec (forallTel xs (d.typeApp j (k + xs.length) is)) =
      forallTel (xs.map d.toRec)
        (appN ((base d j).liftN (k + xs.length)) (is.map d.toRec)) := by
  rw [← at_indices]
  exact instL_forallTel _ _ _

end Mettapedia.Languages.Lean.Spec.RecursorProducts
