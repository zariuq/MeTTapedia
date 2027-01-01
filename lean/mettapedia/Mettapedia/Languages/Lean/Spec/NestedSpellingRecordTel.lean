module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingRecord

/-!
# Telescope operations with source annotations

The same parameter positions are used when restoring a family,
abstracting the motive and forming the recursive call. In particular
the substitution into a telescope increases its cutoff at each binder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling.Term

def bvarsFrom (k : Nat) : Nat → List Term
  | 0 => []
  | n + 1 => .bvar (k+n) :: bvarsFrom k n

theorem erase_vars (k n : Nat) : (bvarsFrom k n).map erase = Expr.bvarsFrom k n := by
  induction n <;> simp [bvarsFrom,Expr.bvarsFrom,erase, *]

theorem compare_vars (v : Revision) (k n : Nat) :
    (bvarsFrom k n).map (compareAs v) = bvarsFrom k n := by
  induction n <;> simp [bvarsFrom,compareAs, *]

def forallTel : List Term → Term → Term
  | [],body => body
  | A :: rest,body => .forallE none A (forallTel rest body)

theorem erase_forallTel (xs : List Term) (b : Term) :
    (forallTel xs b).erase = Expr.forallTel (xs.map erase) b.erase := by
  induction xs <;> simp [forallTel,erase, *]

theorem compare_forallTel (v : Revision) (xs : List Term) (b : Term) :
    (forallTel xs b).compareAs v = forallTel (xs.map (compareAs v)) (b.compareAs v) := by
  induction xs <;> simp [forallTel,compareAs, *]
  cases v <;> rfl

theorem forallTel_inj {xs ys : List Term} {a b : Term} (len : xs.length = ys.length) :
    forallTel xs a = forallTel ys b ↔ xs = ys ∧ a = b := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [forallTel]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have rest := ih (Nat.succ.inj len)
      simp only [forallTel,Term.forallE.injEq,true_and,rest,List.cons.injEq,and_assoc]

def lamTel : List Term → Term → Term
  | [],body => body
  | A :: rest,body => .lam none A (lamTel rest body)

theorem erase_lamTel (xs : List Term) (b : Term) :
    (lamTel xs b).erase = Expr.lamTel (xs.map erase) b.erase := by
  induction xs <;> simp [lamTel,erase, *]

theorem compare_lamTel (v : Revision) (xs : List Term) (b : Term) :
    (lamTel xs b).compareAs v = lamTel (xs.map (compareAs v)) (b.compareAs v) := by
  induction xs <;> simp [lamTel,compareAs, *]
  cases v <;> rfl

theorem lamTel_inj {xs ys : List Term} {a b : Term} (len : xs.length = ys.length) :
    lamTel xs a = lamTel ys b ↔ xs = ys ∧ a = b := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [lamTel]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have rest := ih (Nat.succ.inj len)
      simp only [lamTel,Term.lam.injEq,true_and,rest,List.cons.injEq,and_assoc]

def liftTel (n : Nat) : Nat → List Term → List Term
  | _,[] => []
  | k,A :: rest => A.liftN n k :: liftTel n (k+1) rest

def indepTel : Nat → List Term → List Term
  | _,[] => []
  | k,A :: rest => A.liftN k :: indepTel (k+1) rest

def instTel (a : Term) : Nat → List Term → List Term
  | _,[] => []
  | k,A :: rest => A.inst a k :: instTel a (k+1) rest

def substTel (ds : List Term) : List Term → List Term
  | [] => ds
  | a :: xs => substTel (instTel a xs.length ds) xs

theorem erase_liftTel (n : Nat) (k : Nat) (xs : List Term) :
    (liftTel n k xs).map erase = Expr.liftTel n k (xs.map erase) := by
  induction xs generalizing k <;> simp [liftTel,erase_lift, *]

theorem compare_liftTel (v : Revision) (n : Nat) (k : Nat) (xs : List Term) :
    (liftTel n k xs).map (compareAs v) =
      liftTel n k (xs.map (compareAs v)) := by
  induction xs generalizing k <;> simp [liftTel,compare_lift, *]

theorem erase_indepTel (k : Nat) (xs : List Term) :
    (indepTel k xs).map erase = Expr.indepTel k (xs.map erase) := by
  induction xs generalizing k <;> simp [indepTel,erase_lift, *]

theorem compare_indepTel (v : Revision) (k : Nat) (xs : List Term) :
    (indepTel k xs).map (compareAs v) =
      indepTel k (xs.map (compareAs v)) := by
  induction xs generalizing k <;> simp [indepTel,compare_lift, *]

theorem erase_instTel (arg : Term) (k : Nat) (xs : List Term) :
    (instTel arg k xs).map erase = Expr.instTel arg.erase k (xs.map erase) := by
  induction xs generalizing k <;> simp [instTel,erase_inst, *]

theorem compare_instTel (v : Revision) (arg : Term) (k : Nat) (xs : List Term) :
    (instTel arg k xs).map (compareAs v) =
      instTel (arg.compareAs v) k (xs.map (compareAs v)) := by
  induction xs generalizing k <;> simp [instTel,compare_inst, *]

theorem erase_substTel (ds xs : List Term) :
    (substTel ds xs).map erase = Expr.substTel (ds.map erase) (xs.map erase) := by
  induction xs generalizing ds with
  | nil => rfl
  | cons a xs ih => rw [substTel,ih,erase_instTel,List.map_cons,Expr.substTel,List.length_map]

theorem compare_substTel (v : Revision) (ds xs : List Term) :
    (substTel ds xs).map (compareAs v) =
      substTel (ds.map (compareAs v)) (xs.map (compareAs v)) := by
  induction xs generalizing ds with
  | nil => rfl
  | cons a xs ih => rw [substTel,ih,compare_instTel,List.map_cons,substTel,List.length_map]

end Mettapedia.Languages.Lean.Spec.Nested.Spelling.Term
