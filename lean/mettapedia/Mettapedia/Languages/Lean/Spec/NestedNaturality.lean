module

public import Mettapedia.Languages.Lean.Spec.NestedRestoration

/-!
# Restoration under binders and universe substitution

The argument prefix of a copied family can change length. Traversal
therefore acts on complete application spines. Insertion of new local
binders and instantiation of universe levels commute with this action.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean

open Expr

variable (p : Expansion)

namespace Expansion

theorem replace_lift (k m c : Nat) (hc : c ≤ k) (n : Name) (us : List VLevel) (xs : List Expr) :
    (p.replace k n us xs).liftN m c =
      p.replace (k+m) n us (xs.map (·.liftN m c)) := by
  unfold replace
  cases h : p.image n with
  | none => rw [liftN_appN]; rfl
  | some im =>
    obtain ⟨to,_ | C⟩ := im
    · rw [liftN_appN]; rfl
    simp only [List.length_map]
    split
    · rw [liftN_appN]; rfl
    · simp only [liftN_appN,liftN,List.map_append,List.map_map,Function.comp_def,List.map_drop]
      congr 2
      apply List.map_congr_left
      intro a _
      exact liftN_liftN_merge _ k m 0 c (Nat.zero_le _) (by simpa)

theorem replace_levels (k : Nat) (n : Name) (us ls : List VLevel) (xs : List Expr) :
    (p.replace k n us xs).instL ls =
      p.replace k n (us.map (VLevel.inst ls)) (xs.map (·.instL ls)) := by
  unfold replace
  cases h : p.image n with
  | none => rw [instL_appN]; rfl
  | some im =>
    obtain ⟨to,_ | C⟩ := im
    · rw [instL_appN]; rfl
    simp only [List.length_map]
    split
    · rw [instL_appN]; rfl
    · simp only [instL_appN,instL,List.map_append,List.map_map,Function.comp_def,List.map_drop,
        instL_liftN,instL_instL,VLevel.inst_inst]

theorem spine_lift (e : Expr) (k m c : Nat) (hc : c ≤ k) (xs : List Expr) :
    (p.spine k e xs).liftN m c =
      p.spine (k+m) (e.liftN m c) (xs.map (·.liftN m c)) := by
  induction e generalizing k c xs with
  | const => exact p.replace_lift k m c hc _ _ _
  | app f a ihf iha => simp only [spine,liftN,ihf k c hc,List.map_cons,iha k c hc,List.map_nil]
  | lam A b iha ihb | forallE A b iha ihb =>
    simp only [spine,liftN_appN,liftN,iha k c hc,ihb (k+1) (c+1) (Nat.succ_le_succ hc),
      List.map_nil,Nat.add_right_comm k 1 m]
  | letE A v b iha ihv ihb =>
    simp only [spine,liftN_appN,liftN,iha k c hc,ihv k c hc,
      ihb (k+1) (c+1) (Nat.succ_le_succ hc),List.map_nil,Nat.add_right_comm k 1 m]
  | proj n i a ih => simp only [spine,liftN_appN,liftN,ih k c hc,List.map_nil]
  | bvar | lit | sort => simp only [spine,liftN_appN,liftN]

theorem spine_levels (e : Expr) (k : Nat) (ls : List VLevel) (xs : List Expr) :
    (p.spine k e xs).instL ls =
      p.spine k (e.instL ls) (xs.map (·.instL ls)) := by
  induction e generalizing k xs with
  | const => exact p.replace_levels k _ _ ls _
  | app f a ihf iha => simp only [spine,instL,ihf,List.map_cons,iha,List.map_nil]
  | lam A b iha ihb | forallE A b iha ihb =>
    simp only [spine,instL_appN,instL,iha,ihb,List.map_nil]
  | letE A v b iha ihv ihb =>
    simp only [spine,instL_appN,instL,iha,ihv,ihb,List.map_nil]
  | proj n i a ih => simp only [spine,instL_appN,instL,ih,List.map_nil]
  | bvar | lit | sort => simp only [spine,instL_appN,instL]

end Expansion

theorem restore_lift (k m c : Nat) (hc : c ≤ k) (e : Expr) :
    restoreExpr p (k+m) (e.liftN m c) = (restoreExpr p k e).liftN m c :=
  (p.spine_lift e k m c hc []).symm

theorem restore_levels (k : Nat) (ls : List VLevel) (e : Expr) :
    restoreExpr p k (e.instL ls) = (restoreExpr p k e).instL ls :=
  (p.spine_levels e k ls []).symm

theorem restore_spine (k : Nat) (f : Expr) (xs ys : List Expr) :
    p.spine k (f.appN xs) ys =
      p.spine k f (xs.map (restoreExpr p k) ++ ys) := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih => rw [appN_cons,ih]; rfl

theorem restore_const (k : Nat) (n : Name) (us : List VLevel) (xs : List Expr) :
    restoreExpr p k (appN (.const n us) xs) =
      p.replace k n us (xs.map (restoreExpr p k)) := by
  rw [restoreExpr,restore_spine,List.append_nil]; rfl

theorem restore_bvar (k i : Nat) (xs : List Expr) :
    restoreExpr p k (appN (.bvar i) xs) = appN (.bvar i) (xs.map (restoreExpr p k)) := by
  rw [restoreExpr,restore_spine,List.append_nil]; rfl

@[simp] theorem restore_bvars (k i n : Nat) :
    (bvarsFrom i n).map (restoreExpr p k) = bvarsFrom i n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bvarsFrom_succ,List.map_cons,ih]; rfl

@[simp] theorem length_restoreTel (k : Nat) (xs : List Expr) :
    (restoreTel p k xs).length = xs.length := by
  induction xs generalizing k <;> simp [restoreTel, *]

theorem restoreTel_append (k : Nat) (xs ys : List Expr) :
    restoreTel p k (xs ++ ys) = restoreTel p k xs ++ restoreTel p (k+xs.length) ys := by
  induction xs generalizing k with
  | nil => rfl
  | cons t ts ih => simp [restoreTel,ih,Nat.add_assoc,Nat.add_comm 1]

theorem restoreTel_lift (k m c : Nat) (hc : c ≤ k) (xs : List Expr) :
    restoreTel p (k+m) (liftTel m c xs) = liftTel m c (restoreTel p k xs) := by
  induction xs generalizing c k with
  | nil => rfl
  | cons e xs ih =>
    rw [liftTel_cons,restoreTel,restore_lift _ _ _ _ hc,restoreTel,liftTel_cons,
      Nat.add_right_comm k m 1,ih _ _ (Nat.succ_le_succ hc)]

theorem restoreTel_levels (k : Nat) (ls : List VLevel) (xs : List Expr) :
    restoreTel p k (xs.map (·.instL ls)) = (restoreTel p k xs).map (·.instL ls) := by
  induction xs generalizing k with
  | nil => rfl
  | cons e xs ih => simp only [List.map_cons,restoreTel,restore_levels,ih]

theorem restore_indep (k n : Nat) (xs : List Expr) :
    restoreTel p (k+n) (indepTel n xs) = indepTel n (xs.map (restoreExpr p k)) := by
  induction xs generalizing n with
  | nil => rfl
  | cons e xs ih =>
    rw [indepTel_cons,restoreTel,restore_lift _ _ _ _ (Nat.zero_le k),List.map_cons,
      indepTel_cons,Nat.add_assoc,ih]

theorem restore_forall (k : Nat) (A b : Expr) :
    restoreExpr p k (.forallE A b) =
      .forallE (restoreExpr p k A) (restoreExpr p (k+1) b) := rfl

theorem restore_forallTel (k : Nat) (xs : List Expr) (b : Expr) :
    restoreExpr p k (forallTel xs b) =
      forallTel (restoreTel p k xs) (restoreExpr p (k+xs.length) b) := by
  induction xs generalizing k with
  | nil => rfl
  | cons a xs ih => simp [restore_forall,restoreTel,ih,Nat.add_assoc,Nat.add_comm 1]

theorem restore_lamTel (k : Nat) (xs : List Expr) (b : Expr) :
    restoreExpr p k (lamTel xs b) =
      lamTel (restoreTel p k xs) (restoreExpr p (k+xs.length) b) := by
  induction xs generalizing k with
  | nil => rfl
  | cons a xs ih =>
    change Expr.lam (restoreExpr p k a) (restoreExpr p (k+1) (lamTel xs b)) = _
    rw [ih]
    simp [restoreTel,Nat.add_assoc,Nat.add_comm 1]

#print axioms restore_lift
#print axioms restore_levels
#print axioms restore_forallTel

end Mettapedia.Languages.Lean.Spec.Nested
