module

public import Mettapedia.Languages.Lean.Spec.TelescopeMovement

/-!
# Access to an earlier binder under later dependent binders

An extra segment enters between a telescope and the outer context.
A local term at position i first moves over that segment, then over
the rest of the telescope. The same two movements work beneath the
arguments of a higher-order field. The latter case leaves those
arguments in scope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.TelescopeSegments

open Expr Lean4Lean Revision
open TelescopeMovement (below shift_domains shift_arguments)
open _root_.Lean (DefinitionSafety)

variable {t : Theory} {s : DefinitionSafety} {U i j k n m : Nat}
    {Γ Δ xs ys args : List Expr} {x y T : Expr}

theorem concat (xs ys : List Expr) (n k : Nat) :
    liftTel n k (xs ++ ys) = liftTel n k xs ++ liftTel n (k+xs.length) ys := by
  induction xs generalizing k with
  | nil => rfl
  | cons A xs ih =>
    rw [List.cons_append,liftTel_cons,ih,liftTel_cons,List.cons_append,List.length_cons,
      show k+1+xs.length=k+(xs.length+1) by omega]

theorem merge (xs : List Expr) (n m k i : Nat) (lo : k ≤ i) (hi : i ≤ k+n) :
    liftTel m i (liftTel n k xs) = liftTel (n+m) k xs := by
  induction xs generalizing i k with
  | nil => rfl
  | cons A xs ih =>
    rw [liftTel_cons,liftTel_cons,liftTel_cons,liftN_liftN_merge A n m k i lo hi,ih _ _ (by omega) (by omega)]

theorem entry (base : List Expr) (pos : i < xs.length) :
    LocalTyLookup ((xs.reverse ++ base).map .cdecl) (xs.length-1-i)
      (xs[i].liftN (xs.length-i)) := by
  induction xs generalizing i base with
  | nil => cases pos
  | cons A xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    cases i with
    | zero =>
      have h := (LocalTyLookup.zeroC (Γ := base.map .cdecl) (ty := A)).prepend
        (xs.reverse.map .cdecl)
      rw [← List.map_cons,← List.map_append,List.length_map,List.length_reverse,Nat.zero_add,
        Expr.lift,liftN_liftN_merge _ _ _ _ _ (by omega) (by omega),Nat.add_comm] at h
      simpa using h
    | succ i =>
      have h := ih (A::base) (show i < xs.length by simpa using pos)
      simp only [List.length_cons,List.getElem_cons_succ,Nat.succ_sub_succ_eq_sub]
      rw [show xs.length-0-(i+1)=xs.length-1-i by omega]
      exact h

theorem entry_shift (n k : Nat) (xs : List Expr) (pos : i < xs.length) :
    (liftTel n k xs)[i]'(by simpa using pos) = xs[i].liftN n (k+i) := by
  induction xs generalizing k i with
  | nil => cases pos
  | cons A xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [liftTel_cons,List.getElem_cons_succ]
      rw [ih (k+1) (show i < xs.length by simpa using pos),show k+1+i=k+(i+1) by omega]

theorem local_entry (Γ Δ : List Expr) (pos : i < xs.length) :
    LocalTyLookup (((liftTel Δ.length 0 xs).reverse ++ (Δ ++ Γ)).map .cdecl)
      (xs.length-1-i) ((xs[i].liftN Δ.length i).liftN (xs.length-i)) := by
  have h := entry (xs := liftTel Δ.length 0 xs) (Δ ++ Γ)
    (show i < (liftTel Δ.length 0 xs).length by simpa using pos)
  rw [entry_shift _ _ xs pos,Nat.zero_add,length_liftTel] at h
  exact h

def segment (Γ Δ xs : List Expr) (i : Nat) :=
  (liftTel Δ.length 0 (xs.take i)).reverse ++ (Δ ++ Γ)

def total (Γ Δ xs : List Expr) :=
  (liftTel Δ.length 0 xs).reverse ++ (Δ ++ Γ)

theorem left (Γ Δ : List Expr) (pos : i ≤ xs.length) :
    LiftCtx Δ.length i (((xs.take i).reverse ++ Γ).map .cdecl) ((segment Γ Δ xs i).map .cdecl) := by
  have h := below (TelescopeMovement.insert Γ Δ) (xs.take i)
  rw [Nat.zero_add,List.length_take,Nat.min_eq_left pos] at h
  exact h

theorem right (Γ Δ : List Expr) (pos : i ≤ xs.length) :
    LiftCtx (xs.length-i) 0 ((segment Γ Δ xs i).map .cdecl) ((total Γ Δ xs).map .cdecl) := by
  have h : total Γ Δ xs =
      (liftTel Δ.length i (xs.drop i)).reverse ++ segment Γ Δ xs i := by
    unfold total segment
    conv => lhs; rw [← List.take_append_drop i xs]
    rw [concat,Nat.zero_add,List.length_take,Nat.min_eq_left pos,List.reverse_append,List.append_assoc]
  rw [h,List.map_append]
  exact .zero _ (by simp)

theorem type_at (closed : EnvClosed t.visible t.equations) (Δ : List Expr)
    (pos : i ≤ xs.length) (h : familyJ t s U ((xs.take i).reverse ++ Γ) x y T) :
    let move := fun e : Expr => (e.liftN Δ.length i).liftN (xs.length-i)
    familyJ t s U (total Γ Δ xs) (move x) (move y) (move T) :=
  Derives.weakN closed (Derives.weakN closed h (left Γ Δ pos)) (right Γ Δ pos)

def under (extra nf i : Nat) (ys : List Expr) :=
  liftTel (nf-i) 0 (liftTel extra i ys)

theorem telescope (closed : EnvClosed t.visible t.equations) (Δ : List Expr)
    (pos : i ≤ xs.length) (h : (familyJ t s).TelWF U ((xs.take i).reverse ++ Γ) ys) :
    (familyJ t s).TelWF U (total Γ Δ xs) (under Δ.length xs.length i ys) :=
  shift_domains closed (right Γ Δ pos) (shift_domains closed (left Γ Δ pos) h)

def raised (extra nf i arity : Nat) (args : List Expr) :=
  args.map fun x => (x.liftN extra (arity+i)).liftN (nf-i) arity

theorem arguments (closed : EnvClosed t.visible t.equations) (Δ : List Expr)
    (pos : i ≤ xs.length) (zs : List Expr)
    (h : (familyJ t s).ArgsWF U (ys.reverse ++ ((xs.take i).reverse ++ Γ))
      args (liftTel (i+ys.length) 0 zs)) :
    (familyJ t s).ArgsWF U ((under Δ.length xs.length i ys).reverse ++ total Γ Δ xs)
      (raised Δ.length xs.length i ys.length args)
      (liftTel (ys.length+xs.length+Δ.length) 0 zs) := by
  have h₁ := shift_arguments closed (below (left Γ Δ pos) ys) h
  have h₂ := shift_arguments closed (below (right Γ Δ pos) (liftTel Δ.length i ys)) h₁
  rw [length_liftTel,Nat.zero_add,merge zs _ _ 0 _ (by omega) (by omega),
    merge zs _ _ 0 _ (by omega) (by omega),List.map_map,
    show i+ys.length+Δ.length+(xs.length-i) = ys.length+xs.length+Δ.length by omega,
    Nat.add_comm i ys.length] at h₂
  exact h₂


def subject (nf i arity : Nat) :=
  appN (.bvar (arity + (nf - 1 - i))) (bvarsFrom 0 arity)

/-- A field whose type is a function into a family can be applied
to its own argument variables. The family head comes from the outer
context, so both insertions act on it. Its actual indices may refer
to both the earlier fields and its own arguments. -/
theorem application (closed : EnvClosed t.visible t.equations) (Δ : List Expr)
    (pos : i < xs.length) (ys args : List Expr) (f : Expr) {u : VLevel}
    (h : familyJ t s U ((xs.take i).reverse ++ Γ) xs[i]
      (forallTel ys ((f.liftN (i + ys.length)).appN args)) (.sort u)) :
    let obj := subject xs.length i ys.length
    familyJ t s U ((under Δ.length xs.length i ys).reverse ++ total Γ Δ xs) obj obj
      ((f.liftN (ys.length + xs.length + Δ.length)).appN
        (raised Δ.length xs.length i ys.length args)) := by
  have move := type_at closed Δ (Nat.le_of_lt pos) h
  have value : Derives t U s ((total Γ Δ xs).map .cdecl)
      (.bvar (xs.length-1-i)) (.bvar (xs.length-1-i))
      ((xs[i].liftN Δ.length i).liftN (xs.length-i)) :=
    .bvar (local_entry Γ Δ pos)
  dsimp only at move
  have conv := Derives.defeqDF move value
  rw [TelescopeMovement.lift_products,TelescopeMovement.lift_products,Nat.zero_add,
    length_liftTel,liftN_appN,liftN_appN,liftN_liftN_merge f _ _ 0 _ (by omega) (by omega),
    liftN_liftN_merge f _ _ 0 _ (by omega) (by omega)] at conv
  have applied := Derives.openTel closed conv
  rw [← List.map_append,length_liftTel,length_liftTel,liftN_bvar,ite_eq_right (Nat.not_lt_zero _),
    Nat.add_comm (xs.length-1-i),show i+ys.length+Δ.length+(xs.length-i) =
      ys.length+xs.length+Δ.length by omega,List.map_map,Nat.add_comm i ys.length] at applied
  exact applied

end Mettapedia.Languages.Lean.Spec.TelescopeSegments
