module

public import Mettapedia.Languages.Lean.Spec.Zeta.Composition

/-!
# Expansion under restored parameters

A universe instance commutes with expansion. Simultaneous
substitution commutes when its values are already let-free.
Here the replacements are ordinary families applied to parameters.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Zeta

open Lean4Lean (VLevel)

variable {args : List Expr} {n : Nat} {ρ τ : Values}

theorem expand_levels (e : Expr) (ls : List VLevel)
    (same : ∀ i, ρ i = (τ i).instL ls) :
    expand ρ (e.instL ls) = (expand τ e).instL ls := by
  induction e generalizing ρ τ with
  | bvar => exact same _
  | app _ _ f x => rw [Expr.instL,expand,expand,Expr.instL,f same,x same]
  | lam _ _ a b | forallE _ _ a b =>
    have below : ∀ i, beneath ρ i = (beneath τ i).instL ls := by
      intro i
      cases i with
      | zero => rfl
      | succ i => rw [beneath,beneath,extend,extend,Expr.instL_liftN,same]
    rw [Expr.instL,expand,expand,Expr.instL,a same,b below]
  | letE _ _ _ _ v b =>
    rw [Expr.instL,expand,expand]
    apply b
    intro i
    cases i with
    | zero => exact v same
    | succ i => exact same i
  | proj _ _ _ a => rw [Expr.instL,expand,expand,Expr.instL,a same]
  | const | sort | lit => rfl

theorem normal_levels (e : Expr) (ls : List VLevel) :
    normal (e.instL ls) = (normal e).instL ls :=
  expand_levels e ls (fun _ => rfl)

theorem shift_inputs (e : Expr) (args : List Expr) (n : Nat) :
    (e.liftN 1).substAll args 0 (n+1) = (e.substAll args 0 n).liftN 1 := by
  induction args generalizing n with
  | nil => rw [Expr.substAll_nil,Expr.substAll_nil,Expr.liftN_zero,Expr.liftN_zero]
  | cons a rest ih =>
    rw [Expr.substAll_cons,Expr.substAll_cons,ih,Expr.liftN_inst_lo _ _ _ _ _ (Nat.zero_le _)]

theorem expanded_inputs (e : Expr) (same : ∀ i, ρ i = (τ i).substAll args 0 n) :
    expand ρ e = (expand τ e).substAll args 0 n := by
  induction e generalizing ρ τ n with
  | bvar => exact same _
  | app _ _ f x => rw [expand,expand,Expr.substAll,f same,x same]
  | lam _ _ a b | forallE _ _ a b =>
    have below : ∀ i, beneath ρ i = (beneath τ i).substAll args 0 (n+1) := by
      intro i
      cases i with
      | zero =>
        change Expr.bvar 0 = (Expr.bvar 0).substAll args 0 (n+1)
        rw [Expr.substAll_bvar,ite_eq_left (by omega)]
      | succ i => rw [beneath,beneath,extend,extend,shift_inputs,same]
    rw [expand,expand,Expr.substAll,a same,b below]
  | letE _ _ _ _ v b =>
    rw [expand,expand]
    apply b
    intro i
    cases i with
    | zero => exact v same
    | succ i => exact same i
  | proj _ _ _ a => rw [expand,expand,Expr.substAll,a same]
  | const | sort | lit => rfl

theorem normal_inputs (e : Expr) (clean : ∀ x ∈ args, clear x = true) :
    normal (e.substAll args 0) = (normal e).substAll args 0 := by
  rw [(fill clean e []).1]
  exact expanded_inputs e (fun i => (assign_eq args i).symm)

theorem stored_let :
    let a := Expr.letE (.sort (.succ .zero)) (.sort .zero) (.bvar 0)
    normal ((Expr.bvar 0).substAll [a] 0) ≠ (normal (.bvar 0)).substAll [a] 0 := by
  intro a
  show Expr.sort .zero ≠ .letE _ _ _
  intro bad
  cases bad

end Mettapedia.Languages.Lean.Spec.Zeta
