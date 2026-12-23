module

public import Mettapedia.Languages.Lean.Spec.ProductSubstitution

/-!
# Dependent spines across a simultaneous substitution

Crossing a binder increments the cutoff. Consuming an argument
first specializes the remaining telescope at that argument.
Commutation of these two operations is necessary to restore
the indexed argument judgment.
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

def domains (values : List Expr) (k : Nat) : List Expr → List Expr
  | [] => []
  | A :: types => A.substAll values 0 k :: domains values (k+1) types

theorem under_telescope (values terms before : List Expr) :
    under values (terms.reverse ++ before) =
      (domains values before.length terms).reverse ++ under values before := by
  induction terms generalizing before with
  | nil => rfl
  | cons a rest ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,ih,
      domains,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,under]

theorem commute (B arg : Expr) (values : List Expr) (i k : Nat) :
    (B.inst arg k).substAll values 0 (i+k) =
      (B.substAll values 0 (i+k+1)).inst (arg.substAll values 0 i) k := by
  induction values generalizing i with
  | nil => simp only [substAll_nil,liftN_zero]
  | cons x rest ih =>
    rw [substAll_cons,substAll_cons,substAll_cons]
    have prior := ih (i+1)
    rw [show i+1+k = i+k+1 by omega] at prior
    rw [prior,inst_inst_hi]

theorem consume (types values : List Expr) (arg : Expr) (i k : Nat) :
    domains values (i+k) (instTel arg k types) =
    instTel (arg.substAll values 0 i) k (domains values (i+k+1) types) := by
  induction types generalizing k with
  | nil => rfl
  | cons _ _ ih =>
    rw [instTel_cons,domains,commute,domains,instTel_cons]
    rw [show i+k+1 = i+(k+1) by omega,ih]

abbrev Local (E : Env) (eqs : Equation → Prop) := typedJ true .strictNeverZero E eqs .safe

theorem Filling.telescope (assigned : Filling E eqs U base localTypes values)
    (closed : EnvClosed E eqs)
    (formed : (Local E eqs).TelWF U (before ++ localTypes ++ base) terms) :
    (Local E eqs).TelWF U (under values before ++ base) (domains values before.length terms) := by
  induction terms generalizing before with
  | nil => trivial
  | cons A rest ih =>
    obtain ⟨⟨l,domain⟩,tail⟩ := formed
    have issued := assigned.substitute (before := before) closed domain
    exact ⟨⟨l,issued⟩,ih (before := A::before) tail⟩

theorem Filling.arguments (assigned : Filling E eqs U base localTypes values)
    (closed : EnvClosed E eqs)
    (formed : (Local E eqs).ArgsWF U (before ++ localTypes ++ base) args terms) :
    (Local E eqs).ArgsWF U (under values before ++ base)
      (args.map (fun x => x.substAll values 0 before.length))
      (domains values before.length terms) := by
  induction args generalizing terms with
  | nil => cases terms with
    | nil => trivial
    | cons => cases formed
  | cons a rest ih =>
    cases terms with
    | nil => cases formed
    | cons A terms =>
      have typed := assigned.substitute (before := before) closed formed.1
      have tail := ih formed.2
      have same := consume terms values a before.length 0
      rw [Nat.add_zero] at same
      rw [same] at tail
      exact ⟨typed,tail⟩

theorem Filling.telescopeEquality (assigned : Filling E eqs U base localTypes values)
    (closed : EnvClosed E eqs)
    (formed : (Local E eqs).TelDefEq U (before ++ localTypes ++ base) terms args) :
    (Local E eqs).TelDefEq U (under values before ++ base)
      (domains values before.length terms) (domains values before.length args) := by
  induction terms generalizing args before with
  | nil => cases args with
    | nil => trivial
    | cons => cases formed
  | cons _ _ ih =>
    cases args with
    | nil => cases formed
    | cons a rest =>
      obtain ⟨⟨l,typed⟩,tail⟩ := formed
      exact ⟨⟨l,assigned.substitute (before := before) closed typed⟩,ih (before := a::before) tail⟩

end Mettapedia.Languages.Lean.Spec.ProductFormation
