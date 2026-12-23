module

public import Mettapedia.Languages.Lean.Spec.ProductFormation
public import Mettapedia.Languages.Lean.Spec.TelescopeBeta

/-!
# Replacing a consecutive family of local hypotheses

The most recent declaration is at the head of the list. A replacement
is typed in the ambient context after all older selected hypotheses
have been replaced in its domain. The substitution may occur below
any additional dependent locals.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ProductFormation

open Lean4Lean (VLevel)
open _root_.Lean (Name)

variable {E F : Env} {eqs more : Equation → Prop} {U V i : Nat} {Γ Δ : List LocalDecl}
    {d : LocalDecl} {u : VLevel} {e x y A B C D : Expr} {ls : List VLevel}

variable {base localTypes values before : List Expr} {arg : Expr}

def under (values : List Expr) : List Expr → List Expr
  | [] => []
  | A :: rest => A.substAll values 0 rest.length :: under values rest

theorem under_empty (types : List Expr) : under [] types = types := by
  induction types with
  | nil => rfl
  | cons _ _ ih => simp only [under,Expr.substAll_nil,Expr.liftN_zero,ih]

@[simp] theorem under_length (values types : List Expr) :
    (under values types).length = types.length := by
  induction types <;> simp [under, *]

inductive Filling (E : Env) (eqs : Equation → Prop) (U : Nat) (base : List Expr) :
    List Expr → List Expr → Prop
  | empty : Filling E eqs U base [] []
  | next {domain v : Expr} {types values : List Expr} :
    Filling E eqs U base types values →
    Judges E eqs U (base.map .cdecl) v v (domain.substAll values 0) →
    Filling E eqs U base (domain :: types) (v :: values)

theorem Filling.size (assigned : Filling E eqs U base localTypes values) :
    localTypes.length = values.length := by
  induction assigned <;> simp [*]

theorem single (before base values : List Expr) (D arg : Expr) :
    InstCtx (base.map .cdecl) (.cdecl (D.substAll values 0)) arg before.length
      ((under values (before ++ [D]) ++ base).map .cdecl)
      ((under (arg::values) before ++ base).map .cdecl) := by
  induction before with
  | nil => exact .zero
  | cons A rest ih =>
    simp only [List.cons_append,under,List.length_append,List.length_cons,List.length_nil,
      List.map_cons]
    rw [Expr.substAll_cons]
    exact .succ (d := .cdecl (A.substAll values 0 (rest.length+1))) ih

theorem Filling.substitute (assigned : Filling E eqs U base localTypes values)
    (closed : EnvClosed E eqs)
    (judgment : Judges E eqs U ((before ++ localTypes ++ base).map .cdecl) x y C) :
    Judges E eqs U ((under values before ++ base).map .cdecl)
      (x.substAll values 0 before.length) (y.substAll values 0 before.length)
      (C.substAll values 0 before.length) := by
  induction assigned generalizing before with
  | empty =>
    simpa only [under_empty,List.append_nil,Expr.substAll_nil,Expr.liftN_zero] using judgment
  | @next domain v types values _ typed ih =>
    have earlier := ih (before := before ++ [domain])
      (by simpa only [List.append_assoc,List.singleton_append] using judgment)
    have result := TypedDefEq.instN closed (d₀ := .cdecl (domain.substAll values 0))
      typed earlier (single before base values domain v)
    simpa only [Expr.substAll_cons,List.length_append,List.length_cons,List.length_nil] using result

theorem singleton_type (A : Expr) (typed : Judges E eqs U (base.map .cdecl) arg arg A) :
    Filling E eqs U base [A] [arg] :=
  .next .empty (by simpa only [Expr.substAll_nil,Expr.liftN_zero] using typed)

end Mettapedia.Languages.Lean.Spec.ProductFormation
