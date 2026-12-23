module

public import Mettapedia.Languages.Lean.Spec.Versions.CheckedHead
public import Mettapedia.Languages.Lean.Spec.Versions.DemandReadback

/-!
# Type an application spine while delaying the product codomains

When the head type is a product, read just its domain against the
arguments already received. Keep the codomain and the new array of
arguments for the next step. At a different head, read the pending
substitution and ask the existing product exposure procedure. This
last case includes a product obtained by substituting for a variable.

The comparison with sequential checking is exact on all three
outcomes and for every premise search. Grouping can stop at an
arbitrary prefix, for example to accommodate bounded evidence nodes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.HeadMachine.Products

open Expr Check Demand
open _root_.Lean (DefinitionSafety)

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}
    {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl}
    {f g T R : Expr} {rec : Task → Res Expr}

def walk (rec : Task → Res Expr) (Γ : List LocalDecl) :
    Expr → Array Expr → List Expr → Res Expr
  | T,σ,[] => .ok (instantiate T σ)
  | .forallE A B,σ,a :: more =>
    (typedAt rec Γ a (instantiate A σ)).bind fun _ => walk rec Γ B (σ.push a) more
  | T,σ,a :: more =>
    (argJ rec Γ (instantiate T σ) a a).bind fun R => walk rec Γ R #[] more

theorem single (A B a : Expr) (σ : Array Expr) :
    argJ rec Γ (instantiate (.forallE A B) σ) a a =
    (typedAt rec Γ a (instantiate A σ)).map fun _ => instantiate B (σ.push a) := by
  simp only [instantiate_eq,Array.toList_push,List.reverse_append,List.reverse_singleton,
    List.singleton_append,substAll_cons,substAll]
  unfold argJ typedAt
  rw [toPi,Res.bind]
  cases rec (.synth Γ a a) <;> rfl

theorem walk_eq (rec : Task → Res Expr) (Γ : List LocalDecl) (f g T : Expr)
    (σ : Array Expr) (args : List Expr) :
    walk rec Γ T σ args = spineCong rec Γ f g (instantiate T σ) args := by
  induction args generalizing f g T σ with
  | nil => rfl
  | cons a more ih =>
    rw [spineCong]
    cases T with
    | forallE A B =>
      rw [walk,single]
      cases typedAt rec Γ a (instantiate A σ) with
      | ok => exact ih _ _ _ _
      | _ => rfl
    | _ =>
      rw [walk]
      case x_3 => simp
      congr 1
      funext B
      simpa only [instantiate_eq,Array.toList_empty,List.reverse_nil,substAll_nil,liftN_zero] using
        ih (.app f a) (.app g a) B #[]

theorem walk_empty (rec : Task → Res Expr) (Γ : List LocalDecl) (f g T : Expr)
    (args : List Expr) : walk rec Γ T #[] args = spineCong rec Γ f g T args := by
  simpa only [instantiate_eq,Array.toList_empty,List.reverse_nil,substAll_nil,liftN_zero] using
    walk_eq rec Γ f g T #[] args

theorem walk_sound (sound : ResSound ext pg E eqs U safety rec)
    (typed : TypedDefEq ext pg E eqs U safety Γ f g T)
    {args : List Expr} (yes : walk rec Γ T #[] args = .ok R) :
    TypedDefEq ext pg E eqs U safety Γ (f.appN args) (g.appN args) R :=
  spineCong_sound sound typed ((walk_empty rec Γ f g T args) ▸ yes)

private theorem spine_append (rec : Task → Res Expr) (Γ : List LocalDecl)
    (f g T : Expr) (as bs : List Expr) :
    spineCong rec Γ f g T (as ++ bs) =
    (spineCong rec Γ f g T as).bind (fun R => spineCong rec Γ (f.appN as) (g.appN as) R bs) := by
  induction as generalizing f g T with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append,spineCong]
    cases argJ rec Γ T a a with
    | ok R => exact ih _ _ R
    | _ => rfl

/-- Flush pending arguments at any boundary, preserving every
successful or failed call, with the same premise search. -/
theorem append (rec : Task → Res Expr) (Γ : List LocalDecl)
    (T : Expr) (σ : Array Expr) (as bs : List Expr) :
    walk rec Γ T σ (as ++ bs) =
    (walk rec Γ T σ as).bind (fun R => walk rec Γ R #[] bs) := by
  rw [walk_eq rec Γ T T,spine_append,walk_eq rec Γ T T]
  congr 1
  funext R
  exact (walk_empty rec Γ _ _ R bs).symm

def batches (rec : Task → Res Expr) (Γ : List LocalDecl) : Expr → List (List Expr) → Res Expr
  | T,[] => .ok T
  | T,as :: rest => (walk rec Γ T #[] as).bind fun R => batches rec Γ R rest

theorem batches_eq (rec : Task → Res Expr) (Γ : List LocalDecl) (f g T : Expr)
    (groups : List (List Expr)) :
    batches rec Γ T groups = spineCong rec Γ f g T groups.flatten := by
  induction groups generalizing f g T with
  | nil => rfl
  | cons as more ih =>
    rw [batches,List.flatten_cons,spine_append,walk_empty rec Γ f g]
    congr 1
    funext R
    exact ih _ _ _

theorem batches_sound (sound : ResSound ext pg E eqs U safety rec)
    (typed : TypedDefEq ext pg E eqs U safety Γ f g T)
    {groups : List (List Expr)} (yes : batches rec Γ T groups = .ok R) :
    TypedDefEq ext pg E eqs U safety Γ (f.appN groups.flatten) (g.appN groups.flatten) R :=
  spineCong_sound sound typed ((batches_eq rec Γ f g T groups) ▸ yes)

end Mettapedia.Languages.Lean.Spec.HeadMachine.Products
