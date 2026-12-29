module

public import Mettapedia.Languages.Lean.Spec.BlockClaims

/-!
# Representatives for positivity under a constructor telescope

A weak-head reduction may expose more products. Descend under each
new binder with its local domain, keeping the resulting telescope.
The resulting candidate can be used to classify recursive arguments
and to issue conversion obligations for ordinary fields.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

namespace Block

open Expr

/-- Reduce a constructor field's `∀` spine to weak head normal form and strip head type
annotations on each domain binder, mirroring `add_inductive_fn::check_positivity`,
`add_inductive_fn::is_rec_argument`, and `add_inductive_fn::mk_rec_infos` in
`src/kernel/inductive.cpp` (`Lean4Lean/Inductive/Add.lean`: `deepWhnfField`). -/
def deepWhnfField (whnf : List Expr → Expr → Check.Res Expr) :
    Nat → List Expr → Expr → Check.Res (List Expr × Expr)
  | 0, _, _ => .out
  | n + 1, Γ, A =>
    (whnf Γ A).bind fun A' =>
      match A' with
      | .forallE D B =>
        let D' := consumeTypeAnnotations D
        (deepWhnfField whnf n (D' :: Γ) B).map fun (xs, body) => (D' :: xs, body)
      | body => .ok ([], body)

theorem deepWhnfField_le {f g : Nat} {w₁ w₂ : List Expr → Expr → Check.Res Expr}
    (hw : ∀ Γ e, (w₁ Γ e).Le (w₂ Γ e)) (le : f ≤ g) (Γ : List Expr) (A : Expr) :
    (deepWhnfField w₁ f Γ A).Le (deepWhnfField w₂ g Γ A) := by
  induction f generalizing g Γ A with
  | zero => exact Check.Res.out_le _
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      simp only [deepWhnfField]
      exact Check.Res.bind_le (hw Γ A) fun A' => by
        cases A' with
        | forallE D B =>
          exact Check.Res.map_le (ih (Nat.le_of_succ_le_succ le) _ _)
        | _ => exact .refl _

def FieldOracle.fromWhnf (levelsOf : SortOracle) (depth : Nat)
    (whnf : Nat → List Expr → Expr → Check.Res Expr) : FieldOracle where
  levels := levelsOf
  expose U Γ A := (deepWhnfField (whnf U) depth Γ A).map (fun p => forallTel p.1 p.2)

theorem FieldOracle.fromWhnf_le {f g : Nat} {s s' : SortOracle}
    {w w' : Nat → List Expr → Expr → Check.Res Expr}
    (hs : s.Le s') (hw : ∀ U Γ A, (w U Γ A).Le (w' U Γ A)) (le : f ≤ g) :
    (FieldOracle.fromWhnf s f w).Le (FieldOracle.fromWhnf s' g w') :=
  ⟨hs, fun U Γ A => Check.Res.map_le (deepWhnfField_le (hw U) le Γ A)⟩

end Block

end Mettapedia.Languages.Lean.Spec
