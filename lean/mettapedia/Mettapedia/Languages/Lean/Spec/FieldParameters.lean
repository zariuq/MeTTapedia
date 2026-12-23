module

public import Mettapedia.Languages.Lean.Spec.ApplicationSpine

/-!
# Projecting through local definitions

A structure type can repeat large parameters. In a context containing
`z : S A B`, introduce `a := A` and `b := B` and check a field of `z` at
`S a b` by conversion. Zeta removes the definitions in reverse order.
Beta supplies the actual scrutinee. Its two instances can differ, and
so can the corresponding instances of the field type.

Each definition is typed over its predecessors. The variable naming
the scrutinee lies outside the whole telescope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

/-- The extension from `Γ` to `Δ` consists entirely of checked local
definitions. The values, like the binders, occur nearest first. -/
inductive LocalDefinitions (ext : Bool) (pg : ProjGuardPolicy) (E : Env)
    (eqs : Equation → Prop) (U : Nat) (safety : Lean.DefinitionSafety) (Γ : List LocalDecl) :
    List LocalDecl → List Expr → Prop where
  | nil : LocalDefinitions ext pg E eqs U safety Γ Γ []
  | extend {Δ vs D a} :
      LocalDefinitions ext pg E eqs U safety Γ Δ vs →
      TypedDefEq ext pg E eqs U safety Δ a a D →
      LocalDefinitions ext pg E eqs U safety Γ (.ldecl D a :: Δ) (a :: vs)

namespace LocalDefinitions

variable {ext : Bool} {pg : ProjGuardPolicy} {E : Env} {U : Nat} {safety : Lean.DefinitionSafety} {eqs : Equation → Prop} {Γ Δ Ξ : List LocalDecl}
variable {vs ws : List Expr} {A B x y : Expr} {n : Lean.Name} {i : Nat}

theorem append (first : LocalDefinitions ext pg E eqs U safety Γ Δ vs) (later : LocalDefinitions ext pg E eqs U safety Δ Ξ ws) :
    LocalDefinitions ext pg E eqs U safety Γ Ξ (ws ++ vs) := by
  induction later with
  | nil => exact first
  | extend _ value ih => exact .extend ih value

/-- A value can mention any older definition, so its occurrences must
be exposed before eliminating the older binder. -/
def instantiate (vs : List Expr) (e : Expr) : Expr :=
  vs.foldl (fun b a => b.inst a) e

theorem discharge (bindings : LocalDefinitions ext pg E eqs U safety Γ Δ vs) (enabled : ext = true)
    (body : TypedDefEq ext pg E eqs U safety Δ x x B) :
    TypedDefEq ext pg E eqs U safety Γ
      (instantiate vs x) (instantiate vs x) (instantiate vs B) := by
  induction bindings generalizing x B with
  | nil => exact body
  | extend _ value ih =>
    have step := TypedDefEq.zeta enabled value body
    exact ih (.trans (.symm step) step)

theorem projection (vs : List Expr) (n : Lean.Name) (i : Nat) :
    instantiate vs (.proj n i (.bvar vs.length)) = .proj n i (.bvar 0) := by
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    change instantiate vs (.proj n i ((Expr.bvar (vs.length + 1)).inst a)) = _
    rw [Expr.inst_bvar_succ]
    exact ih

private theorem project_at (n : Lean.Name) (i : Nat) (x : Expr) :
    (Expr.proj n i (.bvar 0)).inst x = .proj n i x := by
  change Expr.proj n i ((Expr.bvar 0).inst x) = _
  rw [Expr.inst_bvar_self, Expr.liftN_zero]

/-- Typing a single field needs no separate conversion of the result. -/
theorem field (bindings : LocalDefinitions ext pg E eqs U safety (.cdecl A :: Γ) Δ vs)
    (enabled : ext = true)
    (body : TypedDefEq ext pg E eqs U safety Δ
      (.proj n i (.bvar vs.length)) (.proj n i (.bvar vs.length)) B)
    (term : TypedDefEq ext pg E eqs U safety Γ x x A) :
    TypedDefEq ext pg E eqs U safety Γ
      (.proj n i x) (.proj n i x) ((instantiate vs B).inst x) := by
  have opened := bindings.discharge enabled body
  rw [projection] at opened
  simpa only [project_at] using ApplicationSpine.beta_diagonal opened term

/-- If the two field types coincide, contract both redexes at that type.
Otherwise transport the right instance through the typed codomain. -/
theorem field_transport {u : Lean4Lean.VLevel}
    (bindings : LocalDefinitions ext pg E eqs U safety (.cdecl A :: Γ) Δ vs)
    (enabled : ext = true)
    (domain : TypedDefEq ext pg E eqs U safety Γ A A (.sort u))
    (body : TypedDefEq ext pg E eqs U safety Δ
      (.proj n i (.bvar vs.length)) (.proj n i (.bvar vs.length)) B)
    (terms : TypedDefEq ext pg E eqs U safety Γ x y A)
    (codomain : (instantiate vs B).inst x = (instantiate vs B).inst y ∨
      ∃ v, TypedDefEq ext pg E eqs U safety (.cdecl A :: Γ)
        (instantiate vs B) (instantiate vs B) (.sort v)) :
    TypedDefEq ext pg E eqs U safety Γ
      (.proj n i x) (.proj n i y) ((instantiate vs B).inst x) := by
  have opened := bindings.discharge enabled body
  rw [projection] at opened
  rcases codomain with same | ⟨_, typed⟩
  · have lhs := TypedDefEq.beta opened (.trans terms (.symm terms))
    have rhs := TypedDefEq.beta opened (.trans (.symm terms) terms)
    have middle := TypedDefEq.appDF (.lamDF domain opened) terms
    rw [← same] at rhs
    simpa only [project_at] using TypedDefEq.trans (.symm lhs) (.trans middle rhs)
  · simpa only [project_at] using
      ApplicationSpine.beta_transport domain typed opened terms

/-- Omitting the shift selects the definition in place of the scrutinee. -/
theorem capture (n : Lean.Name) (i : Nat) (different : x ≠ .bvar 0) :
    instantiate [x] (.proj n i (.bvar 0)) ≠ instantiate [x] (.proj n i (.bvar 1)) := by
  change (Expr.proj n i (.bvar 0)).inst x ≠ instantiate [x] (.proj n i (.bvar [x].length))
  rw [project_at, projection]
  exact fun equality => different (Expr.proj.inj equality).2.2

end LocalDefinitions
end Mettapedia.Languages.Lean.Spec
