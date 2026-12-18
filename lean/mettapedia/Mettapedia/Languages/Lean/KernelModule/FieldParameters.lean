module

public import Mettapedia.Languages.Lean.KernelModule.ApplicationSpine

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

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

/-- The extension from `Γ` to `Δ` consists entirely of checked local
definitions. The values, like the binders, occur nearest first. -/
inductive LocalDefinitions (K : Setting) (eqs : Equation → Prop) (Γ : List LocalDecl) :
    List LocalDecl → List Expr → Prop where
  | nil : LocalDefinitions K eqs Γ Γ []
  | extend {Δ vs D a} :
      LocalDefinitions K eqs Γ Δ vs →
      TypedDefEq K.ext K.pg K.E eqs K.U K.safety Δ a a D →
      LocalDefinitions K eqs Γ (.ldecl D a :: Δ) (a :: vs)

namespace LocalDefinitions

variable {K : Setting} {eqs : Equation → Prop} {Γ Δ Ξ : List LocalDecl}
variable {vs ws : List Expr} {A B x y : Expr} {n : Lean.Name} {i : ℕ}

theorem append (first : LocalDefinitions K eqs Γ Δ vs) (later : LocalDefinitions K eqs Δ Ξ ws) :
    LocalDefinitions K eqs Γ Ξ (ws ++ vs) := by
  induction later with
  | nil => exact first
  | extend _ value ih => exact .extend ih value

/-- A value can mention any older definition, so its occurrences must
be exposed before eliminating the older binder. -/
def instantiate (vs : List Expr) (e : Expr) : Expr :=
  vs.foldl (fun b a => b.inst a) e

theorem discharge (bindings : LocalDefinitions K eqs Γ Δ vs) (enabled : K.ext = true)
    (body : TypedDefEq K.ext K.pg K.E eqs K.U K.safety Δ x x B) :
    TypedDefEq K.ext K.pg K.E eqs K.U K.safety Γ
      (instantiate vs x) (instantiate vs x) (instantiate vs B) := by
  induction bindings generalizing x B with
  | nil => exact body
  | extend _ value ih =>
    have step := TypedDefEq.zeta enabled value body
    exact ih (.trans (.symm step) step)

theorem projection (vs : List Expr) (n : Lean.Name) (i : ℕ) :
    instantiate vs (.proj n i (.bvar vs.length)) = .proj n i (.bvar 0) := by
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    change instantiate vs (.proj n i ((Expr.bvar (vs.length + 1)).inst a)) = _
    rw [Expr.inst_bvar_succ]
    exact ih

private theorem project_at (n : Lean.Name) (i : ℕ) (x : Expr) :
    (Expr.proj n i (.bvar 0)).inst x = .proj n i x := by
  change Expr.proj n i ((Expr.bvar 0).inst x) = _
  rw [Expr.inst_bvar_self, Expr.liftN_zero]

/-- Typing a single field needs no separate conversion of the result. -/
theorem field (bindings : LocalDefinitions K eqs (.cdecl A :: Γ) Δ vs)
    (enabled : K.ext = true)
    (body : TypedDefEq K.ext K.pg K.E eqs K.U K.safety Δ
      (.proj n i (.bvar vs.length)) (.proj n i (.bvar vs.length)) B)
    (term : TypedDefEq K.ext K.pg K.E eqs K.U K.safety Γ x x A) :
    TypedDefEq K.ext K.pg K.E eqs K.U K.safety Γ
      (.proj n i x) (.proj n i x) ((instantiate vs B).inst x) := by
  have opened := bindings.discharge enabled body
  rw [projection] at opened
  simpa only [project_at] using ApplicationSpine.beta_diagonal (K := K) opened term

/-- If the two field types coincide, contract both redexes at that type.
Otherwise transport the right instance through the typed codomain. -/
theorem field_transport {u : Lean4Lean.VLevel}
    (bindings : LocalDefinitions K eqs (.cdecl A :: Γ) Δ vs)
    (enabled : K.ext = true)
    (domain : TypedDefEq K.ext K.pg K.E eqs K.U K.safety Γ A A (.sort u))
    (body : TypedDefEq K.ext K.pg K.E eqs K.U K.safety Δ
      (.proj n i (.bvar vs.length)) (.proj n i (.bvar vs.length)) B)
    (terms : TypedDefEq K.ext K.pg K.E eqs K.U K.safety Γ x y A)
    (codomain : (instantiate vs B).inst x = (instantiate vs B).inst y ∨
      ∃ v, TypedDefEq K.ext K.pg K.E eqs K.U K.safety (.cdecl A :: Γ)
        (instantiate vs B) (instantiate vs B) (.sort v)) :
    TypedDefEq K.ext K.pg K.E eqs K.U K.safety Γ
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
      ApplicationSpine.beta_transport (K := K) domain typed opened terms

/-- Use a compact expected domain for a family argument whose inferred
type may itself be a large computation. The field check sees `F z` under
`z : A := a`. Its result type is instantiated back at the original value,
even if the compared structures are different. -/
theorem field_at_argument {a D F : Expr} {u v : Lean4Lean.VLevel} {fuel : ℕ}
    (enabled : K.ext = true) (closed : EnvClosed K.E eqs)
    (rules : ∀ df ∈ K.eqL, eqs df)
    (ops : ∀ op ∈ K.arithL, op.Family K.ext K.pg K.E eqs K.U K.safety)
    (value : TypedDefEq K.ext K.pg K.E eqs K.U K.safety Γ a a D)
    (domain : TypedDefEq K.ext K.pg K.E eqs K.U K.safety Γ D A (.sort u))
    (family : TypedDefEq K.ext K.pg K.E eqs K.U K.safety Γ F F (.forallE A (.sort v)))
    (terms : TypedDefEq K.ext K.pg K.E eqs K.U K.safety Γ x y (.app F a))
    (check : projAt K.ext K.pg K.E K.U (Conv.runK K fuel) (.ldecl A a :: Γ)
      n i x.lift (.app F.lift (.bvar 0)) = .ok B) :
    TypedDefEq K.ext K.pg K.E eqs K.U K.safety Γ
      (.proj n i x) (.proj n i y) (B.inst a) := by
  let d := LocalDecl.ldecl A a
  have argument : TypedDefEq K.ext K.pg K.E eqs K.U K.safety (d :: Γ)
      a.lift (.bvar 0) A.lift := .symm (.bvarZeta enabled .zero)
  have applied : TypedDefEq K.ext K.pg K.E eqs K.U K.safety (d :: Γ)
      (.app F.lift a.lift) (.app F.lift (.bvar 0)) (.sort v) :=
    .appDF (B := .sort v) (.weak closed d family) argument
  have recast := TypedDefEq.defeqDF applied (.weak closed d terms)
  have field := projAt_sound (run_sound rules ops fuel) recast check
  have result := ApplicationSpine.zeta_instance (K := K) enabled
    (.trans (.symm domain) domain) (.defeqDF domain value) field
  change TypedDefEq _ _ _ _ _ _ _ (.proj n i (x.lift.inst a)) (.proj n i (y.lift.inst a))
    (B.inst a) at result
  simpa only [Expr.lift, Expr.inst_lift_self] using result

/-- Omitting the shift selects the definition in place of the scrutinee. -/
theorem capture (n : Lean.Name) (i : ℕ) (different : x ≠ .bvar 0) :
    instantiate [x] (.proj n i (.bvar 0)) ≠ instantiate [x] (.proj n i (.bvar 1)) := by
  change (Expr.proj n i (.bvar 0)).inst x ≠ instantiate [x] (.proj n i (.bvar [x].length))
  rw [project_at, projection]
  exact fun equality => different (Expr.proj.inj equality).2.2

#print axioms append
#print axioms discharge
#print axioms projection
#print axioms field
#print axioms field_transport
#print axioms field_at_argument
#print axioms capture

end LocalDefinitions
end Mettapedia.Languages.Lean.KernelModule
