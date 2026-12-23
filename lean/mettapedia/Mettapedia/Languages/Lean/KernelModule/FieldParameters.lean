module

public import Mettapedia.Languages.Lean.KernelModule.ApplicationSpine

public import Mettapedia.Languages.Lean.Spec.FieldParameters

/-! # Replaying a projection under a local definition -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check

namespace LocalDefinitions

variable {K : Setting} {eqs : Equation → Prop} {Γ Δ Ξ : List LocalDecl}
variable {vs ws : List Expr} {A B x y : Expr} {n : Lean.Name} {i : ℕ}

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
  have result := Spec.ApplicationSpine.zeta_instance enabled
    (.trans (.symm domain) domain) (.defeqDF domain value) field
  change TypedDefEq _ _ _ _ _ _ _ (.proj n i (x.lift.inst a)) (.proj n i (y.lift.inst a))
    (B.inst a) at result
  simpa only [Expr.lift, Expr.inst_lift_self] using result

#print axioms field_at_argument

end LocalDefinitions
end Mettapedia.Languages.Lean.KernelModule
