module

public import Mettapedia.Languages.Lean.KernelModule.ApplicationSpine

public import Mettapedia.Languages.Lean.Spec.LocalInstantiation

/-! # Applying the recovered body of an observed comparison -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule.LocalInstantiation

open Mettapedia.Languages.Lean.Spec
open CheckedCalls (ObservedComparison)

open Mettapedia.Languages.Lean.Spec.LocalInstantiation

/-- An instance of an observed open comparison in the caller's telescope.
The body can retain earlier dependencies in the prefix `Γ`. -/
theorem at_local {h : Host} {facts : CheckedCalls.SourceFacts} {K : Setting}
    {Γ Δ : List LocalDecl} {k : ℕ} {e A B : Expr} {eqs : Equation → Prop}
    (host : HostOK (hostRelations h) facts) (rules : ∀ df ∈ K.eqL, eqs df)
    (ops : ∀ op ∈ K.arithL, op.Family K.ext K.pg K.E eqs K.U K.safety)
    (source : ObservedComparison facts h K (.cdecl A :: Γ) (body k e) (body k e) B)
    (argument : ObservedComparison facts h K (Γ ++ Δ) (.bvar k) (.bvar k) A)
    (restored : (body k e).inst (.bvar k) = e) :
    TypedDefEq K.ext K.pg K.E eqs K.U K.safety (Γ ++ Δ) e e (B.inst (.bvar k)) := by
  have instanceProof := Spec.ApplicationSpine.beta_diagonal (Γ := Γ ++ Δ)
    ((source.sound host rules ops).append Δ) (argument.sound host rules ops)
  rwa [restored] at instanceProof

#print axioms at_local

end Mettapedia.Languages.Lean.KernelModule.LocalInstantiation
