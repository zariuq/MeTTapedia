module

public import Mettapedia.Languages.Lean.KernelModule.ComparisonWeakening

public import Mettapedia.Languages.Lean.Spec.ApplicationSpine

/-! # Applying an observed head in an extended telescope -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.KernelModule

open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Check
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open CheckedCalls (ObservedComparison)

namespace ApplicationSpine
variable {A B T : Expr} {xs ys us vs : List Expr}
variable {K : Setting} {Γ Δ : List LocalDecl} {f g : Expr} {eqs : Equation → Prop}

variable {h : Host} {facts : CheckedCalls.SourceFacts}

/-- A change at one argument of a checked application. The earlier head
proof is reused only after extending its telescope at the outer end. -/
theorem at_argument {a b U V : Expr}
    (host : HostOK (hostRelations h) facts) (rules : ∀ df ∈ K.eqL, eqs df)
    (ops : ∀ op ∈ K.arithL, op.Family K.ext K.pg K.E eqs K.U K.safety)
    (head : ObservedComparison facts h K Γ f g A)
    (first : ApplicationSpine (ObservedComparison facts h K (Γ ++ Δ)) A xs ys (.forallE U V))
    (argument : ObservedComparison facts h K (Γ ++ Δ) a b U)
    (rest : ApplicationSpine (ObservedComparison facts h K (Γ ++ Δ)) (V.inst a) us vs T) :
    TypedDefEq K.ext K.pg K.E eqs K.U K.safety (Γ ++ Δ)
      (f.appN (xs ++ a :: us)) (g.appN (ys ++ b :: vs)) T := by
  have full := first.append (.arg argument rest)
  exact (full.map (fun p => p.sound host rules ops)).apply
    (ComparisonWeakening.append host rules ops head Δ)

#print axioms at_argument

end ApplicationSpine
end Mettapedia.Languages.Lean.KernelModule
