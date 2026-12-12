module

public import Mettapedia.GSLT.Compilation.Uniform.ScopeClauses
public import Mettapedia.OSLF.Syntax.PatternMetasubstitution

/-!
# The compiler's lowering is strengthening

The compiled clauses lower a term's indices at or above a cutoff by a shift, as the converse of lifting
(`ScopeClauses.lower_lift`, `ScopeClauses.lift_lower`). On the erasure of an intrinsically scoped term,
lowering out of binders the term does not use is strengthening along the weakening: the clauses derive the
erasure of the strengthened term (`lowers_strengthenT`), and by `lower_lift` nothing they derive fails to lift
back to the original.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.LoweringStrengthening

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (Relations)
open RootRewritesOnTheStep (encode numeral)
open DemandTransformation (Clause Derives)
open ScopeClauses (LowerProgram lowerRelation lift_complete lift_lower)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.PatternPresentation
open Mettapedia.OSLF.Binding.PatternMetasubstitution (liftBVars_erase_strengthenT)

variable {R : Relations} {program : List Clause}

/-- **The clauses lower an erased term to the erasure of its strengthening**, along a renaming that shifts the
indices at or above `c` by `k`. -/
theorem lowers_strengthenT (lowers : LowerProgram program) {Γ Δ : Ctx patSig} {rho : Ren patSig Γ Δ} {c k : Nat}
    (shifts : ShiftsAtBy rho c k) (St : Strengthener rho) {s : PatSrt} {t : Term patSig Δ s}
    {t' : Term patSig Γ s} (strengthened : strengthenT St t = some t') :
    Derives R program lowerRelation (.app (.app (numeral c) (numeral k)) (encode (erase t))) (encode (erase t')) := by
  obtain ⟨depth, lifted⟩ := lift_complete (R := R) lowers.scope c k (erase t')
  rw [liftBVars_erase_strengthenT shifts St strengthened] at lifted
  exact lift_lower lowers depth (numeral c) k (encode (erase t')) (encode (erase t)) lifted

end Mettapedia.GSLT.Compilation.Uniform.LoweringStrengthening
