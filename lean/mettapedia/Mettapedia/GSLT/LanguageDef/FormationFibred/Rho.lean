module

public import Mettapedia.GSLT.LanguageDef.FormationFibred.SimpleSorts
public import Mettapedia.OSLF.Syntax.RhoPayloadPresentation

/-!
# The reflective calculus: structural congruence is a fibred conversion

Names and processes are simple sorts, so the reflective calculus lies in the constant
fibration. Its structural congruence, the equational theory of the commutative monoid of
parallel composition and of quote/drop cancellation, is the fibred conversion of its one-layer
frames (`structural_iff`). That congruence passes through every former, including a quotation,
which moves from processes to names, and the body of an input, whose hole lies in the context the
input's binder extends (`quote_comm`, `input_body`).

The calculus's declared permission, that a step fires only inside parallel composition, is a
restriction on the frames of its rewrite step (the rule `parCong`), not on its conversion.
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.FormationFibred.Rho

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.RhoPayloadPresentation
open Mettapedia.Logic.Relation.Fibred
open Mettapedia.GSLT.LanguageDef.FormationFibred.SimpleSorts

/-- **Structural congruence is the fibred conversion of the constant fibration.** -/
theorem structural_iff {Γ : Ctx sig} {s : Srt} (t u : Term sig Γ s) :
    Conversion (declaration equations) (Γ, s) t u ↔ EqClosure equations t u :=
  conversion_iff_eqClosure equations t u

/-- Positive: commutativity holds below a quotation, at the sort of names. -/
theorem quote_comm {Γ : Ctx sig} (a b : Term sig Γ Srt.pr) :
    Conversion (declaration equations) (Γ, Srt.nm) (quoT (parT a b)) (quoT (parT b a)) :=
  (structural_iff _ _).mpr (equiv_quoT (parT_comm a b))

/-- Positive: the unit law holds below the binder of an input, in the extended context. -/
theorem input_body {Γ : Ctx sig} (c : Term sig Γ Srt.nm) (K : Term sig (Srt.pr :: Γ) Srt.pr) :
    Conversion (declaration equations) (Γ, Srt.pr) (inpT c (parT K nilT)) (inpT c K) :=
  (structural_iff _ _).mpr (equiv_inpT (.refl c) (parT_nil K))

/-- Negative: without the equations, the two quotations of `P | Q` and `Q | P` are not
converted when `P` and `Q` differ. -/
theorem not_quote_comm_without_equations {Γ : Ctx sig} {a b : Term sig Γ Srt.pr} (differ : a ≠ b) :
    ¬ Conversion (declaration ([] : List (EqAxiom sig metas))) (Γ, Srt.nm)
      (quoT (parT a b)) (quoT (parT b a)) := by
  intro related
  have same := (conversion_nil_iff _ _).mp related
  injection same with _ _ _ sameArgs
  injection sameArgs with _ _ _ _ sameBody
  injection sameBody with _ _ _ sameParArgs
  injection sameParArgs with _ _ _ _ sameLeft
  exact differ sameLeft

/-! ## Axiom audit -/

#print axioms structural_iff
#print axioms quote_comm
#print axioms input_body
#print axioms not_quote_comm_without_equations

end Mettapedia.GSLT.LanguageDef.FormationFibred.Rho
