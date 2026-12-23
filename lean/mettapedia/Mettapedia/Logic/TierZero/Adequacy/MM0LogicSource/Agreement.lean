module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Completeness

/-!
# The page of a specification is MM0

`agreement`: take a table of sorts, terms, definitions and axioms that MM0 admits, and its page: the core with
the sorts and terms as sorts and operations, equality for the definitions, and the definitions, the axioms and
the dummy variables as further inferences. The page derives the sequent of a theorem exactly when the theorem
is provable in MM0 (`Provable`). `execution_agreement` says the same of the program that the general
translation of definitions gives for the page.

The conditions are those of MM0 on a table and on the variables of a theorem, and these:

* No term declares that its result depends on a bound argument, and the bound variables of terms have sorts
  that are allowed for dummy variables (`Admitted`).
* The regular variables of the theorem depend on no bound variable (`GroundRegular`). A theorem with such
  dependencies is one inference more, not a sequent: a variable of the page may be replaced by any term.
* The hypotheses have no free variables. A hypothesis of MM0 holds for all values of its variables, one of a
  sequent for the values that the conclusion has.

The last two are used in one direction each: `provable_of_derives` and `derives_of_provable`. Without the condition
on the sorts of bound variables, or without one of the last two, the theorem is false: `FreeSort.binders_needed`,
`SmallTable.ground_needed`, `Peano.closed_needed`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0 (Kernel.Theory)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness (GroundRegular)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Hosting.Premises
open FamilyFormation (EqualityLaw DerivesWith programWith executionWith_iff)

variable {H : Sorts} {V : Type} [DecidableEq V] {T : Kernel.Theory} {cs : List (Scheme H Constructor)}
  (L : Layout T.termSignature cs V) (P : Specification T.termSignature) {ctx : Context} {hyps : List Preterm}
  {C : GuardedPremises.Interpretation (contextNames L ctx)}

/-- **The page of a specification derives what MM0 proves.** Take a table `T` that satisfies the conditions `Admitted`, a
specification `P` that states the definitions and axioms of `T`, a layout `L` of the sorts and terms on a page, and a
context without dependencies. The sequent of a theorem in this context whose hypotheses have no free variables is
derived exactly when the theorem is provable. -/
theorem agreement (admitted : Admitted T) (states : P.States T) (wellFormed : Context.WellFormed T.sortSignature ctx)
    (ground : GroundRegular ctx) {t : Statement T.termSignature ctx} {e : Preterm}
    (said : t.States T.definitions hyps e) (closed : ∀ h ∈ hyps, FreeVars T.termSignature ctx h ∅) :
    DerivesWith (FamilyFormation.reconstructed (page cs)) (contextNames L ctx) C (EqualityLaw ⊔ P.Added L _)
      (t.sequent L) ↔ Provable T ctx hyps e :=
  ⟨provable_of_derives L P admitted states (inside_of_wellFormed wellFormed) ground said,
    derives_of_provable L P admitted states (inside_of_wellFormed wellFormed) said closed⟩

/-- **The translated page is MM0.** The program that the general translation gives for the page of a
specification answers the sequent of a theorem exactly when the theorem is provable. -/
theorem execution_agreement (admitted : Admitted T) (states : P.States T)
    (wellFormed : Context.WellFormed T.sortSignature ctx) (ground : GroundRegular ctx)
    {t : Statement T.termSignature ctx} {e : Preterm} (said : t.States T.definitions hyps e)
    (closed : ∀ h ∈ hyps, FreeVars T.termSignature ctx h ∅) :
    (∃ tree, CallReturn.Evaluation (programWith (FamilyFormation.reconstructed (page cs)) (contextNames L ctx) C
        (EqualityLaw ⊔ P.Added L _)) (.call (t.sequent L)) () tree) ↔ Provable T ctx hyps e :=
  (executionWith_iff _ _ _ _ _).trans (agreement L P admitted states wellFormed ground said closed)

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
