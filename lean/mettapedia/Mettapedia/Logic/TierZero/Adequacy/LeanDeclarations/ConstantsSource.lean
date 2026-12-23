module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPages
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.ComputedStatements

/-!
# Where a reference to a constant gets its authority

The binding in Publish ranges over the rest of the article. Its
hypothesis records both a name and a scheme. There is no inference
from a well-typed scheme to an issued name. The proof checker can
only approve an issued judgment already in the current context.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open FamilyFormation
open JudgmentsWithProofs

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
#joined_theory "../../../../../../../metta/gslt/module/LeanConstants.module" Constants
end

namespace Constants

def page : ParametricDecode.Context :=
  ((ParametricDeclarations.readNamed [] Constants.module).toOption.get (by decide +kernel)).declarations

abbrev H : Sorts := ParametricDecode.heads page.families

def signature : ParametricDecode.Declarations H := page.signature

theorem page_read :
    ParametricDeclarations.readNamed [] Constants.module = .ok ⟨["Constants"],page⟩ := by
  kernel_reflexivity

theorem forms : LeanPages.forms signature =
    ["eq","lookup","level","vlookup","admitted","issued","says","same","checked"] := by
  kernel_reflexivity

theorem fits_page : fits signature = true := by kernel_reflexivity

theorem no_tests : untested signature = true := by kernel_reflexivity

theorem expr_arity : H "Expr" = some 0 := by decide +kernel

theorem no_proofs : H "Proof" = none := by decide +kernel

abbrev key : (ParametricSource.relations signature).Site := .inl ⟨5, by decide +kernel⟩

def rows := (readings signature).toOption.getD []

theorem rows_read : readings signature = .ok rows := by kernel_reflexivity

theorem no_issuer : rows.all (fun r => decide (r.body.2.head.index ≠ key)) = true := by
  kernel_reflexivity

end Constants
end Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations
