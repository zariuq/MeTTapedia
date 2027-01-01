module

public import Mettapedia.GSLT.LanguageDef.DeclarationInclusion

/-! # Checking an identity interpretation of a positive rewrite interface

Use this check on the elaborated signatures and binding declarations. A
supplied language may add rules. Every required row must occur literally.
A required interface with equations or implicit collection laws needs
corresponding evidence for its equational moves.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.PositiveInterface
open Mettapedia.OSLF.MeTTaIL.Syntax

def check (required supplied : LanguageDef.Source) : Bool :=
  required.isEquationFree && DeclarationInclusion.check required supplied

theorem check_iff (required supplied : LanguageDef.Source) : check required supplied = true ↔
    required.isEquationFree = true ∧ DeclarationInclusion required supplied := by
  simp only [check,Bool.and_eq_true,DeclarationInclusion.check_iff]

end Mettapedia.GSLT.LanguageDef.PositiveInterface
