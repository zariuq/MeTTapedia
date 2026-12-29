module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Page
public meta import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Page
import all Init.Data.Repr

/-!
# Optional Dedukti profiles

The pattern diagnostics have their own sorts for the closed constraints
and the visited places. Extensional comparison adds a typed equation
and two ways to establish a comparison. The defaults are kept separate.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Profiles

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations
open ParametricDecode (Declarations)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.JoinedTheories
#joined_theory "../../../../../../../metta/gslt/module/DeduktiProfiles.module" Patterns
#joined_theory "../../../../../../../metta/gslt/module/DeduktiProfiles.module" Extensional
end

#assembled_block Patterns
#assembled_block Extensional

def shapes : List ParametricDecode.Family := read_page% Patterns.block
abbrev H : Sorts := ParametricDecode.heads shapes
def patterns : Declarations H := read_page% Patterns.block
def extensional : Declarations H := read_page% Extensional.block

theorem patterns_eq : Patterns.language = .ok ⟨shapes,patterns⟩ :=
  ParametricDeclarations.language_of_block (by kernel_reflexivity : ParametricDeclarations.assembledBlock []
    Patterns.module = .ok Patterns.block) (by kernel_reflexivity)

theorem extensional_eq : Extensional.language = .ok ⟨shapes,extensional⟩ :=
  ParametricDeclarations.language_of_block (by kernel_reflexivity : ParametricDeclarations.assembledBlock []
    Extensional.module = .ok Extensional.block) (by kernel_reflexivity)

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Profiles
