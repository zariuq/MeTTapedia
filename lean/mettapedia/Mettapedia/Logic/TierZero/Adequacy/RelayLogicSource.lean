module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.AssembledTheories
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.AssembledTheories
public import Mettapedia.Tools.KernelReflexivity
import all Init.Data.Repr

/-!
# The judgments of Relay from Dependent.module

The two entries share DependentTyping. Core adds lifting for identity
evidence. ExplicitPaths keeps conversion at the requested carrier and
asks for explicit evidence when the carrier changes.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.RelayLogicSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricCommands
#joined_theory "../../../../../../metta/gslt/module/Dependent.module" Core
#joined_theory "../../../../../../metta/gslt/module/Dependent.module" ExplicitPaths
end

#assembled_block Core
#assembled_block ExplicitPaths

namespace Core
theorem block_right : ParametricDeclarations.assembledBlock [] Core.module = .ok Core.block := by
  kernel_reflexivity

def families : List ParametricDecode.Family := read_page% Core.block
abbrev H : Sorts := ParametricDecode.heads families
def signature : ParametricDecode.Declarations H := read_page% Core.block
def page : ParametricDecode.Context := ⟨families, signature⟩

theorem page_right : ParametricDeclarations.extendR ⟨[], {}⟩ Core.block = .ok page := by
  kernel_reflexivity

theorem language_eq : Core.language = .ok page :=
  ParametricDeclarations.language_of_block block_right page_right

theorem rule_count : signature.rules.length = 164 := by kernel_reflexivity

end Core

namespace ExplicitPaths
theorem block_right : ParametricDeclarations.assembledBlock [] ExplicitPaths.module = .ok ExplicitPaths.block := by
  kernel_reflexivity

def families : List ParametricDecode.Family := read_page% ExplicitPaths.block
abbrev H : Sorts := ParametricDecode.heads families
def signature : ParametricDecode.Declarations H := read_page% ExplicitPaths.block
def page : ParametricDecode.Context := ⟨families, signature⟩

theorem page_right : ParametricDeclarations.extendR ⟨[], {}⟩ ExplicitPaths.block = .ok page := by
  kernel_reflexivity

theorem language_eq : ExplicitPaths.language = .ok page :=
  ParametricDeclarations.language_of_block block_right page_right

theorem rule_count : signature.rules.length = 222 := by kernel_reflexivity

end ExplicitPaths

end Mettapedia.Logic.TierZero.Adequacy.RelayLogicSource
