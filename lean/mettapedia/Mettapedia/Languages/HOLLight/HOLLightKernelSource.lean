module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

/-!
# Source-Bound `HOLLightKernel.module` Leaf

Loads the literal `metta/gslt/module/HOLLightKernel.module` once via `#module_file` in an
isolated minimal-import leaf so downstream proof modules never re-elaborate the `.module` file
or import the `.module` parser/elaborator.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Mettapedia.Languages.HOLLight.HOLLightKernelSource

section
open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../../../metta/gslt/module/HOLLightKernel.module"
end

end Mettapedia.Languages.HOLLight.HOLLightKernelSource
