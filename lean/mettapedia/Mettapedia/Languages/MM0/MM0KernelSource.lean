module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

/-!
# Source-Bound `MM0Kernel.module` Leaf

Loads the literal `metta/gslt/module/MM0Kernel.module` once via `#module_file` in an
isolated minimal-import leaf so downstream proof modules never re-elaborate the `.module` file
or import the `.module` parser/elaborator.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.MM0.MM0KernelSource

section
open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../../../metta/gslt/module/MM0Kernel.module"
end

end Mettapedia.Languages.MM0.MM0KernelSource
