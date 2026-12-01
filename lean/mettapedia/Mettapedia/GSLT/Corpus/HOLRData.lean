import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import Mettapedia.GSLT.Corpus.ByteRecords

/-!
# The data of the HOL reader: the source view of `HOLRData.module`

`HOLRData.module` read from its module source once, for the modules that import it. Its language does not elaborate, so
no language is quoted.
-/

set_option autoImplicit false
set_option maxRecDepth 16384

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

namespace Mettapedia.GSLT.Corpus

section
#module_file "../../../../../metta/gslt/module/readers/hol/HOLRData.module"
end

end Mettapedia.GSLT.Corpus
