module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader

/-! # Authored Lean, MeTTa and Megalodon bridge sources -/


@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls

namespace LeanExportToMegalodonView
#module_tree "../../../../../../metta/gslt/module/LeanExportToMegalodon.module" as Source
end LeanExportToMegalodonView

namespace LeanToLeanExportView
#module_tree "../../../../../../metta/gslt/module/LeanToLeanExport.module" as Source
end LeanToLeanExportView

namespace MeTTaToLeanView
#module_tree "../../../../../../metta/gslt/module/MeTTaToLean.module" as Source
end MeTTaToLeanView

end Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface.Controls
