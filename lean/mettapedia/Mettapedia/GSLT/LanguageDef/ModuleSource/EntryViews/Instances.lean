module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
meta import Mettapedia.Tools.ExposedRepr

/-! # Ordinary representations used by module entry quotation -/

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.EntryViews

derive_exposed_repr _root_.Mettapedia.GSLT.LanguageDef.ModuleSource.Decl
deriving instance Repr for ModuleAlgebra.Entry
deriving instance Repr for Value
deriving instance DecidableEq for Value

end Mettapedia.GSLT.LanguageDef.ModuleSource.EntryViews
