module

import Mettapedia.Validation.GSLT.DependentEnumeration
meta import Mettapedia.Validation.GSLT.DependentEnumeration

/-! Inspect the native indexed candidates before and after independent replay. -/

#eval show IO Unit from do
  let count ← IO.ofExcept Mettapedia.Validation.GSLT.DependentEnumeration.run
  IO.println s!"{count} checks passed for enumeration of typed dependent observations"
