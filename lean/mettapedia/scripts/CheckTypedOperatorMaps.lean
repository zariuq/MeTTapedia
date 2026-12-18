module

import Mettapedia.Validation.GSLT.TypedOperatorMaps
meta import Mettapedia.Validation.GSLT.TypedOperatorMaps

/-! Run both applications in an open object context. -/

#eval show IO Unit from do
  let count ← IO.ofExcept Mettapedia.Validation.GSLT.TypedOperatorMaps.run
  IO.println s!"{count} checks passed for typed constructor images and mapped occurrence replay"
