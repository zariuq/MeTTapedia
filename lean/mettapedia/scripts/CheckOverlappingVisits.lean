module

import Mettapedia.Validation.GSLT.OverlappingVisits
meta import Mettapedia.Validation.GSLT.OverlappingVisits

/-! Examine all four typed observations and their common image. -/

#eval show IO Unit from do
  let count ← IO.ofExcept Mettapedia.Validation.GSLT.OverlappingVisits.run
  IO.println s!"{count} checks passed for typed event alternatives and carrier identification"
