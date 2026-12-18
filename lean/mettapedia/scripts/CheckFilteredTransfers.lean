module

import Mettapedia.Validation.GSLT.FilteredTransfers
meta import Mettapedia.Validation.GSLT.FilteredTransfers

/-! Inspect the generator squares and the later equality of direct maps. -/

#eval show IO Unit from do
  let count ← IO.ofExcept Mettapedia.Validation.GSLT.FilteredTransfers.run
  IO.println s!"{count} checks passed for maps between differently indexed diagrams"
