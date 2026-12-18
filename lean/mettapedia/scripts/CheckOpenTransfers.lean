module

import Mettapedia.Validation.GSLT.OpenTransfers
meta import Mettapedia.Validation.GSLT.OpenTransfers

/-! Inspect the generator squares and the later equality of two maps. -/

#eval show IO Unit from do
  let count ← IO.ofExcept Mettapedia.Validation.GSLT.OpenTransfers.run
  IO.println s!"{count} checks passed for supported maps of growing dependent signatures"
