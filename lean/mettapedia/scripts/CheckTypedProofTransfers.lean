module

import Mettapedia.Validation.GSLT.TypedProofTransfers
meta import Mettapedia.Validation.GSLT.TypedProofTransfers

#eval show IO Unit from do
  let count ← IO.ofExcept Mettapedia.Validation.GSLT.TypedProofTransfers.run
  IO.println s!"{count} checks passed for typed proof transfer along diagram maps"
