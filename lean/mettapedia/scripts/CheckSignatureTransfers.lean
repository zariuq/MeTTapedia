module

import Mettapedia.Validation.GSLT.SignatureTransfers
meta import Mettapedia.Validation.GSLT.SignatureTransfers

#eval show IO Unit from do
  let count ← IO.ofExcept Mettapedia.Validation.GSLT.SignatureTransfers.run
  IO.println s!"{count} checks passed for interpretations between different diagrams"
