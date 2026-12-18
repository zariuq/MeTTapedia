module

import Mettapedia.Validation.GSLT.TypedProofSeparation
meta import Mettapedia.Validation.GSLT.TypedProofSeparation

#eval show IO Unit from do
  let count ← IO.ofExcept Mettapedia.Validation.GSLT.TypedProofSeparation.run
  IO.println s!"{count} checks passed for independent proof and endpoint observations"
