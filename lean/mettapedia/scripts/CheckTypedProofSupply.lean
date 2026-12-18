module

import Mettapedia.Validation.GSLT.TypedProofSupply
meta import Mettapedia.Validation.GSLT.TypedProofSupply

#eval show IO Unit from do
  let count ← IO.ofExcept Mettapedia.Validation.GSLT.TypedProofSupply.run
  IO.println s!"{count} checks passed for typed proof search from endpoints"
