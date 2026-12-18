module

import Mettapedia.Validation.GSLT.TypedProofFragments
meta import Mettapedia.Validation.GSLT.TypedProofFragments

#eval show IO Unit from do
  let count ← IO.ofExcept Mettapedia.Validation.GSLT.TypedProofFragments.run
  IO.println s!"{count} checks passed for finite typed proof tables and their maps"
