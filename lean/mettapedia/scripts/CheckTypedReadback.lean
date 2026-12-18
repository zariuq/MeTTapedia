module

import Mettapedia.Validation.GSLT.TypedReadback
meta import Mettapedia.Validation.GSLT.TypedReadback

#eval show IO Unit from do
  let count ← IO.ofExcept Mettapedia.Validation.GSLT.TypedReadback.run
  IO.println s!"{count} checks passed for typed recovery of a repeated scoped call"
