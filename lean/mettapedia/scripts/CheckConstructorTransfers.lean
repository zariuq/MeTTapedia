module

import Mettapedia.Validation.GSLT.ConstructorTransfers
meta import Mettapedia.Validation.GSLT.ConstructorTransfers

#eval show IO Unit from do
  let count ← IO.ofExcept Mettapedia.Validation.GSLT.ConstructorTransfers.run
  IO.println s!"{count} checks passed for constructor names across typed interpretation"
