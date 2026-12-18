module

import Mettapedia.Validation.GSLT.SignatureDiagram
meta import Mettapedia.Validation.GSLT.SignatureDiagram

#eval show IO Unit from do
  let count ← IO.ofExcept Mettapedia.Validation.GSLT.SignatureDiagram.run
  IO.println s!"{count} checks passed for filtered computations over changing constructor signatures"
