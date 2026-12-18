module

import Mettapedia.Validation.GSLT.InterpretedDiagram
meta import Mettapedia.Validation.GSLT.InterpretedDiagram

#eval show IO Unit from do
  let count ← IO.ofExcept Mettapedia.Validation.GSLT.InterpretedDiagram.run
  IO.println s!"{count} checks passed for changing signatures and a commuting cone"
