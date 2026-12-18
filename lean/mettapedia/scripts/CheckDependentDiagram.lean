module

import Mettapedia.Validation.GSLT.DependentDiagram
meta import Mettapedia.Validation.GSLT.DependentDiagram

/-! Read and check the files, maps and a simultaneous answer in one run. -/

#eval show IO Unit from do
  let count ← IO.ofExcept Mettapedia.Validation.GSLT.DependentDiagram.run
  IO.println s!"{count} checks passed for typed source diagrams and their checked maps"
