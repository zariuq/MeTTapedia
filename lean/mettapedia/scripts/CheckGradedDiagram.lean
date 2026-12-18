module

import Mettapedia.Validation.GSLT.GradedDiagram
meta import Mettapedia.Validation.GSLT.GradedDiagram

/-! Read the modules, compare the diagram maps and replay the proof charges. -/

#eval show IO Unit from do
  let count ← IO.ofExcept Mettapedia.Validation.GSLT.GradedDiagram.run
  IO.println s!"{count} checks passed for graded diagrams and occurrence-sensitive interpretations"
