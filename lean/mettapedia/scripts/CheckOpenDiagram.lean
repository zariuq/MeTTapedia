module

import Mettapedia.Validation.GSLT.OpenDiagram
meta import Mettapedia.Validation.GSLT.OpenDiagram

/-! Inspect a finite part of an unbounded list of declarations. -/

#eval show IO Unit from do
  let count ← IO.ofExcept Mettapedia.Validation.GSLT.OpenDiagram.run
  IO.println s!"{count} checks passed for growing signatures and their typed maps"
