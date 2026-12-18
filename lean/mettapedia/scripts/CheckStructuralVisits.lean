module

import Mettapedia.Validation.GSLT.StructuralVisits
meta import Mettapedia.Validation.GSLT.StructuralVisits

/-! Find and replay the evidence for every visit across the two signatures. -/

#eval show IO Unit from do
  let count ← IO.ofExcept Mettapedia.Validation.GSLT.StructuralVisits.run
  IO.println s!"{count} checks passed for typed structural maps and quantified scoped calls"
