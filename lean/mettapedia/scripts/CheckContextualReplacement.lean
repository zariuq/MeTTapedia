module

import Mettapedia.Validation.GSLT.ContextualReplacement
meta import Mettapedia.Validation.GSLT.ContextualReplacement

#eval show IO Unit from do
  let n ← IO.ofExcept Mettapedia.Validation.GSLT.ContextualReplacement.run
  IO.println s!"{n} checks passed for an explicitly applied operation in a moved binder field"
