module

import Mettapedia.Validation.GSLT.OperatorMaps
meta import Mettapedia.Validation.GSLT.OperatorMaps

/-! Read both authored systems and compare the transported proofs. -/

open Mettapedia.Validation.GSLT.OperatorMaps

#eval show IO Unit from do
  let some seen := run | throw (IO.userError "the source, target or proposed proof could not be read")
  unless seen == List.replicate 16 true do throw (IO.userError s!"unexpected checks {seen}")
  IO.println "16 checks passed for operation images, selected proofs and equation transport"
