module

import Mettapedia.Validation.GSLT.ReplacedPrograms
meta import Mettapedia.Validation.GSLT.ReplacedPrograms

open Mettapedia.Validation.GSLT.ReplacedPrograms

#eval show IO Unit from do
  let some ordinary := library | throw (IO.userError "the named replacement did not elaborate")
  unless ordinary == List.replicate 12 true do throw (IO.userError s!"ordinary replay {ordinary}")
  let some calls := run | throw (IO.userError "the recursive interpretation did not elaborate")
  unless calls == List.replicate 20 true do throw (IO.userError s!"call replay {calls}")
  IO.println "32 checks passed for typed argument permutations and scoped witness replay"
