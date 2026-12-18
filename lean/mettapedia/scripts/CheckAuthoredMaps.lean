module

import Mettapedia.GSLT.Compilation.Correctness.AuthoredMapExamples
meta import Mettapedia.GSLT.Compilation.Correctness.AuthoredMapExamples

/-!
Run with `lake env lean scripts/CheckAuthoredMaps.lean` after building
`Mettapedia.GSLT.Compilation.Correctness.AuthoredMapExamples`. The two
checks parse both ends of each map from their source texts.
-/

open Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Structural.Examples

#guard run == some [true,true,true,true,true,true,true,true]
#guard lawReading == some [true,true]
