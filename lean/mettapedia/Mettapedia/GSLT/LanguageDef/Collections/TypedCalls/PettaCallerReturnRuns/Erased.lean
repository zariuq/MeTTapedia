module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCheckedReplay
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCallerReturnRunFixtures
public meta import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCallerReturnRunFixtures
public import Mettapedia.Tools.CbvDestinationSupport
import all Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCheckedReplay

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 16000

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCallerReturnRuns.Erased

attribute [local cbv_simproc ↓] Mettapedia.Tools.CbvDestinationSupport.encodedSupport
open PettaCallerReturnRunFixtures

kernel_petta_run executionTrace using (PettaOccurrenceOverlay.machine erasedRange .eagerValue refused)
  for 1000 from (initial erasedRange refused)

theorem execution : observed erasedRange refused = some ([num 4, num 4, num 4], [num 7, num 7, num 9]) := by
  unfold observed observe
  rw [executionTrace.run]
  try dsimp only
  all_goals cbv

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCallerReturnRuns.Erased

end
