module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCheckedReplay
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCallerReturnRunFixtures
public meta import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCallerReturnRunFixtures
public import Mettapedia.Tools.CbvDestinationSupport
import all Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCheckedReplay

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 128000000
set_option maxRecDepth 16000

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCallerReturnRuns.Repeated

attribute [local cbv_simproc ↓] Mettapedia.Tools.CbvDestinationSupport.encodedSupport
open PettaCallerReturnRunFixtures

kernel_petta_run executionTrace using (PettaOccurrenceOverlay.machine services .eagerValue repeated)
  for 1000 from (initial services repeated)

theorem execution :
    observed services repeated = some (List.replicate 8 (num 4), List.replicate 8 (sym "dual")) := by
  unfold observed observe
  rw [executionTrace.run]
  try dsimp only
  all_goals cbv

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.PettaCallerReturnRuns.Repeated

end
