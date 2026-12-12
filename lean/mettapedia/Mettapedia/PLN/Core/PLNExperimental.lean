module

public import Mettapedia.PLN.RuleFamilies.FirstOrder.PLNInferenceCalculus
public import Mettapedia.PLN.Core.PLNProofCalculus
public import Mettapedia.PLN.Bridges.Logic.PLNCalcBridge
public import Mettapedia.PLN.TruthValues.PLNIndefiniteTruth
public import Mettapedia.PLN.RuleFamilies.QuantaleSemantics.PLNQuantaleDivergence
public import Mettapedia.PLN.TruthValues.PLNSoundnessCounterexample
public import Mettapedia.PLN.TruthValues.PLNSoundnessDiagnosis
public import Mettapedia.PLN.TruthValues.PLNBugAnalysis

/-!
# PLN Experimental (active proof-debt diagnostics)

This module groups PLN diagnostic and counterexample tracks that are still
under active refinement. It is intentionally separated from the stable PLN core
interface.
-/

@[expose] public section

namespace Mettapedia.PLN.Core.PLNExperimental

end Mettapedia.PLN.Core.PLNExperimental
