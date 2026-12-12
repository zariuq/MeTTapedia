module

public import Mettapedia.PLN.InferenceControl.PremiseSelection.BRGI
public import Mettapedia.PLN.InferenceControl.PremiseSelection.BestPLNDraft
public import Mettapedia.PLN.InferenceControl.PremiseSelection.Coverage
public import Mettapedia.PLN.InferenceControl.PremiseSelection.CoverageCounterexamples
public import Mettapedia.PLN.InferenceControl.PremiseSelection.ExternalBayesianity
public import Mettapedia.PLN.InferenceControl.PremiseSelection.Fusion
public import Mettapedia.PLN.InferenceControl.PremiseSelection.KNN
public import Mettapedia.PLN.InferenceControl.PremiseSelection.KNN_PLNBridge
public import Mettapedia.PLN.InferenceControl.PremiseSelection.LocalMixtureBridge
public import Mettapedia.PLN.InferenceControl.PremiseSelection.OperatorRoles
public import Mettapedia.PLN.InferenceControl.PremiseSelection.Optimality
public import Mettapedia.PLN.InferenceControl.PremiseSelection.PLNInferenceControlAlgorithms
public import Mettapedia.PLN.InferenceControl.PremiseSelection.PLNInferenceControlCanary
public import Mettapedia.PLN.InferenceControl.PremiseSelection.PLNInferenceControlChainer
public import Mettapedia.PLN.InferenceControl.PremiseSelection.PLNInferenceControlCore
public import Mettapedia.PLN.InferenceControl.PremiseSelection.PLNInferenceControlExamples
public import Mettapedia.PLN.InferenceControl.PremiseSelection.PLNInferenceControlRegression
public import Mettapedia.PLN.InferenceControl.PremiseSelection.PUCalibration
public import Mettapedia.PLN.InferenceControl.PremiseSelection.PartitionedPriorNB
public import Mettapedia.PLN.InferenceControl.PremiseSelection.PriorNB
public import Mettapedia.PLN.InferenceControl.PremiseSelection.RankingStability
public import Mettapedia.PLN.InferenceControl.PremiseSelection.SelectorSpec

/-!
# PLN premise-selection inference control

Chapter-13 PLN inference-control interfaces over premise-selection objectives,
selector fusion/revision, ranking transfer, greedy selection, chainer interfaces,
and executable regression canaries.
-/

@[expose] public section
