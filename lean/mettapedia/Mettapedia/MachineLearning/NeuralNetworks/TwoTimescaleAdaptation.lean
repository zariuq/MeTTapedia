module

public import Mettapedia.MachineLearning.NeuralNetworks.TwoTimescaleAdaptation.Model
public import Mettapedia.MachineLearning.NeuralNetworks.TwoTimescaleAdaptation.Attention
public import Mettapedia.MachineLearning.NeuralNetworks.TwoTimescaleAdaptation.RankReachability
public import Mettapedia.MachineLearning.NeuralNetworks.TwoTimescaleAdaptation.OnlineRegret
public import Mettapedia.MachineLearning.NeuralNetworks.TwoTimescaleAdaptation.AdapterReachability
public import Mettapedia.MachineLearning.NeuralNetworks.TwoTimescaleAdaptation.Cadence
public import Mettapedia.MachineLearning.NeuralNetworks.TwoTimescaleAdaptation.DerivedCadence
public import Mettapedia.MachineLearning.NeuralNetworks.TwoTimescaleAdaptation.BeliefInstantiation
public import Mettapedia.MachineLearning.NeuralNetworks.TwoTimescaleAdaptation.Consolidation
public import Mettapedia.MachineLearning.NeuralNetworks.TwoTimescaleAdaptation.Certificate

/-!
# Two-timescale adaptation

Theory for bounded fast-state adaptation followed by periodic weight
consolidation: concrete linear-attention and belief-register instances,
rank-budget and Jacobian-local adapter reachability, online dynamic regret,
the softmax approximation boundary, exact capacity
deadlines, cadence derived from counted updates and evidence loss, evidence
de-duplication, update ordering, retention, and the boundary where weight
updates are unnecessary.
-/

@[expose] public section
