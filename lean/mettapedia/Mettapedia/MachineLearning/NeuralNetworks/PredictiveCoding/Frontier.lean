module

public import Mettapedia.MachineLearning.NeuralNetworks.PredictiveCoding.Frontier.Regime
public import Mettapedia.MachineLearning.NeuralNetworks.PredictiveCoding.Frontier.CoordinateRescue
public import Mettapedia.MachineLearning.NeuralNetworks.PredictiveCoding.Frontier.TrustRegion
public import Mettapedia.MachineLearning.NeuralNetworks.PredictiveCoding.Frontier.DeepLineRestriction
public import Mettapedia.MachineLearning.NeuralNetworks.PredictiveCoding.Frontier.DeepLinearModeDynamics
public import Mettapedia.MachineLearning.NeuralNetworks.PredictiveCoding.Frontier.PreconditionedFlowTransport
public import Mettapedia.MachineLearning.NeuralNetworks.PredictiveCoding.Frontier.ResidualBoundary
public import Mettapedia.MachineLearning.NeuralNetworks.PredictiveCoding.Frontier.ResidualMomentBound
public import Mettapedia.MachineLearning.NeuralNetworks.PredictiveCoding.Frontier.ProspectiveInterference
public import Mettapedia.MachineLearning.NeuralNetworks.PredictiveCoding.Frontier.ProspectiveMinimumInterference
public import Mettapedia.MachineLearning.NeuralNetworks.PredictiveCoding.Frontier.HybridRefinement
public import Mettapedia.MachineLearning.NeuralNetworks.PredictiveCoding.Frontier.ProspectiveErrorCoordinate
public import Mettapedia.MachineLearning.NeuralNetworks.PredictiveCoding.Frontier.DepthScalingRepair
public import Mettapedia.MachineLearning.NeuralNetworks.PredictiveCoding.Frontier.DepthScalingImplementation
public import Mettapedia.MachineLearning.NeuralNetworks.PredictiveCoding.Frontier.DepthScalingVector
public import Mettapedia.MachineLearning.NeuralNetworks.PredictiveCoding.Frontier.PCBPCompute
public import Mettapedia.MachineLearning.NeuralNetworks.PredictiveCoding.Frontier.FiniteSettlingGradientGap
public import Mettapedia.MachineLearning.NeuralNetworks.PredictiveCoding.Frontier.FisherGeometry
public import Mettapedia.MachineLearning.NeuralNetworks.PredictiveCoding.Frontier.NaturalGradientErrorBudget
public import Mettapedia.MachineLearning.NeuralNetworks.PredictiveCoding.Frontier.FisherDiagnostic
public import Mettapedia.MachineLearning.NeuralNetworks.PredictiveCoding.Frontier.FrozenAdapterFisher
public import Mettapedia.MachineLearning.NeuralNetworks.PredictiveCoding.Frontier.FisherOnlineAdaptationLicense
public import Mettapedia.MachineLearning.NeuralNetworks.PredictiveCoding.Frontier.Provenance

/-!
# Predictive-coding optimistic frontier

Umbrella for the regime index, error-coordinate boundary, trust-region and
saddle results, exact deep-linear singular-mode gradient-flow dynamics,
residual Depth-μP boundary, prospective-interference toy and its exact
minimum-interference characterization,
hybrid monotone refinement, joint prospective error-coordinate energy,
finite-settling gradient-gap bounds,
certified Fisher/natural-gradient geometry for frozen online adapters,
depth-scaling repairs, and the machine-readable
provenance manifest.  The depth-scaling rung includes its pinned executable
bridge, full-covariance vector and nonlinear-Jacobian lift, and an explicit
equal-compute PC-versus-BP cost model.
-/

@[expose] public section
