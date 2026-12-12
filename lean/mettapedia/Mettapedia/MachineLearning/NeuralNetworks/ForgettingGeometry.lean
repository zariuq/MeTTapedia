module

public import Mettapedia.MachineLearning.NeuralNetworks.ForgettingGeometry.MetricDictionary
public import Mettapedia.MachineLearning.NeuralNetworks.ForgettingGeometry.RankOneTrichotomy
public import Mettapedia.MachineLearning.NeuralNetworks.ForgettingGeometry.ElementaryHolonomy
public import Mettapedia.MachineLearning.NeuralNetworks.ForgettingGeometry.TransferRigidity
public import Mettapedia.MachineLearning.NeuralNetworks.ForgettingGeometry.InterferenceGram
public import Mettapedia.MachineLearning.NeuralNetworks.ForgettingGeometry.ForgettingGeometryProvenance

/-!
# Coupling, curvature, and the geometry of forgetting

This umbrella exposes the finite-dimensional linear/quadratic connection side
of forgetting: evidence multiplicity, rank-one curvature regimes, elementary
exponential monodromy, coordinate-transfer invariants and counterexamples,
and the degree-two interference Gram diagnostic.

The proved holonomy interface is an elementary symmetry proxy.  Full polar
decomposition claims, nonlinear trained-network transfer, and the
physics-motivated logarithmic localization law remain outside the formal
scope.
-/

@[expose] public section
