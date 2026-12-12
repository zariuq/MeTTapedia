module

public import Mettapedia.Logic.WorldModel.PolynomialObservations
public import Mettapedia.Logic.WorldModel.Approximation
public import Mettapedia.Logic.WorldModel.Observation
public import Mettapedia.Logic.WorldModel.PartialObservationStore
public import Mettapedia.Logic.WorldModel.Basic
public import Mettapedia.Logic.WorldModel.Generative
public import Mettapedia.Logic.WorldModel.Algorithmic
public import Mettapedia.Logic.WorldModel.FeatureContainment
public import Mettapedia.Logic.WorldModel.ContainmentEncoding
public import Mettapedia.Logic.WorldModel.FeatureContainmentConstruction
public import Mettapedia.Logic.WorldModel.FeatureContainmentCompilation
public import Mettapedia.Logic.WorldModel.AlgorithmicConceptFormation
public import Mettapedia.Logic.WorldModel.OpenEnded
public import Mettapedia.Logic.WorldModel.OpenEndedAlgorithmic
public import Mettapedia.Logic.WorldModel.CompressionTransfer
public import Mettapedia.Logic.WorldModel.InferenceControl
public import Mettapedia.Logic.WorldModel.GibbsCompletion

/-!
# General world-model calculus

This namespace contains the representation-neutral world-model interfaces.
They require neither probabilistic values nor PLN evidence.  Particular
revision disciplines—additive evidence, chronological updates, overlap-aware
fusion, and others—are downstream structures or instances.
-/

@[expose] public section
