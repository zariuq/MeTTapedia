module

public import Mettapedia.Tools.AuditStandardAxioms
public import Mettapedia.GSLT.Weighting.Keys
public import Mettapedia.GSLT.Weighting.FormulaKeys
public import Mettapedia.GSLT.Weighting.WeightTheory
public import Mettapedia.GSLT.Weighting.DynamicWeights
public import Mettapedia.GSLT.Weighting.Multiplicity
public import Mettapedia.GSLT.Weighting.StochasticPi
public import Mettapedia.GSLT.Weighting.RateGenerator
public import Mettapedia.GSLT.Weighting.QuantumJump
public import Mettapedia.GSLT.Weighting.ConfigurationChain

@[expose] public section

/-! Axiom audit of the weighting modules. -/

#audit_standard_axioms [
  Mettapedia.GSLT.Weighting.ConfigurationChain,
  Mettapedia.GSLT.Weighting.DynamicWeights,
  Mettapedia.GSLT.Weighting.FormulaKeys,
  Mettapedia.GSLT.Weighting.Keys,
  Mettapedia.GSLT.Weighting.Multiplicity,
  Mettapedia.GSLT.Weighting.QuantumJump,
  Mettapedia.GSLT.Weighting.RateGenerator,
  Mettapedia.GSLT.Weighting.StochasticPi,
  Mettapedia.GSLT.Weighting.WeightTheory]

end
