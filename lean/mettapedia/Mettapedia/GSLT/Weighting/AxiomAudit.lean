import Mettapedia.Tools.AuditStandardAxioms
import Mettapedia.GSLT.Weighting.Keys
import Mettapedia.GSLT.Weighting.FormulaKeys
import Mettapedia.GSLT.Weighting.WeightTheory
import Mettapedia.GSLT.Weighting.DynamicWeights
import Mettapedia.GSLT.Weighting.Multiplicity
import Mettapedia.GSLT.Weighting.StochasticPi
import Mettapedia.GSLT.Weighting.RateGenerator
import Mettapedia.GSLT.Weighting.QuantumJump
import Mettapedia.GSLT.Weighting.ConfigurationChain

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
