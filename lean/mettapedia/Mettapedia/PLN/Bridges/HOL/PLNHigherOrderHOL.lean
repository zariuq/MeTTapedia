module

public import Mettapedia.PLN.Bridges.HOL.PLNHigherOrderHOLRegression
public import Mettapedia.PLN.Bridges.HOL.PLNHigherOrderHOLCredalBridge
public import Mettapedia.PLN.Bridges.HOL.PLNHigherOrderHOLDeductionBridge
public import Mettapedia.PLN.RuleFamilies.FirstOrder.PLNInductionAbductionITVBridge
public import Mettapedia.PLN.RuleFamilies.FirstOrder.PLNIndependencePointApproximation
public import Mettapedia.PLN.RuleFamilies.FirstOrder.PLNAlgorithmicAbductionBridge
public import Mettapedia.PLN.RuleFamilies.FirstOrder.PLNBayesInversionBridge
public import Mettapedia.PLN.RuleFamilies.FirstOrder.PLNRavenInductionBridge
public import Mettapedia.PLN.RuleFamilies.FirstOrder.PLNRavenAbductionBridge
public import Mettapedia.PLN.RuleFamilies.HigherOrder.PLNContextGuardBridge
public import Mettapedia.PLN.ConceptGeometry.AssocPat.PLNTypedSemanticLayerBridge
public import Mettapedia.PLN.ConceptGeometry.AssocPat.PLNTypedSemanticLayerAssocPatBridge
public import Mettapedia.PLN.ConceptGeometry.AssocPat.PLNHigherOrderHOLEmpiricalAssocPatBridge
public import Mettapedia.PLN.Bridges.HOL.PLNHigherOrderHOLCompletenessTightness
public import Mettapedia.PLN.Bridges.HOL.PLNHigherOrderHOLDefinableCuts

/-!
# Higher-Order PLN Over Real HOL

Public entrypoint for the soundness-first HO PLN layer built on:

- real Church-style HOL derivability,
- Henkin semantics,
- the classical Henkin soundness/completeness path for the underlying HOL
  substrate,
- the real HOL world-model bridge,
- the credal/QFM predicate-rule bridge for higher-order PLN truth values,
- and the no-independence deduction interval transport from HOL strengths into
  the shared PLN deduction ITV interface, including the source-rule and sink-rule
  induction/abduction interval lifts.
-/

@[expose] public section
