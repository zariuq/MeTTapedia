module

public import Mettapedia.PLN.Bridges.HOL.PLNHigherOrderHOLCore
public import Mettapedia.PLN.Bridges.HOL.PLNHigherOrderHOLRules
public import Mettapedia.PLN.Bridges.HOL.PLNHigherOrderHOLSoundness
public import Mettapedia.PLN.Bridges.HOL.PLNHigherOrderHOLConsequence
public import Mettapedia.PLN.Bridges.HOL.PLNHigherOrderHOLLinkBridge
public import Mettapedia.PLN.Bridges.HOL.PLNHigherOrderHOLInheritanceBridge
public import Mettapedia.PLN.Bridges.HOL.PLNHigherOrderHOLSimilarityBridge
public import Mettapedia.PLN.ConceptGeometry.AssocPat.PLNHigherOrderHOLAssocPatBridge
public import Mettapedia.PLN.Bridges.HOL.PLNHigherOrderHOLQuantifierBridge
public import Mettapedia.PLN.Bridges.HOL.PLNHigherOrderHOLProbabilisticBridge
public import Mettapedia.PLN.Bridges.HOL.PLNHigherOrderHOLCredalBridge
public import Mettapedia.PLN.Bridges.HOL.PLNHigherOrderHOLCanary
public import Mettapedia.PLN.Bridges.HOL.PLNWorldModelHOLSetBridgeRegression
public import Mettapedia.PLN.RuleFamilies.HigherOrder.PLNProbHOLPlannerBridgeRegression
public import Mettapedia.PLN.RuleFamilies.HigherOrder.PLNRegimeMixtureRegression

/-!
# Higher-Order HOL Regression Suite

Aggregates the initial HO PLN layer built over the real Church/Henkin HOL
semantics, the enriched HO PLN rule family, the real HOL world-model
bridge, the direct `Set -> HOL -> WM` higher-order regression fixtures, and the
planner-facing bridge from semantic `ProbHOL` into mixed-mode higher-order
guarded planning, together with the finite regime-mixture theorem/regression
suite for direct-vs-soft-vs-reveal Chapter-11 reasoning.
-/

@[expose] public section
