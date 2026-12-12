module

public import Mettapedia.PLN.Bridges.ProbabilityTheory.BayesNet.PLNBNCompilation
public import Mettapedia.PLN.Bridges.ProbabilityTheory.BayesNet.PLNBNLocalMarkovPackages
public import Mettapedia.PLN.Core.PLNCanonicalAPI
public import Mettapedia.PLN.InferenceControl.PremiseSelection.PLNInferenceControlExamples
public import Mettapedia.PLN.RuleFamilies.FirstOrder.PLNMultideductionResidual
public import Mettapedia.PLN.InferenceControl.ProtocolDynamics.PLNTrailFreeDampedConvergence
public import Mettapedia.PLN.InferenceControl.PremiseSelection.BRGI
public import Mettapedia.PLN.InferenceControl.SelectorRewriteThreshold.PLNSelectorRewriteThresholdExamples

/-!
# Selector→Rewrite→Threshold Positive Regression

Single-entry build target for the Chapter-9 positive (non-counterexample) path:

- BN local-Markov package modules (chain/fork/collider)
- class-packaged d-separation discharge
- multideduction residual decomposition + assumption-indexed agreement endpoint
- damped SP/SPN positive convergence under eventual fresh evidence
- bounded-gap fairness reset bounds for damped SP/SPN dynamics
- finite BRGI object (feasible-set semantics + optimality endpoint)
- concrete Bool selector fixture + composed rewrite/threshold endpoint

Build with `lake build Mettapedia.PLN.InferenceControl.SelectorRewriteThreshold.PLNSelectorRewriteThresholdRegression`.
-/


@[expose] public section

namespace Mettapedia.PLN.InferenceControl.SelectorRewriteThreshold.PLNSelectorRewriteThresholdRegression

end Mettapedia.PLN.InferenceControl.SelectorRewriteThreshold.PLNSelectorRewriteThresholdRegression
