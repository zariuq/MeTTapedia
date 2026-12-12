module

public import Mettapedia.PLN.InferenceControl.PremiseSelection.SelectorSpec
public import Mettapedia.PLN.InferenceControl.PremiseSelection.Optimality
public import Mettapedia.PLN.InferenceControl.PremiseSelection.RankingStability
public import Mettapedia.PLN.InferenceControl.PremiseSelection.Coverage
public import Mettapedia.PLN.InferenceControl.PremiseSelection.BestPLNDraft
public import Mettapedia.PLN.InferenceControl.PremiseSelection.PLNInferenceControlCore
public import Mettapedia.PLN.InferenceControl.PremiseSelection.PLNInferenceControlAlgorithms
public import Mettapedia.PLN.InferenceControl.PremiseSelection.PLNInferenceControlChainer
public import Mettapedia.PLN.InferenceControl.PremiseSelection.PLNInferenceControlCanary
public import Mettapedia.PLN.InferenceControl.PremiseSelection.PLNInferenceControlExamples

/-!
# Chapter 13 Regression Target

Single-entry build target for Chapter-13 inference-control coverage:

- selector defaults + checklist linkage
- ranking transfer and stability lemmas
- coverage/submodularity objective theorems
- executable positive/negative canaries

Build with `lake build Mettapedia.PLN.InferenceControl.PremiseSelection.PLNInferenceControlRegression`.
-/


@[expose] public section

namespace Mettapedia.PLN.InferenceControl.PremiseSelection.PLNInferenceControlRegression

end Mettapedia.PLN.InferenceControl.PremiseSelection.PLNInferenceControlRegression
