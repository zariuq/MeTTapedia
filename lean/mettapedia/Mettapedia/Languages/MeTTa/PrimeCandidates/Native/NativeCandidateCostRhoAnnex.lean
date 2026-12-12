module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeCandidateCostInterface
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.SelectedCostLayerIterationBoundary
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeCostLayerPaidRuns

/-!
# Reflective rho interpretations of retained cost evidence

This import gate supplies candidate's abstract Cost interface with the
unconditional reflective-rho cost layer domain object and its selected cost-layer iteration
cache/replay boundary.  It is intentionally separate from the
language-independent interface so candidate and dependent type theory can develop
against Cost contracts without importing a concrete language provider.

Compiled rho schedules also have funded occurrence runs with the same receipts,
payment and event work. The wave structure supplies span; the firing list alone
does not determine it. This comparison does not identify payment or event work
with the native evaluator's instruction metric.
-/


@[expose] public section

#check Mettapedia.Languages.ProcessCalculi.RhoCalculus.rhoHereditaryCostLayer
#print axioms Mettapedia.Languages.ProcessCalculi.RhoCalculus.rhoHereditaryCostLayer
