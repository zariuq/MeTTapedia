import Mettapedia.Languages.MeTTa.HE.Spec.Eval.BoundedObservations
import Mettapedia.Languages.MeTTa.PeTTa.BoundedObservations
import Mettapedia.Machines.ErrorBoundaryContracts.RequiredBranch
import Mettapedia.Machines.ErrorBoundaryContracts.HandlerUnwind
import Mettapedia.Machines.ErrorBoundaryContracts.TraversalDiagnostics

/-!
# Error and diagnostic observations for MeTTa

The shared theory separates outcome occurrences, strict dependencies,
exhaustion, and scoped control. HE applies its own priority relation;
PeTTa retains data occurrences and follows the law of the entered
handler scope.
-/
