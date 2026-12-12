module

public import Mettapedia.OSLF.Framework.FiniteEquationCoverage
public import Mettapedia.OSLF.Framework.ResumableEquationOccurrenceFrontier
public import Mettapedia.OSLF.Framework.ResumableEquationCoverage
public import Mettapedia.OSLF.Framework.EquationFrontierBinderProfileGenerated
public import Mettapedia.OSLF.MeTTaIL.ConditionalEquationExecution
public import Mettapedia.OSLF.MeTTaIL.TypedContextualEquationExecution
public import Mettapedia.OSLF.MeTTaIL.ContextualAuthoredEquationExecution
public import Mettapedia.OSLF.MeTTaIL.AuthoredEquationOccurrenceSearch
public import Mettapedia.OSLF.MeTTaIL.AuthoredEquationOccurrenceSemantics
public import Mettapedia.OSLF.MeTTaIL.EquationOccurrenceNativeReceipts
public import Mettapedia.OSLF.MeTTaIL.EquationFrontierAdmissionControls
public import Mettapedia.OSLF.MeTTaIL.EquationFrontierBinderProfile
public import Mettapedia.OSLF.MeTTaIL.EquationFrontierBinderProfileExecution
public import Mettapedia.OSLF.MeTTaIL.EquationFrontierBinderProfileRuntime
public import Mettapedia.OSLF.MeTTaIL.EquationFrontierBinderProfileBatches
public import Mettapedia.OSLF.MeTTaIL.EquationFrontierBinderProfileComparisons
public import Mettapedia.OSLF.MeTTaIL.EquationFrontierBinderProfileCoverage
public import Mettapedia.OSLF.MeTTaIL.EquationFrontierBinderCertifiedRuntime
public import Mettapedia.OSLF.MeTTaIL.EquationFrontierBinderSearch
public import Mettapedia.OSLF.MeTTaIL.EquationFrontierBinderCertifiedSearch
public import Mettapedia.OSLF.MeTTaIL.EquationFrontierBinderContexts
public import Mettapedia.OSLF.MeTTaIL.EquationFrontierBinderContextSearch
public import Mettapedia.OSLF.MeTTaIL.EquationFrontierBinderRunControls
public import Mettapedia.OSLF.MeTTaIL.EquationFrontierSettingControls

/-!
# Typed equation-aware occurrence frontiers

This entry point joins authored scoped-and-sorted execution, ordered finite
query evidence, licensed contextual sites, resumable queues, checked equation
coverage, outgoing modal readouts and dependent native receipts.

The concrete admission theorem covers the ambient-indexed guarded binder
family and every finite provider snapshot. The independent generated GSLT
comparison retains its explicit binder-metadata quotient. Additional terms,
contexts or premise forms require their own admission and coverage proofs;
the executor preserves those obligations instead of certifying absence.
-/

@[expose] public section
