module

public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Syntax
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.StructuralCongruence
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Reduction
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.MultiStep
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.RhoEncoding
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.ForwardSimulation
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.WeakBisim
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.WeakBisimDerived
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.WeakBisimOpenMapBridge
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.BranchingBisim
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.OpenMapBridgeRegression
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.BackwardNormalization
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.EncodingMorphism
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.BackwardAdminReflection
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.NameServerLemmas
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.PiCalcInstance
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.AuthoredSemantics
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.AuthoredRFComparison
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.AuthoredControls
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.ReflectionControls
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.StaticEquationFamily
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.CongruenceToolkit
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.CongruenceKeys
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.CongruenceSubstitution
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.EarlyTransitions
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.SaturatedReduction
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.PrenexForm
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.PrenexCompleteness
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.PrenexCoherence
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.PrenexTyped
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.PrenexSubstitution
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.PrenexSteps
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.PrenexReflection
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.SynchronousStepReflection
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.SynchronousSteps
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.SynchronousSection
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Sums
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.SumsReflection
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.SumsSteps
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.SumsStore
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.PrenexClosing
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.NamedStaticAdequacy
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.ReadBack
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.ReadBackAlpha
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.ReadBackCanonical
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Bridges.RhoEndpointOperational
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Bridges.RhoEndpointControls
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Bridges.RhoNativeTransport
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Bridges.RhoNativeTransportControls
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Bridges.RhoSpatial
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Bridges.RhoSpatialControls
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Bridges.RhoScopedControls
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Bridges.RhoScopedAllocationRunsControls

@[expose] public section

/-!
# Process Calculi: π-Calculus

Language-focused facade for the π-calculus formalization.

This module provides the full π-calculus development (syntax through encoding and
forward-simulation artifacts) under `Mettapedia.Languages.ProcessCalculi.*`.

The authored internal executor has a complete frontier and an exact rule
comparison. Its static quotient remains the declared parallel monoid; the
larger binding-aware static family is available separately, with no implicit
claim that the two quotients coincide.

Structural congruence has its own toolkit: lists of components and restrictions up to congruence
(`CongruenceToolkit`), processes with equal locally nameless translations are congruent (`CongruenceKeys`), and
congruence is closed under substitution (`CongruenceSubstitution`). The early labelled transitions have shapes,
and every silent transition is a reduction (`EarlyTransitions`). Saturated reduction bisimilarity compares
processes by their reductions beside every process (`SaturatedReduction`).

`RhoEncodingCorrectness.lean` is a separate comparison API; its execution
theorems retain their explicit fragment and communication-safety conditions.
The scoped rho bridges provide payload-preserving core servers and a stateful
allocator with actual authored firing blocks. They do not identify the older
derived restriction/replication sketch with a complete core-rho compilation.
-/

end
