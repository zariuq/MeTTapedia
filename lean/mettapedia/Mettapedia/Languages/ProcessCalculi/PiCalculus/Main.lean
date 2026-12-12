module

public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Syntax
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.StructuralCongruence
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Reduction
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.AuthoredSemantics
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.AuthoredRFComparison
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.AuthoredControls
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.ReflectionControls
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.StaticEquationFamily
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.PresentationBoundary
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.MultiStep
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.RhoEncoding
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.ForwardSimulation
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.WeakBisim
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.WeakBisimDerived
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.WeakBisimOpenMapBridge
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.BranchingBisim
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.OpenMapBridgeRegression
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.EncodingMorphism
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.BackwardAdminReflection
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Bridges.RhoScopedControls
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Bridges.RhoScopedAllocationRunsControls
public import Mettapedia.Languages.ProcessCalculi.PiCalculus.Bridges.RhoScopedReplication

/-!
# π-Calculus Formalization

Main entry point that re-exports the core π-calculus modules plus open-map bridges.

## Contents
- Syntax: Process syntax and names
- StructuralCongruence: α-equivalence and ≡ relation
- Reduction: Operational semantics
- AuthoredStepReflection / FrontierCompleteness: exact internal execution and complete finite frontiers
- EquationAdequacy / ObservationBoundary: declared monoid equations and atomic native observations
- StaticEquationFamily: intrinsic scope and guarded unfolding laws joined with generated parallel laws
- MultiStep: Reflexive-transitive closure of reduction
- ForwardSimulation: π→ρ simulation infrastructure
- WeakBisim / WeakBisimDerived: restricted weak bisimilarity
- WeakBisimOpenMapBridge / BranchingBisim: generalized open-map bridges
- OpenMapBridgeRegression: theorem-level bridge regressions
- RhoEncoding: maintained restriction-free comparison and separate derived-extension sketch
- RhoScopedServers / RhoScopedNamed / RhoScopedAllocation: actual core server and allocator firing blocks

## References

- R. Milner, J. Parrow, and D. Walker, *A Calculus of Mobile Processes, I & II*,
  Information and Computation 100(1):1–77, 1992.
- D. Sangiorgi and D. Walker, *The π-Calculus: A Theory of Mobile Processes*,
  Cambridge University Press, 2001.
- L. G. Meredith and M. Radestock, *A Reflective Higher-Order Calculus*,
  ENTCS 141(5):49–67, 2005.
-/

/-! The older non-RF administrative theorems below concern the explicitly
derived rho relation. They do not establish core-rho scoped compilation or
reflection of arbitrary target endpoints. The core replacement blocks are
available from the scoped bridges above, with their own stated observations. -/


@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.PiCalculus

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.ProcessCalculi.RhoCalculus (ReducesStar)
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.DerivedRepNu
  (ReducesDerived ReducesDerivedStar)
open BackwardAdminReflection

/-- Forward RF correspondence clause used by the pre-OSLF calculus package. -/
abbrev CalcRFForwardClause (N : Finset String) : Prop :=
  ∀ {P0 P1 : Process},
    (h : ForwardSimulation.MultiStepRF P0 P1) →
    (hrf : ForwardSimulation.RestrictionFree P0) →
    (hsafe : ForwardSimulation.MultiCommSafe h) →
    ∀ n0 v0,
    ∃ T, Nonempty (ReducesStar (encode P0 n0 v0) T) ∧
      WeakRestrictedBisim N T (encode P1 n0 v0)

/-- One-step backward-outcome clause used by the pre-OSLF calculus package. -/
abbrev CalcBackwardOneStepOutcomeClause (N : Finset String) : Prop :=
  ∀ {src tgt : Pattern},
    EncodedSCStepSource N src →
    Nonempty (ReducesDerived src tgt) →
    WeakBackwardOutcome N src

/-- Star-level backward partition clause used by the pre-OSLF calculus package. -/
abbrev CalcBackwardStarPartitionClause (N : Finset String) : Prop :=
  ∀ {src tgt : Pattern},
    EncodedSCStepSource N src →
    Nonempty (ReducesDerivedStar src tgt) →
    AdminProgress N src ∨ ReflectedPiStep N src

/-- Trace-sensitive + target-sensitive star-level backward decomposition clause
used by the canonical pre-OSLF calculus export. -/
abbrev CalcBackwardStarTraceTargetSensitiveClause (N : Finset String) : Prop :=
  ∀ {src tgt : Pattern},
    EncodedSCStepSource N src →
    Nonempty (ReducesDerivedStar src tgt) →
    src = tgt ∨
    DerivedTraceHead src tgt (fun mid =>
      AdminProgress N src ∨
      (Nonempty (RhoCalculus.Reduction.Reduces src mid) ∧ ReflectedPiStep N src))

/-- RF multi-step trace reflection clause: admin-progress or RF trace branch. -/
abbrev CalcBackwardRFTraceClause (N : Finset String) : Prop :=
  ∀ {src : Pattern},
    EncodedRFTraceSource N src →
      AdminProgress N src ∨
      (∃ P Q n v T,
        src = encode P n v ∧
        Nonempty (ForwardSimulation.MultiStepRF P Q) ∧
        Nonempty (ReducesDerivedStar src T) ∧
        WeakRestrictedBisimD N T (encode Q n v))

/-- Freshness-threaded non-RF admin correspondence clause used by the pre-OSLF
calculus package. -/
abbrev CalcNonRFAdminFreshClause
    (N : Finset String)
    (x : Name) (P : Process)
    (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String)
    (_hfresh : EncodingFresh P) : Prop :=
  NonRFAdminOutcome N x P nuListenerBody seedListenerBody xr yr Pr n v

abbrev CalcBackwardStepBranchSensitiveClause (N : Finset String) : Prop :=
  ∀ {src tgt : Pattern},
    EncodedSCStepSource N src →
    Nonempty (ReducesDerived src tgt) →
    AdminProgress N src ∨
    (Nonempty (RhoCalculus.Reduction.Reduces src tgt) ∧ ReflectedPiStep N src)

abbrev CalcBackwardStarBranchSensitiveClause (N : Finset String) : Prop :=
  ∀ {src tgt : Pattern},
    EncodedSCStepSource N src →
    Nonempty (ReducesDerivedStar src tgt) →
    AdminProgress N src ∨
    (src = tgt ∨
      DerivedTraceHead src tgt (fun mid =>
        Nonempty (RhoCalculus.Reduction.Reduces src mid) ∧ ReflectedPiStep N src))

abbrev CalcBackwardStarOutcomeClause (N : Finset String) : Prop :=
  ∀ {src tgt : Pattern},
    EncodedSCStepSource N src →
    Nonempty (ReducesDerivedStar src tgt) →
    WeakBackwardOutcome N src

private theorem calcRFForwardClause_mono {N Nsup : Finset String}
    (h : CalcRFForwardClause Nsup) (hsub : N ⊆ Nsup) : CalcRFForwardClause N := by
  intro P0 P1 hstep hrf hsafe n0 v0
  rcases h hstep hrf hsafe n0 v0 with ⟨T, hstar, hbisim⟩
  exact ⟨T, hstar, hbisim.mono hsub⟩

/-- Freshness-threaded umbrella re-export theorem: non-RF administrative
correspondence with explicit `EncodingFresh` hypothesis for the ν/listener path. -/
theorem nonRF_admin_correspondence_umbrella_fresh {N : Finset String}
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String) (hfresh : EncodingFresh P) :
    NonRFAdminOutcome N x P nuListenerBody seedListenerBody xr yr Pr n v :=
  full_nonRF_admin_correspondence_bidir_fresh
    (N := N) x P nuListenerBody seedListenerBody xr yr Pr n v hfresh

/-- Observation-set weakening for the freshness-threaded non-RF admin umbrella. -/
theorem nonRF_admin_correspondence_umbrella_fresh_of_obsSuperset
    {N Nsup : Finset String} (hsub : N ⊆ Nsup)
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String) (hfresh : EncodingFresh P) :
    NonRFAdminOutcome N x P nuListenerBody seedListenerBody xr yr Pr n v :=
  (nonRF_admin_correspondence_umbrella_fresh
    (N := Nsup) x P nuListenerBody seedListenerBody xr yr Pr n v hfresh).mono hsub

/-- Calculus-level non-RF administrative correspondence package with explicit
freshness threading. -/
theorem calculus_correspondence_nonRF_admin_package_fresh_umbrella
    {N : Finset String}
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String) (hfresh : EncodingFresh P) :
    NonRFAdminOutcome N x P nuListenerBody seedListenerBody xr yr Pr n v :=
  nonRF_admin_correspondence_umbrella_fresh
    (N := N) x P nuListenerBody seedListenerBody xr yr Pr n v hfresh

/-- Complete pre-OSLF calculus correspondence package:
bundles RF forward correspondence, strongest one-step backward outcomes,
strongest star-level backward partitions, and freshness-threaded non-RF
administrative correspondence into one export theorem. -/
theorem calculus_correspondence_prelude_complete_package_umbrella
    {N : Finset String}
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String) (hfresh : EncodingFresh P) :
    CalcRFForwardClause N ∧
    CalcBackwardOneStepOutcomeClause N ∧
    CalcBackwardStarPartitionClause N ∧
    NonRFAdminOutcome N x P nuListenerBody seedListenerBody xr yr Pr n v :=
  ⟨fun h hrf hsafe n0 v0 => EncodingMorphism.prop4_forward (N := N) h hrf hsafe n0 v0,
    fun hsrc hstep => weak_backward_reflection_oneStep_encodedSC hsrc hstep,
    fun hsrc hstep => weak_backward_reflection_star_encodedSC_partition hsrc hstep,
    calculus_correspondence_nonRF_admin_package_fresh_umbrella
      (N := N) x P nuListenerBody seedListenerBody xr yr Pr n v hfresh⟩

/-- User-observation disciplined non-RF admin umbrella: adds reserved-name
disjointness for the full-encode machinery. -/
theorem nonRF_admin_correspondence_umbrella_fresh_userObs
    {N : Finset String}
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String)
    (hobs : N ⊆ P.freeNames) (hfresh : EncodingFresh P) :
    Disjoint N fullEncodeReservedNames ∧
    CalcNonRFAdminFreshClause N x P nuListenerBody seedListenerBody xr yr Pr n v hfresh :=
  full_nonRF_admin_correspondence_bidir_fresh_userObs
    (N := N) x P nuListenerBody seedListenerBody xr yr Pr n v hobs hfresh

/-- Record-form pre-OSLF calculus correspondence package. This gives a stable API
interface for downstream consumers without unpacking deep conjunctions. -/
structure CalcPreludeCorrespondencePackage
    (N : Finset String)
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String) (hfresh : EncodingFresh P) : Prop where
  forward_rf : CalcRFForwardClause N
  backward_one_step : CalcBackwardOneStepOutcomeClause N
  backward_star_partition : CalcBackwardStarPartitionClause N
  nonRF_admin_fresh :
    CalcNonRFAdminFreshClause N x P nuListenerBody seedListenerBody xr yr Pr n v hfresh

/-- User-observation disciplined record package: adds reserved-name disjointness
to the pre-OSLF correspondence package without exposing giant conjunctions. -/
structure CalcPreludeUserObsPackage
    (N : Finset String)
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String) (hfresh : EncodingFresh P) : Prop where
  disjoint_reserved : Disjoint N fullEncodeReservedNames
  prelude :
    CalcPreludeCorrespondencePackage N x P nuListenerBody seedListenerBody xr yr Pr n v hfresh

/-- Canonical pre-OSLF calculus package:
user-observation disciplined correspondence package plus trace-sensitive
target-sensitive star-level backward decomposition. -/
structure CalcPreludeCanonicalPackage
    (N : Finset String)
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String) (hfresh : EncodingFresh P) : Prop where
  userObs :
    CalcPreludeUserObsPackage N x P nuListenerBody seedListenerBody xr yr Pr n v hfresh
  backward_star_trace_target_sensitive : CalcBackwardStarTraceTargetSensitiveClause N
  backward_rf_trace : CalcBackwardRFTraceClause N

/-- Constructor theorem for the record-form pre-OSLF correspondence package. -/
theorem calculus_correspondence_prelude_complete_package_struct
    {N : Finset String}
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String) (hfresh : EncodingFresh P) :
    CalcPreludeCorrespondencePackage N x P nuListenerBody seedListenerBody xr yr Pr n v hfresh := by
  rcases calculus_correspondence_prelude_complete_package_umbrella
      (N := N) x P nuListenerBody seedListenerBody xr yr Pr n v hfresh with
    ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, h4⟩

/-- Observation-set weakening for the freshness-threaded non-RF admin clause in record form. -/
theorem calcNonRFAdminFreshClause_of_obsSuperset
    {N Nsup : Finset String} (hsub : N ⊆ Nsup)
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String) (hfresh : EncodingFresh P) :
    CalcNonRFAdminFreshClause Nsup x P nuListenerBody seedListenerBody xr yr Pr n v hfresh →
    CalcNonRFAdminFreshClause N x P nuListenerBody seedListenerBody xr yr Pr n v hfresh :=
  fun h => h.mono hsub

/-- Observation-set weakening for the record-form pre-OSLF calculus correspondence package. -/
theorem calculus_correspondence_prelude_complete_package_struct_from_obsSuperset
    {N Nsup : Finset String} (hsub : N ⊆ Nsup)
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String) (hfresh : EncodingFresh P) :
    CalcPreludeCorrespondencePackage N x P nuListenerBody seedListenerBody xr yr Pr n v hfresh :=
  let hpkgSup := calculus_correspondence_prelude_complete_package_struct
    (N := Nsup) x P nuListenerBody seedListenerBody xr yr Pr n v hfresh
  { forward_rf := calcRFForwardClause_mono hpkgSup.forward_rf hsub
    backward_one_step := fun hsrc hstep =>
      (hpkgSup.backward_one_step hsrc.mono hstep).mono hsub
    backward_star_partition := fun hsrc hstep =>
      Or.imp (fun h => h.restrictObservations hsub) (fun h => h.restrictObservations hsub)
        (hpkgSup.backward_star_partition hsrc.mono hstep)
    nonRF_admin_fresh := hpkgSup.nonRF_admin_fresh.mono hsub }

/-- OSLF-morphism-shaped prelude wrapper:
extracts the forward-simulation and one-step backward-reflection components in a
pair form aligned with `LanguageMorphism`-style interfaces. -/
theorem calculus_correspondence_prelude_langMorphism_shape
    {N : Finset String}
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String) (hfresh : EncodingFresh P) :
    CalcRFForwardClause N ∧ CalcBackwardOneStepOutcomeClause N :=
  let hpkg := calculus_correspondence_prelude_complete_package_struct
    (N := N) x P nuListenerBody seedListenerBody xr yr Pr n v hfresh;
  ⟨hpkg.forward_rf, hpkg.backward_one_step⟩

/-- Observation-set weakening for the basic OSLF-morphism-shaped prelude wrapper. -/
theorem calculus_correspondence_prelude_langMorphism_shape_from_obsSuperset
    {N Nsup : Finset String} (hsub : N ⊆ Nsup)
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String) (hfresh : EncodingFresh P) :
    CalcRFForwardClause N ∧ CalcBackwardOneStepOutcomeClause N :=
  let hpkg := calculus_correspondence_prelude_complete_package_struct_from_obsSuperset
    hsub x P nuListenerBody seedListenerBody xr yr Pr n v hfresh;
  ⟨hpkg.forward_rf, hpkg.backward_one_step⟩

/-- Strengthened OSLF-morphism-shaped prelude wrapper:
extracts forward simulation, one-step backward outcomes, and the
trace-sensitive+target-sensitive star decomposition endpoint. -/
theorem calculus_correspondence_prelude_langMorphism_shape_trace_sensitive
    {N : Finset String}
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String) (hfresh : EncodingFresh P) :
    CalcRFForwardClause N ∧
    CalcBackwardOneStepOutcomeClause N ∧
    CalcBackwardStarTraceTargetSensitiveClause N :=
  let hpkg := calculus_correspondence_prelude_complete_package_struct
    (N := N) x P nuListenerBody seedListenerBody xr yr Pr n v hfresh;
  ⟨hpkg.forward_rf, hpkg.backward_one_step,
    fun hsrc hstep =>
      weak_backward_reflection_star_encodedSC_partition_trace_sensitive_target_sensitive hsrc hstep⟩

/-- Branch-sensitive OSLF-morphism-shaped prelude wrapper:
extracts forward simulation plus constructor-sensitive one-step and star
backward decomposition endpoints over `EncodedSCStepSource`. -/
theorem calculus_correspondence_prelude_langMorphism_shape_branch_sensitive
    {N : Finset String}
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String) (hfresh : EncodingFresh P) :
    CalcRFForwardClause N ∧
    CalcBackwardStepBranchSensitiveClause N ∧
    CalcBackwardStarBranchSensitiveClause N :=
  let hpkg := calculus_correspondence_prelude_complete_package_struct
    (N := N) x P nuListenerBody seedListenerBody xr yr Pr n v hfresh;
  ⟨hpkg.forward_rf,
    fun hsrc hstep => weak_backward_reflection_step_encodedSC_branch_sensitive hsrc hstep,
    fun hsrc hstep => weak_backward_reflection_star_encodedSC_branch_sensitive hsrc hstep⟩

/-- Branch-sensitive OSLF-morphism-shaped prelude wrapper with outcome endpoint. -/
theorem calculus_correspondence_prelude_langMorphism_shape_branch_sensitive_outcome
    {N : Finset String}
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String) (hfresh : EncodingFresh P) :
    CalcRFForwardClause N ∧
    CalcBackwardStepBranchSensitiveClause N ∧
    CalcBackwardStarOutcomeClause N :=
  let hpkg := calculus_correspondence_prelude_complete_package_struct
    (N := N) x P nuListenerBody seedListenerBody xr yr Pr n v hfresh;
  ⟨hpkg.forward_rf,
    fun hsrc hstep => weak_backward_reflection_step_encodedSC_branch_sensitive hsrc hstep,
    fun hsrc hstep => weak_backward_reflection_star_encodedSC_from_branch_sensitive hsrc hstep⟩

/-- Observation-set weakening for the branch-sensitive morphism-shaped prelude wrapper. -/
theorem calculus_correspondence_prelude_langMorphism_shape_branch_sensitive_from_obsSuperset
    {N Nsup : Finset String} (hsub : N ⊆ Nsup)
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String) (hfresh : EncodingFresh P) :
    CalcRFForwardClause N ∧
    CalcBackwardStepBranchSensitiveClause N ∧
    CalcBackwardStarBranchSensitiveClause N :=
  ⟨calcRFForwardClause_mono
      (calculus_correspondence_prelude_langMorphism_shape_branch_sensitive
        (N := Nsup) x P nuListenerBody seedListenerBody xr yr Pr n v hfresh).1 hsub,
    fun hsrc hstep =>
      weak_backward_reflection_step_encodedSC_branch_sensitive_of_obsSuperset hsub hsrc.mono hstep,
    fun hsrc hstep =>
      weak_backward_reflection_star_encodedSC_branch_sensitive_of_obsSuperset hsub hsrc.mono hstep⟩

/-- Observation-set weakening for the branch-sensitive prelude wrapper with outcome endpoint. -/
theorem calculus_correspondence_prelude_langMorphism_shape_branch_sensitive_outcome_from_obsSuperset
    {N Nsup : Finset String} (hsub : N ⊆ Nsup)
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String) (hfresh : EncodingFresh P) :
    CalcRFForwardClause N ∧
    CalcBackwardStepBranchSensitiveClause N ∧
    CalcBackwardStarOutcomeClause N :=
  ⟨calcRFForwardClause_mono
      (calculus_correspondence_prelude_langMorphism_shape_branch_sensitive_outcome
        (N := Nsup) x P nuListenerBody seedListenerBody xr yr Pr n v hfresh).1 hsub,
    fun hsrc hstep =>
      weak_backward_reflection_step_encodedSC_branch_sensitive_of_obsSuperset hsub hsrc.mono hstep,
    fun hsrc hstep =>
      weak_backward_reflection_star_encodedSC_from_branch_sensitive_of_obsSuperset
        hsub hsrc.mono hstep⟩

/-- Observation-set weakening for the strengthened morphism-shaped prelude wrapper. -/
theorem calculus_correspondence_prelude_langMorphism_shape_trace_sensitive_from_obsSuperset
    {N Nsup : Finset String} (hsub : N ⊆ Nsup)
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String) (hfresh : EncodingFresh P) :
    CalcRFForwardClause N ∧
    CalcBackwardOneStepOutcomeClause N ∧
    CalcBackwardStarTraceTargetSensitiveClause N :=
  let hPkgSup := calculus_correspondence_prelude_langMorphism_shape_trace_sensitive
    (N := Nsup) x P nuListenerBody seedListenerBody xr yr Pr n v hfresh;
  ⟨calcRFForwardClause_mono hPkgSup.1 hsub,
    fun hsrc hstep => (hPkgSup.2.1 hsrc.mono hstep).mono hsub,
    fun hsrc hstep =>
      weak_backward_reflection_star_encodedSC_partition_trace_sensitive_target_sensitive_of_obsSuperset
        hsub hsrc.mono hstep⟩

/-- User-observation disciplined prelude package:
if observations are restricted to user free names (`N ⊆ fn(P)`), then
freshness excludes all reserved full-encode channels/seeds from `N`, and the
full pre-OSLF calculus correspondence package still holds. -/
theorem calculus_correspondence_prelude_complete_package_userObs
    {N : Finset String}
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String)
    (hobs : N ⊆ P.freeNames) (hfresh : EncodingFresh P) :
    Disjoint N fullEncodeReservedNames ∧
    (CalcRFForwardClause N ∧
      CalcBackwardOneStepOutcomeClause N ∧
      CalcBackwardStarPartitionClause N ∧
      NonRFAdminOutcome N x P nuListenerBody seedListenerBody xr yr Pr n v) :=
  ⟨obs_disjoint_reserved_of_subset_freeNames (P := P) (N := N) hobs hfresh,
    calculus_correspondence_prelude_complete_package_umbrella
      (N := N) x P nuListenerBody seedListenerBody xr yr Pr n v hfresh⟩

/-- Record-form user-observation disciplined prelude package. -/
theorem calculus_correspondence_prelude_complete_package_userObs_struct
    {N : Finset String}
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String)
    (hobs : N ⊆ P.freeNames) (hfresh : EncodingFresh P) :
    CalcPreludeUserObsPackage N x P nuListenerBody seedListenerBody xr yr Pr n v hfresh :=
  ⟨obs_disjoint_reserved_of_subset_freeNames (P := P) (N := N) hobs hfresh,
    calculus_correspondence_prelude_complete_package_struct
      (N := N) x P nuListenerBody seedListenerBody xr yr Pr n v hfresh⟩

/-- Observation-set weakening for the record-form user-observation disciplined prelude package. -/
theorem calculus_correspondence_prelude_complete_package_userObs_struct_from_obsSuperset
    {N Nsup : Finset String} (hsub : N ⊆ Nsup)
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String)
    (hobsSup : Nsup ⊆ P.freeNames) (hfresh : EncodingFresh P) :
    CalcPreludeUserObsPackage N x P nuListenerBody seedListenerBody xr yr Pr n v hfresh :=
  ⟨obs_disjoint_reserved_of_subset_freeNames (P := P) (N := N) (hsub.trans hobsSup) hfresh,
    calculus_correspondence_prelude_complete_package_struct_from_obsSuperset
      hsub x P nuListenerBody seedListenerBody xr yr Pr n v hfresh⟩

/-- Single-entry user-observation + language-morphism-shaped export. -/
theorem calculus_correspondence_prelude_userObs_langMorphism_shape
    {N : Finset String}
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String)
    (hobs : N ⊆ P.freeNames) (hfresh : EncodingFresh P) :
    Disjoint N fullEncodeReservedNames ∧
    CalcRFForwardClause N ∧ CalcBackwardOneStepOutcomeClause N :=
  let hpkg := calculus_correspondence_prelude_complete_package_userObs_struct
    (N := N) x P nuListenerBody seedListenerBody xr yr Pr n v hobs hfresh;
  ⟨hpkg.disjoint_reserved, hpkg.prelude.forward_rf, hpkg.prelude.backward_one_step⟩

/-- Observation-set weakening for the single-entry user-observation
language-morphism-shaped export. -/
theorem calculus_correspondence_prelude_userObs_langMorphism_shape_from_obsSuperset
    {N Nsup : Finset String} (hsub : N ⊆ Nsup)
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String)
    (hobsSup : Nsup ⊆ P.freeNames) (hfresh : EncodingFresh P) :
    Disjoint N fullEncodeReservedNames ∧
    CalcRFForwardClause N ∧ CalcBackwardOneStepOutcomeClause N :=
  let hpkg := calculus_correspondence_prelude_complete_package_userObs_struct_from_obsSuperset
    hsub x P nuListenerBody seedListenerBody xr yr Pr n v hobsSup hfresh;
  ⟨hpkg.disjoint_reserved, hpkg.prelude.forward_rf, hpkg.prelude.backward_one_step⟩

/-- Single strongest pre-OSLF calculus export:
bundles user-observation disciplined correspondence with the trace-sensitive
target-sensitive star-level backward decomposition endpoint. -/
theorem calculus_correspondence_prelude_canonical_package
    {N : Finset String}
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String)
    (hobs : N ⊆ P.freeNames) (hfresh : EncodingFresh P) :
    CalcPreludeCanonicalPackage N x P nuListenerBody seedListenerBody xr yr Pr n v hfresh :=
  ⟨calculus_correspondence_prelude_complete_package_userObs_struct
      (N := N) x P nuListenerBody seedListenerBody xr yr Pr n v hobs hfresh,
    fun hsrc hstep =>
      weak_backward_reflection_star_encodedSC_partition_trace_sensitive_target_sensitive hsrc hstep,
    fun hsrc => weak_backward_reflection_trace_encodedRF hsrc⟩

/-- Observation-set weakening for the canonical pre-OSLF calculus package. -/
theorem calculus_correspondence_prelude_canonical_package_from_obsSuperset
    {N Nsup : Finset String} (hsub : N ⊆ Nsup)
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String)
    (hobsSup : Nsup ⊆ P.freeNames) (hfresh : EncodingFresh P) :
    CalcPreludeCanonicalPackage N x P nuListenerBody seedListenerBody xr yr Pr n v hfresh :=
  ⟨calculus_correspondence_prelude_complete_package_userObs_struct_from_obsSuperset
      hsub x P nuListenerBody seedListenerBody xr yr Pr n v hobsSup hfresh,
    fun hsrc hstep =>
      weak_backward_reflection_star_encodedSC_partition_trace_sensitive_target_sensitive_of_obsSuperset
        hsub hsrc.mono hstep,
    fun hsrc => weak_backward_reflection_trace_encodedRF hsrc⟩

/-- Canonical single-theorem pre-OSLF export (flattened form). -/
theorem calculus_correspondence_prelude_canonical_package_flat
    {N : Finset String}
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String)
    (hobs : N ⊆ P.freeNames) (hfresh : EncodingFresh P) :
    Disjoint N fullEncodeReservedNames ∧
    CalcRFForwardClause N ∧
    CalcBackwardOneStepOutcomeClause N ∧
    CalcBackwardStarTraceTargetSensitiveClause N ∧
    CalcBackwardRFTraceClause N ∧
    CalcNonRFAdminFreshClause N x P nuListenerBody seedListenerBody xr yr Pr n v hfresh :=
  let hcanon := calculus_correspondence_prelude_canonical_package
    (N := N) x P nuListenerBody seedListenerBody xr yr Pr n v hobs hfresh;
  ⟨hcanon.userObs.disjoint_reserved, hcanon.userObs.prelude.forward_rf,
    hcanon.userObs.prelude.backward_one_step, hcanon.backward_star_trace_target_sensitive,
    hcanon.backward_rf_trace, hcanon.userObs.prelude.nonRF_admin_fresh⟩

/-- Observation-set weakening for the canonical flattened pre-OSLF export. -/
theorem calculus_correspondence_prelude_canonical_package_flat_from_obsSuperset
    {N Nsup : Finset String} (hsub : N ⊆ Nsup)
    (x : Name) (P : Process) (nuListenerBody seedListenerBody : Pattern)
    (xr yr : Name) (Pr : Process) (n v : String)
    (hobsSup : Nsup ⊆ P.freeNames) (hfresh : EncodingFresh P) :
    Disjoint N fullEncodeReservedNames ∧
    CalcRFForwardClause N ∧
    CalcBackwardOneStepOutcomeClause N ∧
    CalcBackwardStarTraceTargetSensitiveClause N ∧
    CalcBackwardRFTraceClause N ∧
    CalcNonRFAdminFreshClause N x P nuListenerBody seedListenerBody xr yr Pr n v hfresh :=
  let hcanon := calculus_correspondence_prelude_canonical_package_from_obsSuperset
    hsub x P nuListenerBody seedListenerBody xr yr Pr n v hobsSup hfresh;
  ⟨hcanon.userObs.disjoint_reserved, hcanon.userObs.prelude.forward_rf,
    hcanon.userObs.prelude.backward_one_step, hcanon.backward_star_trace_target_sensitive,
    hcanon.backward_rf_trace, hcanon.userObs.prelude.nonRF_admin_fresh⟩

/-- CI canary for the strongest canonical pre-OSLF export. -/
theorem calculus_correspondence_prelude_canonical_package_canary_nil :
    CalcPreludeCanonicalPackage (∅ : Finset String)
      "x" .nil rhoNil rhoNil "ns_x" "_drop" .nil "n_init" "v_init" encodingFresh_nil :=
  calculus_correspondence_prelude_canonical_package "x" .nil rhoNil rhoNil
    "ns_x" "_drop" .nil "n_init" "v_init" (Finset.empty_subset _) encodingFresh_nil

/-- User-observation hygiene (general reserved-name form):
under `N ⊆ fn(P)` and `EncodingFresh P`, any reserved full-encode name is
excluded from observations. -/
theorem userObs_excludes_reserved_name_of_encodingFresh
    {N : Finset String} {P : Process} {r : String}
    (hobs : N ⊆ P.freeNames) (hfresh : EncodingFresh P)
    (hr : r ∈ fullEncodeReservedNames) : r ∉ N :=
  reserved_notin_obs_of_subset_freeNames (P := P) (N := N) (r := r) hobs hfresh hr

/-- User-observation hygiene corollary for `ns_z`. -/
theorem userObs_excludes_ns_z_of_encodingFresh
    {N : Finset String} {P : Process}
    (hobs : N ⊆ P.freeNames) (hfresh : EncodingFresh P) : "ns_z" ∉ N :=
  ns_z_notin_obs_of_subset_freeNames (P := P) (N := N) hobs hfresh

set_option backward.isDefEq.respectTransparency false in
/-- User-observation hygiene corollary for `n_init`. -/
theorem userObs_excludes_n_init_of_encodingFresh
    {N : Finset String} {P : Process}
    (hobs : N ⊆ P.freeNames) (hfresh : EncodingFresh P) : "n_init" ∉ N :=
  userObs_excludes_reserved_name_of_encodingFresh hobs hfresh (by simp [fullEncodeReservedNames])

set_option backward.isDefEq.respectTransparency false in
/-- User-observation hygiene corollary for `v_init`. -/
theorem userObs_excludes_v_init_of_encodingFresh
    {N : Finset String} {P : Process}
    (hobs : N ⊆ P.freeNames) (hfresh : EncodingFresh P) : "v_init" ∉ N :=
  userObs_excludes_reserved_name_of_encodingFresh hobs hfresh (by simp [fullEncodeReservedNames])

set_option backward.isDefEq.respectTransparency false in
/-- User-observation hygiene corollary for `ns_x`. -/
theorem userObs_excludes_ns_x_of_encodingFresh
    {N : Finset String} {P : Process}
    (hobs : N ⊆ P.freeNames) (hfresh : EncodingFresh P) : "ns_x" ∉ N :=
  userObs_excludes_reserved_name_of_encodingFresh hobs hfresh (by simp [fullEncodeReservedNames])

set_option backward.isDefEq.respectTransparency false in
/-- User-observation hygiene corollary for `ns_seed`. -/
theorem userObs_excludes_ns_seed_of_encodingFresh
    {N : Finset String} {P : Process}
    (hobs : N ⊆ P.freeNames) (hfresh : EncodingFresh P) : "ns_seed" ∉ N :=
  userObs_excludes_reserved_name_of_encodingFresh hobs hfresh (by simp [fullEncodeReservedNames])

/-- Bundled user-observation hygiene result for all concrete reserved
full-encode names/channels. -/
theorem userObs_excludes_all_reserved_of_encodingFresh
    {N : Finset String} {P : Process}
    (hobs : N ⊆ P.freeNames) (hfresh : EncodingFresh P) :
    "n_init" ∉ N ∧ "v_init" ∉ N ∧ "ns_x" ∉ N ∧ "ns_z" ∉ N ∧ "ns_seed" ∉ N :=
  ⟨userObs_excludes_n_init_of_encodingFresh hobs hfresh,
    userObs_excludes_v_init_of_encodingFresh hobs hfresh,
    userObs_excludes_ns_x_of_encodingFresh hobs hfresh,
    userObs_excludes_ns_z_of_encodingFresh hobs hfresh,
    userObs_excludes_ns_seed_of_encodingFresh hobs hfresh⟩

/-- Fully general backward-simulation endpoint (calculus API wrapper):
refl, admin-progress, or reflected π-step branch with explicit head/tail trace. -/
theorem calculus_backward_simulation_full_general
    {N : Finset String} {src tgt : Pattern}
    (hsrc : EncodedSCStepSource N src)
    (hstep : Nonempty (ReducesDerivedStar src tgt)) :
    src = tgt ∨
    AdminProgress N src ∨
    DerivedTraceHead src tgt (fun mid =>
      Nonempty (RhoCalculus.Reduction.Reduces src mid) ∧ ReflectedPiStep N src) :=
  weak_backward_full_simulation_encodedSC hsrc hstep

/-- Encoded-source specialization of `calculus_backward_simulation_full_general`. -/
theorem calculus_backward_simulation_full_general_encode
    {N : Finset String} {P : Process} {n v : String} {tgt : Pattern}
    (hsrc : EncodedSCStepSource N (encode P n v))
    (hstep : Nonempty (ReducesDerivedStar (encode P n v) tgt)) :
    encode P n v = tgt ∨
    AdminProgress N (encode P n v) ∨
    DerivedTraceHead (encode P n v) tgt (fun mid =>
      Nonempty (RhoCalculus.Reduction.Reduces (encode P n v) mid) ∧
      ReflectedPiStep N (encode P n v)) :=
  weak_backward_full_simulation_encode hsrc hstep

/-- Full encoded-source weak correspondence package:
bundles RF forward simulation and full backward star decomposition in one theorem. -/
theorem calculus_weak_correspondence_full_encode
    {N : Finset String} {P P' : Process} {n v : String} {tgt : Pattern}
    (hforward : ForwardSimulation.MultiStepRF P P')
    (hrf : ForwardSimulation.RestrictionFree P)
    (hsafe : ForwardSimulation.MultiCommSafe hforward)
    (hsrc : EncodedSCStepSource N (encode P n v))
    (hstep : Nonempty (ReducesDerivedStar (encode P n v) tgt)) :
    (∃ T, Nonempty (ReducesStar (encode P n v) T) ∧
      WeakRestrictedBisim N T (encode P' n v)) ∧
    (encode P n v = tgt ∨
      AdminProgress N (encode P n v) ∨
      DerivedTraceHead (encode P n v) tgt (fun mid =>
        Nonempty (RhoCalculus.Reduction.Reduces (encode P n v) mid) ∧
        ReflectedPiStep N (encode P n v))) :=
  ⟨EncodingMorphism.forward_multi_step_bisim hforward hrf hsafe n v,
    calculus_backward_simulation_full_general_encode hsrc hstep⟩

/-- Design-boundary corollary:
the non-empty seed-listener observation set `{ns_z}` cannot satisfy user-observation
discipline (`N ⊆ fn(P)`) under `EncodingFresh P`. -/
theorem seed_listener_nonempty_obs_not_userScoped
    {P : Process} (hfresh : EncodingFresh P) :
    ¬ (({ "ns_z" } : Finset String) ⊆ P.freeNames) :=
  not_obs_subset_singleton_ns_z_of_encodingFresh (P := P) hfresh

/-- General singleton reserved-name boundary wrapper in the calculus API. -/
theorem userObs_singleton_reserved_not_userScoped
    {P : Process} {r : String}
    (hfresh : EncodingFresh P) (hr : r ∈ fullEncodeReservedNames) :
    ¬ (({ r } : Finset String) ⊆ P.freeNames) :=
  not_obs_subset_singleton_reserved_of_encodingFresh (P := P) (r := r) hfresh hr

/-- Strict-superset regression for the freshness-threaded seed-listener canary. -/
theorem nonRF_admin_seed_canary_nonempty_from_fresh_umbrella_obs_superset_regression :
    WeakBackwardOutcome ({ "ns_z", "aux" } : Finset String)
      (rhoPar (nameServer "ns_x" "ns_z" "v_init" "ns_seed")
        (.apply "PInput" [.fvar "ns_z", .lambda none rhoNil])) →
    WeakBackwardOutcome ({ "ns_z" } : Finset String)
      (rhoPar (nameServer "ns_x" "ns_z" "v_init" "ns_seed")
        (.apply "PInput" [.fvar "ns_z", .lambda none rhoNil])) :=
  fun h => h.mono (by intro x hx; simp at hx ⊢; exact Or.inl hx)

end Mettapedia.Languages.ProcessCalculi.PiCalculus
