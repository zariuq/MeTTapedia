module

public import Mettapedia.GSLT.Core.ReproducibleBuild
public import Mettapedia.GSLT.ReproducibleBuild.Composition
public import Mettapedia.GSLT.ReproducibleBuild.CertifiedPlanning
public import Mettapedia.GSLT.ReproducibleBuild.Hosting
public import Mettapedia.GSLT.ReproducibleBuild.GSLTIL
public import Mettapedia.GSLT.ReproducibleBuild.OSLF
public import Mettapedia.GSLT.ReproducibleBuild.TrajectoryReplay
public import Mettapedia.GSLT.ReproducibleBuild.HattaProfile
public import Mettapedia.GSLT.ReproducibleBuild.ReplayInstances
public import Mettapedia.GSLT.ReproducibleBuild.RecursiveVerifiability
public import Mettapedia.GSLT.ReproducibleBuild.DiverseDoubleCompiling
public import Mettapedia.GSLT.ReproducibleBuild.DiverseDoubleCompilingHosting
public import Mettapedia.GSLT.ReproducibleBuild.Legibility
public import Mettapedia.GSLT.ReproducibleBuild.Feasibility
public import Mettapedia.GSLT.ReproducibleBuild.DynamicLinkProvenance
public import Mettapedia.GSLT.ReproducibleBuild.Coverage

/-!
# Reproducible builds and transformation integrity

This umbrella collects the dependency-minimal relational core and its
composition, certified-planning, two-sided-hosting, relational GSLT-IL, and
OSLF operational-correspondence bridges, together with source-scoped
trajectory replay and the theorem-backed Hatta R1--R5 profile.
Prime DAG replay is an instance of that boundary. The HE derivation-local
state-free instance replays LeaTTa's interpreter and is built with the
optional LeaTTa integration (`ReproducibleBuild.LeaTTaReplayInstance`).
Recursive verifiability is proved only for current modifications carrying a
protected map of the complete R1--R5 certificate family.
Observer-indexed audit legibility is ordered by sufficient views and actual
permitted verification plans; hierarchical rank is an attained readout, not
an intrinsic property of a transformation or a proxy for attestation.
R7 verification plans retain exact checked occurrences, WorkSpan, and
retained-evidence storage; sampled, selective, and full coverage have distinct
conclusions, and resource feasibility remains independent of semantics and
current attestation.
Dynamic-link routes retain ordered, machine-readable provenance while
relational interoperability remains distinct from functional representation,
global ledger gluing, and external legal adjudication.
The R1--R7 coverage matrix contains actual positive and negative proof terms
and records each row's attribution and premise boundary.
-/

@[expose] public section
