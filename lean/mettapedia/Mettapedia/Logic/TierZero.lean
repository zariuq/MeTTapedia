module

public import Mettapedia.Logic.TierZero.Kernel
public import Mettapedia.Logic.TierZero.Dataflow
public import Mettapedia.Logic.TierZero.Rights
public import Mettapedia.Logic.TierZero.Extension
public import Mettapedia.Logic.TierZero.Hilbert
public import Mettapedia.Logic.TierZero.Criteria
public import Mettapedia.Logic.TierZero.ProofReconstruction
public import Mettapedia.Logic.TierZero.ComputedConversion
public import Mettapedia.Logic.TierZero.ContextualInstantiation
public import Mettapedia.Logic.TierZero.ComputedConversionControls
public import Mettapedia.Logic.TierZero.PresentationPushout
public import Mettapedia.Logic.TierZero.FiniteTranslations
public import Mettapedia.Logic.TierZero.WitnessGraph
public import Mettapedia.Logic.TierZero.LeastProofSlice
public import Mettapedia.Logic.TierZero.DeclarationSlice
public import Mettapedia.Logic.TierZero.ScopedOptions
public import Mettapedia.Logic.TierZero.ScopedSpecialization
public import Mettapedia.Logic.TierZero.AuthoredAgenda
public import Mettapedia.Logic.TierZero.AuthoredEvaluation
public import Mettapedia.Logic.TierZero.OverlayEpoch
public import Mettapedia.Logic.TierZero.OverlayRebase
public import Mettapedia.Logic.TierZero.InterpretationFiring
public import Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraphImports

/-!
# MeTTa Prime's tier-0 kernel built from steps

* `TierZero.Kernel`: presentations, declarative derivability, the checker of topologically ordered
  proofs, and the step machine of the sequential kernel; soundness, completeness, determinism, and
  machine = checker.
* `TierZero.Dataflow`: the dataflow kernel; every schedule that stops ends at the valid nodes, and
  it accepts exactly the derivable judgments, as the sequential kernel does.
* `TierZero.Rights`: only kernel steps make theorems when the kernel's obligations are private; the
  forgery when clients may write them.
* `TierZero.Extension`: an accepted claim added as a rule is conservative (fresh names make the
  renamings that instantiate it).
* `TierZero.Hilbert`: Foundation's intuitionistic and classical Hilbert calculi as presentations,
  with the kernel adequate to the library's own provability.
* `TierZero.Criteria`: the naturalness criteria measured on the kernel's steps: parts used,
  what keep and the full read buy, Bennett weakness and Goertzel's counting weakness of the
  schedule constraints.
* `ContextualInstantiation`: instantiating an unknown that stands for a term with a scope is what the scope
  clauses compute (a lift, then one instantiation per variable it depends on), and it does not depend on the
  names of bound variables. It is the meaning a kernel with framework binders must give its substitution.
* `ComputedConversion`: a conversion that a checker decides by running declared computation rules is a
  derivation of the conversion judgment, of size linear in the run. A checker whose strategy is not
  trusted can only fail to answer. A conversion that needs typing is not a relation on terms.
* `PresentationTransport` and `PresentationPushout` characterize contextual translations,
  restriction of closed theories, and conservative attachment at an explicit interface.
* `FiniteTranslations` decides preservation and reflection on finite presentations and
  lists precisely the closed source theories that do not expand.
* `WitnessGraph` relates the entire verdict and ordered parent graph of a witnessed proof
  to the tier-zero walk.
* `ScopedOptions` compares scoped proof graphs, uncached goal frames, scheduled dataflow,
  and specialized ground Transform firings. It includes open-judgment equivalences,
  ordered physical receipts, guest adequacy and a separation by proof-sharing cost.
* `AuthoredAgenda` generates an agenda machine from licensed inference clauses.
  `AuthoredEvaluation` compares strict-position declarations with generated value guards.
  `TransactionalControl` relates finite first-success plans to occurrence commits,
  including rollback, sequential composition and the exact-row Transform step.
* `Adequacy.HOLLightTransport` gives two-sided GSLT translations for HOL Light
  inference receipts on scoped graphs, finite flat programs and completed frame calls.
  `HOLLightNativeReplay` connects these to recorded OCaml proofs and native HOLR replay
  within a fixed signature. `HOLLightMetagraphImports` checks theory-indexed proof ports,
  local assumptions, provenance-bearing declaration uses and authorized library citations.
* `ScopedProofSearch` returns replayable scripts from proposed witnesses, with completeness
  relative to the provider and path budget. `ResumableControl` proves private suspension,
  first-success replay, and rejection of competing stale publications.
* `InterpretationFiring` realizes consequence-preserving interpretations by persistent
  Transform reads. The composed and staged routes agree on their final publication.
-/

@[expose] public section
