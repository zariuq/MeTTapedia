module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceEmission
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedReceiptReplies
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceLimits
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPathControls
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedProviderCodes
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedBoundedPositions
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveListings
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveEditControls
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedNestedEmission
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedFibreEmission
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedIndexedRecovery
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedHeaderBinders

/-!
# Proof-bearing providers for ordered interpretation

Use `CertifiedStages.Inference.family` on a selected assembly. An
assignment and depth budget specify the search in `Family.query`.
`Family.discover_iff` characterizes all returned receipts at that
budget. `Family.returns` gives the compiled judgment tree and
`source_site` recovers declaration ownership and formation. The
pattern model interprets terms at native scopes. A primitive claim
requires support from the chosen gate.

`Family.replies` keeps each provider occurrence in native order.
`Family.erase` recovers the ordered reader exactly. `transport_iff`,
`Acts.factor` and `emitted` cover receipt changes, factorization and
the two issued operational programs. `Carries.positions_iff` states
the exact reflection requirement for preserving all positions of
a key. `Carries.survives` needs only proof transport and insertion.

The checked module in `Inference.Example` exhibits replacement,
renaming, growth and merging of proof sites. See `programs`,
`two_derivations`, `same_value`, `local_difference`, `all_rows`
and `different_proof`.

`selectedSteps` reads the installed program with a choice of primitive
semantics. `Steps.recovery` characterizes all dependent derivations
recovered from some stage on. It requires assignments supported on
the formal names and scoped at each occurrence. `Example.hidden_assignment`
exhibits an instance outside that class. `Paths.Mode.test_iff` treats
steps, typed chains, equations and stable apartness.

`Numeric.verify_iff` compares the numerical checker with replay through
the dependent signature. See `Numeric.decidable`, `Numeric.enumerable`
and `Numeric.fixed` for the effective boundary. `Numeric.provider_computable`
exposes the ordered tuples to further primitive checks. Their hypotheses
concern the compiled telescope, object data, policy, requests and
external relations. Source parsing is separately certified.

`Bounded.issued_system` installs one written module with one rewrite
and one inference. Its external tuples and primitive graph are
decidable. The judgment represents every recursively enumerable
predicate as a section. See `Bounded.universal`, `Bounded.undecidable`,
`Bounded.no_effective_cutoff`, `Bounded.no_trial_cutoff` and
`Bounded.alternatives`. The two cutoff results cover both exhaustive
receipt generation and the actual ordered interpreter tracked by
`Numeric.trials_computable`.

Use `Primitive.install` to retain primitive offers and positions in
each record. `Primitive.Catalog.replay_iff` recovers the original
dependent proof. `Primitive.recovery` and `Primitive.coverage` explain
which records the numerical schedule finds. `Primitive.extending`
also preserves original offer positions with a supplied prefix.
`Primitive.Codes.records_computable` tracks the complete listing.

For a fixed operational program and external environment,
`Primitive.through` reduces a new interpretation check after a
receiving supply edit to comparing the selected proofs at the proposed
positions. `Primitive.tracks_iff` distinguishes this comparison from
following a particular insertion history. See `Crossing.ambiguous`
and `Transfers.changed` in the same namespace.

The two `Primitive.Transfers` installations use all four primitive
conditions and three independent path choices. See `from_search`,
`moved`, `retained`, `rejects`, `programs` and `generated_programs`.
For a checked single-query rule with aligned candidate slots,
`Primitive.Acts.proofs_iff` characterizes preservation of full query
tags by a condition local to the tuples identified by the image.
`Primitive.Bags` gives two installed examples of such collisions,
with opposite verdicts. See `counts`, `retained` and `programs`.

`Primitive.TypedRows.publish` reads the actual issued tuples as
dependent calls. Both declarations, their particular proof logs
and the interpretation are checked. The target key includes the
instantiated field sorts, in telescope order. `TypedRows.resolve`
recovers the original global ordinal and both proof logs from a
local table rank. See `locate`, `verified`, `primitive` and `visible`
in that namespace. If the two proof systems also share declaration
occurrences, `selectProofs` checks their positions and `selected_sites`
transports the comparison. For non-direct images, `TypedRows.recover_image`
and `TypedRows.compose` use the chosen dependent grafting plan.

`Primitive.Indexed` supplies a checked one-to-two-field image of
three authored proof receipts. See `published`, `declarations`,
`split`, `proof_positions`, `decision`, `conflict`, `retrieved` and
`same_table`. `Primitive.FixedHeader.discrepancy` distinguishes typing
at a fixed header from agreement with the actual dependent row indices.
The binder cases `alpha`, `unresolved`, `escaping` and `separation`
check the native scoped terms and their instantiated headers.
-/
