module

public import Mettapedia.GSLT.ProofPlans.Plan
public import Mettapedia.GSLT.ProofPlans.Contexts
public import Mettapedia.GSLT.ProofPlans.Fixture
public import Mettapedia.GSLT.ProofPlans.Derivations
public import Mettapedia.GSLT.ProofPlans.Execution
public import Mettapedia.GSLT.ProofPlans.Search
public import Mettapedia.GSLT.ProofPlans.ProofStrategy
public import Mettapedia.GSLT.ProofPlans.Composition
public import Mettapedia.GSLT.ProofPlans.Concurrent
public import Mettapedia.GSLT.ProofPlans.Transforms
public import Mettapedia.GSLT.ProofPlans.Generalization
public import Mettapedia.GSLT.ProofPlans.Evidence
public import Mettapedia.GSLT.ProofPlans.WorkPlans

/-!
# Proof plans as partial programs

A proof plan is a derivation with holes: its holes are its obligations, and
its completion space is the set of complete derivations obtained by
discharging them.  For a validated proof definition, plans are
`OpenDerivation`s, the operations of the definition's derivation clone.

* `ProofPlans.Plan`: plans of a multisorted clone; completion spaces,
  refinement, the generalization order, the most general and the closed plans,
  clone algebras (fill-and-resume) and truth assignments (soundness).
* `ProofPlans.Contexts`: injectivity of the wire erasure of open derivations;
  raw closed proofs as raw open proofs.
* `ProofPlans.Fixture`: a validated kernel, a method library with its
  elaboration, an unsound library, and a two-bit calculus, with independent
  truth assignments.
* `ProofPlans.Derivations`: completions are discharges; plan soundness for
  untrusted artifacts, for semantics and through elaboration.
* `ProofPlans.Execution`: incremental execution is fill-and-resume, with the
  recorded context, purity and termination each shown necessary; costs.
* `ProofPlans.Search`: budgeted backward-chaining plan search with authority
  outcomes; exhaustion is incomplete, never refuted.
* `ProofPlans.ProofStrategy` checks proposals from recursive questions and
  gives a complete reference search under eventual coverage of the scoped
  operation vocabulary.
* `ProofPlans.Composition`: plan networks; joint completion is a global
  section; pairwise-compatible plans that fail jointly; holonomy.
* `ProofPlans.Concurrent`: sparse edits, shared parameter agreement and
  order-independent substitution at distinct premise occurrences.
* `ProofPlans.Transforms`: anti-unification, abduction, blending and bypass,
  with what each preserves and a naive variant that loses it.
* `ProofPlans.Generalization`: least general generalization, sharing one
  obligation across repeated erasure pairs, and its instance of the linear
  anti-unification.
* `ProofPlans.Evidence`: evidence records as a readout; ranking without
  substitution; provenance and double counting.
* `ProofPlans.WorkPlans`: plans whose steps act; what receipts must provide.
-/

@[expose] public section
