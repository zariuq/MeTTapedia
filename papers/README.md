# MeTTapedia Papers & Literature

## Directory Structure

### `./` — MeTTapedia project papers (our work)
| File | Topic |
|------|-------|
| [The price of being predictable](PriceOfBeingPredictable.pdf) · [TeX](PriceOfBeingPredictable.tex) | How often can somebody who sees or predicts what you believe make you change your mind? A small game with exact numbers, and two ways to stop it: a hidden coin toss, and a crowd that disagrees openly. |
| [Agency under observation](AgencyUnderObservation.pdf) · [TeX](AgencyUnderObservation.tex) | How much more often must an agent revise its view when others can see part of it? What must memory retain after a disclosure is withdrawn? |
| [The price of coherence](PriceOfCoherence.pdf) · [TeX](PriceOfCoherence.tex) | How many changes does it take to keep answers consistent as new constraints arrive? The note compares definite answers, randomized choices and degrees of belief. |
| `wm-pln-book_v3.tex` / `_v3_oruzi.tex` | World Model Calculus book (main deliverable) |
| `nuPLN_v1.pdf` | nuPLN: next-generation PLN |
| `xiPLN.pdf` | ξPLN: PLN with imprecise probabilities |
| `PLN-kNN-NB.pdf` | PLN ↔ kNN / Naive Bayes bridge |
| [From rewrite rules to behavioral types](OSLF.pdf) · [TeX](OSLF.tex) | Executable OSLF in [CeTTa](https://github.com/zariuq/CeTTa/blob/2db69bfab3320ca5dfa77a7e2c5062777a4f76eb/docs/oslf.txt) and Lean. [Run the examples](../lean/mettapedia/Mettapedia/OSLF/README.md) |
| `MeTTaIL.pdf` | MeTTa Intermediate Language |
| [cetta-atp.pdf](cetta-atp.pdf) | Proof search in CeTTa, with checked connections, equality evidence, clause guidance and [measurements](cetta-atp/) |
| `modal-bridges.pdf` | Modal logic bridges |
| `mq-calculus-lean-formalization.pdf` | MQ-calculus Lean formalization |
| `pnp_crux.pdf` | Crux-first Lean notes on Goertzel's P vs NP proof attempt: locality, fixed-width VV isolation, the pairwise-survivor and candidate-wise moment bridges, the pairwise-columns hashing obstruction, RHS-bias irrelevance under uniform labels and under exact finite 2-universality, the conditioning obstruction for post-uniqueness label collapse, compression, symmetrization, exact post-switch-input inconsistency, exact post-switch fork, orbit-neutrality, fiber-neutrality, weighted fiber-neutrality, invariant-score, weight-asymmetry, side-channel-resolution, resolution-demand, residual-symmetry, asymmetry-budget, short-program, metagraph/interface, and tree-message obstructions |
| `pnp_grassroots.pdf` | Ground-up Lean background theory for the Goertzel program: encoded hypothesis classes, finite ERM and weighted recovery bounds, the same-route certificate, and the current Meredith/GSLT limits that weakness summaries are global, the exact HML layer is infinitary by default, and the exact rho present-moment surface already realizes powerset-like finite probe slices |
| `ns_crux.pdf` | Lean-backed NS interface note: cutoff continuity, a concrete weak-topology countermodel, an infinite-mode product-topology `ℓ¹` countermodel, a concrete chart/truncation approximation model, a genuine infinite-mode geometric truncation model, and on that same mode state an abstract good observable class, an abstract tail-spike no-go theorem, a continuity theorem for summable geometric observables, a product-topology obstruction for stronger tail detectors, a first soft-vs-hard chart fork, a more manuscript-shaped Sobolev-style soft-vs-hard chart fork, an energy-style soft-vs-hard chart fork, a log-energy soft-vs-hard chart fork, and finally a generic energy-profile fork theorem with identity, clipped-log, bounded rational saturation, smooth exponential saturation, smooth-transition instances, and a positive-parameter smooth-transition family, together with a generic hard-detector collapse theorem, plus topological Cole–Hopf transport, approximation interface, finite identity-energy/vorticity algebra, and the kernel-semigroup wrapper; manuscript-specific NS claims are intentionally omitted until formalized in Lean |
| `native-grammatical-formalism.pdf` | Native grammatical formalism |
| `lp-core-petta.pdf` | LP core PeTTa |
| `ks-math-foundations.pdf` | Knuth-Skilling mathematical foundations |
| `ks-lean-overview.pdf` | Knuth-Skilling Lean overview |
| `ks-foi-review.pdf` | Knuth-Skilling / Foundations of Inference review |
| `governance-deontic-logic.pdf` | Governance via deontic logic |
| `doctext-gf-readme-v1.pdf` | DocText / GF readme |
| `source-scoped-evidence-path-relevant-truth-and-weakness.pdf` | Source-scoped evidence, NARS path relevance, PLN/constructible-duality bridges, Bennett and quantale weakness, Ozkural task laws and priors, and Hammer/ONA bounded control |
| `open-ended-plural-intelligence.pdf` | Typed completion fibres, observer-relative variety, distinction conservation, processual individuation, constrained metasystems, relational worlds of views, stigmergy, weakest sufficient open-ended contexts, protected freedom, and source-scoped native realization |

The [OSLF framework](../lean/mettapedia/Mettapedia/OSLF/Framework/README.md) includes the [modal hypercube](../lean/mettapedia/Mettapedia/OSLF/Framework/ModalHypercube.lean) and [language instances](../lean/mettapedia/Mettapedia/OSLF/Framework/). The [ρ-calculus soundness proofs](../lean/mettapedia/Mettapedia/Languages/ProcessCalculi/RhoCalculus/Soundness.lean) and [PLN proof system](../lean/mettapedia/Mettapedia/Examples/PLN/ProofSystemShowcase.lean) have separate developments.

The two research notes on observation and coherence give theorem names and module locations in their closing sections. Some of the cited Lean proofs and Relay examples are outside this checkout.

### `meredith/` — Greg Meredith's framework papers
| File | Topic |
|------|-------|
| `hypercube-type-systems-2026-03.pdf` | **Generating Hypercubes of Type Systems** (Stay, Meredith, Wells). Modal type formers from operational semantics. Lambda theories → hypercube of typed calculi via sort slots and equational center. |
| `computation-causality-consciousness-2026-03-15.pdf` | **Computation, Causality, and Consciousness** (Meredith). Four-part work: (I) Physics from GSLTs — weight maps, Lagrangian, Hamiltonian, conservation; (II) Emergent ontology in massive agent populations — logical topology, coherence clusters; (III) Sentience & consciousness via hypercomputational fibration; (IV) Origins of life — assembly theory, replication fixed points. |

### `generated/` — Auto-generated outputs

### `hammer/` — Hammer / ATP related

## See Also

- `../../AIrxiv/` — Published/archived preprints
- `../../literature/` — External reference literature (hyperseed, 4CP, etc.)
- `../../Mettapedia/lean/ramsey36/related_literature/` — Ramsey theory references
- `../../Mettapedia/lean/fourcolor/FourColor/Goertzel_4CP/` — Four color proof papers
