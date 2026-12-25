# Algebra (Lean 4)

## What this is about

A lot of "how should we combine two quantities?" questions have surprisingly rigid
answers. If you insist that combining things be associative, monotone, and play
nicely with a unit, the algebra you are allowed to use is heavily constrained — and
those constraints are exactly what the probability and PLN developments elsewhere in
Mettapedia lean on. `Mettapedia/Algebra` collects the order-theoretic and algebraic
structures that supply those constraints.

Three threads run through the directory:

- **Ordered structures that force a number line.** An *ordered semigroup* is a set
  with an associative, order-respecting operation. A classical theorem (Hölder)
  says that once such a structure has no "anomalous pairs," it must embed into the
  real numbers — so the abstract algebra is secretly just addition of reals. This is
  the bridge from the Knuth–Skilling derivation of probability to *quantales*
  (complete lattices with a compatible multiplication), where a "weakness" order
  measures how few distinctions a hypothesis commits to — a graded, composable form
  of Occam's razor.
- **The smallest interesting algebras, classified.** Over the reals there are exactly
  three 2-dimensional unital associative algebras — the complex numbers (`i^2 = -1`),
  the dual numbers (`e^2 = 0`), and the split-complex numbers (`j^2 = +1`). They sit
  at the three signs of a single parameter, yet form a *discrete* classification, not
  a continuum. That trichotomy is the algebraic shadow of the Knuth–Skilling
  symmetry argument for why probability is real- (not split- or dual-) valued.
- **What a cost readout can and cannot say.** Running a computation and *measuring*
  it are different acts, and the measurement is a projection. Work and span compose
  in a specific way — sequential phases add both, independent branches add work but
  take the slower span — and that pattern, not any particular pair of numbers, is
  the interface a resource measurement must satisfy. Some familiar resources fit it
  (energy, communication) and at least one does not: peak memory allocation runs the
  *other* way, taking a maximum where span adds and adding where span takes a
  maximum, so no single scalar can stand in for both. The rest of this thread bounds
  what such readouts forget, which is the honest way to say what a replay check can
  actually verify.

## Components

| File | Contents |
|------|----------|
| `OrderedSemigroups.lean` | re-export of the external `ordered_semigroups` Lake library (below); anomalous pairs, the no-anomalous-pair ⇒ commutative/Archimedean lemmas, and the Hölder embedding into the reals |
| `QuantaleWeakness.lean` | the quantale "weakness" measure `w(H)` (Bennett's counting weakness, its probabilistic form, and the general quantale `⊕`/`⊗` form) over `ℝ≥0∞` |
| `ReferenceClassQuality.lean` | reference-class quality `Q(R→T) = P(R\|T)`, structural weakness `1 − Q`, and weakness composition via probabilistic OR `w₁ ⊕ w₂ = 1 − (1−w₁)(1−w₂)` |
| `Hyperstructure.lean` | multivalued operations, exact maps, and finite occurrence tables; binary associativity iff associativity of set extension, with independent associativity and totality checkers |
| `HyperstructureQuantale.lean` | operation-indexed powerset quantales, direct-image preservation of multiplication and arbitrary joins, and the universal-output interpretation of residuation |
| `SplitComplex.lean` | the split-complex numbers (`j^2 = +1`): zero divisors, idempotents `(1±j)/2`, the `a²−b²` norm, ring iso to `ℝ × ℝ` |
| `TwoDimClassification.lean` | the classification of 2-dimensional unital real algebras into complex / dual / split-complex by the sign of the "completed-square" parameter `μ` |
| `FootprintQuantale.lean` | axiom/rule footprints as the quantale `((Set α)ᵒᵈ, ∪, ∅, ⊇)` — reverse inclusion, so a smaller footprint is a *stronger* claim and the unit `∅` is `⊤`; includes why plain inclusion fails to be a quantale |
| `TemporalQuantale.lean` | commutative quantales with a group action by quantale automorphisms; temporal transitivity of residuated implication follows without extra axioms |
| `WorkSpan.lean` | the two-coordinate concurrent cost algebra: sequential composition adds work and span, parallel adds work and maximizes span. The laws are a *lax interchange* inequality, not a semiring; `ConcurrentCostAlgebra` is the reusable interface |
| `WorkSpanInformationLoss.lean` | what a work/span readout forgets — for each of colour, declaration identity, receipt, causal order, elaboration path, and schedule shape, two executions differing in that attribute with identical work and span; plus the two directions in which work and span fail to determine each other |
| `ResourceValuations.lean` | which resources satisfy `ConcurrentCostAlgebra`. Energy and communication do; **peak allocation provably does not** — it violates the lax interchange law — and no single scalar respects both span and allocation |
| `ReceiptSchemaAdequacy.lean` | a receipt is a projection, so it determines exactly what its schema records: a schema separates two executions iff a checker built on it can tell them apart, hence any omitted attribute is one replay cannot check |
| `OccurrenceIdentity.lean` | pairing parallel frontiers by *value* is unsound exactly when elements repeat — which is what parallel composition creates — so a correspondence must be carried as data; an injective frontier is the delimited case where recovery is legitimate |
| `RuleAlgebra/` | rules that take, keep and make atoms of a bag, and can demand that nothing else is left: their composition as a formal sum over all overlaps, an associative algebra; rules owned by a region; moment equations; and two rules in turn as one rule (`DerivedRule.lean`) |

## External dependency

`OrderedSemigroups.lean` is a thin re-export; the actual library is **Eric Luap's
OrderedSemigroups** (upstream <https://github.com/ericluap/OrderedSemigroups>, Apache
2.0). It is **not** vendored as a subdirectory here — it is pulled in as a separate
Lake package `ordered_semigroups` via `require` (a pinned fork,
<https://github.com/zariuq/OrderedSemigroups.git>), so it lives outside this directory
tree and is excluded from the `rg` scans below. The Knuth–Skilling Hölder-embedding
path depends on it.

## Formalization status

Qualification is scoped to the modules actually checked; the component table
is an overview rather than a complete file inventory. Source-level placeholder
scans and transitive kernel axiom checks are separate checks.

The multivalued-algebra development keeps three laws distinct: monadic
sequencing, associativity of a particular binary operation, and nonempty
outputs. Singleton-valued NAND separates the first two; the empty operation
separates associativity from totality. Exact surjections transport associativity
and exact injections reflect it, with counterexamples to reversing these
conditions.

The [finite table module](../GSLT/LanguageDef/HyperoperationModule.lean) compiles
every row occurrence into a ground rewrite. The generic executor and the
independent table scan agree as ordered lists; passing to support forgets
multiplicity explicitly. Canonical module text and UTF-8 decoding recover the
complete declaration before execution, including the finite carrier size;
that size cannot be inferred from a partial table. These are Lean execution and codec
theorems, not a native-runtime correspondence claim.

The negative results in `WorkSpanInformationLoss`, `ResourceValuations`, and
`OccurrenceIdentity` are stated as genuine non-existence or separation claims with
explicit witnesses, never as unproved side conditions: an information-loss claim is
only meaningful if the two distinguishable executions are exhibited.

**Trusted base.** Nothing in this directory uses `native_decide`, so nothing here
enlarges the trusted base by trusting the compiler.

Reproduce from this directory (these are *raw* scans that also match prose in
comments/strings; the comment-stripped per-directory count in the footer below is the
authoritative figure — and the external `ordered_semigroups` Lake project is outside
this tree, so `rg`'s defaults skip it):

```bash
# sorry/admit occurrences (raw — also matches comment/string mentions):
rg -n --glob '*.lean' '\b(sorry|admit)\b' .
# axiom declarations (prints nothing):
rg -n --glob '*.lean' '^\s*(@\[[^]]*\]\s*)*axiom\s' .
# native_decide occurrences (prints nothing):
rg -n --glob '*.lean' 'native_decide' .
```

## References

- Otto Hölder, "Die Axiome der Quantität und die Lehre vom Mass" (1901) — the
  Archimedean-embedding result behind `OrderedSemigroups.lean`.
- Eric Luap, [OrderedSemigroups](https://github.com/ericluap/OrderedSemigroups) — the
  Lean 4 formalization of ordered semigroups and the Hölder embedding re-exported here.
- John Skilling & Kevin H. Knuth, "The Symmetrical Foundation of Measure, Probability
  and Quantum Theories," *Annalen der Physik* (2018/2019) —
  [arXiv:1712.09725](https://arxiv.org/abs/1712.09725),
  DOI [10.1002/andp.201800057](https://onlinelibrary.wiley.com/doi/full/10.1002/andp.201800057) —
  the symmetry argument behind the 2-dimensional-algebra trichotomy (`SplitComplex.lean`,
  `TwoDimClassification.lean`).
- Ben Goertzel, "Weakness and Its Quantale" — the source of the quantale-weakness and
  reference-class-quality material (`QuantaleWeakness.lean`, `ReferenceClassQuality.lean`).
  The quantale-weakness framework is developed publicly in Goertzel,
  [*A Quantale-Weakness Route to P≠NP*](https://arxiv.org/abs/2510.08814) (arXiv:2510.08814).
- Pei Wang, [*Non-Axiomatic Logic: A Model of Intelligent Reasoning*](https://www.worldscientific.com/worldscibooks/10.1142/8665)
  (World Scientific, 2013) — the NARS confidence formulas recovered in `ReferenceClassQuality.lean`.
- Kimmo I. Rosenthal, *Quantales and Their Applications*, Pitman Research Notes in
  Mathematics 234 (Longman, 1990), ISBN 0582064236 — background for the quantale
  formalism.
- David Ellerman, [*Logical Entropy: Introduction to Classical and Quantum Logical
  Information Theory*](https://www.mdpi.com/1099-4300/20/9/679), *Entropy* 20(9):679 (2018)
  — the logical-entropy view of "weakness."
- Frédéric Marty, "Sur une généralisation de la notion de groupe" (1934); Piergiulio
  Corsini & Violeta Leoreanu, *Applications of Hyperstructure Theory* (Kluwer, 2003) —
  the hyperstructure background for `Hyperstructure.lean`.
- Richard P. Brent, "The Parallel Evaluation of General Arithmetic Expressions,"
  *Journal of the ACM* 21(2):201–206 (1974) — the work/depth bound that makes the
  two coordinates of `WorkSpan.lean` the standard pair.
- Marcelo Aguiar & Swapneel Mahajan, *Monoidal Functors, Species and Hopf Algebras*,
  CRM Monograph Series 29 (AMS, 2010) — 2-monoidal (duoidal) categories, where the
  lax interchange between two monoidal structures is the defining axiom rather than
  a defect; this is the categorical home of `ConcurrentCostAlgebra`'s law.

---
*Status (drafted 2026-06-22 by Claude Code, Opus 4.8; cost-readout thread added
2026-08-15 by Claude Code, Fable 5): 13 .lean files, ~3.2k lines, 0 with sorries,
0 axiom declarations, 0 `native_decide`.*
