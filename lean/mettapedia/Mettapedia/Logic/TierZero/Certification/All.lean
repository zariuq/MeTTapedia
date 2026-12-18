module

public import Mettapedia.Logic.TierZero.Certification.Signature
public import Mettapedia.Logic.TierZero.Certification.LCF
public import Mettapedia.Logic.TierZero.Certification.Detachment
public import Mettapedia.Logic.TierZero.Certification.ReconstructionSource
public import Mettapedia.Logic.TierZero.Certification.DeBruijn
public import Mettapedia.Logic.TierZero.Certification.Graphs
public import Mettapedia.Logic.TierZero.Certification.Hypothetical
public import Mettapedia.Logic.TierZero.Certification.Derived
public import Mettapedia.Logic.TierZero.Certification.Computation
public import Mettapedia.Logic.TierZero.Certification.Framework
public import Mettapedia.Logic.TierZero.Certification.Models
public import Mettapedia.Logic.TierZero.Certification.IntrinsicExtrinsic
public import Mettapedia.Logic.TierZero.Certification.Hosted
public import Mettapedia.Logic.TierZero.Certification.Criterion
public import Mettapedia.Logic.TierZero.Certification.Systems.MM0
public import Mettapedia.Logic.TierZero.Certification.Systems.MM0Streams
public import Mettapedia.Logic.TierZero.Certification.Systems.MM0ReadBack
public import Mettapedia.Logic.TierZero.Certification.Systems.MM0Theory
public import Mettapedia.Logic.TierZero.Certification.Systems.Metamath
public import Mettapedia.Logic.TierZero.Certification.Systems.GSLTCalculus
public import Mettapedia.Logic.TierZero.Certification.Systems.Lean
public import Mettapedia.Logic.TierZero.Certification.Systems.HOLLight
public import Mettapedia.Logic.TierZero.Certification.Systems.Megalodon
public import Mettapedia.Logic.TierZero.Certification.Systems.TransformKernel

/-!
# Trust by construction and trust by recheck: one generated algebra, two readings

A logic presented by rules is a **judgment signature** (`JudgmentDerivation.Signature`): rules with
independently supplied conclusions and indexed premise positions, of any type, so derivations may
branch infinitely. Its rules form an indexed polynomial functor whose least fixed point is the
generated derivations, the initial rule algebra; their propositional truncation is provability.
The two classical ways a universal checker of provability earns trust read this one object in two
ways.

* **Provability and axioms** (`Signature`): provability is the least closed predicate; an extension
  is conservative exactly when its added rules are admissible, and axioms are premise-free added
  rules. Finite presentations, rule relations, decidable rule interfaces and tier-0 presentations
  with hypotheses are instances, read through their signatures.
* **LCF** (`LCF`): theorems are an abstract type whose values only the kernel's rule operations
  build. A kernel is any rule algebra; the barrier makes the theorems clients hold the image of
  the generated algebra, so every kernel is sound and complete relative to the rules, whatever it
  stores. The pure LCF kernel is the truncation; proofs it forgets cannot be recovered by a
  homomorphism; recording them inside the barrier is faithful by construction.
* **De Bruijn** (`DeBruijn`): an untrusted certificate is rechecked by a small walk, an
  executable checker of the tree (`KernelAuthority.Checker`). The valid certificates are exactly
  the derivations, so the checker decides membership in the generated derivations; replaying a
  certificate through an LCF kernel is the check; every LCF kernel can be instrumented to emit
  certificates the checker accepts.
* **Certificates with sharing** (`Graphs`): running a derivation-graph certificate (a firing
  history) on a rule algebra is natural in the algebra, so on any algebra the run is the
  interpretation of the derivations the certificate unfolds to, and its verdict does not depend on
  the algebra.
* **Hypothetical judgments** (`Hypothetical`): premises may assume hypotheses; derivations from
  hypotheses are the generated derivations of a judgment signature over judgments in context;
  renaming and substitution (cut) satisfy their laws; a morphism of hypothetical signatures is
  adequate naturally in contexts and commutes with substitution (Harper, Honsell and Plotkin's
  compositional bijection).
* **Derived rules** (`Derived`): derivations with holes are the derivations of the extension by
  the holes as axioms, and filling holes is the substitution of a free monad; derived-rule
  morphisms pull algebras back, act on derivations by interpretation in the pullback, compose
  functorially, include every translation of signatures, and specialize to interpretations.
* **The computation axis** (`Computation`): tier 1 (computed axioms, the Poincaré principle) is a
  conservative extension of tier 0, every computed instance elaborates to a tier-0 certificate
  bounded by its fuel, elaboration retracts tier 1 onto tier 0 at the level of derivations, and
  the gain is certificate size.
* **Frameworks** (`Framework`): hosting a logic is a translation of judgment signatures; it is
  adequate (an equivalence of derivations) when it is a bijection on rules and premise positions
  at every encoded judgment. Provability adequacy is strictly weaker. Derivation-level adequacy
  against a proposition holds exactly at judgments with at most one derivation, and fails wherever
  rules form a loop or a two-cycle, as symmetry does.
* **Semantics and axioms** (`Models`): models are predicates closed under the rules, algebras whose
  theorem values are proofs; interpretations are sound, models pull back along them, and
  faithfulness is a separate theorem; adding axioms changes the models that count, and no checker
  certifies the consistency of its axioms.
* **Sorts** (`IntrinsicExtrinsic`): intrinsically sorted syntax is the typing derivations of the
  extrinsic, Curry-style presentation over raw terms; it is the well-typed fragment exactly when
  erasure is injective. Equations on terms cross the bridge, and a conversion rule on sorts is the
  quotient of sorts: with injective erasure, the raw terms typable with conversion are the
  intrinsic terms over the quotient sorts.
* **The criterion** (`Criterion`): tier 0 is a property each proof system has or lacks on its own
  terms, against its own signature and its own artifacts. There are two styles, LCF
  (reachable = provable) and de Bruijn (accepts = provable, with a read-back when proofs are
  certificates), and two orthogonal axes: the Poincaré axis (tier 0 or tier 1; a tier-1 checker is
  a tier-0 checker with shorter certificates) and the trust axis (read or verified; verification
  machine-checks the same predicate in either style). An LCF kernel meets the de Bruijn criterion
  by recording its inferences (`DeBruijn.record_elaborates`). Hosting and bridges derive checkers
  along translations; the derived checker has exact authority exactly when the translation
  reflects provability.
* **Systems on their own terms** (`Systems`): the criterion applied to each system's own logic,
  certificates and checker; the table below lines up every system we have.
* **Hosted logics** (`Hosted`): HOL Light, the rho calculus and Lean's typing, hosted on the tier-0
  kernel as rule tables. Their propositional references admit no derivation-level adequacy at any
  provable structural congruence or definitional equality.

## The systems we have, on the two styles and the two axes

Each row is one artifact; where a system's running program differs from the Lean statement about
it, the two are separate rows. A cell names the theorem in this tree, or says "not stated". *Exact*
is exact authority (`Checker.Authority`: soundness and certificate completeness), *sound* is
soundness alone. On the trust axis, *read* means trusted by reading its code, *verified* means a
machine-checked theorem, in Lean unless the cell names HOL4.

| System (artifact) | LCF: the kernel's theorems are the provable judgments | De Bruijn: a checker of its own certificates (read-back) | Both: record or replay | Tier | Trust |
| --- | --- | --- | --- | --- | --- |
| Lean 4, the C++ kernel | not stated | not stated | not stated | 1 | read |
| Lean 4, lean4lean | — | upstream leaves the block check unspecified. `Spec.Block.wf_ofV_iff` relates two representations of MeTTapedia's extension | not stated | 1 | read |
| Lean 4, the specification's checker (`Spec.Check`) | — | sound: `Systems.Lean.termChecker_sound`, `defEqChecker_sound`, `declChecker_sound`, `declsChecker_sound`; completeness and read-back not stated | replays the C++ kernel's first forty `Init.Prelude` declaration groups: `Validation.Lean.PreludeReplay.prelude_prefix_admitted` | 1 | verified-sound |
| Metamath, metamath.exe | — | not stated | — | 0 | read |
| Metamath, mm-lean4 (normal proofs) | — | exact in the active frame: `Systems.Metamath.ParsedDatabase.checker_authority`; sound for the semantics with every variable typed, not complete at a fixed frame (`checker_sound_declarative`, `Controls.refuses_without_dummy`); read-back not stated | not stated | 0 | verified-exact (active frame) |
| MM0, mm0-c | — | not stated | — | 0 | read |
| MM0, the MMB stream machine | — | sound per assertion: `Systems.MM0.streamChecker_sound`; in an accepted file, given the meaning of the declarations before it: `MeTTa.ExecutedSoundness.verified_theorem_derives`; completeness not stated | — | 0 | verified-sound |
| MM0, proof witnesses (`ProofWitness.check`) | — | exact: `Systems.MM0.checker_authority`; read-back `Systems.MM0.readBack`, many to one in conversion witnesses (`read_conversion_irrelevant`) | — | 0 | verified-exact |
| MM0, proof files against a specification (`verify?`) | — | sound: `Systems.MM0.ProofFile.checker_sound`; every theorem the specification states is derivable from its axioms alone (`theorem_derivable_of_accepted`); completeness and read-back not stated | — | 0 | verified-sound |
| MM0, the MeTTa kernel module | — | sound for whole files, read from the module's source: `RuleModuleSourceMmbRefine.mmbSourceVerify_strict_theorem_derives` | — | 0 | verified-sound (the module); its engine read |
| Megalodon, the OCaml checker | — | not stated | — | 1 | read |
| Megalodon, the Lean checker (`checkProof`) | — | exact, relative to rules whose conversion condition is its normalizer: `Systems.Megalodon.checker_authority`; Henkin-sound on the monomorphic fragment (`HenkinTermInterpretation.NativeProof.checkProof_sound`); read-back not stated | — | 1 | verified-exact |
| Megalodon, the MeTTa kernel module | — | sound, read from the module's source: `Megalodon.RuleModuleSourceSoundness.mg_derives_sound`, `mg_derives_thmCheckLazy` | — | 1 | verified-sound (the module); its engine read |
| HOL Light, the OCaml kernel | its abstract theorem type; not stated | its proof recorders write proofs, and nothing here checks them: not stated | not stated | 0 | read |
| HOL Light, its rules in Lean (`HOLLight.ProofSystem`) | `Systems.HOLLight.lcf_iff_provable` | exact on proof graphs: `Systems.HOLLight.checker_authority`; read-back not stated | `HOLLight.ProofSystem.node_replay_iff`, with `DeBruijn.replay_eq` and `DeBruijn.record_elaborates` | 0 | verified-exact |
| OpenTheory articles | — | checked only on the tier-0 kernel (hosting), sound: `Adequacy.HOL.owner_walk_sound`; no article machine against OpenTheory's own rules: not stated | — | 0 | verified-sound (hosted) |
| HOL4 | its kernel; not stated | — | articles written by its logging kernel, read by its article reader; not stated | 1 (kernel computation) | read |
| Candle | its kernel, sound in HOL4 (`semantics_thm`); not stated here | — | — | 1 (verified computation) | verified-sound (HOL4) |
| CakeML's OpenTheory article checker | — | sound in HOL4 (`reader_sound`); not stated here | — | 0 | verified-sound (HOL4) |
| Dedukti, dkcheck | — | not stated; the tree has typing modulo rules (`GSLT.Dedukti.HasType`), confluence of orthogonal rules (`GSLT.Dedukti.confluent_of_orthogonal`) and a sound checker for pure type systems without rules (`GSLT.Dedukti.Checker.inferTerm_sound`) | — | 1 | read |
| The tier-0 kernel, its presentation in Lean | `Certification.store_theorem_iff`, `store_complete` | exact: `Systems.TransformKernel.tableChecker_authority`, `Certification.presentationChecker_authority`; read-back not stated | `Certification.store_iff_check` | 0 | verified-exact |
| The tier-0 kernel, the running engine | not stated | its firing history is kept without side conditions, and nothing checks it: not stated | not stated | 0 | read |
| A validated GSLT calculus | — | exact: `Systems.GSLTCalculus.checker_authority`; read-back one to one: `Systems.GSLTCalculus.readBack`, `certificate_bijective` | — | 0 | verified-exact |
| MeTTa through the GSLT-to-transform compiler | the tier-0 kernel's store | provability carried both ways for validated calculi (`Systems.GSLTCalculus.hosting`), call traces equal (`hosting_traces`), single rewrite steps (`CoreRewrites.transform_adequate_binder_of_reads`); runs read back as source derivations: not stated | not stated | 0 | verified-exact at provability (the compiler); its engine read |

How the two styles combine. For one signature, an LCF kernel and a checker with exact authority
accept the same judgments (`DeBruijn.lcf_iff_deBruijn`). Recording inside the kernel's barrier
makes them agree on data as well: every reachable theorem carries a certificate the checker
accepts, whose reading interprets to the theorem (`DeBruijn.record_elaborates`), and replaying a
certificate through the kernel is the check (`DeBruijn.replay_eq`). Proofs a kernel forgets cannot
be recovered afterwards (`Algebra.no_hom_to_generated`), so recording has to happen inside the
barrier.
-/

@[expose] public section
