module

public import Mettapedia.TypeTheory.Calculi.BooleanSTLC.Syntax
public import Mettapedia.TypeTheory.Calculi.BooleanSTLC.Evaluation
public import Mettapedia.TypeTheory.Calculi.BooleanSTLC.ObservationalEquality
public import Mettapedia.TypeTheory.Calculi.BooleanSTLC.ProofRelevance
public import Mettapedia.TypeTheory.Calculi.BooleanSTLC.WitnessIdentity
public import Mettapedia.TypeTheory.OneToOneCorrespondence
public import Mettapedia.GSLT.Logic.EliminatorObservers
public import Mettapedia.GSLT.Logic.QuotientObservers
public import Mettapedia.GSLT.Logic.Views

/-!
# Identity as observation

* `BooleanSTLC.Syntax`, `BooleanSTLC.Evaluation`: a simply typed calculus with
  booleans, propositions, products and functions; renaming, substitution, codes,
  and evaluation in the standard model.
* `BooleanSTLC.ObservationalEquality`: observational equality by recursion on
  type formers, with the pointwise and the logical function clause; the
  fundamental lemma, the coincidence of the two clauses, and the context lemma.
* `BooleanSTLC.ProofRelevance`: proof-relevant propositions; proofs in the
  observational fragment are irrelevant; propositional extensionality as
  equivalence of proof types holds exactly when proofs are unique; an inspectable
  disjunction breaks it.
* `BooleanSTLC.WitnessIdentity`: identifications as witnesses; the groupoid of
  witnesses at the types of the calculus lies in the h-set fragment, while the
  identity of types (equivalences of observational types) satisfies the groupoid
  laws without UIP and is a stage of a groupoid-valued presheaf, not of a plain
  one.
* `OneToOneCorrespondence`: one-to-one correspondences compared with
  equivalences.
* `Logic.EliminatorObservers`: the saturated relative equivalence of the
  eliminator observers is observational equality; the context lemma in the
  observer lattice; too few observers and code observers as controls; a
  step-counting presentation as a control; the stages of the observer presheaf.
* `Logic.QuotientObservers`: quotients as bubbles whose admissible observers
  respect the relation; proof irrelevance and propositional extensionality as
  quotients.
* `Logic.Views`: families of views of one subject; translations as
  factorizations, what they forget as non-trivial fibres; finest views as a
  class of lossless views, common coarsenings and the joint view; the
  two-valued observations and the diagonal limit.  The instances (propositions,
  the computational trinity, values equal to their own negation, table runs)
  are in `Logic.ViewPluralism`.
-/
