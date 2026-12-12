module

public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.Admissibility
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.Basic
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.Blowup
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.CollapsedConstructor
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.HereditaryCongruence
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.Characteristic
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.Compositionality
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.CongruenceScope
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.CostNotSaturated
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.Encoding
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.EncodingLinearity
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.EnvironmentSimulation
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.FanOut
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.FreshReads
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.Gate
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.Inertness
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.MetavariableRouting
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.MeTTaFragment
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.MinimalLabel
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.NameGrowth
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.NormalForm
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.ObservationBoundary
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.OSLFComparison
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.Occupancy
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.OccurrenceClassification
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.OccurrenceDispatch
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.ReactiveSystem
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.RedexDecomposition
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.RuleSkeleton
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.ScopedContextSwitching
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.Seeds
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.Separation
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.SkeletonExtraction
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.SoupInstance
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.SourceCongruence
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.SourceSemantics
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.Sufficiency
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.Termination
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.Translation
public import Mettapedia.Languages.ProcessCalculi.RhoCombinators.TranslationScope

/-!
# Process Calculi: the rho combinators

Language-focused facade for the name-free combinator calculus, so the lane is a
single build target rather than a set of modules reachable only by name.

## Summary

A concurrent calculus with no binders: every name is a quotation, the source
calculus's input prefix is replaced by routing atoms, and the operations that
build a name are atoms too.  The interest is that a calculus without binders
still has to say what its names are, and the answer constrains which
sub-calculi are closed under their own reduction.

## What is here

- `Basic.lean` — the thirteen atom shapes, structural congruence, reduction,
  and the two name lemmas: no constructor-free step invents a name, and a
  constructor step provably does.
- `NormalForm.lean` — the multiset of top-level components is a complete
  invariant of structural congruence, so congruence questions become multiset
  questions.
- `Occupancy.lean` — a sub-calculus is a set of admitted shapes; occupancy is
  decidable in one traversal, and is preserved by reduction exactly when the
  admitted set is closed under what its own rules build.
- `Termination.lean` — without the opener, reduction length is bounded by a
  weight on the top-level atoms.  The unweighted count of non-message atoms
  does not bound it, and the three rules that defeat it are exhibited. An
  initially duplicator-free control loops by constructing and opening one;
  this distinguishes syntactic absence from a rule-closed restriction.
- `Translation.lean`, `Encoding.lean`, `FanOut.lean`, `FreshReads.lean` — the
  compiler from the source calculus, and the routing it needs.
- `Blowup.lean`, `NameGrowth.lean` — how large a name gets.
- `ScopedContextSwitching.lean` — independent prepared context execution,
  support-sensitive coordinate transport and separate activation environments.
  This fragment does not establish the full concurrent translation's hygiene.
- `ReactiveSystem.lean`, `MinimalLabel.lean`, `RedexDecomposition.lean` — the
  labelled transitions, and the fact that a least label exists and is
  determined.
- `Separation.lean`, `Sufficiency.lean`, `Admissibility.lean` — what the
  calculus can and cannot do, and which presentations admit a name-free target.
-/

@[expose] public section
