# Cybernetics

This directory develops reusable mathematics of observation, distinction,
closure, constrained variety, individuation, and trace-mediated coordination.
The definitions are deliberately independent of any particular cognitive
architecture, logic, or runtime; application-specific modules import them and
prove instance theorems.

- `ObservedVariety.lean` treats an observer as a map from states to views. Its
  image type is the informative notion of observed variety; finite cardinality
  is a derived readout. Exact presentations preserve variety, while the
  micro/macro example proves that variety is observer-relative.
- `DistinctionConservation.lean` defines preservation of a named source
  distinction by a target observation. For inequality it is equivalent to
  injectivity. The observer-indexed form permits only losses irrelevant to the
  declared observation.
- `RelationalClosure.lean` packages a network closure with extensivity,
  monotonicity, and idempotence, converts it to Mathlib's closure-operator
  interface, and retains proof-relevant receipts for generated connections.
- `Individuation.lean` separates a static individuated state from a composable
  process of becoming and from persistence of a protected observation.
- `ConstrainedVariety.lean` separates constraint, static variety, and dynamic
  variation, including the full eight-case classification and nontrivial
  positive and negative organizations.
- `Stigmergy.lean` formalizes action, agent, medium, trace, and coordination.
  Its delayed-episode definition requires a persistent trace; an ephemeral
  direct-coordination control therefore does not count as stigmergy.
- `ReflexiveValence.lean` keeps separation and formation as abstract event
  predicates, with independent pain, suffering, joy and happiness profiles.
  Morphisms preserve the declared propagation and classifications. Its
  sustained-cascade predicates concern internally continuing carriers; they
  do not cover every finite or environmentally maintained distress episode.
- `FeedbackDynamics.lean` retains independently indexed rational quantities,
  environmental forcing and actual chronological updates. Row-sum bounds
  give componentwise attenuation; coupling can sustain or amplify activity
  even when both self-couplings vanish. Reconfiguration retains the actual
  prefix endpoint. A selected amplification-to-attenuation control has a
  finite peak, while unchanged amplification keeps increasing.
- `HabitCircles.lean` treats people whose habits answer each other. A fixed
  coalition is trapped in a region exactly when every step open to it keeps the
  region. A region is called vicious if nobody can leave it alone and everybody
  would be better off, by the own standard, in another region that the habits
  would keep; inside, the habits may go round or come to rest. Circles of timing
  end by taking turns, circles of grudge by a joint change of all who do not
  forgive, and a chase has no state of rest.
- `MutualInfluence.lean` asks how many people it takes to lead all to trust
  (`R`) and how many to lead all back to distrust (`D`). For habits that never
  punish more trust and ignore the own last act, `R + D <= n`. Equality holds
  exactly when influence is mutual: whoever would win me over, I would win over
  too. This is the exchange law of matroids, and `R` is the rank. The same holds
  with costs if people who can win each other over cost the same.
- `Guarantees.lean` lets everybody act at the same time and freely. What a
  coalition can force, once or again and again, is a least fixed point or a
  greatest one over a least one, and it is what a strategy with or without
  memory ensures. It also says how much has to be told to somebody who acts
  without knowing: `n` doors, `M` messages and `k` attempts suffice exactly when
  `n <= M * k`.
- `SharedSight.lean` is about people who do not see everything. A right act for
  every state is no guarantee for a group that cannot tell the states apart.
  What it can guarantee is what it can force in the arena whose states are the
  sets of states that fit what it has seen together, and whose acts are plans:
  an act for each thing that a member may see alone.
- `RightToLeave.lean` separates whether people can part, whether one can leave
  whatever the others do, and whether one can afford it. Two bonds can look the
  same for ever although one can be left and the other one cannot. It proves
  when to leave now, later or never, and that honesty pays if a betrayed partner
  can leave and the future counts enough.
- `GuaranteeCertificates.lean` reduces what a coalition can force again and again
  to a finite parity game with checked certificates.
- `ReflexiveValenceDynamics.lean` constructs a propagation system from actual
  positive numerical executions. It distinguishes sustained structure from
  intensity: a carrier can persist while its magnitude becomes arbitrarily
  small. External forcing can sustain magnitudes with no internal path.
- `IntentionCoherence.lean` compiles dependency-ordered standing intentions
  into witnessed `Individuation.Process` histories. Completion reduces the
  outstanding set and every compiled prefix retains future opportunities.
  Cyclic dependencies and reversed agendas give negative controls. This
  finite coordination criterion implies neither compassion nor wellbeing.

The historical sources are Francis Heylighen's work on distinction
conservation (1989), relational closure (1990), constrained variation and
metasystem transitions (1995), and stigmergy (2015), together with David
Weinbaum and Viktoras Veitas on individuation and open-ended intelligence. The
Lean modules state which constructions are project extensions rather than
attributing later bridge theorems to those sources.

## Downstream bridges

- `Mettapedia.GSLT.Dynamics.AnswerDistinctionConservation` identifies answer
  distinction conservation with the independently defined faithfulness law and
  exhibits concrete order- and multiplicity-erasing transforms.
- `Mettapedia.Logic.MarkovLogicIndividuationBridge` recovers the existing
  WM-calculus individuation structures as instances of the general theory.
- `Mettapedia.Enactive.IndividuationGeneration` and
  `Mettapedia.Enactive.MetasystemTransition` give explicit conditions under
  which process or constrained variation warrants a new generation.
- `Mettapedia.Languages.MeTTa.StigmergicSpace` instantiates a stigmergic medium
  with a proof-relevant MeTTa space.
- `Mettapedia.Ethics.RecipientCenteredCare` combines recorded recipient
  participation, recipient-indexed acceptance and agency preservation,
  reusing `StructurePreservingRepair` without freezing all preferences.
- `Mettapedia.Ethics.CareScopeDynamics` constructs Mathlib's closure operator
  from relational scope expansion. Finite scopes stabilize at reachability;
  connected and disconnected controls separate universal from intermediate
  absorbing scopes, including an actual coherent intermediate plan.
- `Mettapedia.CognitiveArchitecture.Consciousness.Valence` accumulates authored
  appraisals in arbitrary additive monoids, including products and coordinate
  families. Optional additive readouts preserve chronological accumulation;
  a scalar balance control loses the independently retained pain and
  suffering coordinates.

The conceptual overview and complete theorem/control map are in
`papers/open-ended-plural-intelligence.tex`.
