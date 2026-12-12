/-
# Probability Theory Hypercube

A multi-axis hypercube framework for classifying probability theories based on their
operational semantics, algebraic structure, and choice of value space.

## Axes (high level)

The master list of axes is defined in `Mettapedia/ProbabilityTheory/Hypercube/Basic.lean`
and currently includes, among others:

- commutativity, distributivity, precision, orderAxis
- density, completeness, separation
- additivity, invertibility
- determinism, support, regularity
- independence

## Key Theories as Vertices

- **Kolmogorov**: commutative, Boolean, precise, linear, additive
- **Dempster-Shafer**: commutative, Boolean, imprecise, linear, subadditive
- **Knuth-Skilling**: commutative, distributive, precise, linear, additive
- **Quantum**: non-commutative, orthomodular, precise, linear, additive

## Novel Theories

Three unexplored vertices with potential applications:
- **Imprecise K&S**: K&S with interval-valued plausibilities
- **Quantum D-S**: D-S on orthomodular lattices
- **Partial Classical**: Classical probability with partial ordering
-/

module

public import Mettapedia.ProbabilityTheory.Hypercube.Basic
public import Mettapedia.ProbabilityTheory.Hypercube.CentralQuestionCounterexample
public import Mettapedia.ProbabilityTheory.Hypercube.DensityAxisStory
public import Mettapedia.ProbabilityTheory.Hypercube.NeighborTheories
public import Mettapedia.ProbabilityTheory.Hypercube.NovelTheories
public import Mettapedia.ProbabilityTheory.Hypercube.OperationalSemantics
public import Mettapedia.ProbabilityTheory.Hypercube.QuantaleSemantics
public import Mettapedia.ProbabilityTheory.Hypercube.ScaleDichotomy
public import Mettapedia.ProbabilityTheory.Hypercube.StayWellsConstruction
public import Mettapedia.ProbabilityTheory.Hypercube.Taxonomy
public import Mettapedia.ProbabilityTheory.Hypercube.ThetaSemantics
public import Mettapedia.ProbabilityTheory.Hypercube.UnifiedTheory
public import Mettapedia.ProbabilityTheory.Hypercube.OrthomodularVertex
public import Mettapedia.ProbabilityTheory.Hypercube.SubspaceLogic
public import Mettapedia.ProbabilityTheory.Hypercube.WeaknessOrder
public import Mettapedia.ProbabilityTheory.Hypercube.AxisLaws
public import Mettapedia.ProbabilityTheory.Hypercube.BeliefControls
public import Mettapedia.ProbabilityTheory.Hypercube.FiniteQuantum
public import Mettapedia.ProbabilityTheory.Hypercube.IndependentProducts
public import Mettapedia.ProbabilityTheory.Hypercube.MeasurableBelief
public import Mettapedia.ProbabilityTheory.Hypercube.CredalFirstPassage
public import Mettapedia.ProbabilityTheory.Hypercube.RectangularEventualMixtures
public import Mettapedia.ProbabilityTheory.Hypercube.MarkovObserverProduct
public import Mettapedia.ProbabilityTheory.Hypercube.MarkovBottomClasses
public import Mettapedia.ProbabilityTheory.Hypercube.TemporalPathMeasure

@[expose] public section
