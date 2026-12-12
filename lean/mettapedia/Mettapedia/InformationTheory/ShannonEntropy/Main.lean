module

public import Mettapedia.InformationTheory.ShannonEntropy.Faddeev
public import Mettapedia.InformationTheory.ShannonEntropy.Shannon1948
public import Mettapedia.InformationTheory.ShannonEntropy.Properties
public import Mettapedia.InformationTheory.ShannonEntropy.ShannonKhinchin
public import Mettapedia.InformationTheory.ShannonEntropy.Interface
public import Mettapedia.InformationTheory.ShannonEntropy.Equivalence
public import Mettapedia.InformationTheory.ShannonEntropy.MeasureTheoreticBridge

/-!
# Shannon Entropy (Entry Point)

This module is a small, reviewer-friendly entry point for the Shannon-entropy
axiomatizations and their relationships.

This entry point is intended to be the "shipping" interface for the finite Shannon
entropy formalization, including:

- Axiomatizations: Faddeev (1956), Shannon (1948), Shannon-Khinchin (1957)
- Equivalence glue between axiom systems
- A unified interface connecting:
  - `ProbVec n` (mathlib `stdSimplex`-based) and
  - `ProbDist n` (K&S / Foundations finite distributions)
- KL divergence and a measure-theoretic bridge for discrete measures
-/
