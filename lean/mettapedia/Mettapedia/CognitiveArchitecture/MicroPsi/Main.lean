/-
# MicroPsi Main Module

Imports all MicroPsi components.

MicroPsi is Joscha Bach's cognitive architecture featuring:
- PAD emotional model (Pleasure-Arousal-Dominance)
- 7 demands (food, water, intactness, affiliation, certainty, competence, exploration)
- Utility-based action selection with emotional modulation

## Key Difference from OpenPsi

MicroPsi uses PAD for emotions; OpenPsi uses 4 modulators!

## References

- Bach, "Principles of Synthetic Intelligence" (2009)
- Bach, "MicroPsi 2: The Next Generation" (AGI 2012)
- Bach, "MicroPsi 2: Modeling Motivation" (AGI 2015)
-/

module

public import Mettapedia.CognitiveArchitecture.MicroPsi.Basic
public import Mettapedia.CognitiveArchitecture.MicroPsi.MetaMoInstance

@[expose] public section
