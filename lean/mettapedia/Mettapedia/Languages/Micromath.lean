module

public import Mettapedia.Languages.Micromath.Kernel
public import Mettapedia.Languages.Micromath.ModelExtension
public import Mettapedia.Languages.Micromath.Checking
public import Mettapedia.Languages.Micromath.Implication
public import Mettapedia.Languages.Micromath.InstructionSemantics
public import Mettapedia.Languages.Micromath.SharedChecking

/-!
# Micromath's equational kernel as a represented checking candidate

The static binary-superposition rules have an independent semantic soundness
theorem and an exact connection to the common finitary certificate checker.
Fresh interpretation extension is conservative on the allocated vocabulary;
future symbol occurrences require uniform validity beyond that vocabulary.
`InstructionSemantics.run_extends` covers arbitrary finite streams of the logical
operations on overwritable slots, including opaque allocation and fresh definition.
`Implication` builds specialization and detachment proofs from the two
substitution rules and explicit equalities for the chosen connectives.

The source reference is revision `41ea90e86d04762b411bac67af43d75986297ecb`:
https://git.olsak.net/mirek/Micromath/src/commit/41ea90e86d04762b411bac67af43d75986297ecb/README.md

The set-theoretic axiom profiles, trusted snapshot/challenge interpretation,
physical allocation, UInt64 bounds, binary readers and C refinement retain
separate obligations. This entry point does not select a Prime foundation or
establish comparative minimality against other checking kernels.
-/
