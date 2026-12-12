module

public import Mettapedia.InformationTheory.Basic
public import Mettapedia.InformationTheory.FiniteRecovery
public import Mettapedia.InformationTheory.MarkovRecovery
public import Mettapedia.InformationTheory.MutualInformation
public import Mettapedia.InformationTheory.ConditionalMutualInformation
public import Mettapedia.InformationTheory.ConditionalMutualInformationBridges
public import Mettapedia.InformationTheory.ShannonEntropy.Main
public import Mettapedia.InformationTheory.EntropyKL
public import Mettapedia.InformationTheory.FiniteBrierInformation
public import Mettapedia.InformationTheory.CodebookRelativity
public import Mettapedia.InformationTheory.FinitePriorCoding
public import Mettapedia.InformationTheory.CountablePriorCoding
public import Mettapedia.InformationTheory.AdditiveMessageValuation
public import Mettapedia.InformationTheory.KnowledgeQuantification.Main

/-!
# Information Theory (Entry Point)

This module collects the stable public entry points for the information-theory subproject.

At the moment, the main focus is finite Shannon entropy, mutual information / log-ratio
separation, and a curated bridge to the Knuth–Skilling (variational/KL) derivation.
`KnowledgeQuantification` measures knowledge as standardized compression (Fanelli's `K`).
-/

@[expose] public section
