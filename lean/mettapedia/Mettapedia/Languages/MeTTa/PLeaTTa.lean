module

public import Mettapedia.Languages.MeTTa.PLeaTTa.SourceEmbedding
public import Mettapedia.Languages.MeTTa.PLeaTTa.PeTTaSpec.PrologGoalSemantics
public import Mettapedia.Languages.MeTTa.PLeaTTa.Proofs.ReaderAdequacy
public import Mettapedia.Languages.MeTTa.PLeaTTa.Proofs.StepCases
public import Mettapedia.Languages.MeTTa.PLeaTTa.Proofs.CompilerAdequacy
public import Mettapedia.Languages.MeTTa.PLeaTTa.Proofs.Unification

/-!
# PeTTa compiler and ordered-search mathematics

The library combines independent reader and Prolog observations with a
versioned executable compiler model and its proved refinement seal. Local
compiler and search correspondences name their fragment hypotheses. The
provenance manifest and obligation ledgers live beside the subject modules.
-/

@[expose] public section
