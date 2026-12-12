module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.SerializedPublication.RevisionValidation
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.SerializedPublication.RefinementObligation

/-!
# Serialized publication

Publication validated by one revision per space, modeled as the commit protocol over proposals
widened by a whole-space read (`RevisionValidation`), and the obligation a fine-grained runtime
must meet instead (`RefinementObligation`).
-/

@[expose] public section
