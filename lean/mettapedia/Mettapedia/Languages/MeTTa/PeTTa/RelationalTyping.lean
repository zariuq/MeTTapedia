module

public import Mettapedia.Languages.MeTTa.PeTTa.ResidualTypeChecks
public import Mettapedia.Languages.MeTTa.PeTTa.JointSchemeContracts
public import Mettapedia.Languages.MeTTa.PeTTa.SchematicCallTyping
public import Mettapedia.Languages.MeTTa.PeTTa.DeclarationTypeCandidates
public import Mettapedia.Languages.MeTTa.PeTTa.SynthesisCandidateComposition
public import Mettapedia.Languages.MeTTa.PeTTa.TypingSourceViews
public import Mettapedia.Languages.MeTTa.PeTTa.TypingSchemeInstantiation
public import Mettapedia.Logic.LP.ListSpine
public import Mettapedia.Languages.MeTTa.PeTTa.JointCallExecution
public import Mettapedia.Languages.MeTTa.PeTTa.ResidualSchemeTruth
public import Mettapedia.Languages.MeTTa.PeTTa.CheckedInstantiation
public import Mettapedia.Languages.MeTTa.PeTTa.CheckedCardinality

/-!
# Relational PeTTa typing and checked modes

The independent components cover resolved value checks, schematic call
constraints, conditional truth, instantiation and answer occurrences. Their
scope statements remain in the individual modules: this import does not
assert a complete source-to-SWI or source-to-native realization theorem.
-/

@[expose] public section
