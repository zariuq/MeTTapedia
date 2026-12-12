module

public import Mettapedia.Tools.AuditStandardAxioms
public import Mettapedia.Languages.Metamath.MM2SourceActionExecution

/-!
# Trust audit for ordered MM2 source-action execution

This opt-in audit preserves the explicit dependency checks for the source
action and verdict GSLT without making ordinary semantic elaboration replay
the entire axiom traversal.
-/


@[expose] public section

#audit_standard_axioms [Mettapedia.Languages.Metamath.MM2SourceActionExecution]
