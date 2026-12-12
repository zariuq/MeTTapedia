module

public import Mettapedia.Languages.Agda.Intrinsic.Controls

/-!
# Intrinsic operational foundation for the Agda host

This aggregate includes scoped terms, the authored conditional rule table,
its independent reduction comparison, the presheaf event interpretation,
OSLF on program terms, and lowering to contextual reference execution.

Typing and typed conversion for these terms, full compiler adequacy,
declaration admission, source adequacy, and native C integration are not
provided by this aggregate.
-/

@[expose] public section
