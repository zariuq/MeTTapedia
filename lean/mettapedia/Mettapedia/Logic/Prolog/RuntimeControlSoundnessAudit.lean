module

public import Mettapedia.Tools.AuditStandardAxioms
public import Mettapedia.Logic.Prolog.RuntimeControlSoundness
public import Mettapedia.Logic.Prolog.SourceRuntime
public import Mettapedia.Logic.LP.RuntimeExceptionSoundness

/-!
# Trusted-base audit for canonical runtime grounding

These commands make the axiom dependencies of the executable conservation and
least-model endpoint visible in ordinary Lean build output.
-/


@[expose] public section

#audit_standard_axioms [
  Mettapedia.Logic.LP.RuntimeDatabase,
  Mettapedia.Logic.LP.RuntimeException,
  Mettapedia.Logic.LP.RuntimeExceptionSoundness,
  Mettapedia.Logic.LP.RuntimeQuery,
  Mettapedia.Logic.LP.RuntimeQueryConservation,
  Mettapedia.Logic.LP.RuntimeRestoration,
  Mettapedia.Logic.LP.RuntimeTerm,
  Mettapedia.Logic.LP.RuntimeUnificationSoundness,
  Mettapedia.Logic.LP.RuntimeUnifierSoundness,
  Mettapedia.Logic.Prolog.RuntimeControl,
  Mettapedia.Logic.Prolog.RuntimeControlSoundness,
  Mettapedia.Logic.Prolog.SourceRuntime]
