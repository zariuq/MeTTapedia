module

public import Mettapedia.Machines.TIsa.EquationCompiler.CountEquation
public import Mettapedia.Machines.TIsa.EquationCompiler.DivisionConstants
public import Mettapedia.Machines.TIsa.EquationCompiler.Stack
public import Mettapedia.Machines.TIsa.EquationCompiler.Groups
public import Mettapedia.Machines.TIsa.EquationCompiler.Records
public import Mettapedia.Machines.TIsa.EquationCompiler.IndexChecks
public import Mettapedia.Machines.TIsa.EquationCompiler.IndexScale

/-!
# From equations to execution on words

The common cases are parallel assignment, a branch, a lexical
binding and a transfer to another turn. Each checked operation
may return control to the language. There are several distinct
translation results.

* `Moves`, `Schedule` and `Placement` prove which old values can be
  overwritten and how to realize the chosen schedule with temporaries.
* `Slices`, `CheckedWords`, `DivisionTurns` and `DivisionConstants`
  connect source arithmetic to successful and unsuccessful turns.
* `FrameImage` and `RegionVisits` connect a successful word execution
  to region words. `CountEquation` gives a closed arithmetic result
  for a concrete emitted loop.
* `Stack` and `Groups` use the same tree of scoped instructions.
  They prove which calls a common bank and a private stack implement,
  including suspension, change of arity and handoff.
* `Records` gives the separate reading, construction, publication
  and collection laws for ground data.
* `IndexFacts` gives the bounds for signed and unsigned comparisons,
  acquiring and transferring a word span, joining branches, and
  checking one endpoint for many accesses. `Scale` states when to
  compare a word count, a byte sum or a difference with a borrow test.

The results state their own input languages and observation boundaries.
They do not yet compose into an end-to-end machine-code theorem for
arbitrary groups with mutable heaps.
-/
