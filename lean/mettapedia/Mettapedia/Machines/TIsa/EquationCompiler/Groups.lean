module

public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.Examples
public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.LiveExamples
public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.Install
public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.Postings
public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.Recheck

/-!
# A group of functions in a shared parameter bank

The source uses lexical callee names and scoped local bindings. The
first checks concern declarations (`Scope.closed`) and calls
(`whole_iff`, `operands_preserved`). The one-function specialization
`same_image` preserves the old command generator on self-calling inputs.

* `minimal`, `scheduled_call` and `placed` justify the shared bank
  and simultaneous changes of arity, including failed operands.
* `Table.dispatch` distinguishes function entries from return points.
  The latter belong to a particular function and its lexical path.
  `Stored.pop` retrieves a waiting closure and its old environment
  from that label and the saved words.
* `tick_ok`, `result_iff` and `enough` connect a word stack to a lexical
  evaluation in both directions. The grant list is arbitrary.
  `tail_iff` gives the stack-free case with capacity zero.
* `handoff` recovers the callee and its active argument prefix at the
  failed turn if no caller waits. With a waiting binder, restore the
  original call. A conservative implementation can also keep that
  original call at every handoff.

`Live.other_key_iff` permits retaining a compiled group when a new
equation lands outside its readers' footprint. `Live.revalidated_iff`
connects an incremental read of the dependencies
to a later call. The validator carries a word from its own invocation
and checks it on return. `Live.delayed` lets a caller postpone the check
when it runs the current definition. `Recheck.productive_bound` charges
each reset to the calls that qualified. Counting misses too can cause a
cycle even without any reuse (`Recheck.example_policy`). Estimates concern
word positions, calls and pending entries. A machine implementation
also needs the appropriate byte-level capability and representation.
-/
