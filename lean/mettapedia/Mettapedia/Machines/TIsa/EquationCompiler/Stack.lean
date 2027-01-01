module

public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Controls

/-!
# Calls with a waiting continuation

A binder can consume a result that is only available after a recursive
call. The judgment `Stack.Returns` gives the lexical reading. `answer_iff`
characterizes it by an evaluator with continuation closures. `Packed`
relates those closures to words below a stack end. The control transfer
uses a nonzero label and a dispatch table. This is the use of
defunctionalization described by Danvy and Nielsen in
[Defunctionalization at Work](https://tidsskrift.dk/brics/article/view/21684).
A pending body retains its scoped syntax throughout the construction.

* `dispatch`, `catalog_safe` and `keep_label` justify consecutive labels
  independent of path depth and repeated references.
* `answer_exact` relates any finite sequence of grants to the source
  judgment for every execution that did not run out of stack.
  `retry_report` and `retry_answer_iff` cover retries. A successful answer,
  a handoff and a paused job have distinct observations.
* `threshold`, `geometric` and `first_adequate` give the capacity threshold
  and the word costs of growth. `push_window` and `pop_window` justify
  a single formation for an entry in the address model.
* `Immediate.inline` permits replacing an immediately used name by its
  checked expression. `LateUse.exhausted` exhibits the failure from moving
  a checked computation across a pending call.

The entry syntax has already classified local and waiting producers.
The arithmetic operations may hand control back. Storage is private,
with natural word positions. Physical access additionally requires
a live capability, representable offsets and the stated capacity.
-/
