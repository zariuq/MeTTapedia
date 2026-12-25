# What a finished saturation run says about models

Problems, runs and checks around one question: when a prover stops without a contradiction, which
models does its final set of clauses give?

| directory | content |
|---|---|
| [clocked_machine](clocked_machine/README.md) | Horn problems on which a run ends although no model is computable, or although no method finds a computable model |
| [unit_equations](unit_equations/README.md) | the same problem translated into unit equations |
| [horn_survey](horn_survey/README.md) | how often the critical kind of clause occurs in finished runs on the TPTP |
| [finite_search](finite_search/README.md) | models and exclusions of given sizes with SAT and answer set solvers, checked again |
| [mixed](mixed/README.md) | answers of different provers and solvers to one question, judged by one program |
| [quotients](quotients/README.md) | finite quotients of saturated systems of equations |
| [smallest_models](../smallest_models/README.md) | least countermodels for law 1486 of the Equational Theories Project |

The runs that Lean theorems are about are stored in `clocked_machine` and `unit_equations`. `../make_runs.py` makes the
other runs again, in folders `out/`.

## Check everything

    python3 -I -B replay_all.py WORK

`WORK` is a new or empty directory for everything that is generated. Needed are Python 3.11 or later and the
Lean project in `lean/mettapedia` with its dependencies in place; no prover, solver or MeTTa program is
started. A check without its runs is reported as skipped. `--python-only` leaves Lean out and takes a few
seconds.

Not included: the lower bounds for law 1486, which need a SAT solver to make 6.9 GB of proofs again
(`../smallest_models/replay.py`), and the surveys of `horn_survey`.
