# What a finished saturation run says about models

Problems, recorded runs and checks around one question: when a prover stops without a contradiction, which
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

The scripts directly in this directory, except `replay_all.py`, and `exchange_fixture` belong to an earlier
experiment. Its instructions are in `REPLAY.txt`.

## Check everything again

    python3 -I -B replay_all.py WORK

`WORK` is a new or empty directory for everything that is generated. Needed are Python 3.11 or later and the
Lean project in `lean/mettapedia` with its dependencies in place; no prover, solver or MeTTa program is
started. The run compares the statements of the Lean theorems with `theorems.txt`. `--python-only` leaves
Lean out and takes a few seconds.

Not included: the lower bounds for law 1486, which need a SAT solver to make 6.9 GB of proofs again
(`../smallest_models/replay.py`), and the runs of provers, which are described in the directories.
