# A prover run that finishes although no model is computable

`universal.p` has 29 clauses. They describe a fixed universal machine on binary trees: `run(T,C)` is
configuration `C` after `T` steps, `sep(C)` must hold if `C` halts with output 0 (`h0`) and fail if it
halts with output 1 (`h1`). Vampire 5.0.1 answers `Satisfiable`:

    vampire --mode vampire -t 20 -m 3000 -to lpo -sp frequency -s 11 -av off -updr off -fde none -bce off universal.p

The clauses have models, but none is computable: if the interpretation of `p` is computable, then
`sep` is not, because it separates the programs that halt on themselves with output 0 from those that
halt with output 1.

## What is proved about the recorded files

The Lean kernel reads the files of this directory character by character.

- [ClockedRun](../../../../lean/mettapedia/Mettapedia/Validation/SaturatedModels/ClockedRun.lean):
  `universal.p` states the clocked theory of the machine. The 38 final clauses in
  `vampire_universal.tptp` have exactly the same models. No definitions or model updates were used.
  The final set is saturated for ground superposition with the precedence and the selected literals
  printed in `vampire_universal_active.txt`. A model exists. None is computable.
- [ClockedFamily](../../../../lean/mettapedia/Mettapedia/Validation/SaturatedModels/ClockedFamily.lean):
  the same for three systems of rules, with the same options and the same kind of ending. `parity` has
  a finite model; `compare` has a computable model but no finite one; `machine` has no computable
  model. All of this also holds without the clause `h0 != h1`.

So `Satisfiable`, a saturated final set and the shape of that set do not say which kind of model
there is. The general statements are in
[ClockedLadder](../../../../lean/mettapedia/Mettapedia/Logic/SaturatedModels/RecognizableSaturation/ClockedLadder.lean),
[ClockedInstances](../../../../lean/mettapedia/Mettapedia/Logic/SaturatedModels/RecognizableSaturation/ClockedInstances.lean) and
[ClockedSaturation](../../../../lean/mettapedia/Mettapedia/Logic/SaturatedModels/RecognizableSaturation/ClockedSaturation.lean).

## Computable models that no method finds

The four problems in `restarts/` differ in one closed term, in line `m18`. They run the same machine
with a time limit; when the time is up, it starts again from that term with one step more. From the
four terms the machine ends with output 0, ends with output 1, gets stuck, or is still running after 60
steps. Vampire stops on each with the 41 clauses that the general theorem predicts.

[UniformExtraction](../../../../lean/mettapedia/Mettapedia/Logic/SaturatedModels/RecognizableSaturation/UniformExtraction.lean)
proves for the whole family, one problem for each closed term `t`:

- the final set is saturated and there is a computable model, for every `t`;
- no computable function gives, for every `t`, the truth value of the one atom `sep(p(t,p(l,l)))` in some
  model of that problem;
- so whatever format is used for explicit models, if a program can check a description and evaluate a
  closed atom in it, then some problem of the family has no description in that format.

It is known that no checkable format covers all satisfiable clause sets, because satisfiability cannot be
enumerated. Here satisfiability is already certified by the saturated set, and a computable model exists.

## Why the search stops

The two `sep` clauses resolve to

    R0:  run(T,C) != h0 | run(U,C) != h1

Showing that R0 is redundant would need induction, so it is kept. One step of one clock gives

    E:   run(T,step(C)) != h0 | run(U,C) != h1

and one step of the other clock gives an instance of R0. Every other inference reduces to
`step(h0) != step(h1)`. The rules of the machine matter only in that their left sides do not overlap.

## When a model can be read off

In a saturated Horn set a fact of the least model comes only from a clause in which no negative literal is
selected and the positive literal is maximal. If the larger side of that literal contains all variables of
the clause, the conditions are smaller closed terms, and evaluation as a conditional rule ends. In the
final sets here exactly one clause is different:

    sep(X1) | h0 != run(X0,X1)

`X0` has to be searched for, and in the order used, every closed term `run(t,x)` is smaller than `sep(x)`.
With a Knuth-Bendix order and positive weights only finitely many closed terms are smaller than a given one,
so the search would end and the least model could be evaluated. A run with such an order therefore cannot end
on the four `machine` problems that contain `run(T,C) != h0 | sep(C)`. This is an argument, not a Lean
theorem. Measured: with KBO, Vampire ends on all 16 `compare` and `parity` problems and on none of the 8
`machine` problems.

- [horn_survey](../horn_survey/README.md): how often such clauses occur in finished runs on the TPTP.
- [unit_equations](../unit_equations/README.md): the same problem as unit equations, which no completion
  procedure can finish.

## Earlier work

- Janota, Rawson and Schulz, *Case study: saturations as explicit models in equational theories* (PAAR 2026):
  for unit equations a finished run is an explicit model. The Horn case is named there as the next step.
- Basin and Ganzinger, *Automated complexity analysis based on ordered resolution* (J. ACM 48, 2001): queries
  to a saturated Horn set are decidable if every maximal literal contains all variables of its clause, or if
  only finitely many terms are smaller; an example by Waldmann shows that they can be undecidable otherwise.
  That example has a simple computable model.
- Horbach and Weidenbach, *Decidability results for saturation-based model building* (CADE 2009): the same
  question for the least model of a saturated set.
- Hanf and Myers, *Nonrecursive tilings of the plane* (J. Symbolic Logic 39, 1974): a finite set of clauses,
  not Horn, with models but no computable one.

## Replay

No prover is needed. From the repository root, with the Lean project's dependencies in place:

    python3 -I -B metta/saturated_models/recognizable_saturation/clocked_machine/replay.py

This compiles the two theorem files again, so that they are about the files as they are now, and takes
about six minutes. `--vampire vampire` adds a live run and compares it with the recorded one.
`--python-only` skips Lean. `../replay_all.py` does this and everything else in the neighbouring directories.

- `test_checks.py` alters the recorded files in 26 ways and requires a refusal for the stated reason:
  a changed symbol, a missing, repeated or altered clause, a model update, another status, another
  selected literal, another precedence. Six harmless changes must pass.
- `check_saturation.py` and `check_output.py` are earlier independent checks in Python: 17 overlaps of
  a presentation by hand that keeps R0 and E, and the 38 final clauses compared with the input. The
  control `nodist.p` leaves 6 of 17 overlaps open, because `h0 != h1` is then available only as
  `step(h0) != step(h1)`; its models are the same.

## Measured

- `run_family.py`: 24 problems (three systems, eight subsets of `h0 != h1` and the two `sep` clauses)
  with 14 configurations. With the order above and selection 11 all 24 stop. The finite model builder
  succeeds on 14, exactly those that have finite models.
- `run_restarts.py`: the four problems with a restart. The order above stops on all four within 0.05
  seconds; the default options, KBO and the finite model builder do not stop within 10.
- `run_clocks.py`: other ways to count. Two steps per tick, and clocks written with `p` and `l` alone,
  still stop. With `run(s(T),C) = step(run(T,C))` none of 11 configurations stops within 5 seconds.
- E 3.3.3 with `--auto` finished on 2 of the 24.

## Limits

- The trace with the selected literals comes from a second run with the same options and more printing.
- What is certified is the final set, not the sequence of inferences inside the prover.
- Saturation is proved for ground instances with the given order and selection. Redundancy is entailment
  by smaller instances of final clauses.
- `machine` is one universal machine. No second one was built.
