# The same problem as unit equations

A Horn problem can be turned into unit equations with a function `ifeq`, read as "if the first two
arguments are equal then the third, else the fourth" (Claessen and Smallbone, *Efficient encodings of
first-order Horn formulas in equational logic*, 2018). For unit equations a finished run gives a
rewrite system that evaluates closed terms, and so an explicit model. Can the clocked problems of
[clocked_machine](../clocked_machine/README.md) be read in this way?

They cannot. `problems/universal.p` is the translation of the 29 clauses: 26 equations stay as they
are, and these five are new.

    ifeq(X,X,A,B) = A
    ifeq(h0,h1,false,true) = true
    ifeq(run(T,C),h0,sep(C),true) = true
    ifeq(run(T,C),h1,ifeq(sep(C),true,false,true),true) = true
    false != true

## What is proved

[HornEquations](../../../../lean/mettapedia/Mettapedia/Logic/SaturatedModels/RecognizableSaturation/HornEquations.lean),
for the equations of the universal machine:

- models with `false != true` exist;
- in every model with computable `p` and `sep`, `false = true`;
- if at least one of the last two equations with `run` is kept, no computable function gives equal
  values exactly to the closed terms that the equations make equal.

A finite, terminating and confluent set of rules with the same closed consequences would be such a
function. So no completion procedure can finish on this problem, whatever computable order it uses.
As clauses it is finished in a hundredth of a second.

[ClockedEquations](../../../../lean/mettapedia/Mettapedia/Validation/SaturatedModels/ClockedEquations.lean)
ties this to the file: the kernel reads `problems/universal.p` character by character and checks that
it is the printed form of these equations. `equation_file` then says that the models of the file are
exactly the models meant above, and that each of them, with the same carrier and functions, is a
model of the clauses.

## Measured

`run.py`: 24 problems (three systems; eight subsets of `h0 != h1` and the two `sep` clauses), one
second each. Counted is the best of three Vampire 5.0.1 and three E 3.3.3 configurations.

| problems | finished as clauses | finished as equations |
|---|---|---|
| `machine`, at least one `sep` clause | 6 of 6 | 0 of 6, impossible by the theorem |
| `machine`, no `sep` clause | 2 of 2 | 2 of 2 |
| `compare`, `parity`, at least one `sep` clause | 12 of 12 | 0 of 12, only measured |
| `compare`, `parity`, no `sep` clause | 4 of 4 | 4 of 4 |

The third encoding of the paper, with a function of its own for every condition, gives the same
table. `universal.p` in both encodings was also tried for 30 seconds with four configurations of
Vampire; none stopped.

## Use

    python3 -I -B encode.py ../clocked_machine/universal.p
    python3 -I -B test_encode.py
    python3 -I -B run.py out/attempts.ndjson --vampire vampire --eprover eprover --seconds 1

`test_encode.py` compares clauses and equations on every structure with two elements for seven small
clauses and both encodings, and requires that altered equations fail (59 checks). `run.py` takes the 24 problems that
`../clocked_machine/run_family.py` prints.
