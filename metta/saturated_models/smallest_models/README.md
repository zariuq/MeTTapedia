# Smallest countermodels for Laws 1486 and 2126

Law 1486 is `x = (y ⋆ x) ⋆ (x ⋆ (z ⋆ z))`, Law 2126 its mirror image. For 39 equations each, finite models are
known in which the law holds and the equation fails. This directory determines the least size of such a
model for all 78 pairs:

| equations | least size |
|---|---|
| 3862, 3877, 3918, 3955, 3993 under Law 1486; 3456, 3457, 3511, 3512, 3513 under Law 2126 | **18** |
| the other 34 under each law | **11** |

One table of each size is enough: `tables.json` has an 18-element table in which all 39 equations fail, and an
11-element table in which the 34 others fail. For Law 2126 exchange the arguments.

## Why 18

Write `u → v` if `v = u ⋆ (z ⋆ z)` for some `z`. Call an element without a predecessor a *source*.
(A graph form of the law, and the partition of the squares below, are from the discussion named at the end.) The ten
equations have the form `x ⋆ z = (y ⋆ (x ⋆ z)) ⋆ z` or its mirror image, and such an equation can fail only if
`z` is a source.

On the elements that do have a predecessor the arrows form a graph with simple properties: from every vertex
there is exactly one path of length two to every square, and at most one to any other vertex; a nonsquare
has no path of length two to itself, but it has a square predecessor; every vertex has a square successor.
The successors of a source are nonsquares, their square successors partition the squares, and no two of them
have a common successor. So a model with a source and at most 17 elements gives such a graph on at most 16
vertices with a *cover made of nonsquares*, and there is none.

The last step is a finite check. The block sizes of the partition give 898 cases, and each is refuted by a
SAT solver with a proof that is then checked. On 17 vertices the first such graph appears; it is the one
behind the table with 18 elements. For the other equations a nonsquare is enough, and no graph with a
nonsquare has fewer than 11 vertices.

## What is proved where

| statement | evidence |
|---|---|
| the graph properties, the reduction to the cases, completeness of the case list | Lean, `Law1486Graph`, `Law1486Sizes` |
| `minimum1486`, `minimum2126`: least size for every equation, *if* the listed cases are unsatisfiable; `minimum_of_proofs`: the same for all 78, *if* the checker accepts some proof for each case | Lean, `Law1486Minimum`; axioms `propext`, `Classical.choice`, `Quot.sound` |
| both tables satisfy the law, and each equation fails | Lean kernel, and `check_tables.py` |
| every listed case is unsatisfiable | LRAT proofs from CaDiCaL, accepted by Lean's verified checker, compiled to a program |

The last row is not a kernel proof: it relies on the Lean compiler and on the run. The checker, the numbering
and the case list are the ones in the hypotheses of the theorems (`unsat_of_refutes`, `coverCases`), and the
solver itself is not trusted. `check_cases.py` rebuilds the formulas from the description above and compares
them clause by clause, confirms the proofs of the smaller cases with a separate program, and tests that
altered proofs are refused and that the first satisfiable sizes are satisfiable.

The Lean files are in `Mettapedia/Logic/SaturatedModels/AsymmetricImages/`, the program in
`Mettapedia/Validation/SaturatedModels/Law1486Cases.lean`.

## Replay

    python3 replay.py              everything; about a quarter of an hour on one core
    python3 replay.py --largest 13 a shorter run that covers the sizes up to 13

`results/cases.txt` has the output of a complete run: solver time, proof size and checking time for each of the
943 cases (898 with a cover, 45 with a nonsquare).
The largest proof has about 300 MB; proofs are deleted after they are checked.

## Notes

* The bounds say nothing about which sizes above the least one are possible.
* The equation numbers are those of the Equational Theories Project.

## Earlier work

Finite models of Law 1486 were studied in the discussion of the Equational Theories Project in November and
December 2024, in the threads
[Austin pairs](https://leanprover-community.github.io/archive/stream/458659-Equational/topic/Austin.20pairs.html) and
[Understanding Finite 1486 Magmas](https://leanprover-community.github.io/archive/stream/458659-Equational/topic/Understanding.20Finite.201486.20Magmas.html).

- M. Bolan stated the law as a property of directed graphs, posted models with 11, 18 and 21 elements, and
  found with Vampire the first countermodel for 3862 and 3877, which has 21 elements. He noted that sizes
  between 13 and 21 had not been searched completely.
- B. Le Floch constructed models with n² + 2 elements for n ≥ 3 and showed that the sets of square successors
  used above are disjoint and contain every square.

We evaluated the posted tables. The one with 11 elements already refutes the 34 equations of the second row, and so
does the one with 18. Neither refutes the five of the first row. The project's repository has 1497 different
tables; those that refute anything here have 21 elements.

What this directory adds is an 18-element table for the first row, and the exclusion of all smaller sizes in both
rows. We found no earlier source for either, in these threads, the repository and the project's paper.
