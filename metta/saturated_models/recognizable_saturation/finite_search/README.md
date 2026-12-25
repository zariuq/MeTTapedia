# Models with exactly n elements: from clauses to checked answers

A problem is a list of clauses with equality (`problems/*.p`), or one equation with one ground question in the
format `one-law-case/1` (`problems/*.json`). For a given size the clauses are translated into propositional clauses about the
tables of a model: one variable per entry `f(v1,..,vk) = v` and per `p(v1,..,vk)`. Every clause is instantiated by all
values of its variables and of its compound subterms. Nothing is added to break symmetries, and different constants
may denote the same element.

## What is proved

`Logic/SaturatedModels/RecognizableSaturation/FiniteTables.lean`:

| theorem | statement |
|---|---|
| `encode_iff` | the propositional clauses are satisfiable exactly if the problem has a model with n elements |
| `decode_satisfies`, `code_satisfies` | a satisfying assignment gives tables, and tables give an assignment |
| `no_model_of_lrat` | a proof accepted by Lean's LRAT checker excludes size n |
| `stable_iff_eval` | with a choice for every variable and one constraint per clause, stable models and satisfying assignments agree |
| `cycle_satisfied_not_stable` | without the choices this fails: `a :- b`, `b :- a` do not give the model {a,b} of `a or b` |

`Logic/SaturatedModels/RecognizableSaturation/FiniteValues.lean`, the same clauses with atoms for values (below):

| theorem | statement |
|---|---|
| `encodeV_iff` | the clauses with atoms for values are satisfiable exactly if the problem has a model with n elements |
| `decodeV_satisfies`, `codeV_satisfies` | a satisfying assignment gives tables, and tables give an assignment |
| `no_model_of_lratV` | a proof accepted by Lean's LRAT checker excludes size n |

The encoder that writes the clauses is this definition, run by Lean (`Tools/Formats/SaturatedModels/FiniteModels.lean`).

## What is checked for each answer

`exact.py` is a second implementation: it reads the problem, numbers the variables and builds the clauses itself.
`replay.py` compares both lists clause by clause and then judges the answers without a solver:

* a *model* is turned into tables, and every clause of the problem is evaluated;
* an *exclusion* needs a proof: LRAT from CaDiCaL, or the certificate of `sat:solve` and `asp:solve` with its
  propagation, loop and Hall steps. The proof is checked against the clauses built here;
* an answer without a proof (MiniSat, Clingo) is reported as such. A timeout is no answer.

`sat:solve` and `asp:solve` share one implementation, and all services get the same clauses. Their agreement is
not independent evidence; the checks above are.

## Run

    python3 search.py out/search ...     ask the solvers (see --help)
    python3 replay.py out/search ...     judge the answers
    python3 controls.py OUT ...          controls with live solvers
    python3 test_exact.py                103 changes to problems, clauses, numbering, answers and proofs; also with -O
    python3 values.py out/values PROBLEM:N ... --lean-root DIR --cadical C --cetta T   atoms for values: ask and check
    python3 values.py COPY PROBLEM:N ... --lean-root DIR                               judge the answers in a copy again
    python3 test_values.py --lean-root DIR                                             4 altered answers, each refused

`../../make_runs.py` asks for the answers that the tests and `../replay_all.py` use: seven tasks with `search.py`, ten
with `values.py`. The answers themselves are not in the repository. Two of the 52 controls:

* The four-element table for law 1486 in which all elements are squares satisfies 64 of 64 instances. After changing
  the entry 0 ⋆ 0 six instances fail, and every service refutes the changed table.
* The added assumption "0 is not a square and 0 ⋆ 0 = 1" excludes this table and is wrong. The form "every element is a
  square, or 0 is not a square and 0 ⋆ 0 = 1" keeps the answers at the sizes tried and is proved in Lean
  (`AsymmetricImages/Law1486Structure.lean`, `transport_guarded`).

## Atoms for values

The reference translation guesses the values of all compound subterms of a clause at once: n to the power of
(variables + compound subterms) instances, 17,657,042,016 for the universal machine at size 2. `encodeV` names the values
instead. For each assignment of the variables of a clause there is an atom for the value of each subterm and one for
the truth of each literal; a compound subterm f(t1,..,tk) gets n^(k+1) clauses that derive its value from the cells,
no term gets two values, the atom of a literal implies the literal, and some literal of the clause holds. The cells
are numbered as before, so `model` reads the answers.

| task | clauses | CaDiCaL | `sat:solve` | `asp:solve` |
|---|---|---|---|---|
| universal machine (`../clocked_machine/universal.p`), size 2 | 23,026 | excluded | excluded | excluded |
| the same without `dist` (`nodist.p`), size 2 | 23,017 | excluded | excluded | excluded |
| universal machine, size 3 | 354,204 | excluded | not run | not run |
| two-element clock (`clock-two-points.p`), size 2 | 22,948 | model | model | model |
| the same, size 3 | 353,769 | model | not run | not run |
| the seven tasks of `search.py` | 60 to 19,735 | the same answers | the same answers | the same answers |

Every answer is checked: a model by evaluation in Lean, an LRAT proof by Lean against the clauses and their numbering
(`lratv`), a certificate of `sat:solve` or `asp:solve` by `exact.py` against the same clauses. The answers took at
most 2 seconds. The machine has no finite model at all, since a finite model would be computable
(`machine_no_computable`); the exclusions at sizes 2 and 3 agree with this.

## Limit

The reference translation is meant as a check, not for speed; with it the universal machine with a two-element clock
would need 17,657,042,012 instances at size 2, so its two-element model is checked by evaluation in `controls.py`
(section `clock`) and in Lean, and with atoms for values as above. Exclusions concern one exact size and say nothing
about others.
