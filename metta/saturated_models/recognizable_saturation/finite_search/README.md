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

The encoder that writes the clauses is this definition, run by Lean (`Tools/Formats/SaturatedModels/FiniteModels.lean`).

## What is checked for each answer

`exact.py` is a second implementation: it reads the problem, numbers the variables and builds the clauses itself.
`replay.py` compares both lists clause by clause and then judges stored answers without a solver:

* a *model* is turned into tables, and every clause of the problem is evaluated;
* an *exclusion* needs a proof: LRAT from CaDiCaL, or the certificate of `sat:solve` and `asp:solve` with its
  propagation, loop and Hall steps. The proof is checked against the clauses built here;
* an answer without a proof (MiniSat, Clingo) is reported as such. A timeout is no answer.

`sat:solve` and `asp:solve` share one implementation, and all services get the same clauses. Their agreement is
not independent evidence; the checks above are.

## Run

    python3 search.py OUT ...            ask the solvers (see --help)
    python3 replay.py OUT ...            judge the stored answers
    python3 replay.py recorded           the same for seven recorded tasks
    python3 controls.py OUT ...          controls with live solvers
    python3 test_exact.py                103 changes to problems, clauses, numbering, answers and proofs; also with -O

`results/` has the output of a complete run: 41 tasks and 52 controls. Two of the controls:

* The four-element table for law 1486 in which all elements are squares satisfies 64 of 64 instances. After changing
  the entry 0 ⋆ 0 six instances fail, and every service refutes the changed table.
* The added assumption "0 is not a square and 0 ⋆ 0 = 1" excludes this table and is wrong. The form "every element is a
  square, or 0 is not a square and 0 ⋆ 0 = 1" keeps the answers at the sizes tried and is proved in Lean
  (`AsymmetricImages/Law1486Structure.lean`, `transport_guarded`).

## Limit

The translation is meant as a reference, not for speed: the number of instances grows with n to the power of
(variables + compound subterms) of a clause. The universal machine with a two-element clock would need 17,657,042,012
instances at size 2, so no clauses are written for it; its two-element model is checked by evaluation instead
(`controls.py`, section `clock`, and in Lean). Exclusions concern one exact size and say nothing about others.
