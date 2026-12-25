# Can the final clauses of a finished Horn run be evaluated?

For [the clocked problems](../clocked_machine/README.md) they cannot, and one clause is responsible:
`sep(X1) | h0 != run(X0,X1)`. To decide `sep(x)` one has to search for `X0`. This survey counts such clauses
in finished runs on problems that were not made for the purpose.

## Two ways to evaluate

- **Downwards.** A fact of the least model comes only from a clause whose positive literal is among the
  selected ones. If every variable of the clause occurs in the larger side of that literal, the conditions
  are smaller closed terms, and evaluation as a conditional rule ends. If this holds for all such clauses,
  the final set is an explicit model. Proved in Lean for the signature of the clocked machine, for every
  order whose comparison is primitive recursive: `Clauses.computable_noMissing` in `MissingVariables.lean`.
- **Upwards.** Otherwise use the equations without conditions for rewriting, after a check that all critical
  pairs join, and collect facts: every way to meet the conditions of a clause with known facts gives a new
  one, unless it is an instance of a known fact. If this ends, rewriting and facts are an explicit model.

## Result

Problems: the 158 satisfiable CNF problems of TPTP 9.2.1 with at most one positive literal per clause, with
function symbols, and with at least one clause that is not a unit. Vampire 5.0.1, 5 seconds, selection 11, the
options of the clocked runs.

| order | finished | with a missing variable | of these, explicit model upwards |
|---|---|---|---|
| LPO | 36 | 11 | 11, with 1 to 49 facts |
| KBO | 63 | 0 | - |

64 problems finished with at least one of the orders. Ten of the 11, NLP104-1 to NLP113-1, are variants of
one text: "Every customer in a restaurant saw a person who drank a coffee". The other, SWV918-1, comes from a
machine-checked proof of type soundness for Java. Typical clauses, with shortened names:

    beverage(X0,X2) | ~patient(X0,X1,X2) | ~agent(X0,X1,X3) | ~drink(X0,X1)
    preallocated(X0) | ~hconf(X1,X0,X2)

`X1` does not occur in the positive literal, but only a few facts can meet the conditions. In all 11 models
every input clause was checked and holds, which also confirms these runs independently of the prover.

So every final set in this survey gives an explicit model in one of the two ways. A Horn problem, not made for
the purpose, on which a run ends and both ways fail is not known to us.

## When a negative literal is always selected

If the selection picks a negative literal in every clause that has one, a non-unit clause never gives a fact,
so only the positive units do. A finished run is then an explicit model as for unit equations: a closed atom
holds if its normal form under the unit equations, taken as rules, is an instance of a positive unit. For
ground clauses the first part is proved in Lean: a saturated set holds in the model that its positive units
generate (`horn_negative_selection` in `SelectedSuperposition`), and two closed terms are equal in it exactly when
the positive units entail it (`horn_negative_selection_initial`). So the model is computable exactly when the word
problem of the positive units is decidable. For the signature of the clocked machine and every order whose
comparison is primitive recursive, the path order of the recorded run included, it is: ordered rewriting with the
unit instances gives the normal forms of the model, a variable that occurs only in the smaller side taking the
least value (`Clauses.computable_units` in `UnitTables.lean`, `Clauses.computable_units_lpo`). The same holds for
every finite signature (`General.computable_units_finite` in `GeneralUnits.lean`). The check needs an order that orients the unit equations; it tries a few.

E 3.3.3 has two such selections, `SelectSmallestNegLit` and `SelectLargestNegLit`. Same 158 problems, 5
seconds, LPO and KBO, `NoSelection` for comparison:

| | finished | model checked against all input clauses | false input clauses |
|---|---|---|---|
| a negative literal selected | 60 | 53 | 0 |
| no selection | 18 | - | - |

The four runs with a negative literal selected finished on the same 60 problems. The 11 problems with a
missing variable above are among them. Seven models were not checked: three give a critical pair with the
simple orders tried here (CAT001-2, CAT002-2, NLP245-1), two would need narrowing (CAT020-1, GRP395-1),
and two have an equation with variables as a condition (CAT020-2, SWV973-1). Five problems finished only for
Vampire (NUM286-1, PLA030-1, SWV013-1, SWV015-1, SWV016-1), one only here (GRP395-1).

On the 24 clocked problems no machine run finished, as the argument predicts for the four with c1: it would
give an explicit model, and there is none. Four problems without c1 finished with KBO (compare-001,
compare-101, parity-001, parity-101); their clause c2 has an equation with variables as a condition, so
the check does not apply.

So in this collection such a selection costs little: 60 problems finished, against 64 for the Vampire runs
above, and each of the 60 final sets is a model that needs no search.

## Limits

- 36 and 63 of 158: most runs did not finish. The survey says nothing about those problems.
- Two provers, a few selections, two orders, one collection of problems.
- "Downwards" is judged from the variables alone, "upwards" was run and checked.
- The clocked problems themselves are outside the upward method: their conditions are equations.

## Use

    python3 -I -B test_survey.py                          # controls, no prover
    python3 -I -B survey.py out/results.ndjson --vampire vampire --tptp TPTP-v9.2.1
    python3 -I -B survey.py out/results.ndjson            # print the counts
    python3 -I -B bottom_up.py out/results.ndjson out/upwards.ndjson --vampire vampire --tptp TPTP-v9.2.1
    python3 -I -B negative_selection.py out/negative.ndjson --eprover eprover --tptp TPTP-v9.2.1 --jobs 4 --memory 2048
    python3 -I -B negative_selection.py out/negative.ndjson   # print the counts

`results.ndjson` gets one line for each attempt, `upwards.ndjson` one for each run that is evaluated upwards,
`negative.ndjson` one for each run of E.
