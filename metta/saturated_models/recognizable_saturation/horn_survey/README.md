# Can the final clauses of a finished Horn run be evaluated?

For [the clocked problems](../clocked_machine/README.md) they cannot, and one clause is responsible:
`sep(X1) | h0 != run(X0,X1)`. To decide `sep(x)` one has to search for `X0`. This survey counts such clauses
in finished runs on problems that were not made for the purpose.

## Two ways to evaluate

- **Downwards.** A fact of the least model comes only from a clause whose positive literal is among the
  selected ones. If every variable of the clause occurs in the larger side of that literal, the conditions
  are smaller closed terms, and evaluation as a conditional rule ends. If this holds for all such clauses,
  the final set is an explicit model. (An argument, not a Lean theorem.)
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

## Limits

- 36 and 63 of 158: most runs did not finish. The survey says nothing about those problems.
- One prover, one selection, two orders, one collection of problems.
- "Downwards" is judged from the variables alone, "upwards" was run and checked.
- The clocked problems themselves are outside the upward method: their conditions are equations.

## Use

    python3 -I -B survey.py results.ndjson                 # print the counts
    python3 -I -B test_survey.py                          # controls, no prover
    python3 -I -B survey.py new.ndjson --vampire vampire --tptp TPTP-v9.2.1
    python3 -I -B bottom_up.py new.ndjson up.ndjson --vampire vampire --tptp TPTP-v9.2.1

`results.ndjson` has one line for each attempt, `upwards.ndjson` one for each run that was evaluated upwards.
