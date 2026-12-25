# One claim, several kinds of evidence

`claims.json` has the receiver's side: clause theories, statements, and the class of models that a claim is about.
`produce.py` asks provers and solvers and writes what they send to `out/evidence.json`. `check.py` rebuilds every problem from the claim and decides what each
piece of evidence shows. The answer is *established*, *refuted*, *open* (with the reason), or *REFUSED* for evidence that
does not hold.

| theory | statement | in | evidence | outcome |
|---|---|---|---|---|
| machine without `dist` | `h0 != h1` | every model | superposition | established from `run0`, `c1`, `c2` |
| machine without `dist` | `run(T,C) != h0 \| run(U,C) != h1` | every model | superposition | established from `c1`, `c2` |
| compare | `sep(..)` for one equal pair | every model | superposition, clauses chosen by running the machine | established |
| compare | `~sep(..)` for one unequal pair | every model | the same | established |
| exchange | `b(c) = c` | every finite model | table with 2 elements | refuted |
| exchange | `b(a(c)) = c` | every model | superposition ends saturated | open |
| | | | normal forms | refuted |
| exchange | `b(a(c)) = c` | every finite model | no model with 2 elements | open: one size only |
| | | | superposition with two inversions | established |
| exchange | `b(a(c)) = c` | every model with 1, 2, 3, 4 elements | `sat:solve`, `asp:solve` | established |
| exchange | `b(a(c)) = c` | normal-form algebra; the table `swap` | evaluation | refuted; established |
| exchange without `g(f(X)) = X` | `b(a(c)) = c` | every finite model | table with 2 elements | refuted |

Exchange has the equations `g(f(X)) = X` and `a(b(f(X))) = f(X)`. So for the same equation the answers differ for all models, all
finite models and one particular table, and each needs its own kind of evidence. An *inversion* is the step from
`g(f(X)) = X` to `f(g(X)) = X`. It holds in finite models only, and a proof that uses it is never counted for all models.
The two machine theories are those of `../clocked_machine`. The first two rows show what the clauses `c1` and `c2`
add: they make the outputs different without a clause that says so.

## Who checks what

* `superposition.py` reads the certificate of the MeTTa prover and repeats each step: parents, positions, substitution,
  conclusion. The first clauses must be those of the claim. It does not check the ordering of the prover, which matters
  for finding a proof but not for its truth.
* `produce.py` gives every certificate to `Superposition.module` as well, with the query `refutes`, and to `mixed:receive` in Relay,
  where the problem is parsed again. All refutations are accepted by both, and refused by both if the first clause is
  missing. A saturated or stopped search has no certificate, and none of these programs reads one.
* Exact sizes go through `../finite_search`: clauses and numbering are rebuilt there, then the proof steps are checked.
* A proof names the clauses of the theory that it starts from, so it stays valid when other clauses change.
  `translate` rewrites a proof after clauses or symbols have been renamed; the result is checked like any other.

## Run

    python3 produce.py --cetta CETTA --cetta-source DIRECTORY [--relay RELAY --relay-source DIRECTORY]
                                           ask the services; `out/log.json` has their versions and times
    python3 check.py                       judge the evidence
    python3 test_mixed.py                  97 checks: changes to theories, claims, tables and proofs; also with -O

With the whole theory and 200 steps the prover did not find the two machine computations; it found them at once from the clauses
that the run of the machine uses. `log.json` lists the unsuccessful searches too.
