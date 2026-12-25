# Saturated models: checkers and prover runs

When a saturation-based prover stops without a contradiction, its final clauses describe a model.
The programs here check such models and prover runs without trusting the prover. The theory is in
`lean/mettapedia/Mettapedia/Logic/SaturatedModels`; the Lean files that read recorded runs are in
`Mettapedia/Validation/SaturatedModels`.

| Where | What |
|---|---|
| `*.metta` | Checkers: rewrite systems (`trs_model`, `ordered_trs_model`, `ordered_completion_cert`), clauses with several literals (`regular_quotient_model`, `conditional_model_cert`, `affine_fol_model`), finite models (`finite_model_checker`, `quotient_cardinality`), proofs that no finite model exists (`finite_bijectivity_cert`, `infinity_obstruction`, `general_obstruction`) and two transition systems (`transition_discriminator`) |
| `test_refusals.py`, `test_regressions.py`, `outcomes.py` | Altered certificates must be refused; regression tests; the table of claims and outcomes |
| `vampire_extract.py`, `ordered_cert_engine.py`, `nonunit_avatar_engine.py`, `obstruction_synth.py` | From the output of a prover to a certificate |
| `stamp_*.py`, `certify_completions.py`, `generate_stamp_implications.py` | The 304 problems of the STAMP set: ordered completions, finite countermodels, and proofs that no finite countermodel exists |
| `finite_images/` | Certificates for finite quotients that keep given terms apart |
| `asymmetric_images/`, `smallest_models/` | Law 1486 of the Equational Theories Project: countermodels and their smallest sizes |
| `recognizable_saturation/`, `recognition/` | Finite saturated clause sets without a computable model: problems, checkers, altered copies that must be refused |
| `saturation_readout/` | Answers from a finished saturation, with evidence that a receiver can check again, also in Relay |
| `gslt/` | The proof calculi as GSLT modules |

## What is stored and what is not

What provers, solvers and scripts write is not in the repository. The one exception is the text that Lean
theorems are about: 48 problems and recorded Vampire runs, read by `ClockedRun`, `ClockedFamily`,
`ClockedHistory`, `ClockedEquations` and `GateRuns` (in `recognition/runs` and
`recognizable_saturation/{clocked_machine,unit_equations}`).

    python3 make_runs.py --vampire V --eprover E --cadical C --clingo G --minisat M --cetta T --cetta-source DIR

makes the rest, in folders `out/` that git ignores. A check that needs such a run says so when it is missing.

`test_refusals.py`, `test_regressions.py` and `test_stamp.py` start the programs themselves and find them through
`VAMPIRE_BIN`, `EPROVER_BIN` and `CETTA_ROOT` (a built CeTTa checkout).

## The STAMP problems

They belong to Janota, Rawson and Schulz, *Case Study: Saturations as Explicit Models in Equational Theories*
(<https://arxiv.org/abs/2602.16324>), and are at <https://people.ciirc.cvut.cz/~janotmik/stamp/>. The scripts look for
them, and for the results of the searches, in `scratch/saturated-models` beside the repository, or take a directory.

- `stamp_replay.py` rebuilds each problem from its CNF, checks the ordered system and proves that it has infinitely
  many normal forms; `stamp_ordered_kernel.py` and `check_ordered_kernel.py` do this in the Lean kernel.
- `stamp_finite.py` and `stamp_factor.py` check finite tables against the CNF and against the final equations.
- `gslt/check_gslt_transform_stamp210.py` replays the 210 proofs that no finite countermodel exists.
- `certify_completions.py` writes certificates for the ordered completions; `replay_certificates.py` checks them in
  CeTTa.
