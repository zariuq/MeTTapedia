# Reading finished saturations as models

A saturation prover that stops on a satisfiable problem leaves a final clause set. These tools read a model
from it, check the model against the original problem, and answer questions with evidence that a receiver
can check again. The prover's output is a proposal and is never trusted.

## Replay without a prover

    python3 -I -B replay.py --lean-root LEAN --cetta CETTA --tptp TPTP

`LEAN` is `lean/mettapedia` of this repository with its pinned toolchain, `CETTA` a CeTTa binary with the
`relay` module loader and `tcalc` language, `TPTP` a TPTP v9.2.1 root.
Omit `--lean-root LEAN` for only the executable tests. `--runs RUNS` adds the outputs of `e_runs.py` and
`transcript.py`, and `--full` the survey; these outputs are not in the repository. The Lean audit
(`audit_lean.py`) follows all theorems of `SaturationReadout` to their axioms.

## Two examples

    python3 -I -B negsel.py CAT001-2.p OUTPUT --tptp TPTP
    python3 -I -B regular.py examples/parity.p examples/parity.json --query fire 'even(s(s(z)))'

The first reads an output of E with a negative selection and checks the model of its positive units against
every input clause. The second checks a tree automaton as the least model of a program with infinitely many
facts.

## What is where

| Purpose | Files |
|---|---|
| Model of the positive units, checked by narrowing | `negsel.py`, `eqlogic.py`, `tptp.py` |
| Second reader, sharing no code with it | `second_reader.py` |
| Automaton certificates: check, construct, fuzz | `regular.py`, `construct.py`, `fuzz_regular.py` |
| Covers of branches: check, produce | `branches.py`, `make_cover.py` |
| Finite models of first-order problems | `fol.py` |
| Relay library and its clients | `relay/` |
| The case rule over a branch cover as a higher-order GSLT module, its evidence checked by a receiver, also inside Relay | `relay/Cover.module`, `relay/cover_module.py`, `relay/readout_cover.metta` |
| To Lean: branch certificates, evidence for the cover judgement | `cert_to_lean.py`, `relay/evidence_to_lean.py` |
| Controls and audits | `test_*.py`, `audit_narrowing.py`, `audit_lean.py`, `mutate_readout.py` |
| Prover runs and their evaluation | `e_runs.py`, `check_survey.py`, `vampire_survey.py`, `survey_*.py`, `fresh_*.py`, `ablate.py`, `transcript.py` |

The Lean theory is in `Mettapedia/Logic/SaturatedModels/SaturationReadout/`: `Receiver` (what a verdict
means), `RegularLayer` and `Unfolding` (when an automaton is the least model, as a finite check),
`UniformFamily` (a family of programs that always have such an automaton), `Narrowing` and `ClauseCheck` (a
finished search misses no solution, and a problem whose clauses all pass the check has the model), `Branches`,
`Revision` and the examples.

## Limits

- "Holds" rests on one implementation of the clause check. The rules of the check are proved in Lean
  (`checked_model`); that the program follows them is not proved. `audit_narrowing.py` tests it against ground
  evaluation.
- For problems that are not Horn the positive units are only a candidate, and usually not a model.
- Covers use propositional split atoms.
