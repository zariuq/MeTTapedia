# Recognizing whether a finished saturation has a computable model

The theorems are in `Mettapedia/Logic/SaturatedModels/RecognizableSaturation/Recognition`. This folder has the
problems and recorded Vampire runs that `Mettapedia/Validation/SaturatedModels/Recognition/GateRuns.lean` reads
inside the kernel, and the programs around them.

    python3 -O -I replay_all.py --lean-root LEAN        everything; compiles GateRuns.lean again
    python3 -O -I replay_all.py --python-only           the gate, and the witnesses and runs that are in out/
    python3 -O -I discover_vampire.py --vampire V       run Vampire on all 16 systems, into out/

`LEAN` is `lean/mettapedia` of this repository; no prover is needed for the first two.

- `runs/`: seven problems (`gatev1-open`, `gatev1-blocked`, `gatev1-cycling`, `flip-hard`, `flip-easy`, `mod-3`,
  `fenced-zero`), each with the report of a finished run and with a second run that also prints the active clauses.
- `verify_clocked_gate_v1.py`: runs the gate `../clocked-gate-v1.json` from its description and compares with the 27
  expected answers; 15 silent states are certified by a fixed point or a cycle.
- `check_positive_cert.py`: reads the partition witnesses that Lean writes, independently of Lean, and refuses nine
  altered ones. A partition is a finite device on trees that keeps the two outputs apart.
- `discover_vampire.py`: Lean prints the 16 problems and the predicted sizes; Vampire runs with the path order and
  selection of the theorems and with three other profiles; every attempt is logged, timeouts included.
- `mutate_recognition.py`: altered copies of the Lean files must fail inside the named theorem, and altered runs,
  problems and witnesses must be refused.
