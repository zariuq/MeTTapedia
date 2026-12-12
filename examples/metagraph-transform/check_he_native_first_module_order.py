#!/usr/bin/env python3
"""Use the test prelude fixture to distinguish physical from module order."""

import argparse
from itertools import product
from pathlib import Path
from subprocess import run

from check_equation_emission_vectors import require
from check_nested_bag_equation_application import BACKENDS, clean_environment


HERE = Path(__file__).resolve().parent
EXPECTED = ("[()]\n[(local-value imported-value absent)]\n[(local-value)]\n"
            "[()]\n[()]\n[(local-after)]\n[(local-after imported-value absent)]\n[(local-after)]\n")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("binary", type=Path, help="instrumented build with the test-only prelude fact")
    args = p.parse_args()
    env = dict(clean_environment(), LC_ALL="C", CETTA_TCALC_EVAL="0",
               CETTA_HE_FIRST_DEMAND_PROBE="1", CETTA_HE_FIRST_DEMAND_PREPARED="1")
    for key in ("CETTA_GC", "CETTA_GC_BUDGET_MB", "CETTA_HE_SHARED_EXECUTION",
                "CETTA_HE_CANONICAL_EXECUTION", "CETTA_PLACEMENT_KEY",
                "CETTA_TCALC_RESIDENT_FACTS", "CETTA_TCALC_LOAN_BINDINGS"):
        env.pop(key, None)
    modes = ("owned", "reached", "scan", "hybrid")
    count = 0
    for backend, capture, mode in product(BACKENDS, ("default", "adaptive"), modes):
        selected = dict(env, CETTA_TCALC_FIRST_DEMAND="0" if mode == "owned" else "resident",
                        CETTA_TCALC_FIRST_FACTS=mode)
        if capture == "adaptive":
            selected["CETTA_TCALC_RESIDENT_FACTS"] = "adaptive"
        result = run([args.binary.absolute(), "--lang", "he", "--profile", "extended",
                      "--space-engine", backend, HERE / "once-he-imported-prefix.metta"],
                     env=selected, text=True, capture_output=True, timeout=30)
        stats, diagnostics = {}, []
        for line in result.stderr.splitlines():
            if line.startswith("resident-fact "):
                _, kind, amount = line.split()
                stats[int(kind)] = stats.get(int(kind), 0) + int(amount)
            else:
                diagnostics.append(line)
        require(result.returncode == 0 and not diagnostics and result.stdout == EXPECTED,
                (backend, capture, mode, result.returncode, result.stdout, diagnostics))
        require(stats.get(42, 0) >= 2 and stats.get(29, 0) == 1,
                ("did not prepare two ordered words on one plan", backend, capture, mode, stats))
        if mode == "hybrid":
            require(stats.get(41, 0) == 2 and stats.get(33, 0) == 1 and stats.get(40, 0) == 1,
                    ("current/stale/current not reached", backend, capture, stats))
        count += 1
    print(f"{count} mixed-prefix module-order observations passed.")


if __name__ == "__main__":
    main()
