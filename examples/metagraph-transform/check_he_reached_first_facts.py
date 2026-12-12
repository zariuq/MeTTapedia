#!/usr/bin/env python3
"""Distinguish a dormant root read from a strict operand's suffix."""

import argparse
from itertools import product
from pathlib import Path
from subprocess import run

from check_equation_emission_vectors import require
from check_nested_bag_equation_application import BACKENDS, clean_environment


HERE = Path(__file__).resolve().parent
ANSWER, REFUSED, HIT, BUILD, READ, REFRESH, REPLAN = 23, 24, 28, 29, 30, 31, 32
REACHED = (
    BUILD, HIT, ANSWER, HIT, READ, REFRESH, REFUSED,
    BUILD, HIT, READ, REFRESH, REFUSED, HIT, READ, REFRESH, ANSWER,
    BUILD, HIT, READ, READ, REFRESH, ANSWER, REPLAN,
    BUILD, HIT, READ, REFRESH, ANSWER, REPLAN,
)
EAGER = (BUILD, HIT, HIT, BUILD, HIT, HIT, ANSWER, BUILD, HIT, ANSWER, BUILD, HIT, ANSWER)
EXPECTED = (
    "(ran strict-data)\n[()]\n[(early)]\n[()]\n[(early)]\n[(good)]\n"
    "[((remembered chosen) (remembered inert) later)]\n"
    "[()]\n[()]\n[((remembered chosen))]\n[()]\n[()]\n[((remembered chosen))]\n"
    "[((chosen one ready-a) (chosen two ready-b) missed)]\n[()]\n[((chosen one ready-a))]\n"
    "[((chosen one ready-a) (chosen two ready-b) missed)]\n"
    "[((together one one) (together two two) fallback)]\n[()]\n[((together one one))]\n"
    "[((together one one) (together two two) (together three three) fallback)]\n"
)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("binary", type=Path)
    p.add_argument("--observer", action="store_true", help="require reached/refresh traces")
    a = p.parse_args()
    guest = HERE / "once-he-reached-facts.metta"
    env = dict(clean_environment(), CETTA_HE_FIRST_DEMAND_PROBE="1",
               CETTA_HE_FIRST_DEMAND_PREPARED="1", CETTA_TCALC_EVAL="0")
    for key in ("CETTA_GC", "CETTA_GC_BUDGET_MB", "CETTA_HE_SHARED_EXECUTION",
                "CETTA_HE_CANONICAL_EXECUTION", "CETTA_PLACEMENT_KEY",
                "CETTA_TCALC_RESIDENT_FACTS", "CETTA_TCALC_LOAN_BINDINGS"):
        env.pop(key, None)
    modes = (("0", "eager", (BUILD,) * 4), ("resident", "eager", EAGER),
             ("resident", "reached", REACHED))
    count = 0
    for backend, gc, facts, (observer, method, expected_trace) in product(
            BACKENDS, ("default", "low"), ("default", "adaptive"), modes):
        selected = dict(env, CETTA_TCALC_FIRST_DEMAND=observer, CETTA_TCALC_FIRST_FACTS=method)
        if gc == "low":
            selected.update(CETTA_GC="1", CETTA_GC_BUDGET_MB="1")
        if facts != "default":
            selected["CETTA_TCALC_RESIDENT_FACTS"] = facts
        outcome = run([a.binary.absolute(), "--lang", "he", "--profile", "extended",
                       "--space-engine", backend, guest], env=selected, capture_output=True,
                      text=True, timeout=30)
        trace, diagnostic = [], []
        for line in outcome.stderr.splitlines():
            if line.startswith("resident-fact "):
                _, kind, n = line.split()
                if int(kind) in (ANSWER, REFUSED, HIT, BUILD, READ, REFRESH, REPLAN):
                    trace += [int(kind)] * int(n)
            else:
                diagnostic.append(line)
        require(outcome.returncode == 0 and not diagnostic, (backend, gc, facts, method,
                                                             outcome.returncode, diagnostic))
        require(outcome.stdout == EXPECTED, (backend, gc, facts, method, outcome.stdout))
        require(tuple(trace) == (expected_trace if a.observer else ()),
                ("changed read obligations", backend, gc, facts, method, trace, expected_trace))
        count += 1
    print(f"{count} reached-data, strict suffix and rescore observations passed.")


if __name__ == "__main__":
    main()
