#!/usr/bin/env python3
"""Compare whole planned joins across paid windows, including mixed keys."""

import argparse
from pathlib import Path
import random

from check_native_delta_rounds import BACKENDS, Fixture, agree, read_observation, run, snapshots


def make_case(index, rng):
    rows = [(0, "wanted", "yes", 0), (0, "wanted", "yes", 1),
            (0, "other", "yes", 2), (0, "wanted", "no", 3)]
    rows += [(rng.randrange(4), rng.choice(("wanted", "other")),
              rng.choice(("yes", "no")), n) for n in range(4, 36)]
    facts = [f"(parcel {group} (route {key} {label}) {switch})"
             for group, key, switch, label in rows]
    ready = ["(ask 0)", "(ask 2)"]
    answers = [f"(seen {group} {label})"
               for group, key, switch, label in rows
               if group in (0, 2) and key == "wanted" and switch == "yes"]
    source = "\n".join(["(seed)", *facts, facts[1]]) + """
(rule open (read (seed)) (make (ask 0) (ask 2)))
(rule select (read (ask $g) (parcel $g (route wanted $v) yes))
             (make (seen $g $v)))
"""
    return Fixture(f"planned-{index}", source, snapshots(["(seed)", *facts], ready, answers))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--fault", type=Path, help="host with a wrong planned-window offer")
    args = parser.parse_args()
    original, candidate = [p.resolve(strict=True) for p in (args.original, args.candidate)]
    rng = random.Random(6811)
    checks = 0
    for index in range(8):
        case = make_case(index, rng)
        for budget in (1, 2, 3, 4):
            for mode in ("outcomes", "run"):
                checks += agree(original, candidate, case, budget, mode, "checked")
    print(f"{checks} exact mixed-key paid windows.", flush=True)
    if args.fault:
        mutant = args.fault.resolve(strict=True)
        profile = "step=every;store=set;budget=4"
        case = make_case(0, random.Random(6811))
        reference = run(original, profile, case.source)
        unaffected = run(mutant, profile, case.source, fault="planned-window")
        if read_observation(unaffected) != read_observation(reference):
            raise ValueError("the fault changed the independent private execution")
        for backend in BACKENDS:
            broken = run(mutant, profile, case.source, backend, fault="planned-window")
            if (broken.returncode != 2 or broken.stdout or
                    b"posting loan left its window" not in broken.stderr):
                raise ValueError(f"{backend}: silently used a position at the upper cutoff")
        print("Both native routes refuse the bad planned-window offer.", flush=True)


if __name__ == "__main__":
    main()
