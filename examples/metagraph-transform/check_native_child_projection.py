#!/usr/bin/env python3
"""Verify child loans through nested native reads and paid publication cuts."""

import argparse
from pathlib import Path

from check_native_delta_rounds import BACKENDS, Fixture, agree, read_observation, run, snapshots


WIDTHS = (0, 1, 7, 8, 9, 65, 257)


def fixture(width):
    kids = ["port" if i == 0 else "(shared child)" for i in range(width)]
    vector = "(" + " ".join(kids) + ")"
    other = ("(" + " ".join(kids[:-1] + ["different"]) + ")") if kids else "(other)"
    labels = [f"key-{i:02}" for i in range(33)]
    initial = [vector, *(f"(given {name} {vector})" for name in labels),
               f"(given rejected {other})"]
    # Repeat a native term as both a root and a child, and include a wrong
    # child at the same outer head and (except at zero) the same arity.
    middle = [f"(published {vector} {name})" for name in labels]
    answer = [f"(found {name})" for name in labels]
    source = "\n".join([*initial, initial[1], vector]) + f"""
(rule pass (read (given $id {vector})) (make (published {vector} $id)))
(rule confirm (read (published {vector} $id)) (make (found $id)))
"""
    return Fixture(f"borrowed-children-{width}", source, snapshots(initial, middle, answer))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("reference", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--fault", type=Path)
    args = p.parse_args()
    original, candidate = [file.resolve(strict=True) for file in (args.reference, args.candidate)]
    checks = 0
    for width in WIDTHS:
        case = fixture(width)
        for budget in (1, 2, 3, 4):
            for mode in ("outcomes", "run"):
                checks += agree(original, candidate, case, budget, mode, "checked")
    print(f"{checks} exact native child-projection and cutoff comparisons.")
    if args.fault:
        body = "\n".join(f"(source key-{i:02})" for i in range(12))
        body += "\n(rule publish (read (source $id)) (make (result $id)))\n"
        requested = "step=every;store=set;budget=5"
        normal = run(original, requested, body)
        read_observation(normal)
        mutant = args.fault.resolve(strict=True)
        private = run(mutant, requested, body, fault="child-projection")
        if read_observation(private) != read_observation(normal) or private.stdout != normal.stdout:
            raise RuntimeError("child fault changed the independent private execution")
        for backend in BACKENDS:
            refusal = run(mutant, requested, body, backend, fault="child-projection")
            lines = refusal.stdout.splitlines()
            if (refusal.returncode != 1 or len(lines) != 2 or
                    not lines[0].startswith(b"(interpretation ") or
                    not lines[1].startswith(b"(explored ") or
                    b"(memory exhausted)" not in lines[1] or b"(finished false)" not in lines[1] or
                    b"projection fault left the original suffix intact" not in refusal.stderr):
                raise RuntimeError((backend, "unexpected failed publication", refusal))
        print("Both native routes refuse a failed projection and keep the old occurrences in order.")


if __name__ == "__main__":
    main()
