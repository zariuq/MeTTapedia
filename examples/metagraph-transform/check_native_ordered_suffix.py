#!/usr/bin/env python3
"""Verify paid native windows across data layout changes and metadata appends."""
import argparse
import os
from pathlib import Path

from check_native_delta_rounds import BACKENDS, Fixture, agree, read_observation, run, snapshots


def capacity_fixture():
    # Interleave two heads. A kept relation's materialized order need not
    # coincide with the order in which the delta runner admitted its atoms.
    atoms = ["(seed)"]
    for i in range(4096):
        atoms.append(f"(data group {i})")
        if i % 1024 == 0:
            atoms.append(f"(keep {i})")
    text = "\n".join(atoms + [atoms[3]]) + """
(rule first (read (seed)) (make (ready)))
(rule finish (read (ready) (data group $value)) (make (finished)))
"""
    return Fixture("ordered-capacity", text, snapshots(atoms, ["(ready)"], ["(finished)"]))


def declaration_fixture():
    return Fixture("declaration-at-a-new-position", """
(= (f 1) u) (: a T) (= (f 1) u)
(rule derive (read (= (f $v) $r) (: a T)) (make (= (g $v) $r)))
(rule use (read (= (g 1) $r)) (make (seen $r)))
""", snapshots(["(= (f 1) u)", "(: a T)"], ["(= (g 1) u)"], ["(seen u)"]))


def check_old_layout_failure(original, previous, case):
    profile = "step=every;store=set;budget=3"
    expected = run(original, profile, case.source)
    read_observation(expected)
    os.environ["CETTA_SPACE_DENSE"] = "off"
    for backend in BACKENDS:
        off = run(previous, profile, case.source, backend)
        read_observation(off)
        if off.stdout != expected.stdout:
            raise ValueError(f"{backend}: the old route diverges even without dense layout")
    os.environ["CETTA_SPACE_DENSE"] = "on"
    for backend in BACKENDS:
        promoted = run(previous, profile, case.source, backend)
        if (promoted.returncode != 2 or promoted.stdout or
                b"did not preserve append order" not in promoted.stderr):
            raise ValueError(f"{backend}: did not reproduce the old append-order refusal")


def check_wrong_window(original, fault_binary):
    source = "(reach 0)\n" + "".join(f"(edge {i} {i + 1})\n" for i in range(48))
    source += "(rule step (read (reach $x) (edge $x $y)) (make (reach $y)))\n"
    profile = "step=every;store=set;budget=55"
    reference = run(original, profile, source)
    read_observation(reference)
    unaffected = run(fault_binary, profile, source, fault="window")
    if read_observation(unaffected) != read_observation(reference):
        raise ValueError("the fault changed the independent private execution")
    for backend in BACKENDS:
        broken = run(fault_binary, profile, source, backend, fault="window")
        if (broken.returncode != 2 or broken.stdout or
                b"posting loan left its window" not in broken.stderr):
            raise ValueError(f"{backend}: silently used a position at the upper cutoff")


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("original", type=Path)
    args.add_argument("candidate", type=Path)
    args.add_argument("--previous", type=Path, help="host before ordered publication")
    args.add_argument("--fault", type=Path, help="host with an out-of-window loan injected")
    opts = args.parse_args()
    original, candidate = [p.resolve(strict=True) for p in (opts.original, opts.candidate)]
    wide, declarations = capacity_fixture(), declaration_fixture()
    if opts.previous:
        check_old_layout_failure(original, opts.previous.resolve(strict=True), wide)
        print("Old native routes: exact with dense layout off, refused on promotion.", flush=True)
    checks = 0
    for dense in ("on", "eager"):
        os.environ["CETTA_SPACE_DENSE"] = dense
        for case in (wide, declarations):
            for budget in (1, 2, 3, 4):
                for observe in ("outcomes", "run"):
                    checks += agree(original, candidate, case, budget, observe, "checked")
    print(f"{checks} exact paid windows through promotion threshold and declaration appends.")
    if opts.fault:
        check_wrong_window(original, opts.fault.resolve(strict=True))
        print("Both native routes refuse the upper-cutoff fault; the private route is exact.")


if __name__ == "__main__":
    main()
