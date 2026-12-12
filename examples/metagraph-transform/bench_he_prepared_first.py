#!/usr/bin/env python3
"""Price terminal preparation and refusal under equal first demand."""

import argparse
import csv
from pathlib import Path
from tempfile import TemporaryDirectory

from bench_he_first_equation_demand import run
from check_he_first_equation_demand import FLAG
from check_he_prepared_first import PREPARED
from check_nested_bag_equation_application import clean_environment


CASES = (
    ("scalar", 1, False),
    ("direct-wide", 96, False),
    ("nested-pair", 2, True),
    ("nested-wide", 96, True),
)


def specimen(branches, nested):
    head = "(measure-body)" if nested else "(measure-first)"
    equations = [f"(= {head} (+ {i + 39} 3))" for i in range(branches)]
    if nested:
        equations.append("(= (measure-first) (measure-body))")
    return "\n".join(equations + ["!(collapse (once (measure-first)))"] * 96) + "\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("binary", type=Path)
    p.add_argument("--scratch", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--cpu", type=int, required=True)
    p.add_argument("--trials", type=int, default=5)
    args = p.parse_args()
    if args.trials < 1:
        p.error("--trials must be positive")
    env = dict(clean_environment(), LC_ALL="C", CETTA_PLACEMENT_KEY="1")
    modes = (("drain", "0", "0"), ("pull", "1", "0"), ("hybrid", "1", "1"))
    with TemporaryDirectory(prefix="prepared-first-", dir=args.scratch) as root, \
            args.output.open("x", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("case", "branches", "layout", "trial", *(mode[0] for mode in modes)))
        guest, counts = (Path(root) / name for name in ("price.metta", "perf.txt"))
        for name, branches, nested in CASES:
            guest.write_text(specimen(branches, nested), encoding="utf-8")
            for layout in ("fixed", "random"):
                for trial in range(args.trials):
                    offset = trial % len(modes)
                    got = {}
                    for mode, probe, prepared in modes[offset:] + modes[:offset]:
                        answer, cost = run(args.binary.absolute(), guest, counts,
                                           dict(env, **{FLAG: probe, PREPARED: prepared}),
                                           args.cpu, layout)
                        if answer != b"[(42)]\n" * 96:
                            raise RuntimeError(f"unmatched observation in {name}, {mode}")
                        got[mode] = cost
                    writer.writerow((name, branches, layout, trial + 1,
                                     *(got[mode[0]] for mode in modes)))
                    stream.flush()


if __name__ == "__main__":
    main()
