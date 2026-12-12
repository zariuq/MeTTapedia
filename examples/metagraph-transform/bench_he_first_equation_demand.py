#!/usr/bin/env python3
"""Price the dormant and enabled receiver on one image and equal outputs."""

import argparse
import csv
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_he_first_equation_demand import FLAG
from check_nested_bag_equation_application import clean_environment


CASES = (
    ("single-cold", 1, 1, False, True),
    ("single-warm", 1, 96, False, True),
    ("many-cold", 96, 1, False, True),
    ("many-warm", 96, 96, False, True),
    ("argument-warm", 96, 96, True, True),
    ("full-warm", 96, 96, False, False),
)


def specimen(branches, requests, argument, prefix):
    head = "(price-first anchor)" if argument else "(price-first)"
    equations = [f"(= {head} (+ {i + 39} 3))" for i in range(branches)]
    request = f"(once {head})" if prefix else head
    queries = [f"!(collapse {request})"] * requests
    return "\n".join(equations + queries) + "\n"


def run(binary, guest, counts, env, cpu, placement):
    command = ["taskset", "-c", str(cpu)]
    if placement == "fixed":
        command += ["setarch", os.uname().machine, "-R"]
    command += ["perf", "stat", "-x,", "-e", "instructions:u", "-o", counts,
                "--", binary, "--lang", "he", "--profile", "extended", guest]
    r = subprocess.run(command, env=env, capture_output=True, timeout=60, check=True)
    if r.stderr:
        raise RuntimeError(r.stderr)
    sample = [line.split(",")[0] for line in counts.read_text().splitlines()
              if ",,instructions:u," in line]
    if len(sample) != 1:
        raise RuntimeError("expected one recorded instruction count")
    return r.stdout, int(sample[0])


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary", type=Path)
    cli.add_argument("--scratch", type=Path, required=True)
    cli.add_argument("--output", type=Path, required=True)
    cli.add_argument("--cpu", type=int, required=True)
    cli.add_argument("--trials", type=int, default=5)
    args = cli.parse_args()
    if args.trials < 1:
        cli.error("--trials must be positive")
    env = dict(clean_environment(), LC_ALL="C", CETTA_PLACEMENT_KEY="1")
    with TemporaryDirectory(prefix="first-cost-", dir=args.scratch) as root, \
            args.output.open("x", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("case", "branches", "requests", "layout", "trial", "disabled",
                         "enabled", "percent"))
        guest, counts = (Path(root) / name for name in ("price.metta", "perf.txt"))
        for name, branches, requests, argument, prefix in CASES:
            guest.write_text(specimen(branches, requests, argument, prefix), encoding="utf-8")
            for layout in ("fixed", "random"):
                for trial in range(args.trials):
                    order = ("0", "1") if trial % 2 == 0 else ("1", "0")
                    got = {option: run(args.binary.absolute(), guest, counts,
                                       dict(env, **{FLAG: option}), args.cpu, layout)
                           for option in order}
                    (old, before), (new, after) = (got["0"], got["1"])
                    if old != new or (prefix and new != b"[(42)]\n" * requests):
                        raise RuntimeError(f"unmatched observation in {name}")
                    writer.writerow((name, branches, requests, layout, trial + 1, before,
                                     after, f"{100 * (after / before - 1):.6f}"))
                    stream.flush()


if __name__ == "__main__":
    main()
