#!/usr/bin/env python3
"""Compare two actual first-demand producers on one linked image."""

import argparse
import csv
from pathlib import Path
from tempfile import TemporaryDirectory

from bench_he_first_equation_demand import run
from check_nested_bag_equation_application import clean_environment


CASES = (
    ("single-warm", 1, 96, "direct"),
    ("pair-warm", 2, 96, "direct"),
    ("wide-cold", 96, 1, "direct"),
    ("wide-warm", 96, 96, "direct"),
    ("nested-pair", 2, 96, "tail"),
    ("nested-wide", 96, 96, "tail"),
    ("resume-prefix", 96, 96, "resume"),
    ("strict-recurse", 2, 96, "recurse"),
    ("data-refresh", 2, 48, "edit"),
)


def specimen(branches, requests, source):
    if source == "edit":
        # Put the mutable fact after both equations: this isolates data
        # refresh from the owner order changes a swap-removal can cause.
        forms = ["(= (measure-first) (match &self (changing a $value) $value))",
                 "(= (measure-first) missed)",
                 "(changing a 41)"]
        expected = []
        for i in range(requests):
            forms.extend((f"!(remove-atom &self (changing a {41+i}))",
                          f"!(add-atom &self (changing a {42+i}))",
                          "!(collapse (once (measure-first)))"))
            expected.append(f"[()]\n[()]\n[({42+i})]\n")
        return "\n".join(forms) + "\n", "".join(expected).encode()
    head = "(measure-body)" if source != "direct" else "(measure-first)"
    equations = [f"(= {head} (+ {i + 39} 3))" for i in range(branches)]
    if source == "tail":
        equations.append("(= (measure-first) (measure-body))")
    elif source == "resume":
        equations.append("(= (measure-first) (let 65 (measure-body) 42))")
    elif source == "recurse":
        equations = [
            "(= (measure-cold 0) 88)",
            "(= (measure-cold $x) (if (> $x 0) (measure-cold (- $x 1)) (superpose ())))",
            "(= (measure-body) 42)",
            "(= (measure-body) (measure-cold 6))",
            "(= (measure-first) (let $value (measure-body) $value))",
        ]
    text = "\n".join(equations + ["!(collapse (once (measure-first)))"] * requests) + "\n"
    return text, b"[(42)]\n" * requests


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("binary", type=Path)
    p.add_argument("--scratch", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--cpu", type=int, required=True)
    p.add_argument("--trials", type=int, default=5)
    p.add_argument("--break-even", action="store_true",
                   help="price a sequence of repeat counts on the wide direct case")
    args = p.parse_args()
    if args.trials < 1:
        p.error("--trials must be positive")
    env = dict(clean_environment(), LC_ALL="C", CETTA_PLACEMENT_KEY="1",
               CETTA_HE_FIRST_DEMAND_PROBE="1", CETTA_HE_FIRST_DEMAND_PREPARED="1")
    with TemporaryDirectory(prefix="price-first-producer-", dir=args.scratch) as root, \
            args.output.open("x", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("case", "branches", "requests", "layout", "trial", "owned", "compiled"))
        guest, counts = (Path(root) / name for name in ("price.metta", "perf.txt"))
        cases = tuple(("wide-prefix", 96, count, "direct") for count in range(1, 9)) \
            if args.break_even else CASES
        for name, branches, requests, source in cases:
            text, expected = specimen(branches, requests, source)
            guest.write_text(text, encoding="utf-8")
            for layout in ("fixed", "random"):
                for trial in range(args.trials):
                    order = ("0", "1") if trial % 2 == 0 else ("1", "0")
                    got = {
                        mode: run(args.binary.absolute(), guest, counts,
                                  dict(env, CETTA_TCALC_FIRST_DEMAND=mode), args.cpu, layout)
                        for mode in order
                    }
                    for mode in order:
                        if got[mode][0] != expected:
                            raise RuntimeError(f"unmatched observation in {name}, {mode}: {got[mode][0]!r}")
                    writer.writerow((name, branches, requests, layout, trial + 1,
                                     got["0"][1], got["1"][1]))
                    stream.flush()


if __name__ == "__main__":
    main()
