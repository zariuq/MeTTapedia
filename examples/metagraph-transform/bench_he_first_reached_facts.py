#!/usr/bin/env python3
"""Isolate facts edited for a branch a first-answer observer never enters."""

import argparse
import csv
from pathlib import Path
from tempfile import TemporaryDirectory

from bench_he_first_equation_demand import run
from check_nested_bag_equation_application import clean_environment


def specimen(size, edits, final_read, read_each_edit=False, unchanged=False):
    forms = [
        "!(import! &self tcalc)",
        "(= (decision yes) early)",
        "(= (decision no) (match &self (large needle $v) $v))",
        "(large needle generation-0)",
    ]
    forms += [f"(large other-{i} value-{i})" for i in range(size)]
    forms.append("!(collapse (tcalc:space-eval &self (quote (decision yes))))")
    expected = ["[()]", "[(early)]"]
    if unchanged:
        forms.extend(["!(collapse (once (decision no)))"] * edits)
        expected.extend(["[(generation-0)]"] * edits)
        return "\n".join(forms) + "\n", ("\n".join(expected) + "\n").encode()
    for i in range(edits):
        forms.extend((f"!(remove-atom &self (large needle generation-{i}))",
                      f"!(add-atom &self (large needle generation-{i+1}))",
                      "!(collapse (once (decision no)))" if read_each_edit
                      else "!(collapse (once (decision yes)))"))
        expected.extend(("[()]", "[()]",
                         f"[(generation-{i+1})]" if read_each_edit else "[(early)]"))
    if final_read:
        forms.append("!(collapse (once (decision no)))")
        expected.append(f"[(generation-{edits})]")
    return "\n".join(forms) + "\n", ("\n".join(expected) + "\n").encode()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("binary", type=Path)
    p.add_argument("scratch", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("cpu", type=int)
    p.add_argument("--without-final-read", action="store_true")
    p.add_argument("--include-scan", action="store_true", help="compare the owner-pinned candidate scan")
    p.add_argument("--include-hybrid", action="store_true", help="use a current projection before scanning")
    p.add_argument("--read-each-edit", action="store_true", help="make all updated keys actually reached")
    p.add_argument("--unchanged", action="store_true", help="repeat reached reads without editing the data")
    args = p.parse_args()
    env = dict(clean_environment(), LC_ALL="C", CETTA_PLACEMENT_KEY="1",
               CETTA_HE_FIRST_DEMAND_PROBE="1", CETTA_HE_FIRST_DEMAND_PREPARED="1",
               CETTA_TCALC_EVAL="0")
    modes = ("owned", "eager", "reached", "scan") if args.include_scan else ("owned", "eager", "reached")
    if args.include_hybrid:
        modes += ("hybrid",)
    with TemporaryDirectory(prefix="unused-facts-", dir=args.scratch) as root, \
            args.output.open("x") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("facts", "edits", "layout", "trial", *modes))
        guest, counts = (Path(root) / name for name in ("price.metta", "perf.txt"))
        for size in (32, 512, 2048, 8192):
            source, expected = specimen(size, 24, not args.without_final_read,
                                        args.read_each_edit, args.unchanged)
            guest.write_text(source)
            for layout in ("fixed", "random"):
                for trial in range(5):
                    got = {
                        mode: run(args.binary.absolute(), guest, counts, dict(
                            env, CETTA_TCALC_FIRST_DEMAND="0" if mode == "owned" else "resident",
                            CETTA_TCALC_FIRST_FACTS=mode), args.cpu, layout)
                        for mode in (modes if trial % 2 == 0 else modes[::-1])
                    }
                    for mode in modes:
                        if got[mode][0] != expected:
                            raise RuntimeError(f"unmatched observation in {size}, {mode}: {got[mode][0][:400]!r}")
                    writer.writerow((size + 1, 24, layout, trial + 1, *(got[mode][1] for mode in modes)))
                    stream.flush()


if __name__ == "__main__":
    main()
