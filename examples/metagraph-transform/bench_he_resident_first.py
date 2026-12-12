#!/usr/bin/env python3
"""Price plan publication, resident-only borrowing, and failed lookup separately."""

import argparse
import csv
from pathlib import Path
from tempfile import TemporaryDirectory

from bench_he_first_equation_demand import run
from check_nested_bag_equation_application import clean_environment


CASES = (
    ("load-only", 0, "none"),
    ("cold-once", 1, "none"),
    ("unprepared", 96, "none"),
    ("prepare-only", 0, "ready"),
    ("ready-once", 1, "ready"),
    ("ready-repeated", 96, "ready"),
    ("ready-nested", 96, "nested"),
    ("data-refresh", 48, "edit"),
    ("stale-plan", 96, "stale"),
    ("nonempty-miss", 192, "unrelated"),
)

IMPORT = "!(import! &self tcalc)"


def specimen(requests, setting):
    head = "(measure-body)" if setting == "nested" else "(measure-first)"
    forms = [f"(= {head} (+ {i + 39} 3))" for i in range(96)]
    expected = []
    if setting == "edit":
        forms = [IMPORT,
                 "(= (measure-first) (match &self (changing a $value) $value))",
                 "(= (measure-first) missed)",
                 "(changing a 41)",
                 "!(collapse (tcalc:space-eval &self (quote (measure-first))))"]
        expected = ["[()]", "[(41 missed)]"]
        for i in range(requests):
            forms.extend((f"!(remove-atom &self (changing a {41+i}))",
                          f"!(add-atom &self (changing a {42+i}))",
                          "!(collapse (once (measure-first)))"))
            expected.extend(("[()]", "[()]", f"[({42+i})]"))
        return "\n".join(forms) + "\n", ("\n".join(expected) + "\n").encode()
    if setting == "nested":
        forms.append("(= (measure-first) (measure-body))")
    if setting in ("ready", "nested", "stale"):
        forms.insert(0, IMPORT)
        forms.append("!(collapse (tcalc:space-eval &self (quote (measure-first))))")
        expected += ["[()]", "[(" + " ".join(str(i + 42) for i in range(96)) + ")]"]
    if setting == "stale":
        forms.append("!(add-atom &self (= (measure-first) 999))")
        expected.append("[()]")
    if setting == "unrelated":
        forms.insert(0, IMPORT)
        forms += [f"(= (other-{i}) value-{i})" for i in range(63)]
        forms += [f"!(tcalc:space-eval &self (quote (other-{i})))" for i in range(63)]
        expected += ["[()]"] + [f"[value-{i}]" for i in range(63)]
    forms += ["!(collapse (once (measure-first)))"] * requests
    expected += ["[(42)]"] * requests
    return "\n".join(forms) + "\n", "".join(answer + "\n" for answer in expected).encode()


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
    env = dict(clean_environment(), LC_ALL="C", CETTA_PLACEMENT_KEY="1",
               CETTA_HE_FIRST_DEMAND_PROBE="1", CETTA_HE_FIRST_DEMAND_PREPARED="1",
               CETTA_TCALC_EVAL="0")
    modes = ("0", "resident", "1")
    with TemporaryDirectory(prefix="price-resident-", dir=args.scratch) as root, \
            args.output.open("x", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("case", "requests", "policy", "layout", "trial", "owned", "resident", "force"))
        guest, counts = (Path(root) / name for name in ("price.metta", "perf.txt"))
        for name, requests, source in CASES:
            text, expected = specimen(requests, source)
            guest.write_text(text, encoding="utf-8")
            for layout in ("fixed", "random"):
                for trial in range(args.trials):
                    offset = trial % len(modes)
                    got = {
                        mode: run(args.binary.absolute(), guest, counts,
                                  dict(env, CETTA_TCALC_FIRST_DEMAND=mode), args.cpu, layout)
                        for mode in modes[offset:] + modes[:offset]
                    }
                    for mode in modes:
                        if got[mode][0] != expected:
                            raise RuntimeError(f"unmatched observation in {name}, {mode}: {got[mode][0][:400]!r}")
                    writer.writerow((name, requests, source, layout, trial + 1,
                                     *(got[mode][1] for mode in modes)))
                    stream.flush()


if __name__ == "__main__":
    main()
