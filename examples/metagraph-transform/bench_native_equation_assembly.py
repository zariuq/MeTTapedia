#!/usr/bin/env python3
"""Price native constructor assembly and call admission independently."""

import argparse
import csv
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_native_equation_assembly import assembly_environment
from check_resident_equation_facts import command


START = ["!(import! &self tcalc)"]
WRAP = "(= (wrap $k) (match &self (input $k $blob) (Wrap $blob $blob)))"
PEEK = "(= (peek $blob) (car-atom $blob))"
CALL = "(= (ask $k) (match &self (input $k $blob) (peek $blob)))"


def ask(head, key="selected"):
    return f"!(collapse (tcalc:space-eval &self (quote ({head} {key}))))"


def payload(width):
    return " ".join(f"(piece {i % 7} ((same part) (same part)))" for i in range(width))


def specimens(width, calls, adversarial=False):
    if adversarial:
        # Across this word neither the payloads nor their interior
        # constructor coordinates repeat. The fast projection memo
        # cannot retain all of them from one call to the next.
        n = min(calls, 64)
        facts = START + [
            f"(input key-{i} (Label " + " ".join(
                f"(part {i} {j} token-{i}-{j})" for j in range(width)) + "))"
            for i in range(n + 1)]
        queries = [ask("ask", f"key-{i}") for i in range(n)]
        return {
            "distinct-spine-load": facts + [PEEK, CALL],
            "distinct-spine-once": facts + [PEEK, CALL] + queries,
            "distinct-spine-repeat": facts + [PEEK, CALL] + queries * 2,
        }
    shape = "(Label " + payload(width) + ")"
    facts = START + [f"(input selected {shape})", "(input ignored (Other payload))",
                     "(input different (Other variant))"]
    small = START + ["(input selected (Small cell))", "(input ignored (Other payload))"]
    narrow = "(= (shortcut $k) (let $blob (match &self (input $k $v) $v)"
    narrow += " (let $wrapped (Node $blob $blob) (car-atom $wrapped))))"
    n = min(calls, 96)
    window = payload(min(width, 96))
    distinct = START + [f"(input k{i} ((Label {i}) {window}))" for i in range(n + 1)]
    numeric = START + ["(input selected (Label -0.0))", "(input ignored (Other payload))"]
    return {
        "only-load": facts + [WRAP, PEEK, CALL],
        "wrap-cold": facts + [WRAP, ask("wrap")],
        "wrap-warm": facts + [WRAP] + [ask("wrap")] * min(calls, 30),
        "construct-then-select": facts + [narrow] + [ask("shortcut")] * calls,
        "call-head-cold": facts + [PEEK, CALL, ask("ask")],
        "call-head-warm": facts + [PEEK, CALL] + [ask("ask")] * calls,
        "call-head-distinct": distinct + [PEEK, CALL] + [ask("ask", f"k{i}") for i in range(n)],
        "call-nonplain": numeric + [PEEK, CALL] + [ask("ask")] * calls,
        "call-small": small + [PEEK, CALL] + [ask("ask")] * calls,
    }


def sample(binary, lane, guest, mode, cpu, layout, counts):
    target = ["taskset", "-c", str(cpu)]
    if layout == "fixed":
        target += ["setarch", os.uname().machine, "-R"]
    target += ["perf", "stat", "-x,", "-e", "instructions:u", "-o", counts, "--"]
    actual = subprocess.run(target + command(binary, lane, guest),
                            env=assembly_environment(mode), capture_output=True,
                            timeout=90, check=True)
    amounts = [line.split(",")[0] for line in counts.read_text().splitlines()
               if ",,instructions:u," in line]
    if len(amounts) != 1 or actual.stderr:
        raise RuntimeError(("missing measurement or unexpected diagnostics", actual.stderr, amounts))
    return actual.stdout, int(amounts[0])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("reference", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--scratch", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--cpu", type=int, required=True)
    p.add_argument("--width", type=int, default=512)
    p.add_argument("--calls", type=int, default=192)
    p.add_argument("--trials", type=int, default=5)
    p.add_argument("--uncertified", type=Path,
                   help="also measure native calls without the plainness summary")
    p.add_argument("--wide", action="store_true", help="also measure the wide-argument policy")
    p.add_argument("--adversarial", action="store_true",
                   help="only run wide arguments with distinct interior coordinates")
    p.add_argument("--values-candidate", type=Path,
                   help="also measure the build with no alternate call keys")
    args = p.parse_args()
    if min(args.width, args.calls, args.trials) < 1:
        p.error("width, calls, and trials must be positive")
    ref = args.reference.resolve(strict=True)
    cand = args.candidate.resolve(strict=True)
    variants = [(ref, "0"), (cand, "0"), (cand, "values"), (cand, "calls")]
    headings = ["old", "dormant", "values", "calls"]
    if args.uncertified:
        variants.append((args.uncertified.resolve(strict=True), "calls"))
        headings.append("traversal")
    if args.wide:
        variants.append((cand, "wide"))
        headings.append("wide")
    if args.values_candidate:
        variants.append((args.values_candidate.resolve(strict=True), "values"))
        headings.append("values_only")
    with TemporaryDirectory(prefix="assembly-cost-", dir=args.scratch) as root, \
            args.output.open("x", encoding="utf-8", newline="") as stream:
        guest, counts = (Path(root) / name for name in ("price.metta", "perf.txt"))
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("case", "dialect", "layout", "trial", *headings))
        for name, source in specimens(args.width, args.calls, args.adversarial).items():
            guest.write_text("\n".join(source) + "\n", encoding="utf-8")
            for lane in ("he", "petta"):
                expected = None
                for layout in ("fixed", "random"):
                    for trial in range(args.trials):
                        costs = {}
                        for k in range(len(variants)):
                            rank = (trial + k) % len(variants)
                            binary, mode = variants[rank]
                            output, cost = sample(binary, lane, guest, mode, args.cpu,
                                                  layout, counts)
                            if expected is None:
                                expected = output
                            if output != expected:
                                raise RuntimeError(f"unmatched observation in {name}/{lane}")
                            costs[rank] = cost
                        writer.writerow((name, lane, layout, trial + 1,
                                         *(costs[i] for i in range(len(variants)))))
                        stream.flush()


if __name__ == "__main__":
    main()
