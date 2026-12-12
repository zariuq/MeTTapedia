#!/usr/bin/env python3
"""Measure local loans separately from native readback of terminal answers."""

import argparse
import csv
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_loaned_equation_bindings import loan_environment
from check_resident_equation_facts import command


def guest_facts(width):
    items = " ".join(f"(piece {i % 7} ((same part) (same part)))" for i in range(width))
    blob = f"((Pack a) {items})"
    return ["!(import! &self tcalc)", f"(input selected {blob})",
            "(input nobody ((Pack b) unused))",
            "(input again ((Pack c) unused))"]


def specimens(width, calls, adversarial=False):
    facts = guest_facts(width)
    make = lambda name, rhs: f"(= ({name} $k) (match &self (input $k $blob) {rhs}))"
    ask = lambda name: f"!(collapse (tcalc:space-eval &self (quote ({name} selected))))"
    if adversarial:
        # A late floating result cannot be read back as a plain native
        # answer; prefix answers should not be detached provisionally.
        extra = []
        for i in range(1, 8):
            fact = facts[1].replace("(Pack a)", f"(Pack native-{i})", 1)
            extra.append(fact)
        late = facts + extra + [facts[1].replace("(Pack a)", "(Pack -0.0)", 1)]
        return {
            "late-representation": late + [make("forward", "$blob")] + [ask("forward")] * min(calls, 12),
            "many-plain": facts + extra + [make("forward", "$blob")] +
                          [ask("forward")] * min(calls, 12),
        }
    distinct_count = min(calls, 96)
    window = " ".join(f"(piece {i % 7} ((same part) (same part)))" for i in range(min(width, 96)))
    distinct = ["!(import! &self tcalc)"] + [
        f"(input key-{i} ((Pack {i}) {window}))" for i in range(distinct_count + 1)]
    distinct += [make("one", "(car-atom $blob)")] + [
        f"!(collapse (tcalc:space-eval &self (quote (one key-{i}))))"
        for i in range(distinct_count)]
    return {
        "load-alone": facts + [make("one", "(car-atom $blob)")],
        "head-cold": facts + [make("one", "(car-atom $blob)"), ask("one")],
        "head-warm": facts + [make("one", "(car-atom $blob)")] + [ask("one")] * calls,
        "head-distinct": distinct,
        "await-head": facts + ["(= (mark) ok)",
            "(= (await $k) (let $blob (match &self (input $k $q) $q)"
            " (let $m (mark) (car-atom $blob))))"] + [ask("await")] * calls,
        "forward-whole": facts + [make("forward", "$blob")] + [ask("forward")] * min(calls, 40),
        "construct-whole": facts + [make("wrap", "(Wrap $blob)")] + [ask("wrap")] * min(calls, 40),
        "mixed-root": facts + [make("mixed", "(car-atom $blob)"), "(= (mixed selected) (Pack a))"] +
                         [ask("mixed")] * calls,
        "tiny-head": guest_facts(2) + [make("one", "(car-atom $blob)")] + [ask("one")] * calls,
    }


def sample(binary, lane, guest, mode, cpu, layout, counts):
    target = ["taskset", "-c", str(cpu)]
    if layout == "fixed":
        target += ["setarch", os.uname().machine, "-R"]
    target += ["perf", "stat", "-x,", "-e", "instructions:u", "-o", counts, "--"]
    actual = subprocess.run(target + command(binary, lane, guest),
                            env=loan_environment(mode), capture_output=True,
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
    p.add_argument("--memo-candidate", type=Path,
                   help="also measure the generation-qualified resident-value memo build")
    p.add_argument("--hybrid", action="store_true",
                   help="also measure borrowing with a memo only when a value is forced")
    p.add_argument("--adversarial", action="store_true",
                   help="only run long native return words, with and without a late representation refusal")
    args = p.parse_args()
    if min(args.width, args.calls, args.trials) < 1:
        p.error("width, calls, and trials must be positive")
    ref = args.reference.resolve(strict=True)
    cand = args.candidate.resolve(strict=True)
    variants = [(ref, "0"), (cand, "0"), (cand, "1"), (cand, "return")]
    headings = ["old", "dormant", "loan", "return"]
    if args.memo_candidate:
        variants.append((args.memo_candidate.resolve(strict=True), "memo"))
        headings.append("memo")
    if args.hybrid:
        if not args.memo_candidate:
            p.error("--hybrid requires --memo-candidate")
        variants.append((args.memo_candidate.resolve(strict=True), "hybrid"))
        headings.append("hybrid")
    with TemporaryDirectory(prefix="loan-cost-", dir=args.scratch) as root, \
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
                        writer.writerow((name, lane, layout, trial + 1, *(costs[i] for i in range(len(variants)))))
                        stream.flush()


if __name__ == "__main__":
    main()
