#!/usr/bin/env python3
"""Compare existing projection, eager native projection, and native field demand."""

import argparse
import csv
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_resident_equation_facts import build_environment, command


def input_fact(i, width):
    payload = " ".join(f"(piece {j % 4} value-{i})" for j in range(width))
    return f"(entry item-{i} {i} (Payload {payload}))"


def specimens(size, width, adversarial=False):
    preface = ["!(import! &self tcalc)"]
    facts = [input_fact(i, width) for i in range(size)]
    narrow = "(= (seek $key) (match &self (entry $key $v $rest) (Result $v)))"
    lookup = "!(collapse (tcalc:space-eval &self (quote (seek item-4))))"
    edit = "!(let $_ (add-atom &self {}) (collapse (tcalc:space-eval &self (quote (seek item-4)))))"
    unused = ["(= (drive idle) ok)",
              "(= (drive (ask $k)) (match &self (entry $k $v $rest) (Result $v)))",
              "!(tcalc:space-eval &self (quote (drive idle)))"]
    dense = ["(= (dense) (match &self (entry $key $v $rest) (Result $v)))",
             "!(collapse (tcalc:space-eval &self (quote (dense))))"]
    if adversarial:
        return {
            "dense-warm": preface + facts[:min(size, 512)] + dense[:1] + dense[1:] * 16,
            "fallback-late": preface + facts + ["(entry unselected $open (Payload guard))",
                                               narrow, lookup],
        }
    return {
        "cold-load": preface + facts + [narrow],
        "unused-relation": preface + facts + unused,
        "narrow-cold": preface + facts + [narrow, lookup],
        "narrow-warm": preface + facts + [narrow] + [lookup] * 64,
        "narrow-edits": preface + facts + [narrow, lookup] +
                        [edit.format(input_fact(size + i, width)) for i in range(12)],
        "dense": preface + facts[:min(size, 512)] + dense,
        "tiny-narrow": preface + facts[:8] + [narrow, lookup],
    }


def sample(binary, lane, guest, mode, cpu, layout, counts):
    target = ["taskset", "-c", str(cpu)]
    if layout == "fixed":
        target += ["setarch", os.uname().machine, "-R"]
    target += ["perf", "stat", "-x,", "-e", "instructions:u", "-o", counts, "--"]
    actual = subprocess.run(target + command(binary, lane, guest),
                            env=build_environment(mode), capture_output=True,
                            timeout=60, check=True)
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
    p.add_argument("--size", type=int, default=2048)
    p.add_argument("--width", type=int, default=32)
    p.add_argument("--trials", type=int, default=5)
    p.add_argument("--adversarial", action="store_true",
                   help="only run repeated dense demands and late refusal")
    p.add_argument("--adaptive", action="store_true",
                   help="also measure first dense-use materialization on the probe")
    args = p.parse_args()
    if args.size < 8 or args.width < 1 or args.trials < 1:
        p.error("require at least eight facts, one payload field, and one trial")
    ref = args.reference.resolve(strict=True)
    cand = args.candidate.resolve(strict=True)
    variants = [(ref, "0"), (cand, "0"), (cand, "eager"), (cand, "1")]
    headings = ["old", "dormant", "eager", "resident"]
    if args.adaptive:
        variants.append((cand, "adaptive"))
        headings.append("adaptive")
    with TemporaryDirectory(prefix="resident-cost-", dir=args.scratch) as root, \
            args.output.open("x", encoding="utf-8", newline="") as stream:
        guest, counts = (Path(root) / name for name in ("price.metta", "perf.txt"))
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("case", "dialect", "layout", "trial", *headings))
        for name, source in specimens(args.size, args.width, args.adversarial).items():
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
