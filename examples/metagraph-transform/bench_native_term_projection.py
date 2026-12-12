#!/usr/bin/env python3
"""Price initial projection, a wide write round, and one-atom rounds separately."""

import argparse
import csv
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from bench_native_index_build import chain


PREFACE = "(step every) (store set) (budget 1) (seed)\n"
MAKE_NEXT = "(rule reach (read (seed)) (make (ready)))\n"


def loads(count, mixed):
    shapes = (
        lambda i: f"(piece {i} (common child))",
        lambda i: f"(part {i})",
        lambda i: f"(edge {i} {i + 1} common)",
    )
    return (PREFACE + "\n".join(shapes[i % 3 if mixed else 0](i)
                                 for i in range(count)) + "\n" + MAKE_NEXT).encode()


def publication(count):
    return (PREFACE + "".join(f"(lane {i})\n" for i in range(count)) +
            "(rule wide (read (seed) (lane $i)) (make (made (stamp $i))))\n").encode()


def distinct_source(count):
    return (PREFACE + "".join(f"(piece name-{i:08} (part tag-{i:08}))\n"
                              for i in range(count)) + MAKE_NEXT).encode()


def unused_ground_code(count):
    return (PREFACE + MAKE_NEXT + "(rule blocked (read (missing)) (make " +
            " ".join(f"(unused tag-{i:08} (some data))" for i in range(count)) +
            "))\n").encode()


def run(binary, backend, source, counts, env, cpu, layout):
    command = ["taskset", "-c", str(cpu)]
    if layout == "fixed":
        command.extend(["setarch", os.uname().machine, "-R"])
    command += ["perf", "stat", "-x", ",", "-e", "instructions:u", "-o", counts,
                "--", binary, "--lang", "tcalc"]
    if backend != "private":
        command += ["--space-engine", backend]
    r = subprocess.run(command + ["/dev/stdin"], input=source, cwd=binary.parent,
                       env=env, capture_output=True, timeout=60, check=True)
    m = re.search(r"^([0-9]+),,instructions:u,", counts.read_text(), re.M)
    if m is None:
        raise RuntimeError("no instruction count")
    return (r.stdout, r.stderr), int(m[1])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--scratch", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--cpu", type=int, required=True)
    p.add_argument("--trials", type=int, default=5)
    p.add_argument("--count", type=int, default=32768)
    p.add_argument("--adversarial", action="store_true",
                   help="also charge mostly fresh names and ground code that never fires")
    p.add_argument("variants", nargs="+",
                   help="name:binary:backend[:owner-mode[:cache]] "
                        "(private for the default backend; cache is 0 or 1)")
    args = p.parse_args()
    if args.trials < 1 or args.count < 1 or len(args.variants) < 2:
        p.error("positive count and trials, with at least two variants, are required")
    variants = []
    for spec in args.variants:
        parts = spec.split(":")
        if len(parts) not in (3, 4, 5):
            p.error(f"invalid variant: {spec}")
        name, binary, backend, *mode = parts
        if mode and mode[0] not in ("0", "1", "late"):
            p.error("owner mode must be 0, 1 or late")
        if len(mode) == 2 and mode[1] not in ("0", "1"):
            p.error("the constructor cache mode must be 0 or 1")
        variants.append((name, Path(binary).resolve(strict=True), backend, mode))
    if len(set(v[0] for v in variants)) != len(variants):
        p.error("variant names must be distinct")
    workloads = [
        ("initial-uniform", loads(args.count, False)),
        ("initial-mixed", loads(args.count, True)),
        ("publish-wide", publication(args.count // 4 or 1)),
        ("chain-cut1", chain(2048, 1)),
        ("chain-singleton-rounds", chain(2048, 2050)),
    ]
    if args.adversarial:
        workloads.extend([
            ("initial-distinct", distinct_source(args.count // 4 or 1)),
            ("unused-code", unused_ground_code(args.count // 4 or 1)),
        ])
    env = dict(os.environ, CETTA_PLACEMENT_KEY="1", LC_ALL="C")
    env.pop("CETTA_TCALC_HOSTED_TERMS_PROBE", None)
    env.pop("CETTA_TCALC_HOSTED_TERMS_PROBE_CACHE", None)
    with TemporaryDirectory(prefix="native-projection-", dir=args.scratch) as root, \
            args.output.open("x", encoding="utf-8", newline="") as stream:
        counts = Path(root) / "perf.txt"
        w = csv.writer(stream, delimiter="\t", lineterminator="\n")
        w.writerow(("workload", "layout", "trial", *(v[0] for v in variants)))
        for workload, source in workloads:
            expected = None
            for layout in ("fixed", "random"):
                for trial in range(args.trials):
                    offset = trial % len(variants)
                    samples = {}
                    for name, binary, backend, mode in variants[offset:] + variants[:offset]:
                        selected_env = env.copy()
                        if mode:
                            selected_env["CETTA_TCALC_HOSTED_TERMS_PROBE"] = mode[0]
                        if len(mode) == 2:
                            selected_env["CETTA_TCALC_HOSTED_TERMS_PROBE_CACHE"] = mode[1]
                        answer, cost = run(binary, backend, source, counts, selected_env,
                                           args.cpu, layout)
                        if expected is None:
                            expected = answer
                        if answer != expected:
                            raise RuntimeError(f"different observation: {workload}, {name}")
                        samples[name] = cost
                    w.writerow((workload, layout, trial + 1, *(samples[v[0]] for v in variants)))
                    stream.flush()


if __name__ == "__main__":
    main()
