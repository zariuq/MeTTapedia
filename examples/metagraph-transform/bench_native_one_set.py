#!/usr/bin/env python3
"""Screen native set exploration against a full-merge and a persistent reference."""

import argparse
import os
from pathlib import Path
import re
import statistics
import subprocess
import tempfile


def padding(n):
    return "".join(f"(padding {i})\n" for i in range(n))


def workloads():
    for tail, picks in ((64, 32), (8192, 1024), (32768, 4096)):
        yield f"no-change-{tail}x{picks}", (
            padding(tail)
            + "".join(f"(event {i})\n" for i in range(picks))
            + "(rule keep (take (event $x)) (make (event $x) (event $x)))\n"
        ), None
    branching = (
        padding(8192) + "(token)\n"
        + "".join(f"(event {i})\n" for i in range(32))
        + "(rule pick (take (token)) (read (event $x)) (make (chosen $x)))\n"
    )
    yield "competing-32", branching, None
    yield "competing-32-frontier", branching, 1
    for tail, added in ((64, 64), (4096, 4096), (64, 8192)):
        yield f"dense-{tail}x{added}", (
            padding(tail) + "(token)\n(rule batch (take (token)) (make "
            + " ".join(f"(padding {i})" for i in range(tail // 2, tail // 2 + added))
            + "))\n"
        ), None


def branch_family():
    # Budget one: report the reached frontier without printing the leaves.
    # Compare both genuinely different successors and many paths to one.
    for tail, picks in ((8192, 128), (8192, 512), (32768, 1536)):
        base = padding(tail) + "(token)\n" + "".join(f"(event {i})\n" for i in range(picks))
        take = "(rule pick (take (token)) (read (event $x)) (make (chosen {})))\n"
        yield f"wide-frontier-{tail}x{picks}", base + take.replace("{}", "$x"), 1
        yield f"converged-frontier-{tail}x{picks}", base + take.replace("{}", "same"), 1

    # Most entry presences disappear before a long run over a small live set.
    # No final output masking carries the cost of the obsolete seed here.
    for tail, ticks in ((128, 128), (1024, 192)):
        base = "(cursor 0)\n" + "".join(f"(ticket {i} {i + 1})\n" for i in range(tail))
        drain = "(rule discard (take (cursor $u) (ticket $u $v)) (make (cursor $v)))\n"
        reset = f"(rule start-clock (take (cursor {tail})) (make (clock "
        reset += "(s " * ticks + "z" + ")" * ticks + ")))\n"
        advance = "(rule tick (take (clock (s $t))) (make (clock $t)))\n"
        yield f"drain-then-churn-{tail}x{ticks}", base + drain + reset + advance, None


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("reference", type=Path)
    ap.add_argument("merge", type=Path)
    ap.add_argument("candidate", type=Path)
    ap.add_argument("--trials", type=int, default=5)
    ap.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    ap.add_argument("--work-dir", type=Path)
    ap.add_argument("--branch-family", action="store_true", help="measure larger and adversarial branch families")
    args = ap.parse_args()
    if args.trials < 1:
        ap.error("need at least one trial")
    variants = [("reference", args.reference, ()),
                ("merge", args.merge, ("--space-engine", "native")),
                ("candidate", args.candidate, ("--space-engine", "native"))]
    print("layout\tworkload\tvariant\tmedian\ttrials", flush=True)
    with tempfile.TemporaryDirectory(dir=args.work_dir) as temp:
        counts = Path(temp, "instructions")
        for fixed in (True, False):
            pinned = ["taskset", "-c", str(args.cpu)]
            if fixed:
                pinned += ["setarch", os.uname().machine, "-R"]
            layout = "fixed" if fixed else "randomized"
            for name, source, budget in (branch_family() if args.branch_family else workloads()):
                profile = "step=one;store=set" + (f";budget={budget}" if budget is not None else "")
                finished = b"(finished false)" if budget is not None else b"(finished true)"
                want = None
                measures = {label: [] for label, _, _ in variants}
                for trial in range(args.trials):
                    for j in range(len(variants)):
                        label, binary, engine = variants[(j + trial) % len(variants)]
                        command = [*pinned, "perf", "stat", "-x,", "-e", "instructions:u",
                                   "-o", counts, "--", binary.resolve(), "--lang", "tcalc", "--profile", profile,
                                   *engine, "/dev/stdin"]
                        result = subprocess.run(command, input=source.encode(), capture_output=True,
                                                cwd=binary.resolve().parent, timeout=90)
                        if result.returncode or result.stderr or finished not in result.stdout:
                            raise SystemExit((name, label, result.returncode, result.stderr))
                        if want is None:
                            want = result.stdout
                        if result.stdout != want:
                            raise SystemExit((name, label, "observation differs"))
                        count = re.search(r"^(\d+),,instructions:u,", counts.read_text(), re.M)
                        if not count:
                            raise SystemExit((name, label, "missing instructions"))
                        measures[label].append(int(count[1]))
                for label, values in measures.items():
                    print(layout, name, label, int(statistics.median(values)),
                          ",".join(map(str, values)), sep="\t", flush=True)


if __name__ == "__main__":
    main()
