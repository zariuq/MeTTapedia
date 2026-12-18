"""End-to-end route-count experiments. Build route_counts.cpp separately."""

import argparse
import os
from pathlib import Path
import random
import statistics
import subprocess

METHODS = ("scan", "index", "packed", "memo", "pairs", "adaptive", "triples", "slice")
# rows, readers, queries, replacement interval, wide interval, repeat length
CASES = {
    "build":    (131072, 256,     0,  0, 0,   1),
    "live":     (131072, 256, 16384, 17, 0,   1),
    "half":     (131072, 256, 65536, 17, 0,   1),
    "sweep":    (131072, 256,131072, 17, 0,   1),
    "hot":      (131072, 256, 16384, 17, 0, 256),
    "churn":    ( 16384, 128,  8192,  1, 0,   1),
    "wider":    ( 32768, 128,  4096, 11, 3,   1),
    "recurring": (131072, 256,131072, 17, 2,   1),
    "brief":    (   192, 256,    24,  4, 0,   1),
}
SEED = 314159


def run(binary, method, parameters, perf=False):
    cmd = [binary, method, *map(str, parameters)]
    env = dict(os.environ, LC_ALL="C")
    if perf:
        cmd = ["perf", "stat", "-x;", "-e", "instructions:u", "--", *cmd]
    result = subprocess.run(cmd, check=True, capture_output=True, timeout=180, env=env, text=True)
    total, peak = map(int, result.stdout.split())
    if not perf:
        if result.stderr:
            raise RuntimeError(result.stderr[:500])
        return total, peak
    retired = next(row for row in result.stderr.splitlines() if ";instructions:u;" in row)
    return total, peak, int(retired.split(";")[0])


def verify(binary, trials):
    rng = random.Random(SEED)
    for i in range(trials):
        size = rng.choice((1, 3, 63, 64, 65, 127, 128, 129, 997, 2000))
        alphabet = rng.choice((3, 4, 5, 37, 127, 128, 255, 256))
        edits = rng.choice((0, 1, 2, 7, 64))
        wide = rng.choice((0, 1, 3, 19, 77))
        repeat = rng.choice((1, 2, 10, 64))
        case = (size, alphabet, 211, edits, wide, repeat, i+1)
        run(binary, "check", case)
        run(binary, "check", (*case, "recurring"))
    print(f"# {trials} randomized panels, both reader schedules: all individual answers checked", flush=True)


def measure(binary, samples):
    print("case method queries updates hash peak_table_bytes user_instructions")
    for case, params in CASES.items():
        workload = (*params, SEED)
        if case == "recurring":
            workload += ("recurring",)
        oracle, _ = run(binary, "check", workload)
        for method in METHODS:
            results = [run(binary, method, workload, perf=True) for _ in range(samples)]
            if not all(r[0] == oracle for r in results):
                raise AssertionError((case, method, results))
            n, period = params[2:4]
            print(case, method, n, n//period if period else 0, oracle,
                  max(r[1] for r in results), int(statistics.median(r[2] for r in results)),
                  flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary", type=Path)
    cli.add_argument("--trials", type=int, default=128)
    cli.add_argument("--samples", type=int, default=0, help="if positive, run perf after validation")
    args = cli.parse_args()
    if args.trials <= 0 or args.samples < 0:
        cli.error("trials must be positive and samples must be nonnegative")
    verify(args.binary.resolve(), args.trials)
    if args.samples:
        measure(args.binary.resolve(), args.samples)
