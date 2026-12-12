#!/usr/bin/env python3
"""Compare instruction counts only after each route prints the same result."""
import argparse
import os
from pathlib import Path
import statistics
import subprocess
import tempfile


def chain(size: int, fuel: int) -> bytes:
    return (
        f"(step every) (store set) (budget {fuel}) (reach 0)\n"
        + "".join(f"(edge {i} {i + 1})\n" for i in range(size))
        + "(rule step (read (reach $x) (edge $x $y)) (make (reach $y)))\n"
    ).encode()


def wide_posting(old: int, rounds: int, width: int) -> bytes:
    return (
        f"(step every) (store set) (budget {rounds + 5}) (clock 0)\n"
        + "".join(f"(occ cap {i})\n" for i in range(old))
        + "".join(f"(tick {t} {t + 1})\n" for t in range(rounds))
        + "".join(f"(lane {b})\n" for b in range(width))
        + "(rule advance (read (clock $t) (tick $t $next)) (make (clock $next)))\n"
        + "(rule emit (read (clock $t) (lane $b)) (make (occ cap (event $t $b))))\n"
        + "(rule observe (read (occ cap $item)) (make (observed cap)))\n"
    ).encode()


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--trials", default=5, type=int)
    parser.add_argument("--cpu", default=min(os.sched_getaffinity(0)), type=int)
    parser.add_argument("--work-dir", type=Path)
    parser.add_argument("--wide", action="store_true",
                        help="also measure narrow fresh windows over a growing repeated key")
    parser.add_argument("trip", type=Path)
    parser.add_argument("local", type=Path)
    parser.add_argument("variants", nargs="+", help="name:path, or name:path:native")
    args = parser.parse_args()
    variants = [v.split(":") for v in args.variants]
    if args.trials < 1 or len(variants) < 2:
        parser.error("comparison requires at least one trial of two routes")
    if any(len(v) not in (2, 3) or not v[0] for v in variants):
        parser.error("provide each route as name:path, or name:path:engine")
    if len({v[0] for v in variants}) != len(variants):
        parser.error("route names must be distinct")
    for v in variants:
        v[1] = str(Path(v[1]).resolve(strict=True))
    jobs = [
        ("chain64", "/dev/stdin", chain(64, 65)),
        ("chain512-cut1", "/dev/stdin", chain(512, 1)),
        ("chain512", "/dev/stdin", chain(512, 513)),
        ("chain2048", "/dev/stdin", chain(2048, 2049)),
        ("authored-trip", str(args.trip.resolve(strict=True)), b""),
        ("authored-local", str(args.local.resolve(strict=True)), b""),
    ]
    if args.wide:
        jobs.extend(
            (f"wide-{old}x{rounds}x{width}", "/dev/stdin", wide_posting(old, rounds, width))
            for old, rounds, width in ((64, 64, 16), (4096, 64, 16),
                                       (16384, 64, 16), (32768, 96, 16))
        )
    print("layout\tworkload\tvariant\tmedian\ttrials", flush=True)
    # Keep instructions and the computation's own stderr distinct.
    with tempfile.TemporaryDirectory(dir=args.work_dir) as tmp:
        counts = Path(tmp) / "instructions"
        for fixed in [True, False]:
            layout = "fixed" if fixed else "randomized"
            for name, file, data in jobs:
                answers = None
                measurements = {v[0]: [] for v in variants}
                for trial in range(args.trials):
                    for j in range(len(variants)):
                        variant, binary, *engines = variants[(j + trial) % len(variants)]
                        command = ["taskset", "-c", str(args.cpu)]
                        if fixed:
                            command += ["setarch", os.uname().machine, "-R"]
                        command += [
                            "perf", "stat", "-x", ",", "-e", "instructions:u",
                            "-o", str(counts), binary, "--lang", "tcalc",
                        ]
                        if engines:
                            command += ["--space-engine", engines[0]]
                        result = subprocess.run(
                            command + [file], input=data, capture_output=True,
                            timeout=45, cwd=Path(binary).parent,
                        )
                        observed = result.returncode, result.stdout, result.stderr
                        if answers is None:
                            answers = observed
                        if answers != observed or observed[0] != 0:
                            raise SystemExit(f"{name}/{variant} differs or failed: {observed[2]!r}")
                        if name.startswith("wide-") and b"(finished true)" not in result.stdout:
                            raise SystemExit(f"{name}/{variant} did not finish")
                        event = next(
                            line.split(",")[0] for line in counts.read_text().splitlines()
                            if ",instructions:u," in line
                        )
                        measurements[variant].append(int(event))
                for variant, values in measurements.items():
                    print(
                        f"{layout}\t{name}\t{variant}\t{int(statistics.median(values))}\t"
                        + ",".join(map(str, values)),
                        flush=True,
                    )


if __name__ == "__main__":
    main()
