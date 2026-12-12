#!/usr/bin/env python3
"""Compare open-set branch representations without changing the observation."""

import argparse
import os
from pathlib import Path
import re
import statistics
import subprocess
import tempfile

from scoped_report import expected_report


def workloads():
    for tail, picks, cut in ((0, 3, 10), (8192, 128, 1),
                             (8192, 512, 1), (32768, 1024, 1), (8192, 128, 4)):
        base = "(token) (root (pair $x $y)) (mirror $x) (left-open $y)\n"
        base += "".join(f"(background {i})\n" for i in range(tail))
        base += "".join(f"(event {i})\n" for i in range(picks))
        rule = ("(rule choose (take (token)) (read (event $value) (root (pair $first $second))) "
                "(tell (= $first $value)) (make (refined $second)))\n")
        yield f"scoped-{tail}x{picks}-cut{cut}", base + rule, cut


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("reference", type=Path)
    ap.add_argument("candidate", type=Path)
    ap.add_argument("--trials", type=int, default=5)
    ap.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    ap.add_argument("--work-dir", type=Path)
    args = ap.parse_args()
    if args.trials < 1:
        ap.error("need at least one trial")
    variants = [("reference", args.reference, None),
                ("full", args.candidate, ""), ("compact", args.candidate, "compact")]
    print("layout\tworkload\tvariant\tmedian\ttrials", flush=True)
    with tempfile.TemporaryDirectory(dir=args.work_dir) as work:
        counts = Path(work) / "instructions"
        for fixed in (True, False):
            pinned = ["taskset", "-c", str(args.cpu)]
            if fixed:
                pinned += ["setarch", os.uname().machine, "-R"]
            layout = "fixed" if fixed else "randomized"
            for name, source, fuel in workloads():
                answers = []
                measurements = {label: [] for label, _, _ in variants}
                for trial in range(args.trials):
                    for j in range(len(variants)):
                        label, binary, mode = variants[(j + trial) % len(variants)]
                        command = [*pinned, "perf", "stat", "-x,", "-e", "instructions:u",
                                   "-o", counts, "--", binary.resolve(), "--lang", "tcalc"]
                        profile = f"step=one;store=set;budget={fuel}"
                        env = dict(os.environ)
                        env.pop("CETTA_TCALC_SEED_RELATIVE", None)
                        if mode is not None:
                            command += ["--space-engine", "native"]
                            profile += ";store-atoms=open"
                            env["CETTA_TCALC_SEED_RELATIVE"] = mode
                        run = subprocess.run([*command, "--profile", profile, "/dev/stdin"],
                                             input=source.encode(), env=env, capture_output=True,
                                             cwd=binary.resolve().parent, timeout=90)
                        if run.returncode or run.stderr:
                            raise SystemExit((name, label, run.returncode, run.stderr))
                        marker = b" (store-atoms open)"
                        expected_markers = int(mode is not None)
                        if run.stdout.count(marker) != expected_markers:
                            raise SystemExit((name, label, "incorrect open grant marker"))
                        answers.append((mode, run.stdout, label))
                        event = re.search(r"^(\d+),,instructions:u,", counts.read_text(), re.M)
                        if not event:
                            raise SystemExit((name, label, "missing instructions"))
                        measurements[label].append(int(event[1]))
                reference = next(output for mode, output, _ in answers if mode is None)
                for mode, output, label in answers:
                    if output != expected_report(reference, mode is not None):
                        raise SystemExit((name, label, "observation differs"))
                for label, values in measurements.items():
                    print(layout, name, label, int(statistics.median(values)),
                          ",".join(map(str, values)), sep="\t", flush=True)


if __name__ == "__main__":
    main()
