#!/usr/bin/env python3
"""Probe native ownership without losing a preexisting rule-literal alias."""

import argparse
import os
from pathlib import Path
import re
import subprocess

from check_native_delta_rounds import BACKENDS, Fixture, oracle, read_observation, snapshots


SOURCE = """(seed chosen)
(rule prepare (read (seed $x)) (make (ready) (first $x)))
(rule from-bindings (read (seed $x)) (make (made $x)))
(rule from-literal (read (ready)) (make (made chosen)))
(rule reached (read (ready) (made chosen)) (make (confirmed)))
(rule another (read (made $x)) (make (new (nested $x))))
"""
CASE = Fixture("parsed and derived aliases", SOURCE, snapshots(
    ["(seed chosen)"], ["(ready)", "(first chosen)", "(made chosen)"],
    ["(confirmed)", "(new (nested chosen))"]))
TRACE = re.compile(
    rb"ground-owner sealed=(\d+) new-ground=(\d+) private-nonground=(\d+) ground-index=0\n"
)


def run(binary, profile, backend=None, owner="0", fault=None, cache="1"):
    args = [binary, "--lang", "tcalc", "--profile", profile]
    if backend is not None:
        args += ["--space-engine", backend]
    env = dict(os.environ, CETTA_TCALC_HOSTED_TERMS_PROBE=owner,
               CETTA_TCALC_HOSTED_TERMS_PROBE_CACHE=cache, CETTA_PLACEMENT_KEY="1")
    env.pop("NATIVE_DELTA_TEST_FAULT", None)
    if fault:
        env["NATIVE_DELTA_TEST_FAULT"] = fault
    return subprocess.run([*args, "/dev/stdin"], input=SOURCE.encode(),
                          capture_output=True, timeout=30, env=env)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("reference", type=Path)
    p.add_argument("observed_candidate", type=Path)
    args = p.parse_args()
    reference = args.reference.resolve(strict=True)
    candidate = args.observed_candidate.resolve(strict=True)
    checks = 0
    for observe in ("outcomes", "run"):
        for budget in (1, 2, 3, 5):
            profile = f"step=every;store=set;observe={observe};budget={budget}"
            expected = run(reference, profile)
            if read_observation(expected) != oracle(CASE, budget, observe):
                raise RuntimeError(("independent snapshot", profile, expected.stdout))
            for backend in BACKENDS:
                for owner, cache in (("1", "0"), ("1", "1"), ("late", "1")):
                    actual = run(candidate, profile, backend, owner, cache=cache)
                    trace = TRACE.fullmatch(actual.stderr)
                    if actual.returncode or actual.stdout != expected.stdout or not trace:
                        raise RuntimeError((backend, profile, owner, cache, actual))
                    prefix, born, nonground = (int(x) for x in trace.groups())
                    if (prefix == 1) != (owner == "1") or born == 0 or nonground == 0:
                        raise RuntimeError(("unexpected term ownership", owner, actual.stderr))
                    checks += 1
    profile = "step=every;store=set;observe=run;budget=5"
    expected = run(reference, profile)
    for backend in BACKENDS:
        mutant = run(candidate, profile, backend, "late", "skip-parsed-alias")
        if mutant.returncode != 1 or b"(memory exhausted)" not in mutant.stdout or \
                mutant.stdout == expected.stdout or not TRACE.fullmatch(mutant.stderr):
            raise RuntimeError(("skipping the alias check was not detected", backend, mutant))
    print(f"{checks} exact ownership and cutoff comparisons; two discarded-alias mutants detected.")


if __name__ == "__main__":
    main()
