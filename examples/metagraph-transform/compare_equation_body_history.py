#!/usr/bin/env python3
"""Compare returned alternatives and an independently observable body history.

The history is one atom, updated by each body; its order does not come
from enumerating a space of event atoms. Comparison is strict by default.
"""
import argparse
from pathlib import Path
import os
import subprocess


def invoke(command, fixture):
    p = subprocess.run([*command, Path(__file__).with_name(fixture + ".metta")],
                       capture_output=True, timeout=30, env=dict(os.environ, RUST_LOG="error"))
    if p.returncode or p.stderr:
        raise RuntimeError((fixture, p.returncode, p.stderr))
    return p.stdout.decode().splitlines()


def history(events):
    term = "start"
    for event in events:
        term = f"(then {term} {event})"
    return f"[{term}]"


def observe(command):
    a = invoke(command, "equation-retained-alternatives")
    b = invoke(command, "equation-sibling-effects")
    c = invoke(command, "equation-blind-writers")
    if len(a) != 6 or a[:3] != ["[()]", "[()]", "[(editor echo echo)]"] or a[4] != "[(editor echo fresh)]":
        raise ValueError(("changed entry alternatives", a))
    if len(b) != 6 or [b[i] for i in [0, 2, 3, 5]] != ["[()]", "[(present)]", "[()]", "[(present)]"]:
        raise ValueError(("bad initial or final mark", b))
    if len(c) != 8 or c[:2] != ["[()]", "[(done done)]"] or c[2] not in ("[first]", "[last]"):
        raise ValueError(("changed blind writers", c))
    if c[3:] != ["[()]", "[()]", "[(done done)]", "[first]", "[last]"]:
        raise ValueError(("private cells should not interfere", c))
    return (a[2], a[4]), (a[3], a[5]), (b[1], b[4]), c[2]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cetta", type=Path)
    p.add_argument("rust_he", type=Path)
    p.add_argument("--repetitions", type=int, default=3)
    p.add_argument("--classify-only", action="store_true", help="report differing profiles without failing on them")
    opts = p.parse_args()
    if opts.repetitions < 1:
        p.error("repetitions must be positive")
    cetta = opts.cetta.resolve(strict=True)
    engines = [("Rust HE", [opts.rust_he.resolve(strict=True)]),
               ("CeTTa he", [cetta, "--lang", "he", "--profile", "he"]),
               ("CeTTa he-compat", [cetta, "--lang", "he", "--profile", "he-compat"])]
    results = []
    for name, command in engines:
        value = observe(command)
        for _ in range(opts.repetitions - 1):
            if observe(command) != value:
                raise ValueError((name, "varied between invocations"))
        first = ["editor", "echo", "echo"]
        second = ["editor", "echo", "fresh"]
        orders = {"forward": (history(first), history(first+second)),
                  "reverse": (history(first[::-1]), history(first[::-1]+second[::-1]))}
        label = next((k for k, v in orders.items() if v == value[1]), "other: " + repr(value[1]))
        print(f"{name}: returned {value[0]}; body history {label}; writer/reader {value[2]}; last write {value[3]}")
        results.append(value)
    if not opts.classify_only and any(other != results[0] for other in results[1:]):
        raise SystemExit("public observations differ")


if __name__ == "__main__":
    main()
