#!/usr/bin/env python3
"""Verify the explicit one-firing lowering on both hosted dialects."""

import argparse
from pathlib import Path
import subprocess


BEFORE = "(enclosing (bag (mover (parcel)) (receiver (slots))))"
ENTERED = (
    "(bag (named-world b (bag (named-world a (bag message))))"
    " (named-world b (bag)) (named-world a (bag spare)))"
)
DROPPED = "(bag (named-world b (bag)) (named-world b (bag)) (named-world a (bag spare)))"
AFTER = f"(enclosing {ENTERED} (named-world b (bag)))"
AFTER_DROP = f"(enclosing {DROPPED} (named-world b (bag)))"
RETURNED = (
    "(bag (named-world a (bag message)) (named-world b (bag))"
    " (named-world b (bag)) (named-world a (bag spare)))"
)
AFTER_RETURN = f"(enclosing {RETURNED} (named-world b (bag)))"


def expected(lang):
    results = [
        f"({value})"
        for value in (ENTERED, AFTER, RETURNED, AFTER_RETURN, ENTERED, AFTER, "(bag)", AFTER_DROP)
    ]
    if lang == "he":
        return ["[()]"] * 3 + [f"[{value}]" for value in results] + ["[()]"] * 3 + [f"[({BEFORE})]"]
    return ["true", "true", *results, "true", "()", f"({BEFORE})"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    binary = parser.parse_args().cetta.resolve(strict=True)
    fixture = Path(__file__).with_name("contained-world-move.metta").resolve(strict=True)
    for lang in ("he", "petta"):
        for backend in ("native", "native-candidate-exact"):
            result = subprocess.run(
                [binary, "--lang", lang, "--profile", "extended", "--space-engine", backend, fixture],
                capture_output=True, text=True, timeout=30,
            )
            if result.returncode or result.stderr or result.stdout.splitlines() != expected(lang):
                raise ValueError(f"{lang}/{backend}: {result.returncode}, {result.stdout!r}, {result.stderr!r}")
    print("Both dialects and both native backends: nested round trip, whole-world drop, atomic overlap refusal.")


if __name__ == "__main__":
    main()
