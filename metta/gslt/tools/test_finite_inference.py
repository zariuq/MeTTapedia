#!/usr/bin/env python3
"""Replay Lean-emitted finite inference programs on the selected CeTTa."""

import argparse
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta", type=Path, required=True)
    args = parser.parse_args()
    binary = args.cetta.resolve(strict=True)
    gslt = Path(__file__).resolve().parents[1]
    lean = gslt.parents[1] / "lean" / "mettapedia"
    emitter = gslt / "tools" / "emit_finite_inference.lean"
    program = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", str(emitter)],
        cwd=lean,
        check=True,
        text=True,
        stdout=subprocess.PIPE,
    ).stdout
    expected = [
        line.removeprefix("; expected ")
        for line in program.splitlines()
        if line.startswith("; expected ")
    ]
    if not expected:
        raise SystemExit("The Lean emitter returned no inference controls.")
    result = subprocess.run(
        [str(binary), "--lang", "petta", "--prefer-rationals", "-e", program],
        cwd=gslt,
        check=True,
        text=True,
        stdout=subprocess.PIPE,
    )
    actual = result.stdout.splitlines()
    if actual != ["true", *expected]:
        raise SystemExit(
            "CeTTa and Lean disagree.\nExpected\n"
            + "\n".join(expected)
            + "\nReceived\n"
            + result.stdout
        )
    print(f"{len(expected)} finite inference controls agree with Lean.")


if __name__ == "__main__":
    main()
