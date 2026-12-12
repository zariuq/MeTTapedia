#!/usr/bin/env python3
"""Check the four guest crossings, equality gluing, and suspended publication."""

import argparse
import subprocess
import sys
import tempfile
from pathlib import Path

CURRICULUM = Path(__file__).resolve().parents[1]
PROJECT = CURRICULUM.parents[1]
WORKSPACE = PROJECT.parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    evidence = Path(tempfile.mkdtemp(prefix="guest-triangles-", dir=args.output.resolve()))
    cetta = WORKSPACE / "hyperon/cetta-megalodon-source-20261104/cetta"
    lean = PROJECT / "lean/mettapedia"
    stages = [
        (
            "models",
            [
                "lake",
                "build",
                "Mettapedia.Logic.TierZero",
                "Mettapedia.Logic.TierZero.Adequacy",
                "Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraphControls",
            ],
        ),
        (
            "declaration-slices",
            [
                sys.executable,
                WORKSPACE / "tcalc/reference/holr/test_slice.py",
                "--check-marking",
                "--output",
                evidence / "slices",
            ],
        ),
        (
            "micromath",
            [sys.executable, CURRICULUM / "Micromath/check_micromath_tier0_transport.py"],
        ),
        (
            "micromath-native",
            [
                sys.executable,
                CURRICULUM / "Micromath/check_micromath_native.py",
                "--output",
                evidence / "micromath-native",
            ],
        ),
        (
            "fresh-definitions",
            [sys.executable, CURRICULUM / "Micromath/check_micromath_module_crossing.py"],
        ),
        (
            "interpretations",
            [
                sys.executable,
                CURRICULUM / "Micromath/check_superposition_exchange.py",
                "--cetta",
                cetta,
            ],
        ),
        (
            "mm0-mmb-hol",
            [
                sys.executable,
                CURRICULUM / "MM0/check_mmb_transport.py",
                "--output",
                evidence / "mmb",
                "--cetta",
                cetta,
            ],
        ),
        (
            "dedukti",
            [
                sys.executable,
                CURRICULUM / "DeduktiLambdapi/check_tier0_dedukti.py",
                "--output",
                evidence / "dedukti",
            ],
        ),
        (
            "megalodon",
            [
                sys.executable,
                CURRICULUM / "Megalodon/check_tier0_manifest.py",
                "--output",
                evidence / "megalodon",
            ],
        ),
        (
            "resumed-search",
            [
                "lake",
                "env",
                "lean",
                "--run",
                CURRICULUM / "CrossSmoke/TierZeroDependencyPublication.lean",
                cetta,
            ],
        ),
    ]
    for name, cmd in stages:
        logfile = evidence / (name + ".log")
        print(f"Checking {name}", flush=True)
        with logfile.open("w") as log:
            result = subprocess.run(
                cmd, check=False, cwd=lean, stdout=log, stderr=subprocess.STDOUT
            )
        if result.returncode:
            raise SystemExit(f"{name} exited {result.returncode}. See {logfile}")
    print(f"All guest transports and resumed-search checks passed. Logs in {evidence}")


if __name__ == "__main__":
    main()
