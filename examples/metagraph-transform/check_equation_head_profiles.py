#!/usr/bin/env python3
"""Compare public equation behavior; do not replay a clause inside a running guest."""
from argparse import ArgumentParser
from pathlib import Path
import os
import subprocess


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("cetta", type=Path)
    p.add_argument("--rust-he", type=Path, help="optional metta-repl")
    p.add_argument("--swi-petta", type=Path, help="optional PeTTa run.sh")
    args = p.parse_args()
    root = Path(__file__).resolve().parent
    cetta = args.cetta.resolve(strict=True)
    engines = [("CeTTa HE", "he", [cetta, "--lang", "he"]), ("CeTTa PeTTa", "petta", [cetta, "--lang", "petta"])]
    if args.rust_he:
        engines.append(("Rust HE", "he", [args.rust_he.resolve(strict=True)]))
    if args.swi_petta:
        engines.append(("SWI PeTTa", "petta", ["bash", args.swi_petta.resolve(strict=True), "--silent"]))
    for engine, dialect, cmd in engines:
        cases = ("equation-placement", "equation-head-effects", "equation-head-resumption", "equation-frame-sharing")
        for case in cases:
            expected = (root / f"{case}.{dialect}.expected").read_bytes()
            got = subprocess.run([*cmd, root / f"{case}.metta"], capture_output=True, timeout=30,
                                 env=dict(os.environ, RUST_LOG="error"))
            if got.returncode or got.stdout != expected or got.stderr:
                raise ValueError((engine, case, got.returncode, expected, got.stdout, got.stderr))
        print(f"{engine}: {len(cases)} fixture outputs and diagnostics agree")


if __name__ == "__main__":
    main()
