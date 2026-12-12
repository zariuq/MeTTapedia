#!/usr/bin/env python3
"""Check original SWI-PeTTa calls against the fixture's goal and write events."""
import argparse
import json
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("petta_source", type=Path, help="PeTTa src/metta.pl")
    args = parser.parse_args()
    source = args.petta_source.resolve(strict=True)
    root = Path(__file__).resolve().parent
    waiting = {(d, i) for d in ("all", "first") for i in ("ground", "open")}
    words=json.loads((root/"equation-head-resumption.expected.json").read_text())
    for key in sorted(waiting):
        answers,events=words[key[0]]
        reference=dict(demand=key[0],input=key[1],answers=answers,bindings=["cooked"]*len(answers),events=events)
        if key not in waiting:
            raise ValueError(f"duplicate or unknown case: {key}")
        got = subprocess.run(
            ["swipl", "-q", "-s", root / "check_equation_head_ports.pl", "--", source,
             root / "equation-head-resumption.metta", *key, "--silent"],
            text=True, capture_output=True, timeout=30, check=True)
        if got.stderr or json.loads(got.stdout) != reference:
            raise ValueError((key, reference, got.stdout, got.stderr))
        waiting.remove(key)
        print(f"{key[0]} {key[1]}: {len(reference['answers'])} answer(s), "
              f"{len(reference['events'])} original goal/write events agree")
    if waiting:
        raise ValueError(f"missing fixture cases: {sorted(waiting)}")


if __name__ == "__main__":
    main()

