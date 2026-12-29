#!/usr/bin/env python3
"""Run a Lean export checker on 1204 hostile or malformed exports.

    check_hostile_exports.py [--jobs N] [--timeout S] -- CHECKER [ARG ...]

The checker gets one file path as its last argument. Status 0 means
acceptance, 1 means explicit refusal. Other positive statuses, signals
and timeouts never decide a case. The names for 2, 3 and 4 follow the
CeTTa Lean command. A checker with a different exit convention needs
an adapter that translates its actual verdicts.

hostile-exports.tsv gives one row per file.
  lean    what `leanchecker --from-export` of Lean 4.36.0 does with it.
  expect  refuse: Lean refuses it, or it proves every proposition. Lean accepts 24
                  files of the second kind, because it takes the prelude's names
                  (Nat, Bool, String and their operations) and, for three of them,
                  the standard axioms on trust.
          accept: an ordinary export.
          either: Lean accepts it, and a stricter reader may refuse it, for a missing
                  version, an unknown field, an unsafe declaration, an altered
                  prelude or an unusual name. Two files that Lean refuses are also here, with a note.

`leanchecker --from-export` itself therefore fails this test on exactly 24 files.
"""
import argparse
import collections
import concurrent.futures
import csv
import hashlib
import io
import os
import pathlib
import subprocess
import sys
import tarfile
import tempfile

HERE = pathlib.Path(__file__).resolve().parent


def unpack(target):
    with tarfile.open(HERE / "hostile-exports.tar.xz") as archive:
        archive.extractall(target, filter="data")
    for line in (target / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        if hashlib.sha256((target / name).read_bytes()).hexdigest() != digest:
            sys.exit(f"damaged archive: {name}")


def run(command, path, timeout):
    try:
        status = subprocess.run([*command, str(path)], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                stderr=subprocess.DEVNULL, timeout=timeout).returncode
    except subprocess.TimeoutExpired:
        return "timeout"
    except OSError as exc:
        return f"launch error {exc.errno}"
    if status < 0:
        return f"signal {-status}"
    return {0: "accept", 1: "refuse", 2: "decline", 3: "error", 4: "resource"}.get(status, f"exit {status}")


def agrees(expected, seen):
    return seen in ("accept", "refuse") and expected in (seen, "either")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1))
    parser.add_argument("--timeout", type=float, default=60)
    parser.add_argument("checker", nargs="+")
    args = parser.parse_args()
    table = (HERE / "hostile-exports.tsv").read_text()
    rows = list(csv.DictReader(io.StringIO(table), delimiter="\t"))
    if collections.Counter(row["expect"] for row in rows) != {"accept": 180, "refuse": 792, "either": 232}:
        sys.exit("the table does not have the expected decisions")
    if len({row["file"] for row in rows}) != len(rows):
        sys.exit("a file is listed more than once")
    with tempfile.TemporaryDirectory() as work:
        work = pathlib.Path(work)
        unpack(work)
        if {row["file"] for row in rows} != {str(p.relative_to(work)) for p in work.rglob("*.ndjson")}:
            sys.exit("the table and the archive list different files")
        with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
            got = list(pool.map(lambda row: run(args.checker, work / row["file"], args.timeout), rows))
    wrong = [(row, seen) for row, seen in zip(rows, got) if not agrees(row["expect"], seen)]
    for row, seen in wrong:
        kind = "WRONG" if seen in ("accept", "refuse") else "UNRESOLVED"
        print(f"{kind} {row['file']}: expected {row['expect']}, got {seen}. {row['note']}".rstrip())
    count = collections.Counter((row["expect"], seen) for row, seen in zip(rows, got))
    for (expected, seen), n in sorted(count.items()):
        print(f"expected {expected:6}  got {seen:8} {n}")
    print(f"{'FAIL' if wrong else 'PASS'}: {len(rows) - len(wrong)} of {len(rows)}")
    return bool(wrong)


if __name__ == "__main__":
    sys.exit(main())
