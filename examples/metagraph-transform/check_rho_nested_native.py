#!/usr/bin/env python3
"""Compare closed Lean rho successor classes with both native rho observations."""

import argparse
import json
from pathlib import Path
import subprocess

from check_equation_emission_vectors import parse, require


CASES = (
    "equal-sends", "different-payloads", "competing-receivers",
    "beneath-next-binder", "waiting-body", "quoted-redex", "equivalent-channel",
)
VECTORS = Path(__file__).with_name("rho-nested-native.jsonl")


def name_key(name, binders):
    if isinstance(name, str) and name.startswith("$") and name in binders:
        return "index", binders.index(name)
    if isinstance(name, tuple) and len(name) == 2 and name[0] == "rho:quote":
        proc = process_key(name[1], binders)
        if proc[0] == "drop":
            return proc[1]
        return "quote", proc
    raise ValueError(("not a closed rho name", name))


def process_key(proc, binders=()):
    """Compare printed processes at the lexical and parallel-monoid boundary."""
    if proc == "rho:nil":
        return ("nil",)
    if not isinstance(proc, tuple) or not proc:
        raise ValueError(("not a strict-core result", proc))
    head, *args = proc
    if head == "rho:send" and len(args) == 2:
        return "send", name_key(args[0], binders), process_key(args[1], binders)
    if head == "rho:recv" and len(args) == 3 and isinstance(args[1], str):
        require(args[1].startswith("$"), ("wrong binder", proc))
        return "recv", name_key(args[0], binders), process_key(args[2], (args[1], *binders))
    if head == "rho:drop" and len(args) == 1:
        return "drop", name_key(args[0], binders)
    if head == "rho:par":
        parts = []
        for arg in args:
            part = process_key(arg, binders)
            if part[0] == "par":
                parts.extend(part[1:])
            elif part[0] != "nil":
                parts.append(part)
        if not parts:
            return ("nil",)
        if len(parts) == 1:
            return parts[0]
        return ("par", *sorted(parts))
    raise ValueError(("not a strict-core result", proc))


def read_key(text):
    return process_key(parse(text))


def native(binary, flags, expression, expected_codes):
    result = subprocess.run(
        [binary, *flags, "-e", expression],
        capture_output=True, text=True, timeout=30,
    )
    warning = ""
    if result.returncode == 3 and "--rho-reduction-limit" in flags:
        limit = int(flags[flags.index("--rho-reduction-limit") + 1])
        word = "reduction" if limit == 1 else "reductions"
        warning = f"warning: rhocalc reduction limit exhausted after {limit} COMM {word}"
    require(result.returncode in expected_codes and result.stderr.strip() == warning,
            (flags, expression, result.returncode, result.stderr))
    lines = result.stdout.splitlines()
    require(lines, (flags, "missing native result"))
    return lines[-1]


def lts(binary, source):
    result = native(binary, ["--lang", "he", "--profile", "extended"],
                    f"!(import! &self lts:rho) !(rho-frontier (collapse (lts:rho:transitions {source})))",
                    (0,))
    require(result.startswith("[") and result.endswith("]"), ("not an LTS word", result))
    word = parse(result[1:-1])
    require(isinstance(word, tuple) and len(word) == 2 and word[0] == "rho-frontier"
            and isinstance(word[1], tuple), ("LTS did not report a frontier", word))
    return {process_key(term) for term in word[1]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("lean_vectors", type=Path, nargs="?", default=VECTORS)
    args = parser.parse_args()
    records = [json.loads(line) for line in args.lean_vectors.read_text().splitlines()]
    names = set(CASES)
    require(len(records) == len(names) and {record["name"] for record in records} == names,
            "expected one record for each closed-process family")
    binary = args.binary.absolute()
    classes = {}
    native_checks = 0
    witnesses = 0
    layouts = 0
    for row in records:
        one = {read_key(p) for p in row["one"]}
        two = {read_key(p) for p in row["two"]}
        quiet = read_key(row["quiet"])
        classes[row["name"]] = (len(one), row["pairCount"])
        require(len(row["layouts"]) == 3, ("missing physical layouts", row["name"]))
        for i, source in enumerate(row["layouts"]):
            label = f"{row['name']}/{i}"
            require(lts(binary, source) == one, ("native LTS class disagreement", label))
            native_checks += 1
            for budget, targets in ((1, one or {quiet}), (2, two)):
                for scheduler in ("canonical", "rotating"):
                    result = native(binary, ["--lang", "rhocalc", "--syntax", "mrho",
                                             "--rho-scheduler", scheduler,
                                             "--rho-reduction-limit", str(budget)],
                                    source, (0, 3))
                    require(read_key(result) in targets,
                            ("native bounded run outside the oracle", label, scheduler, budget, result))
                    native_checks += 1
            layouts += 1
            witnesses += row["pairCount"]
    require(classes["equal-sends"] == (1, 2),
            "equal sends should distinguish participants, not residual classes")
    print(f"{layouts} closed layouts; {witnesses} direct pairs at the first step; "
          f"{native_checks} native LTS and bounded-run comparisons.")


if __name__ == "__main__":
    main()
