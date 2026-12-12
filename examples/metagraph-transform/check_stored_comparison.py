#!/usr/bin/env python3
"""Compare the mathematical observations with CeTTa's standalone equality API."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

PROFILES = ("he-exact", "he-compat", "petta-stored")
BUILD = """.PHONY: build-comparison-probe
build-comparison-probe: private CPPFLAGS += -DCETTA_RUNTIME_STATS_IMPL=1
build-comparison-probe:
\t$(CC) $(CPPFLAGS) $(CFLAGS) -o "$(PROBE_OUTPUT)" "$(PROBE_INPUT)" $(filter-out tests/test_term_equality.c,$(TERM_EQUALITY_TEST_SRC)) src/term_parts.c $(LDFLAGS)
\t$(CC) $(CPPFLAGS) $(CFLAGS) -Iinclude -o "$(SPACE_OUTPUT)" "$(SPACE_INPUT)" $(EMBED_RUNTIME_OBJ) $(BRIDGE_DEPS) $(LDFLAGS)
"""


def check_token(token):
    forms = (r"(v|named):[0-9]+:[\w-]+", r"(sym|str):[\w-]*", r"bool:(true|false)",
             r"cell:[01]", r"f:[0-9a-fA-F]{16}", r"(i|b):-?[0-9]+", r"q:-?[0-9]+/[1-9][0-9]*")
    if not isinstance(token, str) or not any(re.fullmatch(f, token, re.ASCII) for f in forms):
        raise ValueError(f"invalid probe token: {token!r}")


def run_suite(probe, data, inventory, space_probe=None):
    counts, problems = Counter(), []
    if data["version"] != 1 or not all(data.get(k) for k in ("comparisons", "scans", "substitutions")):
        raise ValueError("empty or unsupported suite")

    def read(name, left, right, side, depth, cells):
        for token in (left, right, side):
            check_token(token)
        if type(depth) != int or not 0 <= depth <= 256 or len(cells) != 2 or not all(
                type(v) == int and -(2**63) <= v < 2**63 for v in cells):
            raise ValueError(f"bad depth/cell data: {name}")
        proc = subprocess.run([probe, left, right, side, str(depth), *map(str, cells)],
                              check=True, capture_output=True, text=True, timeout=30)
        rows = [list(map(int, line.split())) for line in proc.stdout.splitlines()]
        if proc.stderr or len(rows) != 3:
            raise ValueError(f"{name}: malformed probe result {proc.stdout!r} {proc.stderr!r}")
        for ix, row in enumerate(rows):
            if len(row) != 6 or row[0] != ix or row[1] not in (0, 1) or row[5] not in (0, 1):
                raise ValueError(f"{name}: malformed fields {row}")
            _, atom, packed, same, identity, key = row
            counts["materialized"] += 1
            if atom and not key:
                raise ValueError(f"{name}/{PROFILES[ix]}: key discarded an actual match")
            if packed == -1:
                if [same, identity] != [-1, -1]:
                    raise ValueError(f"{name}: partial handle data")
                counts["no-pair-of-ids"] += 1
            else:
                if any(bit not in (0, 1) for bit in (packed, same, identity)):
                    raise ValueError(f"{name}: malformed handle data")
                counts["represented"] += 1
                if packed != atom or (identity and same != atom):
                    counts["disagreements"] += 1
                    problems.append(f"{name}/{PROFILES[ix]} atom={atom} ids={packed} same={same} identity={identity}")
        return rows

    def compare(name, left, right, side, depth, cells, want):
        if len(want) != 3 or any(type(v) != bool for v in want):
            raise ValueError(f"{name}: expected three Boolean observations")
        rows = read(name, left, right, side, depth, cells)
        if [bool(r[1]) for r in rows] != want:
            raise ValueError(f"{name}: expected {want} but materialized answers were {[r[1] for r in rows]}")

    for c in data["comparisons"]:
        compare(c["name"], c["left"], c["right"], c["side"], c["depth"], c["cells"], c["want"])
    for s in data["scans"]:
        observations = [read(f"{s['name']}[{i}]", s["q"], x, "sym:keep", 0, [4, 4])
                        for i, x in enumerate(s["store"])]
        for ix in range(3):
            rows = [v[ix] for v in observations]
            if any(row[2] == -1 for row in rows):
                raise ValueError(f"{s['name']}: scan requires represented handles")
            if [r[3] == 1 for r in rows] != s["sameHandle"]:
                raise ValueError(f"{s['name']}: claimed handle identities disagree with native")
            direct = [i for i, row in enumerate(rows) if row[1]]
            unique = all(not r[1] or r[3] for r in rows)
            if direct != s["picks"][ix] or unique != s["distinct"][ix]:
                raise ValueError(f"{s['name']}/{PROFILES[ix]}: observed selection={direct}, unique={unique}")
    for e in data["substitutions"]:
        term = e["input"]
        parts = term.split(":")
        # These cases have one possible variable at the bottom of two constructors.
        out = e["to"] if parts[0] in ("v", "named") and int(parts[1]) == e["changed"] else term
        for phase, value in (("before", term), ("after", out)):
            compare(f"{e['name']}/{phase}", value, value, "sym:binder-free", 2, [4, 4], e[phase])
    for c in data["paths"]:
        depth = c["depth"]
        if type(depth) != int or not 0 <= depth <= 60:
            raise ValueError("invalid doubled-path depth")
        count = subprocess.run([probe, "--paths", str(depth)], check=True, capture_output=True, text=True, timeout=30)
        raw, he, petta, physical = map(int, count.stdout.split())
        unit = 1 << depth
        if [unit, 2 * unit] != [c["physical"], c["logical"]] or (raw, physical) != (unit, unit) or count.stderr:
            raise ValueError(f"{c['name']}: physical reference, tcalc, or expected multiplicity disagrees")
        for dialect, n in (("he", he), ("petta", petta)):
            counts["path-tests"] += 1
            if n != 2 * unit:
                counts["path-disagreements"] += 1
                problems.append(f"{c['name']}/{dialect}: actual paths={n}, expected={2 * unit}, raw={raw}")
    if space_probe:
        for rebuild in (False, True):
            env = dict(os.environ, CETTA_SPACE_CONTAINMENT_REFERENCE="1" if rebuild else "0")
            p = subprocess.run([space_probe], capture_output=True, text=True, timeout=30, check=True, env=env)
            lines = p.stdout.splitlines()
            if len(lines) != 8 or p.stderr:
                raise ValueError(f"malformed space result: {p.stdout!r} {p.stderr!r}")
            for line, (stage, mode) in zip(lines, ((s, m) for s in ("initial", "extended")
                                                  for m in ("physical", "he", "petta", "tcalc"))):
                words = line.split()
                if words[:2] != [stage, mode]:
                    raise ValueError(f"incorrect result order: {line}")
                want = data["containment"][stage]["physical" if mode in ("tcalc", "physical") else "logical"]
                got = list(map(int,words[2:]))
                counts["space-observations"] += 1
                if want != got:
                    counts["space-disagreements"] += 1
                    problems.append(f"containment rebuild={rebuild}/{stage}/{mode}: actual={got}, expected={want}")
    for problem in problems:
        print(f"DISAGREEMENT {problem}")
    print(" ".join(f"{key}={counts[key]}" for key in ("materialized", "represented", "no-pair-of-ids", "disagreements", "path-tests", "path-disagreements", "space-observations", "space-disagreements")))
    return 0 if inventory or not problems else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--source", type=Path, help="already-configured CeTTa source tree")
    source.add_argument("--probe", type=Path, help="already-built standalone probe")
    parser.add_argument("--space-probe", type=Path, help="already-built space containment client")
    parser.add_argument("--binary", type=Path, help="also run the HE and PeTTa extended-profile source control")
    parser.add_argument("--fixture", type=Path, default=Path(__file__).with_name("stored-comparison.json"))
    parser.add_argument("--inventory", action="store_true", help="record atom-vs-ID failures without passing the strict gate")
    opts = parser.parse_args()
    data = json.loads(opts.fixture.read_text(encoding="utf-8"))
    binary = opts.binary or (opts.source / 'cetta' if opts.source else None)
    if binary:
        for dialect in ('he', 'petta'):
            cli = [binary.resolve(strict=True), '--lang', dialect, '--profile', 'extended',
                   Path(__file__).with_name('stored-comparison.metta').resolve()]
            result = subprocess.run(cli, capture_output=True, text=True, timeout=30, check=True)
            if result.stderr or result.stdout.splitlines() != data['surface'][dialect]:
                raise ValueError(f'{dialect} source observer: {result.stdout!r} {result.stderr!r}')
            print(f'{dialect}: complete surface output matched', flush=True)
    if opts.probe:
        return run_suite(opts.probe.resolve(strict=True), data, opts.inventory,
                         opts.space_probe.resolve(strict=True) if opts.space_probe else None)
    with tempfile.TemporaryDirectory(prefix="stored-comparison-") as directory:
        probe = Path(directory) / "probe"
        space = probe.with_name("space-probe")
        subprocess.run(["make", "--no-print-directory", "-s", "-f", "Makefile", "-f", "-",
                        f"PROBE_INPUT={Path(__file__).with_name('compare_stored_variables.c').resolve()}",
                        f"PROBE_OUTPUT={probe}", f"SPACE_INPUT={Path(__file__).with_name('compare_space_occurrences.c').resolve()}",
                        f"SPACE_OUTPUT={space}", "build-comparison-probe"],
                       cwd=opts.source.resolve(strict=True), input=BUILD, text=True, check=True)
        return run_suite(probe, data, opts.inventory, space)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, KeyError, ValueError, subprocess.SubprocessError) as exc:
        sys.exit(f"stored comparison check failed: {exc}")
