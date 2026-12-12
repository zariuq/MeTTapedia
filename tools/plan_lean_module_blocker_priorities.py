#!/usr/bin/env python3
"""Rank observed local Lean build failures by their blocked wave members."""

import argparse
from collections import Counter
from graphlib import TopologicalSorter
import json
from pathlib import Path
import re


LOCAL_ERROR = re.compile(r"^error: (.+?\.lean):[0-9]+:[0-9]+: (.*)$")
IMPORT_FAILURES = (
    "bad import ", "missing data file for module ", "object file '",
    "cannot import non-`module`", "module imports itself",
)


def failure_observations(log_lines, module_paths):
    """Use each module's latest build block, never inherited import errors."""
    active = None
    blocks = {}
    header = re.compile(r"^[✖✔ℹ⚠] \[[^]]+\] (?:Building|Running|Built|Replayed) ([^ (]+)")
    for line in log_lines:
        if match := header.match(line):
            name = match[1]
            active = name if name in module_paths and line.startswith("✖") else None
            if name in module_paths:
                blocks[name] = []
            continue
        if active is not None and (match := LOCAL_ERROR.match(line)):
            if match[1].removeprefix("./") == module_paths[active] and not match[2].startswith(IMPORT_FAILURES):
                blocks[active].append(match[2])
    return {name: list(dict.fromkeys(errors)) for name, errors in blocks.items() if errors}


def blame_sets(graph, failures):
    """Compute observed blockers without counting a shared dependency twice."""
    if not set(failures) <= graph.keys() or any(not set(v) <= graph.keys() for v in graph.values()):
        raise ValueError("a blocker or dependency is outside the graph")
    output = {}
    for name in TopologicalSorter(graph).static_order():
        blockers = {name} if name in failures else set()
        for predecessor in graph[name]:
            blockers.update(output[predecessor])
        output[name] = frozenset(blockers)
    return output


def ranking(graph, failures, count=20):
    gates = blame_sets(graph, failures)
    exclusive = Counter(next(iter(s)) for s in gates.values() if len(s) == 1)
    downstream = Counter(n for s in gates.values() for n in s)
    overlap = Counter(choices for choices in gates.values() if len(choices) > 1)
    return dict(observed_failures=len(failures),
                candidates_with_observed_blocker=sum(bool(s) for s in gates.values()),
                candidates_with_multiple_observed_blockers=sum(overlap.values()),
                priorities=[dict(module=n, sole_observed_blocker=exclusive[n],
                    among_observed_blockers=downstream[n], first_diagnostic=failures[n][0])
                    for n in sorted(failures, key=lambda n: (-exclusive[n],-downstream[n],n))[:count]],
                common_joint_blockers=[dict(modules=sorted(s), candidates=n) for s,n in
                    sorted(overlap.items(), key=lambda row: (-row[1],sorted(row[0])))[:count]])


def covered_by(gates, repairs):
    """Count candidates with an observed blocker, all of which are selected."""
    return sorted(module for module, blockers in gates.items() if blockers and blockers <= repairs)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("manifest", type=Path)
    cli.add_argument("build_log", type=Path)
    cli.add_argument("--consider-repair", action="append", default=[], metavar="MODULE")
    args = cli.parse_args()
    manifest = json.loads(args.manifest.read_bytes())
    entries = manifest["modules"]
    names = {r["module"]: r["relpath"] for r in entries}
    if len(names) != len(entries):
        raise ValueError("duplicate wave module")
    graph = {r["module"]: set(r["owned_legacy_deps"]) & names.keys() for r in entries}
    with args.build_log.open("rb") as stream:
        prefix = stream.read(args.build_log.stat().st_size)
    errors = failure_observations(prefix.decode(errors="replace").splitlines(), names)
    report = ranking(graph, errors)
    if args.consider_repair:
        repairs = set(args.consider_repair)
        if not repairs <= graph.keys():
            raise ValueError("a proposed repair is outside the wave")
        cleared = covered_by(blame_sets(graph, errors), repairs)
        report["conditional_repair_scope"] = dict(repairs=sorted(repairs),
            without_observed_blockers_after_repair=len(cleared), modules=cleared)
    report.update(scope="observed local failures on recorded wave edges, not a build receipt", log_bytes=len(prefix))
    print(json.dumps(report,indent=2))


if __name__ == "__main__":
    main()
