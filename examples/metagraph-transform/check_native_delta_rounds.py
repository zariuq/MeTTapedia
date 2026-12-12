#!/usr/bin/env python3
"""Compare direct native tcalc rounds, including work cuts and paid readback."""

import argparse
from dataclasses import dataclass
import os
from pathlib import Path
import random
import re
import subprocess


BACKENDS = ("native", "native-candidate-exact")
SUMMARY = re.compile(rb"\(explored \(states (\d+)\) \(work (\d+)\) "
                     rb"\(finished (true|false)\) \(cycle false\)\)")


@dataclass(frozen=True)
class Fixture:
    name: str
    source: str
    snapshots: tuple[frozenset[str], ...]
    profile: str = ""


def snapshots(*increments):
    seen = set()
    result = []
    for batch in increments:
        seen.update(batch)
        result.append(frozenset(seen))
    return tuple(result)


def fixed_cases():
    yield Fixture("empty", "", snapshots(()))
    yield Fixture("first-round", """
(seed) (seed)
(rule first (read (seed)) (make (middle)))
(rule second (read (middle)) (make (ready)))
""", snapshots(["(seed)"], ["(middle)"], ["(ready)"]))
    yield Fixture("halt-unpaid", """
(seed)
(halt (ready))
(rule first (read (seed)) (make (middle)))
(rule second (read (middle)) (make (ready)))
(rule too-late (read (ready)) (make (unreached)))
""", snapshots(["(seed)"], ["(middle)"], ["(ready)"]))
    yield Fixture("entry-halt", """
(seed)
(halt (seed))
(rule too-late (read (seed)) (make (unreached)))
""", snapshots(["(seed)"]))
    yield Fixture("region-alias", """
(item a)
(rule base (read (item $x)) (make (passed $x)))
(rule alias (read (item $y)) (make (passed $y)))
(rule later (read (passed $z)) (make (unselected $z)))
""", snapshots(["(item a)"], ["(passed a)"]), "region=alias")
    yield Fixture("nested-keys-and-ground-guards", """
(entry (addr a) same) (entry (addr b) diff)
(rule demand (make (find a) (find b)))
(rule match (read (find $key) (entry (addr $key) $value))
            (check (/= $value same)) (make (verdict $key $value)))
""", snapshots(["(entry (addr a) same)", "(entry (addr b) diff)"],
                ["(find a)", "(find b)"], ["(verdict b diff)"]))
    padding = [f"(unused {i})" for i in range(10)]
    yield Fixture("inert-equation-shaped-data", "\n".join(padding) + """
(= (record a) (record b))
(rule pass (read (= (record $x) (record $y))) (make (seen $x $y)))
""", snapshots([*padding, "(= (record a) (record b))"], ["(seen a b)"]))
    yield Fixture("nonsymbol-head", """
((wrap a) item)
(rule pass (read ($h item)) (make (saw $h)))
""", snapshots(["((wrap a) item)"], ["(saw (wrap a))"]))


def wide_ordinal_case():
    # This crosses CeTTa's default dense promotion threshold for a bag.
    # The runner needs stable insertion coordinates, including when a newly
    # published marker is joined with an older member of the large relation.
    facts = [f"(edge cap {i})" for i in range(4096)]
    source = "\n".join([*facts, facts[-1], "(seed)"]) + """
(rule enter (read (seed)) (make (probe cap)))
(rule select (read (probe $p) (edge $p 4095)) (make (seen $p)))
"""
    return Fixture("wide-ordered-prefix", source,
                   snapshots([*facts, "(seed)"], ["(probe cap)"], ["(seen cap)"]))


def graph_cases(n):
    rng = random.Random(9206)
    for i in range(n):
        vertices = 4 + i % 4
        edges = [(rng.randrange(vertices), rng.randrange(vertices)) for _ in range(3 * vertices)]
        facts = frozenset(f"(edge {a} {b})" for a, b in edges)
        states, paths = [facts], set()
        while True:
            new = paths | set(edges) | {(a, d) for a, b in paths for c, d in edges if b == c}
            if new == paths:
                break
            paths = new
            states.append(facts | {f"(path {a} {b})" for a, b in paths})
        rules = ("(rule direct (read (edge $a $b)) (make (path $a $b)))\n"
                 "(rule extend (read (path $a $b) (edge $b $c)) (make (path $a $c)))\n")
        # Feed the original input, including repeated set members.
        source = "\n".join(f"(edge {a} {b})" for a, b in edges) + "\n" + rules
        yield Fixture(f"graph-{i}", source, tuple(states))


def run(binary, profile, source, backend=None, mode="fast", fault=None):
    args = [binary, "--lang", "tcalc", "--profile", profile]
    if backend:
        args += ["--space-engine", backend]
    env = dict(os.environ, CETTA_CHECK=f"tcalc.shortcuts={mode}")
    if fault:
        env["NATIVE_DELTA_TEST_FAULT"] = fault
    return subprocess.run([*args, "/dev/stdin"], input=source.encode(), capture_output=True,
                          env=env, timeout=30)


def read_observation(result):
    if result.returncode or result.stderr:
        raise ValueError((result.args, result.returncode, result.stderr[:700], result.stdout[:400]))
    lines = result.stdout.splitlines()
    summary = SUMMARY.fullmatch(lines[-1]) if lines else None
    if len(lines) < 2 or not lines[0].startswith(b"(interpretation ") or not summary:
        raise ValueError(("malformed observation", result.args, lines[-1:]))
    states, work, finished = summary.groups()
    return lines[1:-1], (int(states), int(work), finished == b"true")


def oracle(case, budget, observe):
    number = len(case.snapshots)
    paid = min(number, budget)
    if observe == "run":
        visible, kind, observed = case.snapshots[:paid], "state", paid
    else:
        visible, kind, observed = case.snapshots[-1:] if paid == number else (), "outcome", min(number, paid + 1)
    records = [("(" + kind + "".join(" " + atom for atom in sorted(s)) + ")").encode() for s in visible]
    return records, (observed, paid, paid == number)


def agree(original, candidate, case, budget, observe, mode):
    profile = ";".join(x for x in ("step=every", "store=set", f"budget={budget}", f"observe={observe}", case.profile) if x)
    reference = run(original, profile, case.source, mode=mode)
    want = oracle(case, budget, observe)
    if read_observation(reference) != want:
        raise ValueError(("reference differs from independent snapshots", case.name, profile, reference.stdout[:400]))
    for backend in BACKENDS:
        actual = run(candidate, profile, case.source, backend, mode)
        if read_observation(actual) != want or actual.stdout != reference.stdout:
            raise ValueError((case.name, profile, backend, mode, actual.stdout[:700], reference.stdout[:700]))
    return len(BACKENDS)


def compare_authored(original, candidate, path):
    source = path.read_text(encoding="utf-8")
    base = "step=every;store=set"
    initial = run(original, base, source)
    _, (_, finish, complete) = read_observation(initial)
    if not complete or finish < 2:
        raise ValueError(("authored source did not complete multiple states", path.name))
    conditions = [("outcomes", n) for n in {1, 2, finish - 1, finish, finish + 1}]
    conditions += [("run", n) for n in range(1, 5)]
    for observe, budget in conditions:
        profile = f"{base};observe={observe};budget={budget}"
        reference = run(original, profile, source, mode="checked")
        read_observation(reference)
        for backend in BACKENDS:
            actual = run(candidate, profile, source, backend, "checked")
            read_observation(actual)
            if actual.stdout != reference.stdout:
                raise ValueError(("authored output changed", path.name, observe, budget, backend))
    return len(conditions) * len(BACKENDS)


def refusals(candidate):
    for body in (
        "(a) (rule take-one (take (a)) (make (b)))",
        "(a) (rule missing (read (a)) (absent (b)) (make (c)))",
        "(a $unknown) (rule test (read (a $x)) (make (b $x)))",
    ):
        for backend in BACKENDS:
            result = run(candidate, "step=every;store=set;budget=2", body, backend)
            if result.returncode != 2 or result.stdout or b"requires ground propagation" not in result.stderr:
                raise ValueError(("unsupported native round was not explicitly refused", body, result))


def check_faults(original, candidate):
    source = "".join(f"(edge {i} {i+1})\n" for i in range(24))
    source += "(rule r (read (edge $a $b)) (make (known $b)))\n"
    profile = "step=every;store=set;budget=12"
    reference = run(original, profile, source)
    read_observation(reference)
    for fault, reason in (("scan", b"could not open the probe"), ("append", b"did not preserve append order")):
        unaffected = run(candidate, profile, source, fault=fault)
        read_observation(unaffected)
        if unaffected.stdout != reference.stdout:
            raise ValueError(("fault wrapper changed the private route", fault))
        for backend in BACKENDS:
            actual = run(candidate, profile, source, backend, fault=fault)
            if actual.returncode != 2 or actual.stdout or reason not in actual.stderr:
                raise ValueError(("native store fault was ignored", fault, backend, actual))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--authored", type=Path, action="append", default=[])
    parser.add_argument("--graphs", type=int, default=8)
    parser.add_argument("--fault", type=Path, help="optionally check a candidate linked with the fault wrapper")
    args = parser.parse_args()
    original, candidate = args.original.resolve(strict=True), args.candidate.resolve(strict=True)
    comparisons = 0
    for case in (*fixed_cases(), *graph_cases(args.graphs)):
        for budget in range(1, len(case.snapshots) + 2):
            for observe in ("outcomes", "run"):
                comparisons += agree(original, candidate, case, budget, observe, "checked")
        # Select the full round path as well as the delta path.
        comparisons += agree(original, candidate, case, len(case.snapshots), "run", "reference")
    wide = wide_ordinal_case()
    for budget in (1, 2, 3, 5):
        for observe in ("outcomes", "run"):
            comparisons += agree(original, candidate, wide, budget, observe, "checked")
    refusals(candidate)
    print(f"{comparisons} native comparisons against independent snapshots; six explicit refusals.")
    for source in args.authored:
        count = compare_authored(original, candidate, source)
        print(f"{source.name}: {count} authored schedule and cutoff comparisons.")
    if args.fault:
        check_faults(original, args.fault.resolve(strict=True))
        print("Four explicit native storage-fault refusals; private route unchanged.")


if __name__ == "__main__":
    main()
