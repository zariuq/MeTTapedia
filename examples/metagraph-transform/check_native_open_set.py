#!/usr/bin/env python3
"""Check scoped native sets against the private reports and an entry-identity oracle."""

import argparse
from pathlib import Path
import random

from check_native_delta_rounds import BACKENDS, run
from check_native_one_set import observe
from scoped_report import OPEN_REFUSALS, expected_report


HERE = Path(__file__).resolve().parent
AUTHORED = ("set-scoped-presences", "set-refined-presences",
            "set-guard-entry-multiplicity", "set-take-before-merge")


def outcome(atoms):
    return ("(outcome" + "".join(" " + atom for atom in sorted(set(atoms))) + ")").encode()


def examples():
    yield "open-stutter", "(slot $x) (rule idle (read (slot $x)) (make (slot $x)))", {
        outcome(["(slot ?0)"])
    }, 1
    yield "fresh-shared-then-ground", """
(seed)
(rule issue (take (seed)) (make (slot $new) (peg $new) (slot $new)))
(rule force (take (slot $x)) (read (peg $x)) (tell (= $x red)) (make (peg red)))
""", {outcome(["(peg red)"])}, 3


def generated(number):
    rng = random.Random(168121)
    colors = ("red", "blue", "(box amber)")
    for i in range(number):
        alias = i % 3 == 0
        right = "left" if alias else "right"
        # Select one source identity. The two remaining images, if distinct
        # sources have one image, are still idempotent on publication.
        slots = {"$left", "$" + right}
        if i % 2:
            slots.add("red")
        offers = {("red", "red"), *(tuple(rng.choices(colors, k=2)) for _ in range(4))}
        facts = [f"(offer {a} {b})" for a, b in sorted(offers)]
        roots = ["(start)", "(left $left)", f"(right ${right})", *facts,
                 *[f"(slot {name})" for name in sorted(slots)], "(slot $left)"]
        if i % 4:
            rng.shuffle(roots)
        rule = """
(rule consume (take (start) (slot $chosen))
    (read (left $x) (right $y) (offer $a $b))
    (tell (= $x $a) (= $y $b))
    (make (used $a $b) (used $a $b)))
"""
        expected = set()
        for a, b in offers:
            if alias and a != b:
                continue
            image = {"$left": a, "$" + right: b, "red": "red"}
            for taken in slots:
                expected.add(outcome([*facts, f"(left {a})", f"(right {b})", f"(used {a} {b})",
                                      *[f"(slot {image[other]})" for other in slots - {taken}]]))
        yield f"scope-choices-{i}", "\n".join(roots) + rule, expected, 1 + len(expected)


def compare(original, native, name, source, fuel, ask):
    profile = f"step=one;store=set;ask={ask};budget={fuel}"
    reference = run(original, profile, source, mode="checked")
    records, status = observe(reference)
    for engine in BACKENDS:
        closed = run(native, profile, source, engine, "checked")
        needed = closed.returncode == 2 and not closed.stdout and closed.stderr in OPEN_REFUSALS
        if not needed and (closed.returncode or closed.stderr or closed.stdout != reference.stdout):
            raise ValueError((name, profile, engine, "host default", closed))
        candidate = run(native, profile + ";store-atoms=open", source, engine, "checked")
        observe(candidate)
        if candidate.stdout != expected_report(reference.stdout, needed):
            raise ValueError((name, profile, engine, reference.stdout, candidate.stdout))
    return records, status


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("reference", type=Path)
    ap.add_argument("candidate", type=Path)
    ap.add_argument("--samples", type=int, default=128)
    args = ap.parse_args()
    original, native = map(Path.resolve, (args.reference, args.candidate))
    checks = 0
    for stem in AUTHORED:
        source = (HERE / f"{stem}.tcalc").read_text()
        expected = (HERE / f"{stem}.expected").read_bytes()
        if run(original, "step=one;store=set;ask=after-tells", source).stdout != expected:
            raise ValueError((stem, "authored reference changed"))
        for ask in ("before-tells", "after-tells"):
            for fuel in (1, 2, 3, 100):
                compare(original, native, stem, source, fuel, ask)
                checks += len(BACKENDS)
    terminal_chains = [(case, True) for case in examples()]
    one_step_branches = [(case, False) for case in generated(args.samples)]
    for (name, source, answers, nstates), linear in (*terminal_chains, *one_step_branches):
        for ask in ("before-tells", "after-tells"):
            for fuel in (1, 2, 4, 100):
                records, status = compare(original, native, name, source, fuel, ask)
                work = min(nstates, fuel)
                reached = min(nstates, work + 1) if linear else nstates
                terminals = int(work == nstates) if linear else work - 1
                if (status != (reached, work, work == nstates, False)
                        or not set(records) <= answers
                        or len(records) != terminals
                        or (work == nstates and set(records) != answers)):
                    raise ValueError((name, ask, fuel, status, records, nstates, answers))
                checks += len(BACKENDS)
    invalid = run(native, "step=one;store=set;store-atoms=open", "(seed)")
    if invalid.returncode != 2 or invalid.stdout or b"requires a hosted" not in invalid.stderr:
        raise ValueError(("provider grant escaped native host", invalid))
    print(f"PASS: {checks} exact open-set observations on both native indexes")


if __name__ == "__main__":
    main()
