#!/usr/bin/env python3
"""Compare open first-demand deliveries and refusals with their HE owner."""

import argparse
from itertools import product
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

from check_equation_emission_vectors import require
from check_he_native_first_scan import (
    BACKENDS, FIRST_ANSWER, IMPORT, OPEN, PADDING, REFUSED, clean_environment,
)


GROUNDED, UNRESOLVED, REFUTED, NOT_INERT, BYPASS = 43, 44, 45, 46, 47


def named():
    yield "same-stored-variable", """
(= (lookup-open $k) (match &self (datum $k $out) (seen $out)))
(= (lookup-open $k) later)
(datum anchor initial)
!(collapse (tcalc:space-eval &self (quote (lookup-open anchor))))
!(add-atom &self (datum $same $same))
!(collapse (once (lookup-open new)))
!(collapse (once (lookup-open other)))
""", "[((seen new))]\n[((seen other))]\n", {GROUNDED: 2, FIRST_ANSWER: 2, REFUSED: 0}
    yield "open-refutation-then-nested-delivery", """
(= (lookup-open $k) (match &self (datum $k tag $out) (seen $out)))
(= (lookup-open $k) later)
(datum anchor tag initial)
!(collapse (tcalc:space-eval &self (quote (lookup-open anchor))))
!(add-atom &self (datum $same $same refused))
!(add-atom &self (datum $key tag (pair (one left) (one left))))
!(add-atom &self (datum new tag later-exact))
!(collapse (once (lookup-open new)))
""", "[((seen (pair (one left) (one left))))]\n", {REFUTED: 1, GROUNDED: 1, FIRST_ANSWER: 1}
    yield "open-comes-before-ground", """
(= (lookup-open $k) (match &self (datum $k $out) (seen $out)))
(= (lookup-open $k) later)
(datum anchor initial)
!(collapse (tcalc:space-eval &self (quote (lookup-open anchor))))
!(add-atom &self (datum key (pair $unresolved $unresolved)))
!(add-atom &self (datum key too-late))
!(collapse (once (lookup-open key)))
""", "[((seen (pair $unresolved $unresolved)))]\n", {UNRESOLVED: 1, FIRST_ANSWER: 0, REFUSED: 1}
    yield "continuation-resumes-with-new-scope", """
(= (lookup-open $k)
   (match &self (datum $k $out) (let target $out (accepted $out))))
(= (lookup-open $k) later)
(datum anchor target)
!(collapse (tcalc:space-eval &self (quote (lookup-open anchor))))
!(add-atom &self (datum $stored wrong))
!(add-atom &self (datum $stored target))
!(collapse (once (lookup-open new)))
""", "[((accepted target))]\n", {GROUNDED: 2, FIRST_ANSWER: 1, REFUSED: 0}
    yield "matched-but-callable", """
(= (effectual) (let $side (println! marked) returned))
(= (lookup-open $k) (match &self (datum $k $out) $out))
(= (lookup-open $k) later)
(datum anchor initial)
!(collapse (tcalc:space-eval &self (quote (lookup-open anchor))))
!(add-atom &self (datum $key (effectual)))
!(add-atom &self (datum key too-late))
!(collapse (once (lookup-open key)))
!(collapse (once (lookup-open another)))
""", "[(returned)]\n[(returned)]\n", {NOT_INERT: 2, FIRST_ANSWER: 0, REFUSED: 2}


def generated():
    rng = Random(85921)
    lines, refuted = [], 0
    for i in range(24):
        fn, data = f"open{i}", f"data{i}"
        good = f"value{rng.randrange(500)}"
        lines += [f"(= ({fn} $k) (match &self ({data} $k wanted $v $v) (seen $v)))",
                  f"(= ({fn} $k) later)", f"({data} anchor wanted warm warm)",
                  f"!(collapse (tcalc:space-eval &self (quote ({fn} anchor))))"]
        atoms = [f"({data} $same $same ignored ignored)",
                 f"({data} $key wanted bad different)",
                 f"({data} $key wanted $value {good})"]
        noise = atoms[:2]
        rng.shuffle(noise)
        if i % 2:
            lines += [f"!(add-atom &self {item})" for item in noise]
            refuted += 2
        lines += [f"!(add-atom &self {atoms[2]})",
                  f"!(add-atom &self ({data} test wanted late late))",
                  f"!(collapse (once ({fn} test)))"]
    return "generated-correlations", "\n".join(lines) + "\n", None, {
        GROUNDED: 24, REFUTED: refuted, FIRST_ANSWER: 24, REFUSED: 0,
    }


def observe(binary, guest, backend, mode, low, overrides=None):
    env = dict(clean_environment(), LC_ALL="C", CETTA_TCALC_EVAL="0",
               CETTA_HE_FIRST_DEMAND_PROBE="1", CETTA_HE_FIRST_DEMAND_PREPARED="1",
               CETTA_TCALC_FIRST_DEMAND="0" if mode == "owner" else "resident",
               CETTA_TCALC_FIRST_FACTS=mode)
    for key in ("CETTA_GC", "CETTA_GC_BUDGET_MB", "CETTA_HE_SHARED_EXECUTION",
                "CETTA_HE_CANONICAL_EXECUTION", "CETTA_PLACEMENT_KEY",
                "CETTA_TCALC_RESIDENT_FACTS", "CETTA_TCALC_LOAN_BINDINGS"):
        env.pop(key, None)
    if low:
        env.update(CETTA_GC="1", CETTA_GC_BUDGET_MB="1")
    if overrides:
        env.update(overrides)
    result = run([binary, "--lang", "he", "--profile", "extended", "--pretty-vars",
                  "--space-engine", backend, guest], env=env, capture_output=True,
                 text=True, timeout=30)
    events, errors = {}, []
    for line in result.stderr.splitlines():
        if line.startswith("resident-fact "):
            _, kind, amount = line.split()
            events[int(kind)] = events.get(int(kind), 0) + int(amount)
        else:
            errors.append(line)
    require(result.returncode == 0 and not errors, (guest.name, backend, mode,
                                                   result.returncode, errors, result.stdout))
    return result.stdout, events


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--scratch", type=Path, required=True)
    parser.add_argument("--observer", action="store_true")
    args = parser.parse_args()
    comparisons = 0
    with TemporaryDirectory(prefix="open-first-scan-", dir=args.scratch) as root:
        for name, body, suffix, want in (*named(), generated()):
            guest = Path(root) / f"{name}.metta"
            guest.write_text(IMPORT + PADDING + body)
            for backend, low in product(BACKENDS, (False, True)):
                expected, _ = observe(args.binary.absolute(), guest, backend, "owner", low)
                require(suffix is None or expected.endswith(suffix), ("HE control", name, expected))
                if name == "matched-but-callable":
                    require(expected.count("marked\n") == 2, ("missing source effect", expected))
                before, events = observe(args.binary.absolute(), guest, backend, "scan", low)
                require(before == expected, ("previous scan", name, backend, low, before, expected))
                if args.observer:
                    require(events.get(OPEN, 0) > 0 and not events.get(GROUNDED),
                            ("expected to exercise the previous scan", name, events))
                for mode in ("scan-open", "hybrid-open"):
                    actual, events = observe(args.binary.absolute(), guest, backend, mode, low)
                    require(actual == expected, (name, backend, low, mode, actual, expected))
                    if args.observer:
                        exact = want
                        if name == "matched-but-callable" and mode == "hybrid-open":
                            exact = want | {NOT_INERT: 1, REFUSED: 1, OPEN: 1, BYPASS: 1}
                        require(all(events.get(k, 0) == v for k, v in exact.items()),
                                ("wrong open frontier", name, backend, low, mode, events, exact))
                    comparisons += 1
    print(f"{comparisons} open first-demand comparisons passed.")


if __name__ == "__main__":
    main()
