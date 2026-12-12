#!/usr/bin/env python3
"""Verify that the compiled consumer, not merely its fallback, returns first."""

import argparse
from itertools import product
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

from bench_he_first_reached_facts import specimen
from check_equation_emission_vectors import require
from check_nested_bag_equation_application import BACKENDS, clean_environment


OPEN, OFFER, REFUSED, DECODE, MATCHED = 33, 34, 35, 36, 40
BUILD, FIRST_ANSWER, CURRENT = 29, 23, 41
IMPORT = "!(import! &self tcalc)\n"
PADDING = "".join(f"(padding other-{i} filler-{i})\n" for i in range(80))


def named():
    yield (
        "order-and-occurrences",
        IMPORT + PADDING + """
(= (ord $k) (match &self (pick $k $x) $x))
(= (ord $k) end)
(= (scan-rank $k) (match &self (pick $k $x) (let target $x accepted)))
(= (scan-rank $k) nobody)
(pick key before)
(pick key before)
(pick key target)
(pick key later)
(pick swap early)
(pick swap middle)
(pick swap last)
!(collapse (tcalc:space-eval &self (quote (scan-rank key))))
!(collapse (tcalc:space-eval &self (quote (ord swap))))
!(collapse (once (scan-rank key)))
!(collapse (once (ord swap)))
!(remove-atom &self (pick swap early))
!(collapse (once (ord swap)))
!(collapse (once (ord missing)))
""",
        "[()]\n[(accepted nobody)]\n[(early middle last end)]\n[(accepted)]\n[(early)]\n"
        "[()]\n[(last)]\n[(end)]\n",
        {OPEN: 4, REFUSED: 0, MATCHED: 5, FIRST_ANSWER: 4, BUILD: 2},
    )
    yield (
        "correlated-columns",
        IMPORT + PADDING + """
(= (same $key) (match &self (couple $key $v $v) (common $v)))
(= (same $key) fallback)
(couple a a b)
(couple a c d)
(couple a z z)
(couple a w w)
!(collapse (tcalc:space-eval &self (quote (same a))))
!(collapse (once (same a)))
""", "[()]\n[((common z) (common w) fallback)]\n[((common z))]\n",
        {OPEN: 1, REFUSED: 0, MATCHED: 1, FIRST_ANSWER: 1, BUILD: 1},
    )
    yield (
        "nested-frontiers",
        IMPORT + PADDING + """
(= (join-scan $seed)
   (match &self (, (left-key $seed $key) (right-key $key $v)) (paired $key $v)))
(= (join-scan $seed) end)
(left-key seed missing)
(left-key seed b)
(left-key seed c)
(right-key b yes)
(right-key c suffix)
!(collapse (tcalc:space-eval &self (quote (join-scan seed))))
!(collapse (once (join-scan seed)))
""", "[()]\n[((paired b yes) (paired c suffix) end)]\n[((paired b yes))]\n",
        {OPEN: 3, REFUSED: 0, MATCHED: 3, FIRST_ANSWER: 1, BUILD: 1},
    )
    yield (
        "ground-structured-key",
        IMPORT + PADDING + """
(= (graph-scan $anchor)
   (match &self (indexed-node (port ($anchor)) $content) (view $content)))
(= (graph-scan $anchor) absent)
(indexed-node (port (different)) (small other))
(indexed-node (port (target)) (payload (leaf a) (leaf a)))
(indexed-node (port (target)) (payload (leaf b)))
!(collapse (tcalc:space-eval &self (quote (graph-scan target))))
!(collapse (once (graph-scan target)))
""", "[()]\n[((view (payload (leaf a) (leaf a))) (view (payload (leaf b))) absent)]\n"
        "[((view (payload (leaf a) (leaf a))))]\n",
        {OPEN: 1, REFUSED: 0, MATCHED: 1, FIRST_ANSWER: 1, BUILD: 1},
    )
    yield (
        "open-comes-first",
        IMPORT + PADDING + """
(= (open-here $k) (match &self (datum $k $v) $v))
(= (open-here $k) later)
(datum anchor initial)
!(collapse (tcalc:space-eval &self (quote (open-here anchor))))
!(add-atom &self (datum $relational-key schematic))
!(add-atom &self (datum new exact))
!(collapse (once (open-here new)))
""", "[()]\n[(initial later)]\n[()]\n[()]\n[(schematic)]\n",
        {OPEN: 1, REFUSED: 1, MATCHED: 0, FIRST_ANSWER: 0, BUILD: 1},
    )
    yield (
        "numeric-owner",
        IMPORT + PADDING + """
(= (number-here $k) (match &self (number-source $k $v) $v))
(= (number-here $k) late)
(number-source 8 warm)
!(collapse (tcalc:space-eval &self (quote (number-here 8))))
!(add-atom &self (number-source 1.0 float-value))
!(add-atom &self (number-source 1 exact-value))
!(collapse (once (number-here 1)))
""", None,
        {OPEN: 1, REFUSED: 1, MATCHED: 0, FIRST_ANSWER: 0, BUILD: 1},
    )
    yield (
        "strict-inline",
        IMPORT + PADDING + """
(= (inline-effect) (let $side (println! (ran inline-strict)) effect-value))
(= (strict-inline)
   (let $result (match &self (read-inline needle $value) $value)
        (seen $result)))
(= (strict-inline) fallback-later)
(read-inline needle first-value)
(read-inline needle inert-suffix)
!(collapse (tcalc:space-eval &self (quote (strict-inline))))
!(remove-atom &self (read-inline needle inert-suffix))
!(add-atom &self (read-inline needle (inline-effect)))
!(collapse (once (strict-inline)))
""", "(ran inline-strict)\n[()]\n[((seen first-value) (seen inert-suffix) fallback-later)]\n"
        "[()]\n[()]\n[((seen first-value))]\n",
        {OPEN: 0, MATCHED: 0, FIRST_ANSWER: 0, BUILD: 1},
    )
    source, output = specimen(8192, 24, True)
    yield "only-the-final-lookup", source, output.decode(), {
        OPEN: 1, REFUSED: 0, MATCHED: 1, FIRST_ANSWER: 25, BUILD: 1,
    }


def generated():
    rng = Random(77423)
    lines = [IMPORT, PADDING]
    answer = ["[()]"]
    matched = 0
    for i in range(24):
        primitive = f"(run-c{i})"
        relation = f"candidate-{i}"
        lines += [f"(= {primitive} (match &self ({relation} fixed $x $x) (captured $x)))",
                  f"(= {primitive} end)"]
        rows = [(rng.randrange(6), rng.randrange(6)) for _ in range(12)]
        if i % 3 == 0:
            rows = [(a, b) for a, b in rows if a != b]
        lines += [f"({relation} fixed k{x} k{y})" for x, y in rows]
        good = [f"(captured k{x})" for x, y in rows if x == y]
        first = good[0] if good else "end"
        matched += bool(good)
        lines += [f"!(collapse (tcalc:space-eval &self (quote {primitive})))",
                  f"!(collapse (once {primitive}))"]
        answer += ["[(" + " ".join(good + ["end"]) + ")]", f"[({first})]"]
    return ("generated", "\n".join(lines) + "\n", "\n".join(answer) + "\n",
            {OPEN: 24, REFUSED: 0, MATCHED: matched, FIRST_ANSWER: 24, BUILD: 24})


def hybrid_case():
    return IMPORT + PADDING + """
(= (policy) (match &self (policy-data k $v) $v))
(= (policy) later)
(policy-data k before)
!(collapse (tcalc:space-eval &self (quote (policy))))
!(collapse (once (policy)))
!(remove-atom &self (policy-data k before))
!(add-atom &self (policy-data k after))
!(collapse (once (policy)))
!(collapse (tcalc:space-eval &self (quote (policy))))
!(collapse (once (policy)))
""", "[()]\n[(before later)]\n[(before)]\n[()]\n[()]\n[(after)]\n[(after later)]\n[(after)]\n"


def observe(binary, guest, backend, env, mode):
    p = run([binary, "--lang", "he", "--profile", "extended", "--space-engine", backend, guest],
            env=dict(env, CETTA_TCALC_FIRST_DEMAND="0" if mode == "owned" else "resident",
                     CETTA_TCALC_FIRST_FACTS=mode),
            capture_output=True, text=True, timeout=30)
    stats, diagnostics = {}, []
    for line in p.stderr.splitlines():
        if line.startswith("resident-fact "):
            _, kind, amount = line.split()
            stats[int(kind)] = stats.get(int(kind), 0) + int(amount)
        else:
            diagnostics.append(line)
    require(p.returncode == 0 and not diagnostics, (guest.name, backend, mode, p.returncode,
                                                   diagnostics, p.stdout))
    return p.stdout, stats


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("binary", type=Path)
    p.add_argument("--scratch", type=Path, required=True)
    p.add_argument("--observer", action="store_true")
    p.add_argument("--hybrid", action="store_true", help="also check a current/stale/current projection")
    args = p.parse_args()
    binary = args.binary.absolute()
    env = dict(clean_environment(), LC_ALL="C", CETTA_TCALC_EVAL="0",
               CETTA_HE_FIRST_DEMAND_PROBE="1", CETTA_HE_FIRST_DEMAND_PREPARED="1")
    for key in ("CETTA_GC", "CETTA_GC_BUDGET_MB", "CETTA_HE_SHARED_EXECUTION",
                "CETTA_HE_CANONICAL_EXECUTION", "CETTA_PLACEMENT_KEY",
                "CETTA_TCALC_RESIDENT_FACTS", "CETTA_TCALC_LOAN_BINDINGS"):
        env.pop(key, None)
    count = 0
    with TemporaryDirectory(prefix="native-first-scan-", dir=args.scratch) as root:
        for name, source, expected, ran in (*named(), generated()):
            guest = Path(root) / f"{name}.metta"
            guest.write_text(source)
            for backend, gc in product(BACKENDS, ("default", "low")):
                selected = dict(env)
                if gc == "low":
                    selected.update(CETTA_GC="1", CETTA_GC_BUDGET_MB="1")
                owned = observe(binary, guest, backend, selected, "owned")[0]
                if expected is not None:
                    require(owned == expected, ("source oracle", name, backend, gc, owned, expected))
                for mode in ("reached", "scan"):
                    outcome, stats = observe(binary, guest, backend, selected, mode)
                    require(outcome == owned, (name, backend, gc, mode, outcome, owned))
                    if args.observer and mode == "scan":
                        require(all(stats.get(key, 0) == value for key, value in ran.items()),
                                ("wrong native frontier", name, backend, gc, stats, ran))
                        if name == "only-the-final-lookup":
                            require(stats.get(OFFER, 0) <= 4 and stats.get(DECODE, 0) <= 4,
                                    ("a point probe read a broad relation", stats))
                    else:
                        require(not stats.get(OPEN), ("unexpected scan", name, backend, gc, mode, stats))
                    count += 1
        if args.hybrid:
            guest = Path(root) / "hybrid.metta"
            source, expected = hybrid_case()
            guest.write_text(source)
            for backend, gc in product(BACKENDS, ("default", "low")):
                selected = dict(env)
                if gc == "low":
                    selected.update(CETTA_GC="1", CETTA_GC_BUDGET_MB="1")
                outcome, stats = observe(binary, guest, backend, selected, "hybrid")
                want = {CURRENT: 2, OPEN: 1, MATCHED: 1, REFUSED: 0, FIRST_ANSWER: 3, BUILD: 1}
                require(outcome == expected, ("changed projection", backend, gc, outcome, expected))
                if args.observer:
                    require(all(stats.get(key, 0) == value for key, value in want.items()),
                            ("current/stale/current not reached", backend, gc, stats, want))
                count += 1
    print(f"{count} pinned scan comparisons passed, including 24 generated ordered queries per configuration.")


if __name__ == "__main__":
    main()
