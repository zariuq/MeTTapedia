#!/usr/bin/env python3
"""Use another observer's compiled plan; never compile on a resident miss."""

import argparse
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from check_equation_emission_vectors import require
from check_nested_bag_equation_application import BACKENDS, clean_environment


ANSWER, REFUSED, MISS, HIT, BUILD = 23, 24, 27, 28, 29
DECISIONS = {ANSWER, REFUSED, MISS, HIT, BUILD}
IMPORT = "!(import! &self tcalc)\n"


def observe(binary, guest, backend, environment, mode):
    p = run([binary, "--lang", "he", "--profile", "extended", "--space-engine", backend, guest],
            env=dict(environment, CETTA_TCALC_FIRST_DEMAND=mode),
            capture_output=True, text=True, timeout=30)
    trace, diagnostic = [], []
    for line in p.stderr.splitlines():
        if line.startswith("resident-fact "):
            _, kind, count = line.split()
            if int(kind) in DECISIONS:
                trace += [int(kind)] * int(count)
        else:
            diagnostic.append(line)
    require(p.returncode == 0 and not diagnostic, (guest.name, backend, mode, p.returncode,
                                                   diagnostic, p.stdout))
    return p.stdout, trace


def eviction():
    def full(i):
        return f"!(collapse (tcalc:space-eval &self (quote (entry-{i}))))"

    def first(i):
        return f"!(collapse (once (entry-{i})))"

    forms = [IMPORT.strip()]
    for i in range(66):
        forms.extend((f"(= (entry-{i}) early-{i})", f"(= (entry-{i}) late-{i})"))
    forms.extend(full(i) for i in range(64))
    # A new first query may not evict in the full bank. An explicit build
    # then really does evict the earlier plans.
    forms += [first(64), first(0), full(65), first(0), first(65)]
    expected = ["[()]"] + [f"[(early-{i} late-{i})]" for i in range(64)]
    expected += ["[(early-64)]", "[(early-0)]", "[(early-65 late-65)]",
                 "[(early-0)]", "[(early-65)]"]
    return ("\n".join(forms) + "\n", "\n".join(expected) + "\n",
            [BUILD] * 64 + [MISS, HIT, ANSWER, BUILD, MISS, HIT, ANSWER])


CASES = {
    "without-plan": (
        "(= (prospect) early)\n(= (prospect) later)\n"
        "!(collapse (once (prospect)))\n"
        "!(collapse (once (prospect)))\n",
        "[(early)]\n[(early)]\n",
        [MISS, MISS],
    ),
    "live-facts": (IMPORT + """
(= (resident-root $x) (match &self (resident-fact $x $v) $v))
(= (resident-root $x) (late $x))
(resident-fact anchor old)
!(collapse (once (resident-root anchor)))
!(collapse (tcalc:space-eval &self (quote (resident-root anchor))))
!(collapse (once (resident-root anchor)))
!(add-atom &self (= (irrelevant-rule $x) $x))
!(collapse (once (resident-root anchor)))
!(remove-atom &self (resident-fact anchor old))
!(add-atom &self (resident-fact anchor new))
!(collapse (once (resident-root anchor)))
""", "[()]\n[(old)]\n[(old (late anchor))]\n[(old)]\n[()]\n[(old)]\n[()]\n[()]\n[(new)]\n",
        [MISS, BUILD, HIT, ANSWER, HIT, ANSWER, HIT, ANSWER]),
    "rule-edit": (IMPORT + """
(= (inner-late) 12)
(= (inner-late) 13)
(= (derived-root) (inner-late))
(= (derived-root) 90)
!(collapse (tcalc:space-eval &self (quote (derived-root))))
!(collapse (once (derived-root)))
!(remove-atom &self (= (inner-late) 12))
!(collapse (once (derived-root)))
!(collapse (once (derived-root)))
!(collapse (tcalc:space-eval &self (quote (derived-root))))
!(collapse (once (derived-root)))
""", "[()]\n[(12 13 90)]\n[(12)]\n[()]\n[(90)]\n[(90)]\n[(90 13)]\n[(90)]\n",
        [BUILD, HIT, ANSWER, MISS, MISS, BUILD, HIT, ANSWER]),
    "alias-and-demand": (IMPORT + """
(= (typed-late $x) (+ $x 7))
(= (typed-late $x) (+ $x 8))
!(collapse (tcalc:space-eval &self (quote (typed-late 5))))
!(collapse (once (typed-late 5)))
!(add-atom &self (: typed-late (-> Number Number)))
!(collapse (once (typed-late 5)))
(= (alias-warm A) first-alias)
(= (alias-warm A) second-alias)
!(collapse (tcalc:space-eval &self (quote (alias-warm A))))
!(collapse (once (alias-warm A)))
!(add-atom &self (=e A B))
!(collapse (once (alias-warm B)))
""", "[()]\n[(12 13)]\n[(12)]\n[()]\n[(12)]\n"
        "[(first-alias second-alias)]\n[(first-alias)]\n[()]\n[(first-alias)]\n",
        [BUILD, HIT, ANSWER, MISS, BUILD, HIT, ANSWER, MISS]),
    "space-and-presence": (IMPORT + """
!(bind! &far (new-space))
!(add-atom &far (= (same-id) alien))
(= (same-id) nearby)
(= (same-id) later)
!(collapse (tcalc:space-eval &far (quote (same-id))))
!(collapse (once (same-id)))
!(collapse (tcalc:space-eval &self (quote (same-id))))
!(collapse (once (same-id)))
(node a b)
(node b c)
(= (next-node $x) (match &self (node $x $y) $y))
(= (next-node $x) (match &self (node $x $y) (next-node $y)))
!(collapse (unique (next-node a)))
!(collapse (once (next-node a)))
""", "[()]\n[()]\n[()]\n[(alien)]\n[(nearby)]\n[(nearby later)]\n[(nearby)]\n"
        "[(c b)]\n[(b)]\n",
        [BUILD, MISS, BUILD, HIT, ANSWER, BUILD, MISS]),
    "strict-operand": (IMPORT + """
(= (strict-operand) first-value)
(= (strict-operand) (strict-suffix 4))
(= (strict-suffix 0) second-value)
(= (strict-suffix $n) (if (> $n 0) (strict-suffix (- $n 1)) (superpose ())))
(= (strict-root) (let $value (strict-operand) (delivered $value)))
(= (strict-root) too-late)
!(collapse (tcalc:space-eval &self (quote (strict-root))))
!(collapse (once (strict-root)))
""", "[()]\n[((delivered first-value) (delivered second-value) too-late)]\n"
        "[((delivered first-value))]\n", [BUILD, HIT, REFUSED]),
    "full-cache": eviction(),
}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("binary", type=Path)
    p.add_argument("--scratch", type=Path, required=True)
    p.add_argument("--observer", action="store_true", help="require compiled-route traces")
    a = p.parse_args()
    binary = a.binary.absolute()
    env = dict(clean_environment(), CETTA_HE_FIRST_DEMAND_PROBE="1",
               CETTA_HE_FIRST_DEMAND_PREPARED="1", CETTA_TCALC_EVAL="0")
    for key in ("CETTA_GC", "CETTA_GC_BUDGET_MB", "CETTA_HE_SHARED_EXECUTION",
                "CETTA_HE_CANONICAL_EXECUTION", "CETTA_PLACEMENT_KEY"):
        env.pop(key, None)
    count = 0
    with TemporaryDirectory(prefix="live-first-", dir=a.scratch) as root:
        for name, (source, want, reached) in CASES.items():
            fixture = Path(root) / f"{name}.metta"
            fixture.write_text(source, encoding="utf-8")
            for backend, gc, planning in product(BACKENDS, ("default", "low"), ("default", "off")):
                selected = dict(env)
                if gc == "low":
                    selected.update(CETTA_GC="1", CETTA_GC_BUDGET_MB="1")
                if planning == "off":
                    selected["CETTA_HE_MATCH_DECISION"] = "off"
                for mode in ("0", "resident"):
                    result, trace = observe(binary, fixture, backend, selected, mode)
                    reference = [event for event in reached if event == BUILD] if mode == "0" else reached
                    require(result == want, (name, backend, gc, planning, mode, result, want))
                    require(trace == (reference if a.observer else []),
                            ("program acquisition trace", name, backend, gc, planning, mode, trace, reference))
                    count += 1
    print(f"{count} resident plan, fresh data, and refusal observations passed.")


if __name__ == "__main__":
    main()
