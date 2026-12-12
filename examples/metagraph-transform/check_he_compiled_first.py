#!/usr/bin/env python3
"""Verify the paid compiled prefix, including explicit refusals."""

import argparse
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

from check_equation_emission_vectors import require
from check_nested_bag_equation_application import BACKENDS, clean_environment


HERE = Path(__file__).resolve().parent
PREFIX = "CETTA_TCALC_FIRST_DEMAND"
ATTEMPT, CLAUSE, ANSWER, REFUSED, OP, CALL = range(21, 27)
NAMED = {
    "prefix": (
        "(ran reached-effect)\n[((earliest a))]\n[(early-after-resume)]\n"
        "[((paired (earliest a) (earliest a)))]\n[(recovered)]\n[(right)]\n"
        "[(right right left none-reached)]\n[((joined one ready-a) (joined two ready-b) join-fallback)]\n"
        "[((joined one ready-a))]\n[(effect-winner)]\n[(recovered-after-error)]\n[((some-shape b))]\n"
        "[(integer-proposal)]\n[(early)]\n",
        {ATTEMPT: 9, CLAUSE: 15, ANSWER: 7, REFUSED: 2, CALL: 13},
    ),
    "edits": (
        "[(schematic-first literal-second literal-third)]\n[(schematic-first)]\n"
        "[(shared-first literal-second two)]\n[(shared-first)]\n[(reached-b)]\n[()]\n"
        "[(old)]\n[()]\n[()]\n[(new)]\n[(old-equation)]\n[()]\n[(remaining-equation)]\n[(12)]\n"
        "[(12)]\n[()]\n[(12)]\n"
        "[(41)]\n[()]\n[()]\n[(42)]\n[(alternate)]\n",
        {ATTEMPT: 10, CLAUSE: 11, ANSWER: 9, REFUSED: 0, CALL: 11},
    ),
    "strict": (
        "[((delivered first-value))]\n[((delivered first-finite))]\n",
        {ATTEMPT: 2, CLAUSE: 3, ANSWER: 1, REFUSED: 1, CALL: 3},
    ),
}


def observe(binary, guest, backend, profile, env, *options):
    p = run([binary, "--lang", "he", "--profile", profile, "--space-engine", backend,
             *options, guest], env=env, capture_output=True, text=True, timeout=30)
    stats, diagnostics = Counter(), []
    for line in p.stderr.splitlines():
        if line.startswith("resident-fact "):
            _, kind, count = line.split()
            if ATTEMPT <= int(kind) <= CALL:
                stats[int(kind)] += int(count)
        else:
            diagnostics.append(line)
    require(p.returncode == 0 and not diagnostics, (guest.name, backend, options, p.returncode,
                                                      diagnostics, p.stdout))
    return p.stdout, stats


def generated(n):
    code, expected = [], []
    rng = Random(4891)
    for i in range(n):
        later = f"later-{i}"
        if i % 2:
            values = [(rng.randrange(6), rng.randrange(9)) for _ in range(10)]
            items = " ".join(f"(item k{k} v{v})" for k, v in values)
            code += [
                f"(= (subject-{i}) (superpose ({items})))",
                f"(= (choose-{i}) (let (item k{i % 6} $v) (subject-{i}) (chosen $v)))",
            ]
            result = next((f"(chosen v{v})" for k, v in values if k == i % 6), later)
        else:
            lhs = [(rng.randrange(7), rng.randrange(4)) for _ in range(11)]
            rhs = [(rng.randrange(7), rng.randrange(4)) for _ in range(4)]
            code += [f"(lhs-{i} k{k} l{v})" for k, v in lhs]
            code += [f"(rhs-{i} k{k} r{v})" for k, v in rhs]
            code += [f"(= (choose-{i}) (match &self (, (lhs-{i} $k $l) (rhs-{i} $k $r))"
                     " (joined $l $r)))"]
            result = next((f"(joined l{l} r{r})" for k, l in lhs for kk, r in rhs if k == kk),
                          later)
        code.extend((f"(= (choose-{i}) {later})", f"!(collapse (once (choose-{i})))"))
        expected.append(f"[({result})]\n")
    return "\n".join(code) + "\n", "".join(expected)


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
    count = n = 0
    with TemporaryDirectory(prefix="first-ordered-", dir=a.scratch) as root:
        sample = Path(root) / "generated.metta"
        source, expected = generated(24)
        sample.write_text(source, encoding="utf-8")
        for backend, planner, gc in product(BACKENDS, ("default", "linear", "off"),
                                            ("default", "low")):
            config = dict(env)
            if planner != "default":
                config["CETTA_HE_MATCH_DECISION"] = planner
            if gc == "low":
                config.update(CETTA_GC="1", CETTA_GC_BUDGET_MB="1")
            for name, (want, witness) in NAMED.items():
                guest = HERE / f"once-he-compiled-{name}.metta"
                for mode in ("0", "1"):
                    got, stats = observe(binary, guest, backend, "extended", dict(config, **{PREFIX: mode}))
                    require(got == want, (name, backend, planner, gc, mode, got))
                    if a.observer and mode == "1":
                        require(all(stats[tag] == c for tag, c in witness.items()),
                                ("wrong paid prefix", name, backend, planner, gc, stats))
                    else:
                        require(not stats, ("disabled mode ran compiled prefix", name, stats))
                    count += 1
                got, stats = observe(binary, guest, backend, "extended", dict(config, **{PREFIX: "1"}),
                                     "--fuel", "10000")
                require(got == want and not stats, ("metered route changed", name, got, stats))
                count += 1
            for mode in ("0", "1"):
                got, stats = observe(binary, sample, backend, "extended", dict(config, **{PREFIX: mode}))
                require(got == expected, ("oracle order", backend, planner, gc, mode, got, expected))
                require(stats[ANSWER] == (24 if a.observer and mode == "1" else 0),
                        ("wanted 24 reached root answers", backend, planner, gc, mode, stats))
                n += 24
    excluded = 0
    for backend, profile in product(BACKENDS, ("he", "he-compat")):
        guest = HERE / "once-he-compiled-edits.metta"
        before, off = observe(binary, guest, backend, profile, dict(env, **{PREFIX: "0"}))
        after, on = observe(binary, guest, backend, profile, dict(env, **{PREFIX: "1"}))
        require(before == after and not off and not on,
                ("profile entered the compiled producer", profile, backend, off, on))
        excluded += 1
    print(f"{count} named runs, {n} generated ordered answers and {excluded} profile exclusions passed.")


if __name__ == "__main__":
    main()
