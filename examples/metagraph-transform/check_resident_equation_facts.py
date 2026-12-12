#!/usr/bin/env python3
"""Verify exact stored-equation answers and which resident facts were read."""

import argparse
import os
from pathlib import Path
import random
import re
import subprocess
from tempfile import TemporaryDirectory

from check_nested_bag_equation_application import clean_environment


SOURCE = """!(import! &self tcalc)
(input kk (Node (Tree 3) (Tree 3)))
(input kk (Node (Tree 3) (Tree 3)))
(input kk (Node (Tree 4) (Tree 5)))
(input kk (Node (Tree 8) (Tree 8)))
(input other (Node (Tree 7) (Tree 7)))
(= (inspect $key) (match &self (input $key (Node $val $val)) (Ans $val)))
!(collapse (tcalc:space-eval &self (quote (inspect kk))))
!(collapse (tcalc:space-eval &self (quote (inspect absent))))
!(let $_ (add-atom &self (input kk (Node (Tree 9) (Tree 9)))) (collapse (tcalc:space-eval &self (quote (inspect kk)))))
!(let $_ (add-atom &self (input other (Node $unknown nope))) (collapse (tcalc:space-eval &self (quote (inspect kk)))))
!(tcalc:space-cache-stats &self inspect)
"""
ANSWER_1 = "((Ans (Tree 3)) (Ans (Tree 3)) (Ans (Tree 8)))"
ANSWER_2 = "((Ans (Tree 3)) (Ans (Tree 3)) (Ans (Tree 8)) (Ans (Tree 9)))"
EVENT = re.compile(rb"resident-fact (\d+) (\d+)")

NUMBERS = """!(import! &self tcalc)
(entry (Key 1.0) float)
(entry (Key 1) int)
(entry (Key 3) other)
(= (seek $x) (match &self (entry $x $y) (result $y)))
!(collapse (tcalc:space-eval &self (quote (seek (Key 1)))))
!(collapse (tcalc:space-eval &self (quote (seek (Key 1.0)))))
"""

NUMBERS_ORACLE = NUMBERS.replace("(tcalc:space-eval &self (quote (seek (Key 1))))", "(seek (Key 1))").replace(
    "(tcalc:space-eval &self (quote (seek (Key 1.0))))", "(seek (Key 1.0))")

VALUES = """!(import! &self tcalc)
(values selected -0.0)
(values selected True)
(values selected "sample")
(values selected 3.125)
(values ignored other)
(= (choose $key) (match &self (values $key $v) (kept $v)))
!(collapse (tcalc:space-eval &self (quote (choose selected))))
"""

DENSE = """!(import! &self tcalc)
(input first x)
(input first x)
(input second y)
(= (all) (match &self (input $label $v) (kept $v)))
!(collapse (tcalc:space-eval &self (quote (all))))
!(collapse (tcalc:space-eval &self (quote (all))))
"""


def build_environment(mode, gc="0"):
    env = dict(clean_environment(), LC_ALL="C", CETTA_TCALC_EVAL="always",
               CETTA_TCALC_RESIDENT_FACTS=mode, CETTA_GC=gc,
               CETTA_GC_BUDGET_MB="1", CETTA_PLACEMENT_KEY="1")
    env.pop("CETTA_TCALC_RESIDENT_REUSE_CONTROL", None)
    return env


def command(binary, lane, guest):
    return [binary, "--lang", lane, "--profile", "extended", "--quiet", guest]


def run(binary, lane, guest, mode, gc, auto=True, check_reuse=False):
    env = build_environment(mode, gc)
    if not auto:
        env["CETTA_TCALC_EVAL"] = "0"
    if check_reuse:
        env["CETTA_TCALC_RESIDENT_REUSE_CONTROL"] = "1"
    result = subprocess.run(command(binary, lane, guest),
                            capture_output=True, env=env,
                            timeout=45, check=True)
    events = []
    for line in result.stderr.splitlines():
        event = EVENT.fullmatch(line)
        if not event:
            raise RuntimeError(("unrecognized trace report", line))
        events.append(tuple(int(n) for n in event.groups()))
    return result.stdout, events


def expected_answers(lane):
    if lane == "he":
        return [f"[{answer}]" for answer in (ANSWER_1, ANSWER_2, ANSWER_2)]
    return ["true", ANSWER_1, "()", ANSWER_2, ANSWER_2]


def randomized_case(seed):
    rng = random.Random(seed)
    values = ("low", "high", "8", "(Node 3)", "(Node (Node 8))")
    roots = [("k0", "low", "low"), ("k1", "high", "high")]
    for _ in range(32):
        key = rng.choice(("k0", "k1", "k2"))
        left = rng.choice(values)
        roots.append((key, left, rng.choice(values) if rng.getrandbits(1) else left))
    roots += roots[-4:]  # reuses values, not the physical occurrence
    rng.shuffle(roots)
    edits = ("k0", "(Node 19)", "(Node 19)")
    spelling = "(facts " + " ".join(edits) + ")"
    text = ["!(import! &self tcalc)"]
    text += ["(facts " + " ".join(parts) + ")" for parts in roots]
    text += ["(facts k0 wrong-arity)",
             "(= (runs (k $key)) (match &self (facts $key $v $v) (Out $v)))",
             "(= (runs each) (match &self (facts $key $v $v) (Out $v)))"]
    narrow = "(collapse (tcalc:space-eval &self (quote (runs (k k0)))))"
    dense = "(collapse (tcalc:space-eval &self (quote (runs each))))"
    text += ["!" + narrow, "!" + dense, "!" + narrow,
             f"!(let $_ (add-atom &self {spelling}) {narrow})",
             f"!(let $_ (remove-atom &self {spelling}) {narrow})"]

    def outcomes(facts, selected):
        return [left for key, left, right in facts
                if (not selected or key == "k0") and left == right]

    query = outcomes(roots, True)
    return "\n".join(text) + "\n", [query, outcomes(roots, False), query,
                                  outcomes(roots + [edits], True), query]


def answer_word(lane, values):
    if lane == "petta":
        # This compiled observer emits the first-seen answer classes with
        # counts. The HE observer replays the full ungrouped witness word.
        counts = {}
        for value in values:
            counts[value] = counts.get(value, 0) + 1
        values = [value for value in counts for _ in range(counts[value])]
    word = "(" + " ".join(f"(Out {value})" for value in values) + ")"
    return f"[{word}]" if lane == "he" else word


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("reference", type=Path)
    p.add_argument("observed_candidate", type=Path)
    p.add_argument("--unguarded", type=Path,
                   help="the earlier binary should miss one HE answer per query")
    p.add_argument("--adaptive", action="store_true",
                   help="also check a probe with first dense-use materialization")
    p.add_argument("--random-trials", type=int, default=8)
    p.add_argument("--scratch", type=Path, required=True)
    args = p.parse_args()
    if args.random_trials < 0:
        p.error("the number of random trials must not be negative")
    reference = args.reference.resolve(strict=True)
    observed = args.observed_candidate.resolve(strict=True)
    checks = 0
    modes = ("0", "1", "eager", "adaptive") if args.adaptive else ("0", "1", "eager")
    with TemporaryDirectory(prefix="resident-control-", dir=args.scratch) as root:
        source = Path(root) / "control.metta"
        source.write_text(SOURCE, encoding="utf-8")
        for lane in ("he", "petta"):
            for gc in ("0", "1"):
                expected, previous = run(reference, lane, source, "0", gc)
                lines = expected.decode().splitlines()
                if previous or lines[:-1] != expected_answers(lane):
                    raise RuntimeError(("independent answer word", lane, gc, lines))
                for mode in modes:
                    answer, events = run(observed, lane, source, mode, gc)
                    if answer != expected:
                        raise RuntimeError(("exact word and edit observations", lane, gc, mode))
                    if mode == "0":
                        if events:
                            raise RuntimeError(("disabled route", events))
                    else:
                        captured = [n for tag, n in events if tag == 0]
                        declined = [n for tag, n in events if tag == 1]
                        matched = sum(n for tag, n in events if tag == 2)
                        eager = [n for tag, n in events if tag == 3]
                        if captured != [5, 6] or not declined or any(n != 6 for n in declined):
                            raise RuntimeError(("capture/fallback", lane, gc, mode, events))
                        if (mode in ("1", "adaptive") and (matched != 9 or eager)) or \
                                (mode == "eager" and (matched or eager != [5, 6])):
                            raise RuntimeError(("wrong fact path", lane, gc, mode, events))
                    checks += 1
        oracle = Path(root) / "numbers-oracle.metta"
        oracle.write_text(NUMBERS_ORACLE, encoding="utf-8")
        source.write_text(NUMBERS, encoding="utf-8")
        for lane in ("he", "petta"):
            for gc in ("0", "1"):
                expected, previous = run(reference, lane, oracle, "0", gc, auto=False)
                lines = expected.decode().splitlines()
                if lane == "he":
                    independent = ["[((result float) (result int))]", "[((result int) (result float))]"]
                else:
                    independent = ["true", "((result int))", "((result float))"]
                if previous or lines != independent:
                    raise RuntimeError(("independent numeric comparison and order", lane, gc, lines))
                for mode in modes:
                    answer, events = run(observed, lane, source, mode, gc)
                    if answer != expected:
                        raise RuntimeError(("mixed numeric key loses answers/order", lane, gc, mode, answer))
                    if lane == "he" and any(tag == 2 for tag, _ in events):
                        raise RuntimeError(("ambiguous index used its candidate word", events))
                    if lane == "petta" and mode in ("1", "adaptive") and sum(n for tag, n in events if tag == 2) != 2:
                        raise RuntimeError(("exact numeric PeTTa index lost", events))
                    checks += 1
                if args.unguarded and lane == "he":
                    old, _ = run(args.unguarded.resolve(strict=True), lane, source, "0", gc)
                    if old.decode().splitlines() != ["[((result int))]", "[((result float))]"]:
                        raise RuntimeError(("the counterexample did not reproduce", old))
        source.write_text(VALUES, encoding="utf-8")
        for lane in ("he", "petta"):
            word = '((kept -0.0) (kept True) (kept "sample") (kept 3.125))'
            independent = (f"[{word}]\n" if lane == "he" else
                           "true\n" + word.replace("True", "true") + "\n").encode()
            for gc in ("0", "1"):
                expected, previous = run(reference, lane, source, "0", gc)
                if expected != independent or previous:
                    raise RuntimeError(("primitive answer representations", lane, expected))
                for mode in modes:
                    answer, events = run(observed, lane, source, mode, gc)
                    correct = {"0": [], "1": [(0, 5)] + [(2, 1)] * 4,
                               "adaptive": [(0, 5)] + [(2, 1)] * 4,
                               "eager": [(0, 5), (3, 5)]}
                    if answer != expected or events != correct[mode]:
                        raise RuntimeError(("primitive field admission", lane, mode, answer, events))
                    checks += 1
        _, events = run(observed, "he", source, "0", "0", check_reuse=True)
        if len(events) != 1 or events[0][0] != 5 or events[0][1] == 0:
            raise RuntimeError(("physical slot was not recycled and refused", events))
        if args.adaptive:
            source.write_text(DENSE, encoding="utf-8")
            for lane in ("he", "petta"):
                word = "((kept x) (kept x) (kept y))"
                independent = (f"[{word}]\n" * 2 if lane == "he" else
                               "true\n" + (word + "\n") * 2).encode()
                for gc in ("0", "1"):
                    expected, previous = run(reference, lane, source, "0", gc)
                    answer, events = run(observed, lane, source, "adaptive", gc)
                    if expected != independent or answer != expected or previous or events != [(0, 3), (3, 3)]:
                        raise RuntimeError(("dense word not transferred exactly once", lane, gc, answer, events))
                    checks += 1
        for seed in range(args.random_trials):
            specimen, word = randomized_case(seed)
            source.write_text(specimen, encoding="utf-8")
            for lane in ("he", "petta"):
                expected, previous = run(reference, lane, source, "0", str(seed % 2))
                independent = [answer_word(lane, values) for values in word]
                if lane == "petta":
                    independent.insert(0, "true")
                if expected.decode().splitlines() != independent or previous:
                    raise RuntimeError(("independent generated occurrence word", lane, seed, expected))
                for mode in modes:
                    answer, events = run(observed, lane, source, mode, str(seed % 2))
                    if answer != expected or (mode != "0") != any(tag == 0 for tag, _ in events):
                        raise RuntimeError(("generated selective/dense/edited word", lane, seed, mode, answer, events))
                    checks += 1
    print(f"{checks} exact stored-equation observations, with native route evidence.")
    print("A reclaimed native slot with a different value refuses the old generation.")


if __name__ == "__main__":
    main()
