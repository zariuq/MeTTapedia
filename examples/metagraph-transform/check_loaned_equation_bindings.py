#!/usr/bin/env python3
"""Verify borrowed locals, suspension, and detached root answers."""

import argparse
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory

from check_resident_equation_facts import EVENT, build_environment, command


SOURCE = """!(import! &self tcalc)
(input kk ((Pack a) pad pad))
(input kk ((Pack b) pad pad))
(input kk ((Pack a) pad pad))
(input other ((Pack c) pad pad))
(input num (-0.0 pad))
(input cert ((Pack a) (Pack a)))
(= (view $key) (match &self (input $key $blob) $blob))
(= (one $key) (match &self (input $key $blob) (car-atom $blob)))
(= (read-label) mark)
(= (suspend $key) (let $blob (match &self (input $key $q) $q) (let $lbl (read-label) (car-atom $blob))))
(= (mixed $key) (match &self (input $key $blob) (car-atom $blob)))
(= (mixed kk) (Pack a))
(= (identical-fields $key) (match &self (input $key ($value $value)) $value))
!(collapse (tcalc:space-eval &self (quote (view kk))))
!(collapse (tcalc:space-eval &self (quote (one kk))))
!(collapse (tcalc:space-eval &self (quote (suspend kk))))
!(collapse (tcalc:space-eval &self (quote (mixed kk))))
!(collapse (tcalc:space-eval &self (quote (one num))))
!(collapse (tcalc:space-eval &self (quote (identical-fields cert))))
!(let $answer (tcalc:space-eval &self (quote (view other)))
   (let $_ (remove-atom &self (input other ((Pack c) pad pad)))
     (car-atom $answer)))
"""

SUSPEND_AND_PROMOTE = """!(import! &self tcalc)
(input kk ((Pack a) pad pad))
(input kk ((Pack b) pad pad))
(input kk ((Pack a) pad pad))
(input other ((Pack c) pad pad))
(= (all-keys) (match &self (input $k $v) $k))
(= (suspend $key) (let $whole (match &self (input $key $q) $q) (let $k (all-keys) (car-atom $whole))))
!(collapse (tcalc:space-eval &self (quote (suspend kk))))
"""

HE = [
    "[(((Pack a) pad pad) ((Pack b) pad pad) ((Pack a) pad pad))]",
    "[((Pack a) (Pack b) (Pack a))]",
    "[((Pack a) (Pack b) (Pack a))]",
    "[((Pack a) (Pack b) (Pack a) (Pack a))]",
    "[(-0.0)]",
    "[((Pack a))]",
    "[(Pack c)]",
]
PETTA = [
    "true",
    "(((Pack a) pad pad) ((Pack a) pad pad) ((Pack b) pad pad))",
    "((Pack a) (Pack a) (Pack b))",
    "((Pack a) (Pack a) (Pack b))",
    "((Pack a) (Pack a) (Pack a) (Pack b))",
    "(-0.0)",
    "((Pack a))",
    "(Pack c)",
]


def loan_environment(mode, gc="0"):
    return dict(build_environment("adaptive", gc), CETTA_TCALC_LOAN_BINDINGS=mode)


def run(binary, lane, guest, mode, gc):
    result = subprocess.run(command(binary, lane, guest),
                            capture_output=True, env=loan_environment(mode, gc),
                            timeout=45, check=True)
    events = []
    for line in result.stderr.splitlines():
        event = EVENT.fullmatch(line)
        if not event:
            raise RuntimeError(("unrecognized trace report", line))
        events.append(tuple(int(n) for n in event.groups()))
    return result.stdout.decode().splitlines(), events


def generated(seed):
    rng = random.Random(seed)
    choices = ("(Pack a)", "(Pack b)", "(Pack (Inner c))", "(Pack (Inner d))")
    values = [rng.choice(choices) for _ in range(13)] + [choices[0]] * 2
    if seed % 2:
        values += ["-0.0", choices[1]]
    rng.shuffle(values)
    source = ["!(import! &self tcalc)", "(input other (noise padding))"] + [
        f"(input selected ({v} pad))" for v in values]
    source += [
        "(= (borrow $k) (match &self (input $k $blob) (car-atom $blob)))",
        "(= (mix $k) (match &self (input $k $blob) (car-atom $blob)))",
        "(= (mix selected) (Pack a))",
        "!(collapse (tcalc:space-eval &self (quote (borrow selected))))",
        "!(collapse (tcalc:space-eval &self (quote (mix selected))))",
    ]
    return "\n".join(source) + "\n", [values, [*values, choices[0]]]


def answer_word(lane, values):
    if lane == "petta":
        counts = {}
        for value in values:
            counts[value] = counts.get(value, 0) + 1
        values = [value for value in counts for _ in range(counts[value])]
    word = "(" + " ".join(values) + ")"
    return f"[{word}]" if lane == "he" else word


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("reference", type=Path)
    p.add_argument("observed_candidate", type=Path)
    p.add_argument("--scratch", type=Path, required=True)
    p.add_argument("--memo-modes", action="store_true",
                   help="also check the memo and memo-on-force modes")
    p.add_argument("--random-trials", type=int, default=8)
    args = p.parse_args()
    if args.random_trials < 0:
        p.error("the number of random trials must not be negative")
    before = args.reference.resolve(strict=True)
    observed = args.observed_candidate.resolve(strict=True)
    checks = 0
    modes = ("0", "1", "return", "memo", "hybrid") if args.memo_modes else ("0", "1", "return")
    with TemporaryDirectory(prefix="loaned-locals-", dir=args.scratch) as root:
        source = Path(root) / "control.metta"
        source.write_text(SOURCE, encoding="utf-8")
        for lane in ("he", "petta"):
            for gc in ("0", "1"):
                expected, previous = run(before, lane, source, "0", gc)
                if expected != (HE if lane == "he" else PETTA) or previous:
                    raise RuntimeError(("independent answer expectations", lane, gc, expected))
                for mode in modes:
                    answer, events = run(observed, lane, source, mode, gc)
                    if answer != expected:
                        raise RuntimeError(("changed answer word", lane, gc, mode, answer))
                    totals = {tag: sum(n for k, n in events if tag == k) for tag in range(6, 13)}
                    if mode == "0" and any(totals.values()):
                        raise RuntimeError(("disabled loan route", events))
                    if mode in ("1", "return", "hybrid") and not all(totals[tag] for tag in (6, 7, 8, 11)):
                        raise RuntimeError(("missing bound, forced, projected or suspended loan", mode, events))
                    if mode == "1" and (totals[9] or totals[10]):
                        raise RuntimeError(("local loans sent a native-only answer", events))
                    if mode in ("return", "hybrid") and (totals[9] < 6 or totals[10] < 4):
                        raise RuntimeError(("missing native or mixed terminal word", events))
                    if mode in ("memo", "hybrid") and not totals[12]:
                        raise RuntimeError(("memo did not serve a valid value", events))
                    checks += 1
        source.write_text(SUSPEND_AND_PROMOTE, encoding="utf-8")
        for lane in ("he", "petta"):
            for gc in ("0", "1"):
                expected, previous = run(before, lane, source, "0", gc)
                word = "(" + " ".join(["(Pack a)"] * 4 + ["(Pack b)"] * 4 + ["(Pack a)"] * 4) + ")"
                if lane == "he":
                    independent = [f"[{word}]"]
                else:
                    independent = ["true", "(" + " ".join(["(Pack a)"] * 8 + ["(Pack b)"] * 4) + ")"]
                if expected != independent or previous:
                    raise RuntimeError(("independent promoted word", lane, gc, expected))
                for mode in ("1", "return", "hybrid") if args.memo_modes else ("1", "return"):
                    answer, events = run(observed, lane, source, mode, gc)
                    suspend = next((i for i, (tag, _) in enumerate(events) if tag == 11), -1)
                    promote = next((i for i, (tag, _) in enumerate(events) if tag == 3), -1)
                    project = next((i for i, (tag, _) in enumerate(events) if tag == 8), -1)
                    if answer != expected or not (0 <= suspend < promote < project):
                        raise RuntimeError(("loan did not survive suspension and promotion", lane, gc, mode, events, answer))
                    checks += 1
        for seed in range(args.random_trials):
            specimen, words = generated(seed)
            source.write_text(specimen, encoding="utf-8")
            for lane in ("he", "petta"):
                gc = str(seed % 2)
                expected, previous = run(before, lane, source, "0", gc)
                independent = [answer_word(lane, values) for values in words]
                if lane == "petta":
                    independent.insert(0, "true")
                if expected != independent or previous:
                    raise RuntimeError(("independent generated result", lane, seed, expected))
                for mode in ("return", "hybrid") if args.memo_modes else ("return",):
                    answer, events = run(observed, lane, source, mode, gc)
                    sends = sum(n for tag, n in events if tag == 9)
                    normalization = sum(n for tag, n in events if tag == 10)
                    native = len(words[0])
                    if seed % 2:
                        ok = sends == 0 and normalization == 2 * native
                    else:
                        ok = sends == native and normalization == native
                    if not ok or answer != expected:
                        raise RuntimeError(("generated native/mixed result", lane, seed, mode, events, answer))
                    checks += 1
    print(f"{checks} exact borrowed-local, suspension, and detached answer observations.")


if __name__ == "__main__":
    main()
