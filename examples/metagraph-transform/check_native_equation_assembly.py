#!/usr/bin/env python3
"""Verify sharing, exact table identity, and a live constructor/call edit."""

import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_loaned_equation_bindings import loan_environment
from check_resident_equation_facts import EVENT, command


PROGRAM = """!(import! &self tcalc)
(input selected (Pack a pad pad))
(input other (Pack b unused))
(input num (0 pad))
(input signed (Pack -0.0 pad))
(input wide (Big a 1 2 3 4 5 6 7 8 9))
(input variant (Big a 1 2 3 42 5 6 7 8 9))
(input signed-wide (Pack -0.0 1 2 3 4 5 6 7 8 9))
(= (wrap $key) (match &self (input $key $blob) (Wrap $blob $blob)))
(= (inside $key) (let $blob (match &self (input $key $v) $v)
  (let $box (Wrap $blob $blob) (car-atom $box))))
(= (pick-head $blob) (car-atom $blob))
(= (twice $key) (let $blob (match &self (input $key $v) $v)
  (let $a (pick-head $blob)
    (let $b (pick-head (Pack a pad pad))
      (Heads $a $b)))))
(= (twice-wide $key) (let $blob (match &self (input $key $v) $v)
  (let $a (pick-head $blob)
    (let $b (pick-head (Big a 1 2 3 4 5 6 7 8 9))
      (Heads $a $b)))))
(= (echo $x) $x)
(= (two-kinds $k) (let $blob (match &self (input $k $v) $v)
  (let $x (echo (car-atom $blob))
    (let $y (echo 0.0) (Both $x $y)))))
(= (signed-twice $key) (let $blob (match &self (input $key $v) $v)
  (let $x (echo $blob)
    (let $y (echo (Pack -0.0 pad)) (Both $x $y)))))
(= (signed-wide-twice $key) (let $blob (match &self (input $key $v) $v)
  (let $x (echo $blob)
    (let $y (echo (Pack -0.0 1 2 3 4 5 6 7 8 9)) (Both $x $y)))))
(= (different-middle $k) (let $first (match &self (input $k $x) $x)
  (let $second (match &self (input variant $x) $x)
    (let $x (echo $first) (let $y (echo $second) (Pair $x $y))))))
(= (spine-middle $k) (let $first (match &self (input $k $x) $x)
  (let $second (match &self (input variant $x) $x)
    (let $x (Shell first $first last) (let $y (Shell first $second last) (Pair $x $y))))))
"""

EXERCISES = (
    ("wrap", "selected", "(Wrap (Pack a pad pad) (Pack a pad pad))"),
    ("inside", "selected", "Wrap"),
    ("twice", "selected", "(Heads Pack Pack)"),
    ("twice-wide", "wide", "(Heads Big Big)"),
    ("two-kinds", "num", "(Both 0 0.0)"),
    ("signed-twice", "signed", "(Both (Pack -0.0 pad) (Pack -0.0 pad))"),
    ("signed-wide-twice", "signed-wide",
     "(Both (Pack -0.0 1 2 3 4 5 6 7 8 9) (Pack -0.0 1 2 3 4 5 6 7 8 9))"),
    ("different-middle", "wide", "(Pair (Big a 1 2 3 4 5 6 7 8 9) (Big a 1 2 3 42 5 6 7 8 9))"),
    ("spine-middle", "wide",
     "(Pair (Shell first (Big a 1 2 3 4 5 6 7 8 9) last) (Shell first (Big a 1 2 3 42 5 6 7 8 9) last))"),
)


def assembly_environment(mode, gc="0", split=False):
    env = dict(loan_environment("hybrid", gc), CETTA_TCALC_NATIVE_ASSEMBLY=mode)
    env.pop("CETTA_TCALC_ASSEMBLY_SPLIT_KEYS_CONTROL", None)
    if split:
        env["CETTA_TCALC_ASSEMBLY_SPLIT_KEYS_CONTROL"] = "1"
    return env


def run(binary, lane, guest, mode, gc, split=False):
    result = subprocess.run(command(binary, lane, guest),
                            capture_output=True, env=assembly_environment(mode, gc, split),
                            timeout=45, check=True)
    events = {tag: 0 for tag in range(21)}
    for line in result.stderr.splitlines():
        event = EVENT.fullmatch(line)
        if not event:
            raise RuntimeError(("unrecognized trace report", line))
        tag, count = (int(n) for n in event.groups())
        events[tag] += count
    return result.stdout.decode().splitlines(), events


def demand(head, arg):
    return f"(collapse (tcalc:space-eval &self (quote ({head} {arg}))))"


def word(lane, result):
    return [f"[({result})]"] if lane == "he" else ["true", f"({result})"]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("reference", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--scratch", type=Path, required=True)
    p.add_argument("--wide", action="store_true", help="also check the wide-argument policy")
    p.add_argument("--values-only", action="store_true",
                   help="the build has no alternate call-key representation")
    args = p.parse_args()
    before = args.reference.resolve(strict=True)
    candidate = args.candidate.resolve(strict=True)
    checks = 0
    mutants = 0
    modes = (("0", "values") if args.values_only else
             ("0", "values", "calls", "wide") if args.wide else ("0", "values", "calls"))
    with TemporaryDirectory(prefix="native-assembly-", dir=args.scratch) as root:
        source = Path(root) / "control.metta"
        for lane in ("he", "petta"):
            for gc in ("0", "1"):
                for case, key, result in EXERCISES:
                    suffix = "!(collapse (match &self (Wrap $x $y) leaked))\n" if case == "wrap" else ""
                    source.write_text(PROGRAM + "!" + demand(case, key) + "\n" + suffix, encoding="utf-8")
                    expected, old_events = run(before, lane, source, "0", gc)
                    extra = ["()"] if lane == "petta" and case == "wrap" else []
                    if expected != word(lane, result) + extra or any(old_events.values()):
                        raise RuntimeError(("independent answer or unpublished construction", lane, case, expected))
                    for mode in modes:
                        actual, events = run(candidate, lane, source, mode, gc)
                        if actual != expected:
                            raise RuntimeError(("changed answer word", lane, mode, case, actual))
                        if mode == "0" and any(events[tag] for tag in range(13, 21)):
                            raise RuntimeError(("disabled native assembly", events))
                        if mode == "values" and (any(events[tag] for tag in range(14, 21)) or
                                                 (case in ("wrap", "inside", "spine-middle") and not events[13])):
                            raise RuntimeError(("wrong construction mode", lane, case, events))
                        if mode == "calls":
                            if case in ("twice", "twice-wide") and (events[14], events[15], events[17], events[18]) != (3, 1, 2, 0):
                                raise RuntimeError(("one call across two representation routes", events))
                            if case == "two-kinds" and (events[17], events[16], events[18]) != (2, 1, 1):
                                raise RuntimeError(("structurally different numeric keys merged", events))
                            if case in ("signed-twice", "signed-wide-twice") and (events[17], events[16], events[18], events[19]) != (1, 2, 1, 1):
                                raise RuntimeError(("same representation-sensitive call split", events))
                        if mode == "wide":
                            if case == "twice-wide" and (events[14], events[15], events[17], events[18]) != (2, 1, 1, 1):
                                raise RuntimeError(("wide call did not merge both origins", events))
                            if case == "twice" and (events[17], events[18], events[19]) != (0, 2, 1):
                                raise RuntimeError(("small call did not keep its ordinary key", events))
                            if case == "signed-wide-twice" and (events[17], events[16], events[18], events[19]) != (0, 2, 2, 1):
                                raise RuntimeError(("wide shape cannot admit nonplain key", events))
                            if case == "different-middle" and (events[17], events[15]) != (2, 0):
                                raise RuntimeError(("matching endpoints conflated different calls", events))
                        checks += 1
                    if case == "twice" and not args.values_only:
                        same, split = run(candidate, lane, source, "calls", gc, split=True)
                        if same != expected or split[15] or split[17] + split[18] != 3:
                            raise RuntimeError(("split-key negative did not add a demand", split, same))
                        mutants += 1
                source.write_text(PROGRAM + """
!(collapse (tcalc:space-eval &self (quote (wrap selected))))
!(let $edit (add-atom &self (= (Wrap $left $right) changed)) 
  (collapse (tcalc:space-eval &self (quote (wrap selected)))))
""", encoding="utf-8")
                expected, _ = run(before, lane, source, "0", gc)
                term = "(Wrap (Pack a pad pad) (Pack a pad pad))"
                independent = (word(lane, term) + word(lane, "changed")[-1:])
                if expected != independent:
                    raise RuntimeError(("constructor/call edit", lane, expected))
                for mode in modes[1:]:
                    actual, _ = run(candidate, lane, source, mode, gc)
                    if actual != expected:
                        raise RuntimeError(("program edit did not change authority", lane, mode, actual))
                    checks += 1
                if args.wide:
                    for arity in (2, 7, 8, 9, 16, 33):
                        value = "(" + " ".join(["Width"] + [str(i) for i in range(arity - 1)]) + ")"
                        generated = f"""!(import! &self tcalc)
(input selected {value})
(input other (Shape else))
(= (head $v) (car-atom $v))
(= (same-call $k) (let $blob (match &self (input $k $x) $x)
  (let $first (head $blob)
    (let $second (head {value}) (R $first $second)))))
"""
                        source.write_text(generated + "!" + demand("same-call", "selected") + "\n",
                                          encoding="utf-8")
                        expected, _ = run(before, lane, source, "0", gc)
                        actual, events = run(candidate, lane, source, "wide", gc)
                        if actual != expected or actual != word(lane, "(R Width Width)"):
                            raise RuntimeError(("generated cutoff changed answer", lane, arity, actual))
                        if arity >= 8:
                            if (events[17], events[18], events[15]) != (1, 1, 1):
                                raise RuntimeError(("generated wide call split", lane, arity, events))
                        elif (events[17], events[18], events[19]) != (0, 2, 1):
                            raise RuntimeError(("generated small call split", lane, arity, events))
                        checks += 1
    print(f"{checks} exact assembly, call-key and live program-edit observations.")
    print(f"{mutants} split-route controls preserve output but induce an extra dispatch.")


if __name__ == "__main__":
    main()
