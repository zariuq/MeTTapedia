#!/usr/bin/env python3
"""Compare selected ground ambient firings with CeTTa's addressed Transform.

The rule generator uses the selected slots and input arities, not the oracle's
answers. Each attempt observes the returned result, the enclosing atom, and
the live permission in a different space.
"""

import argparse
import json
from pathlib import Path
import re
import subprocess


def metta(atom):
    if isinstance(atom, list):
        return "(" + " ".join(map(metta, atom)) + ")"
    if not isinstance(atom, str) or not re.fullmatch(r"[a-zA-Z$][a-zA-Z0-9_-]*", atom):
        raise ValueError(f"not a ground fixture symbol or rule variable: {atom!r}")
    return atom


def bag(*items):
    return ["bag", *items]


def ambient(name, members):
    return ["AAmb", name, bag(*members)]


def members(value):
    if not isinstance(value, list) or not value or value[0] != "bag":
        raise ValueError(f"expected a finite bag: {value!r}")
    return value[1:]


def body(value):
    head, _, contents = value
    if head != "AAmb":
        raise ValueError(f"expected a compartment: {value!r}")
    return members(contents)


def slots(prefix, values):
    return [f"${prefix}{i}" for i, _ in enumerate(values)]


def lowering(step):
    """Make an ordinary Transform pattern and replacement for selected slots."""
    i, j, k = (step[key] for key in ("i", "j", "k"))
    op = step["op"]
    shape = members(step["shape"])
    peers = slots("peer", shape)
    pattern = peers.copy()
    target, mover, resume = "$target", "$mover", "$resume"
    if op == "open":
        released = slots("released", body(shape[j]))
        pattern[i] = ["AOpen", target, resume]
        pattern[j] = ambient(target, released)
        remaining = [p for n, p in enumerate(peers) if n not in (i, j)]
        return bag(*pattern), bag(resume, *released, *remaining)

    if op == "in":
        crossing = body(shape[i])
        enclosed = body(shape[j])
    elif op == "out":
        enclosed = body(shape[i])
        crossing = body(enclosed[j])
    else:
        raise ValueError(f"unknown ambient operation: {op}")
    capabilities = slots("cap", crossing)
    remaining = [c for n, c in enumerate(capabilities) if n != k]
    carried = ambient(mover, [resume, *remaining])
    occupants = slots("occupant", enclosed)
    if op == "in":
        capabilities[k] = ["AIn", target, resume]
        pattern[i] = ambient(mover, capabilities)
        pattern[j] = ambient(target, occupants)
        peers[j] = ambient(target, [carried, *occupants])
        del peers[i]
        return bag(*pattern), bag(*peers)

    capabilities[k] = ["AOut", target, resume]
    # Select one mover in the actual containing compartment.
    peers[i] = ambient(target, [c for n, c in enumerate(occupants) if n != j])
    occupants[j] = ambient(mover, capabilities)
    pattern[i] = ambient(target, occupants)
    return bag(*pattern), bag(carried, *peers)


def enclosure(current, decoy):
    return metta(["ambient-shell", ["side", current], ["side", decoy]])


def program(case, lang):
    decoy = case["start"]
    initial = enclosure(decoy, decoy)
    forms = [
        "!(import! &self (library lib_transform))",
        "!(import! &self part)",
        "!(bind! &dock (new-space))",
        f"!(add-atom &dock {initial})",
        # Two paths to the same value; later only (1 1) may be edited.
        f"!(ambient-paths (collapse (transform &dock (,"
        f" (read (part:match {metta(decoy)} $at)) (let ($shell $path) $at)) $path)))",
    ]
    if case["sealed"]:
        forms.extend([
            "!(import! &self seal)",
            "!(let $writer (seal:seal-head &dock ambient-shell ambient-brand)"
            " (bind! &hold (new-state $writer)))",
        ])
    for n, step in enumerate(case["steps"]):
        permit, state = metta(step["permit"]), step["during"]
        policy = f"&policy{n}"
        forms.extend([
            f"!(bind! {policy} (new-space))",
            f"!(add-atom {policy} (permit {permit}))",
            f"!(add-atom {policy} (noise))",
        ])
        pattern, replacement = map(metta, lowering(step))
        clauses = [
            f"(take (part:match {pattern} $at))",
            "(let ($shell (1 1)) $at)",
            f"(read {policy} (permit $target))",
        ]
        if state != "none":
            remove = {"revoke": "(permit $target)", "unrelated": "(noise)"}[state]
            clauses.append(f"(let $ignored (remove-atom {policy} {remove}))")
        query = f"(collapse (transform &dock (, {' '.join(clauses)}) {replacement}))"
        if case["sealed"] and lang == "petta":
            forms.append(f"!(case (catch {query})"
                         f" (((Error $at $why) (ambient-return-{n} (refused $why)))"
                         f" ($got (ambient-return-{n} $got))))")
        else:
            forms.append(f"!(ambient-return-{n} {query})")
        forms.extend([
            f"!(ambient-store-{n} (collapse (get-atoms &dock)))",
            f"!(ambient-policy-{n} (collapse (match {policy} (permit $p) $p))"
            f" (collapse (match {policy} (noise) present)))",
        ])
    return "\n".join(forms) + "\n"


def expected(case, lang):
    decoy = case["start"]
    prior = decoy
    observations = ["(ambient-paths ((1 1) (2 1)))"]
    for n, step in enumerate(case["steps"]):
        kind = step["kind"]
        if kind == "published":
            answer = f"({metta(step['answer'])})"
        elif kind == "none":
            answer = "()"
        elif kind == "refused" and lang == "he":
            before = enclosure(prior, decoy)
            answer = f"((Error (remove-atom &dock {before}) (SealFault head-sealed)))"
        elif kind == "refused":
            answer = "(refused (SealFault head-sealed))"
        else:
            raise ValueError(f"unknown reference result: {kind}")
        state = step["during"]
        has_permit = "()" if state == "revoke" else f"({metta(step['permit'])})"
        has_noise = "()" if state == "unrelated" else "(present)"
        prior = step["reached"]
        observations.extend([
            f"(ambient-return-{n} {answer})",
            f"(ambient-store-{n} ({enclosure(prior, decoy)}))",
            f"(ambient-policy-{n} {has_permit} {has_noise})",
        ])
    return [f"[{s}]" if lang == "he" else s for s in observations]


def check(binary, case, lang, backend):
    result = subprocess.run(
        [binary, "--lang", lang, "--profile", "extended", "--space-engine", backend, "/dev/stdin"],
        input=program(case, lang), capture_output=True, text=True, timeout=30,
    )
    identity = f"{case['name']}/{lang}/{backend}"
    if result.returncode or result.stderr:
        raise ValueError(f"{identity}: {result.returncode}, {result.stdout!r}, {result.stderr!r}")
    ack = "[()]" if lang == "he" else "true"
    got = [line for line in result.stdout.splitlines() if line != ack]
    want = expected(case, lang)
    if got != want:
        mismatch = next((i for i, (a, b) in enumerate(zip(got, want)) if a != b),
                        min(len(got), len(want)))
        raise ValueError(f"{identity}: comparison {mismatch}\n"
                         f"got  {got[mismatch:mismatch + 1]}\nwant {want[mismatch:mismatch + 1]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    binary = parser.parse_args().cetta.resolve(strict=True)
    fixture = Path(__file__).with_name("ambient-native-traces.json")
    cases = json.loads(fixture.read_text(encoding="utf-8"))
    for lang in ("he", "petta"):
        for backend in ("native", "native-candidate-exact"):
            for case in cases:
                check(binary, case, lang, backend)
    attempts = sum(len(case["steps"]) for case in cases)
    print(f"{len(cases)} traces, {attempts} attempts per configuration: "
          "both dialects and both native backends agree with Lean.")


if __name__ == "__main__":
    main()
