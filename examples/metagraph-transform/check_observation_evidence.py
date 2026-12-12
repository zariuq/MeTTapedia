#!/usr/bin/env python3
"""Compare projected observer evidence with the full table in both hosts."""

import argparse
import json
from pathlib import Path
import random
import re
from tempfile import TemporaryDirectory

from check_authored_he_writer import DIALECTS, q, run_metta, write
from check_authored_source_observer import fields, fixture_form, lcons
from check_equation_emission_vectors import parse, require


def term(name):
    return f'(ap {q(name)} nil)'


def place(name):
    return f'(at nil (tc "State") {term(name)})'


def obs(*, modality="may", arrow="=>*", cardinality="first", returned="verdict", target=None):
    goal = q('"Goal"')
    target = target or f"(term {goal})"
    return f'(Obs (LCons {target} LNil) all {modality} {arrow} none none {cardinality} {returned} raw none)'


def packet(facts, finished):
    return lcons(("(interpretation fixture)",
                  f"(outcome {' '.join(facts)})",
                  f"(explored (states 2) (work 1) (finished {str(finished).lower()}) (cycle false))"))


def normalized_variables(value):
    variables = {}

    def walk(x):
        if isinstance(x, tuple):
            return tuple(map(walk, x))
        if x.startswith("$"):
            return variables.setdefault(x, f"$v{len(variables)}")
        return x

    return walk(value)


def check_native_records(binary, lib):
    duplicate = ('(store multiset) (step one) (budget 2) '
                 '(wanted $u $u) (wanted $u $u) (wanted $u $v) (noise $v)')
    growing = "(store set) (step every) (seed) (rule step (read (seed)) (make (wanted one)))"
    branching = ("(store set) (step one) (seed) "
                 "(rule left (take (seed)) (make (noise left))) "
                 "(rule right (take (seed)) (make (noise right)))")
    cases = [(duplicate, "", ("wanted",)),
             (duplicate, "", ()),
             (growing, "budget=1", ("wanted",)),
             (growing, "budget=3;observe=run", ("wanted",)),
             (branching, "budget=8", ())]
    rng = random.Random(612)
    labels = ("alpha", "beta", "gamma", "delta")
    for _ in range(12):
        data = ["alpha", "()"]
        for _ in range(rng.randint(0, 22)):
            name, left, right = rng.choice(labels), rng.randrange(5), rng.randrange(5)
            fact = f"({name} (link $a{left} $a{right}))"
            data.extend([fact] * rng.randint(1, 3))
        rng.shuffle(data)
        heads = tuple(rng.choices(labels, k=rng.randrange(7)))
        cases.append(("(store multiset) (step one) " + " ".join(data), "budget=2", heads))
    for dialect in DIALECTS:
        for source, profile, names in cases:
            args = f"{q(source)} {q(profile)}"
            full = parse(run_metta(binary, dialect, lib, f"(__cetta_tcalc_source_outcomes {args})"))
            headings = "(" + " ".join(map(q, names)) + ")"
            selected = parse(run_metta(binary, dialect, lib, f"(__cetta_tcalc_source_report {args} {headings})"))
            expected = tuple(
                (record[0], *(fact for fact in record[1:]
                              if isinstance(fact, tuple) and fact and fact[0] in names))
                if record[0] == "outcome" else record
                for record in full
            )
            # PeTTa numbers printed variables by first visible occurrence.
            require(normalized_variables(selected) == normalized_variables(expected),
                    ("native record projection changed the packet", dialect, profile, expected, selected))
            if source == duplicate and names:
                (outcome,) = (record for record in selected if record[0] == "outcome")
                require(len(outcome) == 4 and outcome[1] == outcome[2] and
                        outcome[1][1] == outcome[1][2] and outcome[3][1] != outcome[3][2],
                        ("duplicate copies or shared unknowns changed", dialect, outcome))
            if source == branching:
                require(sum(record == ("outcome",) for record in selected) == 2,
                        ("projection combined two distinct outcomes", dialect, selected))
        invalid = run_metta(binary, dialect, lib,
                            f'(__cetta_tcalc_source_report {q(duplicate)} "" (wanted))')
        require(invalid.startswith("(Error ") and "heading strings" in invalid,
                ("malformed selection was not refused", dialect, invalid[:250]))
        print(f"{dialect}: native projection preserves paid metadata, open terms and every selected copy", flush=True)


def check_projections(binary, lib, baseline):
    start, left, right, goal = map(place, ("Start", "Left", "Right", "Goal"))
    origin = f"(origin {start})"
    hit = f"(hit 1 {goal})"
    asked = f"(demand move {goal})"
    seen = f"(seen {goal})"
    loop = [f"(edge {goal} {goal})", f"(answer move {goal} {goal})"]
    via_left = [origin, hit, f"(edge {start} {left})", f"(edge {left} {goal})"]
    via_right = [origin, hit, f"(edge {start} {right})", f"(edge {right} {goal})"]
    go = [origin, hit, asked, seen, f"(seen {start})", f"(demand move {start})",
          f"(edge {start} {goal})", f"(answer move {start} {goal})"]

    def path(*names):
        return "(observed yes (path (" + " ".join(map(term, names)) + ")))"

    tests = (
        ("left path", obs(returned="path"), via_left, True, path("Start", "Left", "Goal")),
        ("right path", obs(returned="path"), via_right, True, path("Start", "Right", "Goal")),
        ("same hit left", obs(), via_left, True, "(observed yes)"),
        ("same hit right", obs(), via_right, True, "(observed yes)"),
        ("no hit on a closed table", obs(), [origin], True, "(observed no)"),
        ("same absence at a fuel cut", obs(), [origin], False, "(observed unknown (bound fuel))"),
        ("same absence at a depth cut", obs(), [origin, "(frontier)"], True, "(observed unknown (bound depth))"),
        ("hit at normal form", obs(arrow="=>!"), [hit, asked, seen], True, "(observed yes)"),
        ("same hit at a redex", obs(arrow="=>!"), [hit, asked, seen, *loop], True, "(observed no)"),
        ("normal target without a hit row", obs(target="normal-form"), [asked, seen], True, "(observed yes)"),
        ("no normal target on self-loop", obs(target="normal-form"), [asked, seen, *loop], True, "(observed no)"),
        ("count distinct witnesses", obs(returned="count", cardinality="all"), [hit, hit], True,
         "(observed yes (counted 1))"),
        ("must reach", obs(modality="must"), go, True, "(observed yes)"),
        ("same hit and an avoiding cycle", obs(modality="must"), [*go, f"(edge {start} {start})",
                                                                 f"(answer move {start} {start})"], True, "(observed no)"),
        ("must still pending", obs(modality="must"), go, False, "(observed unknown (bound fuel))"),
    )
    for dialect in DIALECTS:
        for label, read, facts, finished, expected in tests:
            rows = packet(facts, finished)
            full = f"(gslt:obs-answer {read} (gslt:obs-ran {rows}))"
            named = run_metta(binary, dialect, lib, f"(gslt:obs-report-names (gslt:obs-evidence-heads {read}))")
            heads = {json.loads(h) for h in parse(named)}
            retained = [fact for fact in facts if re.match(r"\(([^\s()]+)", fact)[1] in heads]
            picked = f"(gslt:obs-answer {read} (gslt:obs-ran {packet(retained, finished)}))"
            old = run_metta(binary, dialect, baseline, full)
            actual = run_metta(binary, dialect, lib, picked)
            require(old == expected and actual == expected, (dialect, label, expected, old, actual))
        print(f"{dialect}: all {len(tests)} full/projected evidence controls agree", flush=True)


def check_ccs(binary, lib, baseline, fixtures, work, full, timeout):
    fixture = fixtures / "observe_ccs_class.observe"
    form = fixture_form(fixture)
    prefix = "(tcalc:gslt-observe "
    require(form.startswith(prefix), ("unexpected CCS fixture shape", form[:240]))
    args = form[len(prefix):-1]
    with TemporaryDirectory(prefix="ccs-evidence-", dir=work) as directory:
        source = write(binary, "petta", baseline, "tcalc:gslt-observe-write",
                       args, Path(directory) / "ccs-class.tcalc", timeout=timeout)
    text = source.decode()
    require(text.startswith("; observation: search canonical,"), "unexpected CCS search policy")
    (request,) = fields(fixture)["observe"]
    replay = f'''(let (some $entries) (gslt:obs-entries {request})
 (let* (($read (gslt:obs-read $entries))
        ($resolved (gslt:obs-with-search $read canonical))
        ($ran (gslt:obs-run-for $resolved {q(text)})))
   (gslt:obs-answer $resolved $ran)))'''
    expected = fixture.with_suffix(".expected").read_text().rstrip()
    for dialect in DIALECTS:
        result = run_metta(binary, dialect, lib, replay, timeout=timeout)
        require(result == expected, ("prepared CCS verdict changed", dialect, expected, result[:250]))
    print("prepared CCS class: both hosts return the same verdict", flush=True)
    if full:
        result = run_metta(binary, "he", lib, form, timeout=timeout)
        require(result == expected, ("authored HE CCS verdict changed", expected, result[:250]))
        print("authored HE CCS class: exact verdict", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--library", type=Path, required=True, help="observer with projected readback")
    parser.add_argument("--baseline-library", type=Path, required=True, help="observer with fully materialized readback")
    parser.add_argument("--fixtures", type=Path, required=True)
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--full-ccs", action="store_true", help="also compile the CCS class query in HE")
    parser.add_argument("--fixture-timeout", type=float)
    opts = parser.parse_args()
    binary, lib, baseline, fixtures, work = (
        p.resolve(strict=True) for p in (opts.binary, opts.library, opts.baseline_library, opts.fixtures, opts.work_dir)
    )
    check_native_records(binary, lib)
    check_projections(binary, lib, baseline)
    check_ccs(binary, lib, baseline, fixtures, work, opts.full_ccs, opts.fixture_timeout)


if __name__ == "__main__":
    main()
