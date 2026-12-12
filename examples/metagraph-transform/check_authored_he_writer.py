#!/usr/bin/env python3
"""Check emitted artifacts, not just writer receipts, in HE and PeTTa."""

import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_authored_scoped_departure import lowering_request, states, wire_parcel
from check_authored_scoped_dock import ROOT, invoke
from check_equation_emission_vectors import parse, require
from check_native_delta_rounds import compare_authored


q = json.dumps
WRITTEN = "(tcalc:gslt-written "
DIALECTS = ("he", "petta")


def run_metta(binary, dialect, library, form, extra_import=None, *, timeout=30):
    imports = [library] if extra_import is None else [library, extra_import]
    source = "".join(f"!(import! &self {q(str(path))})\n" for path in imports)
    lines = invoke([binary, "--lang", dialect, "--profile", "extended", "/dev/stdin"],
                   source + "!" + form + "\n", timeout=timeout)
    loaded = "[()]" if dialect == "he" else "true"
    require(len(lines) > len(imports) and lines[:len(imports)] == [loaded] * len(imports),
            ("imports or result missing", dialect, lines[:2]))
    line = "\n".join(lines[len(imports):])
    if dialect == "he":
        require(line.startswith("[") and line.endswith("]"), ("invalid HE result", line[:160]))
        return line[1:-1]
    return line


def write(binary, dialect, library, op, args, out, *, extra_import=None, receipt="written", counts="", timeout=30):
    result = run_metta(binary, dialect, library, f"({op} {args} {q(str(out))})", extra_import, timeout=timeout)
    require(result == f"(tcalc:gslt-{receipt} {q(str(out))}{counts})" and out.is_file(),
            ("did not publish", op, dialect, result[:250]))
    return out.read_bytes()


def same_artifact(binary, library, baseline, work, name, op, args, **kwargs):
    he = work / f"{name}-he.tcalc"
    pe = work / f"{name}-petta.tcalc"
    old = work / f"{name}-legacy-petta.tcalc"
    expected = write(binary, "petta", baseline, op, args, old, **kwargs)
    require(write(binary, "he", library, op, args, he, **kwargs) == expected,
            ("HE artifact differs from working PeTTa", name))
    require(write(binary, "petta", library, op, args, pe, **kwargs) == expected,
            ("PeTTa artifact changed", name))
    print(f"{name}: both dialects match legacy PeTTa ({len(expected)} bytes)", flush=True)
    return he


def outcome(binary, program):
    lines = invoke([binary, "--lang", "tcalc", program])
    require("(finished true)" in lines[-1], ("incomplete", program.name, lines[-1]))
    facts, = (parse(line)[1:] for line in lines if line == "(outcome)" or line.startswith("(outcome "))
    return set(facts)


def check_clock(binary, library, baseline, clock, work):
    module = f'{q(str(clock))} "" LNil'
    one_text, four_text = q('"One"'), q('"Four"')
    start = f'{module} "Time" {one_text}'
    reach = f'{start} 2 (LCons {four_text} LNil) LNil'
    one = ("at", "nil", ("tc", '"Time"'), ("ap", '"One"', "nil"))
    two = ("at", "nil", ("tc", '"Time"'), ("ap", '"Two"', "nil"))
    cases = (
        ("rules", "tcalc:gslt-write", f"{module} none", (), "written", ""),
        ("run", "tcalc:gslt-run-write", f"{start} LNil", (("answer", "move", one, two),), "written", ""),
        ("reach", "tcalc:gslt-reach-write", reach, (("reached", "1"),), "written", ""),
        ("query", "tcalc:gslt-query-write", reach, (("reached", "1"), ("found",)), "written", ""),
        ("type", "tcalc:gslt-type-write-with", f'LNil {module} {one_text} "Time"',
         (("typed",),), "written", ""),
        ("smoke", "tcalc:gslt-smoke-write", module, (("fired", "1"), ("fired", "2")), "smoke-written", " 2 2 0"),
        ("static", "tcalc:gslt-static-write", module,
         (("wellformed", "1"), ("wellformed", "2"), ("wellformed", "3")), "static-written", " 1 0 3 3 0"),
    )
    for name, op, args, wanted, receipt, counts in cases:
        program = same_artifact(binary, library, baseline, work, name, op, args, receipt=receipt, counts=counts)
        actual = outcome(binary, program)
        require(set(wanted) <= actual and (name != "rules" or not actual),
                ("emitted program did not run as expected", name, set(wanted) - actual))

    obs_library = library.with_name("tcalc_gslt_observe.metta")
    obs_baseline = baseline.with_name(obs_library.name)
    raw = "(search raw) (fuel 512)"
    for setting, fields, wanted in (("may", raw, ("hitAny",)),
                                     ("must", f"{raw} (modality must)", ("hitAny",)),
                                     ("k", f"{raw} (cardinality (k 1))", ("hitK",))):
        obs = f"(observe (target (term {four_text})) (depth 2) {fields})"
        program = same_artifact(binary, obs_library, obs_baseline, work, "observe-" + setting,
                                "tcalc:gslt-observe-write", f"{obs} {start} LNil")
        require(wanted in outcome(binary, program), ("missing observation", setting, wanted))


def check_scoped(binary, library, baseline, work, candidate=None):
    parcel = '"Parcel"(^.#1)'
    dock = '"Dock"(^.[])'
    start = f'"Start"(^."Board"({{{parcel}, {dock}, {parcel}, {dock}}}))'
    good = f'"Arrived"(^."Board"({{"Dock"(^.["Parcel"(^.#2)]), {parcel}, {dock}}}))'
    bad = good.replace("#2", "#1")
    cases = [("entry", start, 1, [good, bad]), *states()]
    for name, start, depth, targets in cases:
        wanted = "LNil"
        for target in reversed(targets):
            wanted = f"(LCons {q(target)} {wanted})"
        if name == "entry":
            op = "tcalc:gslt-reach-write"
            args = f'{q(str(ROOT / "ScopedDock.module"))} "" LNil "World" {q(start)} {depth} {wanted} LNil'
            extra = None
        else:
            op = "dock-demo:write"
            args = f'{q(str(ROOT / "ScopedDockDeparture.module"))} {q(start)} {depth} {wanted}'
            extra = ROOT / "ScopedDockDeparture.metta"
        program = same_artifact(binary, library, baseline, work, name, op, args, extra_import=extra)
        facts = outcome(binary, program)
        expected = {"entry": {"1"}, "trip": {"1", "2"}, "local": set()}[name]
        require({f[1] for f in facts if f[0] == "reached"} == expected, ("wrong reached markers", name))
        if name == "trip":
            pos = lowering_request(2)
            require(("demand", "lower", pos) in facts and
                    ("answer", "lower", pos, wire_parcel(1)) in facts, "missing round trip lowering")
        elif name == "local":
            neg = lowering_request(1)
            require(("demand", "lower", neg) in facts and not any(
                f[:3] == ("answer", "lower", neg) or f[:2] == ("answer", "step") for f in facts
            ), "a reference to the receiver escaped")
        if candidate is not None:
            count = compare_authored(binary, candidate, program)
            print(f"{name}: {count} direct native comparisons at selected work cuts", flush=True)


def check_failures(binary, library, baseline, clock, work):
    directory = work / "not-a-file"
    directory.mkdir()
    absent = work / "invalid-artifact.tcalc"
    literal = q("(smallerThan 1 2)")
    rule = (f"(tcrule literal (LCons (read (value (var 0) {literal})) "
            f"(LCons (check (smallerThan (var 0) 2)) (LCons (make (witness (var 0) {literal})) LNil))))")
    line = f"(rule literal (read (value $v0 {literal})) (check (< $v0 2)) (make (witness $v0 {literal})))"
    prefix = f"(store set)\n(step every)\n(value 1 {literal})\n(value 3 {literal})\n"
    for dialect in DIALECTS:
        out = work / f"quoted-guard-{dialect}.tcalc"
        form = (f"(let $line (gslt:rule-text {rule}) (let $text (str:concat {q(prefix)} $line)"
                f" (gslt:publish-text {q(str(out))} $text (tcalc:gslt-written {q(str(out))}))))")
        result = run_metta(binary, dialect, library, form)
        require(result == f"(tcalc:gslt-written {q(str(out))})" and out.read_text() == prefix + line,
                ("guard rendering changed quoted data", dialect))
        actual = invoke([binary, "--lang", "tcalc", out])
        require(f"(witness 1 {literal})" in actual[-2] and "(witness 3 " not in actual[-2] and
                "(finished true)" in actual[-1],
                ("guarded witness was not derived", dialect))
        result = run_metta(binary, dialect, library,
                           f'(tcalc:gslt-write {q(str(clock))} "" LNil none {q(str(directory))})')
        require(WRITTEN not in result and ("Error" in result or "artifact write failed" in result),
                ("directory write falsely acknowledged", dialect, result[:180]))
        result = run_metta(binary, dialect, library,
                           f"(gslt:publish-text {q(str(absent))} NotText (tcalc:gslt-written unexpected))")
        require("expected rendered program text" in result and not absent.exists(),
                ("non-string accepted as code", dialect, result[:180]))
    corrupt = run_metta(binary, "petta", baseline, f"(gslt:rule-text {rule})")
    require(json.loads(corrupt) == line.replace(literal, q("(< 1 2)")),
            "legacy corruption no longer reproduced")
    print("both dialects: exact quoted payload, actual guarded witness, refused directory and non-string",
          flush=True)


def check_completion(binary, library, baseline):
    source = "((store set) (step every) (rule progress (read (one)) (make (two))) (one))"
    branched = ("((store set) (step one) (seed) (rule leaf (take (seed)) (make (leaf))) "
                "(rule climb (take (seed)) (make (grow z))) "
                "(rule continue (take (grow $n)) (make (grow (s $n)))))")
    partial = (f'(let $p (parse {q(branched)}) '
               '(gslt:query-answers (tcalc:query $p "budget=3" (missing))))')
    for dialect in DIALECTS:
        def query(budget, pattern):
            return run_metta(binary, dialect, library,
                             f'(let $p (parse {q(source)}) '
                             f'(gslt:query-answers (tcalc:query $p "budget={budget}" ({pattern}))))')

        require(query(3, "two") == "(LCons (two) LNil)", ("finished witness", dialect))
        require(query(3, "missing") == "LNil", ("finished empty answers", dialect))
        cutoff = query(1, "two")
        require(cutoff.startswith("(check-failed ") and "(finished false)" in cutoff,
                ("an unpaid witness was taken for a completed negative check", dialect, cutoff[:220]))
        actual = run_metta(binary, dialect, library, partial)
        require(actual.startswith("(check-failed ") and "(answers (outcome (leaf)))" in actual and
                "(finished false)" in actual, ("incomplete search with a paid leaf was accepted", dialect))
        require(run_metta(binary, dialect, baseline, partial) == "LNil",
                ("legacy incomplete search control did not reproduce", dialect))
    print("both dialects: an incomplete search with a paid leaf no longer passes for a complete absence",
          flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--library", type=Path, required=True, help="corrected compiler entry file")
    parser.add_argument("--legacy-library", type=Path, required=True, help="working PeTTa compiler entry file")
    parser.add_argument("--clock", type=Path, required=True, help="CeTTa's tests/tcalc/modules/gslt/Clock.module")
    parser.add_argument("--work-dir", type=Path, required=True, help="existing directory for emitted artifacts")
    parser.add_argument("--native-candidate", type=Path, help="optional direct native delta binary")
    opts = parser.parse_args()
    binary, library, baseline, clock, work_dir = (
        p.resolve(strict=True) for p in (opts.binary, opts.library, opts.legacy_library, opts.clock, opts.work_dir)
    )
    candidate = opts.native_candidate.resolve(strict=True) if opts.native_candidate else None
    with TemporaryDirectory(prefix="authored-writer-", dir=work_dir) as scratch:
        work = Path(scratch)
        check_clock(binary, library, baseline, clock, work)
        check_scoped(binary, library, baseline, work, candidate)
        check_failures(binary, library, baseline, clock, work)
        check_completion(binary, library, baseline)


if __name__ == "__main__":
    main()
