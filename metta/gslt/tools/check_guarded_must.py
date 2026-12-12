#!/usr/bin/env python3
"""Check live closed-guard CEK observations and their native work thresholds."""

import argparse
from pathlib import Path
import re
import subprocess
import tempfile

from check_native_value_returns import capture, quoted


def source(term):
    head, *children = term
    if not children:
        return quoted(head)
    return f"{quoted(head)}({', '.join(map(source, children))})"


def payload(term):
    head, *children = term
    fields = "nil"
    for child in reversed(children):
        fields = f"(cell {payload(child)} {fields})"
    return f"(ap {quoted(head)} {fields})"


def run(cetta, directory, source_text, name):
    script = directory / f"{name}.metta"
    script.write_text(source_text, encoding="utf-8")
    return subprocess.run([str(cetta), str(script)], cwd=cetta.parent,
                          capture_output=True, text=True, timeout=180, check=True).stdout.splitlines()


def run_export(cetta, file, out):
    execution = subprocess.run([str(cetta), "--lang", "tcalc", str(file)], cwd=cetta.parent,
                               capture_output=True, text=True, timeout=180, check=True)
    out.write_text(execution.stdout, encoding="utf-8")
    return execution.stdout


def check_frontiers(cetta, directory, module, header):
    selection = f'{quoted(module)} "Cycles" LNil (strategy "Watch") "Term" {quoted(source(("Begin",)))}'
    programs = [directory / f"frontier-{i}.tcalc" for i in range(3)]
    files = "LNil"
    for program in reversed(programs):
        files = f"(LCons {quoted(program)} {files})"
    export = """
(= (record-frontiers $done $rules $count $front LNil) recorded)
(= (record-frontiers $done $rules $count $front (LCons $file $files))
   (let* (($text (occ:program $done $rules "" $front (some 5000)))
          ($written (fs:write $file $text))
          ((Ran $rows True $halt) (occ:table $done $rules "" $front (some 5000))))
     (record-frontiers $done $rules $count (occ:expand $front $count $rows) $files)))
"""
    export += f"""!(case (occ:read-input {selection})
  (((Ok (occ-input $lang $grammar $rules $strategy $input))
    (case (occ:prepare (cek:install (cek:compile-plan-for occurrences $lang $strategy)) (cek:rule-names $rules) "Term" $input True)
      (((Ok (plan $done $code $count $start))
        (record-frontiers $done $code $count (LCons $start LNil) {files}))
       ($bad $bad))))
   ($bad $bad)))
"""
    written = run(cetta, directory, header + export, "export-frontiers")
    if written != ["true", "recorded"]:
        raise ValueError(f"the three occurrence frontiers did not settle: {written}")
    snapshots = []
    work = []
    for program in programs:
        outcome = program.with_suffix(".out")
        text = run_export(cetta, program, outcome)
        found = re.search(r"\(work (\d+)\) \(finished true\)", text)
        if found is None:
            raise ValueError(f"{program.name} did not finish")
        work.append(int(found[1]))
        snapshots.append(f"({quoted(program)} {quoted(outcome)})")
    early, peak = max(work[:2]), max(work)
    if not early < peak:
        raise ValueError("the third frontier must require more work than the first two")
    caps = [(9, 0, "all"), (9, early, "first"), (9, early, "all"),
            (9, peak - 1, "(take 2)"), (9, peak, "(take 2)"), (9, peak, "all"),
            (2, peak, "all"), (3, peak + 1, "all")]
    commands = [f"!(tcalc:cek-answers {demand} (limits {depth} {budget}) {selection})"
                for depth, budget, demand in caps]
    replies = run(cetta, directory, header + "\n".join(commands) + "\n", "frontier-answers")
    if len(replies) != len(caps) + 1 or replies[0] != "true":
        raise ValueError("expected one answer for every pair of limits")
    queries = [f"({depth} {budget} {request} {reply})"
               for (depth, budget, request), reply in zip(caps, replies[1:])]
    return f"(frontiers ({' '.join(snapshots)}) ({' '.join(queries)}))"


def check(cetta, work):
    tools = Path(__file__).resolve().parent
    package = tools.parents[2] / "lean/mettapedia"
    module = tools.parent / "examples/evaluation/PremiseValueRoots.module"
    frame_module = tools.parent / "examples/evaluation/GuardedFrames.module"
    theories = {
        "Proofs": (module, ["Inspect"]),
        "Cycles": (module, ["Watch"]),
        "Framed": (frame_module, ["RightFirst", "LeftFirst"]),
    }
    packets = {}
    for theory, (source_module, modes) in theories.items():
        dest = work / theory
        dest.mkdir(exist_ok=True)
        tables = capture(cetta, source_module, modes, theory, dest, closed_service=True)
        packets.update(((theory, mode), table) for mode, table in zip(modes, tables))
    leaf = ("Leaf",)
    separate = ("Join", ("OnlyL",), ("OnlyR",))
    together = ("Join", leaf, leaf)
    left = ("Result", ("Value", ("L",)))
    pick = ("Pick", ("OnlyR",))
    spin = ("Try", ("Spin",))
    quiet = ("Try", ("Quiet",))
    nested = ("Envelope", ("Lift", ("Alpha",)))
    returned = ("Envelope", ("Result", ("One",)))
    ordered = ("Pair", ("Alpha",), ("Beta",))
    cases = [
        ("closed-miss", "Proofs", "Inspect", separate, separate, "yes"),
        ("one-branch-misses-goal", "Proofs", "Inspect", together, left, "terminal"),
        ("all-branches-return", "Proofs", "Inspect", together, None, "yes"),
        ("literal-competitor", "Proofs", "Inspect", pick, ("Result", ("OnlyR",)), "yes"),
        ("avoiding-cycle", "Cycles", "Watch", spin, None, "cycle"),
        ("closed-cycle-guard", "Cycles", "Watch", quiet, quiet, "yes"),
        ("nested-return", "Framed", "RightFirst", nested, returned, "yes"),
        ("returned-root-misses-goal", "Framed", "RightFirst", nested, nested, "terminal"),
        ("cycle-under-frames", "Framed", "RightFirst", ("Envelope", ("Lift", ("Choose",))), None, "cycle"),
        ("deadlock-under-frames", "Framed", "RightFirst", ("Envelope", ("Lift", ("Stuck",))), None, "terminal"),
        ("right-first", "Framed", "RightFirst", ordered, ordered, "yes"),
        ("left-first", "Framed", "LeftFirst", ordered, ordered, "yes"),
        ("two-visited-operands", "Framed", "RightFirst", ("Pair", ("Alpha",), ("Alpha",)), ("Result", ("One",)), "yes"),
        ("three-frames", "Framed", "RightFirst", ("Envelope", nested), ("Envelope", returned), "yes"),
    ]
    library = quoted(cetta.parent / "lib/tcalc_gslt_cek_must.metta")
    header = f"!(import! &self {library})\n"
    export = []
    calls = []
    checks = []

    def queue(label, theory, mode, term, goal, budget, expected):
        source_module, _ = theories[theory]
        selection = f'{quoted(source_module)} {quoted(theory)} LNil (strategy {quoted(mode)}) "Term" {quoted(source(term))}'
        request = "any-value" if goal is None else f"(value {quoted(source(goal))})"
        target = "any-value" if goal is None else f"(value {payload(goal)})"
        program = work / f"{label}.tcalc"
        outcome = work / f"{label}.out"
        reply = work / f"{label}.reply"
        export.append(f'!(tcalc:cek-observe-write (observe (target (value {quoted(source(term))})) '
                      f'(fuel {budget}) (cardinality all) (search raw)) {selection} {quoted(program)})')
        calls.append(f"!(tcalc:cek-must {request} {budget} {selection})")
        checks.append((label, theory, mode, payload(term), target, program, outcome, reply, expected))

    for case in cases:
        queue(*case[:-1], 5000, case[-1])
    written = run(cetta, work, header + "\n".join(export) + "\n", "export")
    if len(written) != len(cases) + 1 or written[0] != "true" or not all(
        line.startswith("(tcalc:gslt-written ") for line in written[1:]
    ):
        raise ValueError(f"an observer program was refused: {written}")
    first_work = {}
    for label, _, _, _, _, program, outcome, _, _ in checks:
        text = run_export(cetta, program, outcome)
        found = re.search(r"\(work (\d+)\) \(finished true\)", text)
        if found is None:
            raise ValueError(f"the generous run of {label} did not finish")
        first_work[label] = int(found[1])
    for case in (cases[0], cases[1], cases[4], cases[8], cases[9]):
        label, theory, mode, term, goal, expected = case
        tip = first_work[label]
        for cap in (1, tip - 1, tip, tip + 1):
            case_label = f"{label}-work-{cap}"
            queue(case_label, theory, mode, term, goal, cap, "pending" if cap < tip else expected)
            program, outcome = checks[-1][5:7]
            amended = (work / f"{label}.tcalc").read_text(encoding="utf-8").replace("(budget 5000)", f"(budget {cap})", 1)
            program.write_text(amended, encoding="utf-8")
            run_export(cetta, program, outcome)
    replies = run(cetta, work, header + "\n".join(calls) + "\n", "answers")
    if len(replies) != len(checks) + 1 or replies[0] != "true":
        raise ValueError("the must observer did not report one result per query")
    for record, reply in zip(checks, replies[1:]):
        record[7].write_text(reply, encoding="utf-8")

    original = checks[0]
    program = work / "removed-miss.tcalc"
    outcome = work / "removed-miss.out"
    lines = original[5].read_text(encoding="utf-8").splitlines()
    missing = [line for line in lines if line.startswith("(rule cek.raw.miss.") and '(ap "Join"' in line]
    if len(missing) != 1:
        raise ValueError("expected one closed Join guard")
    lines.remove(missing[0])
    program.write_text("\n".join(lines) + "\n", encoding="utf-8")
    run_export(cetta, program, outcome)
    checks.append(("removed-miss", *original[1:5], program, outcome, original[7], "altered"))

    frontiers = check_frontiers(cetta, work, module, header)
    manifest = work / "must-cases.sexp"
    manifest.write_text("\n".join(
        f"(case {quoted(label)} {quoted(theory)} {quoted(mode)} {subject} {target} "
        f"{quoted(packets[theory, mode])} {quoted(program)} {quoted(outcome)} {quoted(reply)} {expected})"
        for label, theory, mode, subject, target, program, outcome, reply, expected in checks
    ) + "\n" + frontiers + "\n", encoding="utf-8")
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                    str(tools / "CheckGuardedMust.lean"), str(manifest)], cwd=package, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("--work", type=Path)
    args = parser.parse_args()
    if args.work:
        args.work.mkdir(parents=True, exist_ok=True)
        check(args.cetta.resolve(), args.work.resolve())
    else:
        with tempfile.TemporaryDirectory() as work:
            check(args.cetta.resolve(), Path(work))


if __name__ == "__main__":
    main()
