#!/usr/bin/env python3
"""Check emitted value-root tables, ordered answers and replay against Lean."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from check_native_value_returns import capture, quoted


def metta_list(items):
    result = "LNil"
    for item in reversed(items):
        result = f"(LCons {item} {result})"
    return result


def occurrence(key, tag="at"):
    if isinstance(key, int):
        ordinal, children = key, []
    else:
        ordinal, children = key["ordinal"], key["children"]
    return f"({tag} {ordinal} {metta_list([occurrence(child, 'proof') for child in children])})"


def check_batch(cetta, directory, module, theory, cases):
    library = quoted(cetta.parent / "lib/tcalc_gslt_cek_occurrences.metta")
    selection = f'{quoted(module)} {quoted(theory)} LNil (strategy "Inspect") "Term"'
    source = [f"!(import! &self {library})"]
    expected = ["true"]
    for case in cases:
        term = quoted(case["input"])
        receipts = case["answers"]
        source.append(f"!(tcalc:cek-answers all 4 {selection} {term})")
        values = metta_list([row["value"] for row in receipts])
        expected.append(f"(tcalc:answers {values} exhausted)")
        for row in receipts:
            word = metta_list([occurrence(key) for key in row["word"]])
            source.append(f"!(tcalc:cek-replay {word} {selection} {term})")
            expected.append(f'(tcalc:replayed {row["value"]})')
    batch = directory / "answers-and-replay.metta"
    batch.write_text("\n".join(source) + "\n", encoding="utf-8")
    result = subprocess.run([str(cetta), str(batch)], cwd=cetta.parent,
                            capture_output=True, text=True, timeout=180, check=True)
    lines = result.stdout.splitlines()
    if len(lines) != len(expected):
        raise ValueError(f"{cases[0]['input']}: expected {len(expected)} lines, got {len(lines)}")
    for query, got, want in zip(source, lines, expected):
        if got != want:
            raise ValueError(f"{query}\n  expected {want}\n  received {got}")


def export_premise_query(cetta, directory, module, theory):
    output = directory / "premise-query.tcalc"
    writer = directory / "write-premise-query.metta"
    subject = quoted('"Join"("OnlyL","OnlyR")')
    library = quoted(cetta.parent / "lib/tcalc_gslt_cek.metta")
    selection = f'{quoted(module)} {quoted(theory)} LNil (strategy "Inspect") "Term"'
    writer.write_text(
        f'!(import! &self {library})\n'
        f'!(tcalc:cek-observe-write (observe (modality must) (target (value {subject})) (fuel 5000)) '
        f'{selection} {subject} {quoted(output)})\n',
        encoding="utf-8",
    )
    subprocess.run([str(cetta), str(writer)], cwd=cetta.parent, capture_output=True,
                   text=True, timeout=180, check=True)
    run = subprocess.run([str(cetta), "--lang", "tcalc", str(output)], cwd=cetta.parent,
                         capture_output=True, text=True, timeout=180, check=True)
    outcome = directory / "premise-query.out"
    outcome.write_text(run.stdout, encoding="utf-8")
    return output, outcome


def check_family(cetta, directory, tools, family):
    examples = tools.parent / "examples/evaluation"
    package = tools.parents[2] / "lean/mettapedia"
    if family == "linear":
        checker = "CheckNativeRootFallback.lean"
        modules = [("ValueRootPatterns", "Palette", ["Inspect"]),
                   ("LocalEvaluationWords", "data.Before", ["TryTick", "DefaultTick"])]
    elif family == "nonlinear":
        checker = "CheckNonlinearRootFallback.lean"
        modules = [("NonlinearValueRoots", "Repeated", ["Inspect"])]
    else:
        checker = "CheckClosedPremiseRoots.lean"
        modules = [("PremiseValueRoots", "Proofs", ["Inspect"])]
    files = []
    for module, theory, keys in modules:
        folder = directory / module
        folder.mkdir()
        files.extend(capture(cetta, examples / f"{module}.module", keys, theory, folder,
                             closed_service=family == "premises"))
    if family == "premises":
        files.extend(export_premise_query(cetta, directory, examples / "PremiseValueRoots.module", "Proofs"))
    cases_file = directory / f"{family}-receipts.json"
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run", str(tools / checker),
                    *map(str, files), str(cases_file)], cwd=package, check=True)
    cases = json.loads(cases_file.read_text(encoding="utf-8"))
    module, theory, _ = modules[0]
    for i in range(0, len(cases), 8):
        check_batch(cetta, directory, examples / f"{module}.module", theory, cases[i:i + 8])
    replays = sum(len(c["answers"]) for c in cases)
    print(f"PASS: {family}, {len(cases)} public ordered answer queries and {replays} native replays", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("--family", choices=["linear", "nonlinear", "premises"], help="run one value-root family")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        for family in ([args.family] if args.family else ["linear", "nonlinear", "premises"]):
            check_family(args.cetta.resolve(), Path(work), Path(__file__).resolve().parent, family)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        raise SystemExit(str(error)) from None
    except subprocess.CalledProcessError as error:
        raise SystemExit(error.stderr or error.returncode) from None
