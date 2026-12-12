#!/usr/bin/env python3
"""Check a live CeTTa generator's value, frame, and publication rules in Lean.

Run after building Mettapedia.GSLT.Compilation.EvaluationNativeRuleTable and
Mettapedia.GSLT.LanguageDef.ModuleSource.Loader in the Lean package.
"""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile


def quoted(value):
    return json.dumps(str(value), ensure_ascii=False)


def capture(cetta, module, keys, theory, directory, *, closed_service=False):
    root = cetta.parent
    program = directory / "value-tables.metta"
    if closed_service:
        control = "(control cek $state $active (closed-root-input $raw $live $service))"
        packet = "(closed-cek $n $es $rs $service)"
        prefix = "(closed-cek "
    else:
        control = "$control"
        packet = "(cek-table $n $es $rs)"
        prefix = "(cek-table "
    program.write_text(
        f'!(import! &self {quoted(root / "lib/tcalc_gslt_cek.metta")})\n'
        f'(= (table $key) (case (tcalc:cek-generate {quoted(module)} {quoted(theory)} LNil (strategy $key))\n'
        f'  (((tcalc:cek-generated (language $n $ts $gs $es $rs) {control} $names $count)\n'
        f'    {packet}) ($reason $reason))))\n'
        + "".join(f'!(table {quoted(key)})\n' for key in keys),
        encoding="utf-8",
    )
    completed = subprocess.run([str(cetta), str(program)], cwd=root,
                               stdout=subprocess.PIPE, text=True)
    if completed.returncode:
        raise ValueError(completed.stdout.strip() or f"CeTTa exited with status {completed.returncode}")
    raw = completed.stdout.splitlines()
    if len(raw) != len(keys) + 1 or raw[0] != "true":
        raise ValueError(f"expected a successful import and one table for each strategy, got {len(raw)} lines")
    files = []
    for index, (key, table) in enumerate(zip(keys, raw[1:])):
        if not table.startswith(prefix):
            raise ValueError(f"{key}: {table}")
        path = directory / f"table-{index}.sexp"
        path.write_text(table, encoding="utf-8")
        files.append(path)
    return files


def lean_source(module, keys, sort, theory, files):
    override = f'(some {quoted(theory)})' if theory else "none"
    source = (
        "import Mettapedia.GSLT.Compilation.EvaluationNativeRuleTable\n"
        "import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader\n"
        "open Mettapedia.GSLT\nopen scoped LanguageDef.ModuleSource.Commands\n"
        f"#module_tree {quoted(module)} as Guest\n"
    )
    for key, path in zip(keys, files):
        source += (
            "#eval show IO Unit from do\n"
            f"  let text ← IO.FS.readFile {quoted(path)}\n"
            "  match Compilation.EvaluationStructuralValues.NativeTable.verify Guest.library Guest.document "
            f"{quoted(key)} {quoted(sort)} text {override} with\n"
            f'  | .ok rows => IO.println ({quoted(key)} ++ " passed (" ++ toString rows ++ " emitted rows)")\n'
            f'  | .error reason => throw (IO.userError ({quoted(key)} ++ ": " ++ reason))\n'
        )
    return source


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("module", type=Path)
    parser.add_argument("sort")
    parser.add_argument("strategies", nargs="+")
    parser.add_argument("--theory", default="", help="explicit qualified theory path")
    parser.add_argument("--lean-setup", type=Path, help="Lean module setup for an independently built proof closure")
    args = parser.parse_args()
    package = Path(__file__).resolve().parents[3] / "lean/mettapedia"
    with tempfile.TemporaryDirectory() as work:
        module = args.module.resolve()
        files = capture(args.cetta.resolve(), module, args.strategies, args.theory, Path(work))
        source = lean_source(module, args.strategies, args.sort, args.theory, files)
        command = ["lake", "env", "lean"]
        if args.lean_setup:
            command.append(f"--setup={args.lean_setup.resolve()}")
        subprocess.run([*command, "--stdin"], cwd=package, input=source, text=True, check=True)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        raise SystemExit(error.returncode) from None
    except (OSError, ValueError) as error:
        raise SystemExit(str(error)) from None
