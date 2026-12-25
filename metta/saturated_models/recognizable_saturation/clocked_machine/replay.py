"""Replay the checks of the clocked problems. No prover is needed unless --vampire is given."""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PARTS = ["Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClauseRun",
         "Mettapedia.Logic.SaturatedModels.RecognizableSaturation.PrintedSteps",
         "Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ReadSeparations",
         "Mettapedia.Tools.Formats.SaturatedModels.FileChars"]
THEOREMS = {"ClockedRun": ["clocked_run"],
            "ClockedFamily": ["same_status_three_outcomes", "also_without_dist", "second_machine"],
            "ClockedHistory": ["clocked_history"],
            "ClockedRunModel": ["report_onlySep", "run_candidate_not_computable"]}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(cmd, *, cwd=HERE, status=0, suffix=None):
    proc = subprocess.run(cmd, capture_output=True, text=True, cwd=cwd)
    if proc.returncode != status or (suffix and not proc.stdout.rstrip().endswith(suffix)):
        raise SystemExit(f"status {proc.returncode} for {cmd}: {proc.stderr[-2000:]} {proc.stdout[-2000:]}")
    return proc.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    lean = parser.add_mutually_exclusive_group()
    lean.add_argument("--lean-root", type=Path, default=HERE.parents[3] / "lean/mettapedia",
                      help="built Mettapedia Lean project (defaults to this checkout)")
    lean.add_argument("--python-only", action="store_true", help="skip Lean checks")
    parser.add_argument("--vampire", help="path or name of the Vampire executable")
    args = parser.parse_args()
    py = [sys.executable, "-I", "-B", "-O"]
    run([*py, "gen_universal.py", "--check"])
    for problem, extra, status, count, bad in [
        ("universal.p", [], 0, 17, 0), ("nodist.p", [], 1, 17, 6),
        ("universal.p", ["--other-selection"], 1, 37, 21),
    ]:
        result = run([*py, "check_saturation.py", problem, *extra], status=status,
                     suffix=f"{count} inferences checked, not redundant: {bad}")
        print(result.splitlines()[-1])
    run([*py, "check_saturation.py", "vampire_universal.tptp"], status=2)
    print(run([*py, "check_output.py", "--mutations"]).strip())
    # the inferences printed by a third run with the same options and more printing, replayed one by one
    print(run([*py, "check_history.py", "vampire_universal_history.txt", "universal.p", "vampire_universal.tptp"]).strip())
    print(run([*py, "test_history.py"]).splitlines()[-1])
    if args.python_only:
        print("Lean checks skipped")
    else:
        project = args.lean_root.resolve()
        run(["lake", "build", *PARTS], cwd=project)
        # Compiled afresh, not taken from the build: the build does not notice a changed text file.
        for module, names in THEOREMS.items():
            out = run(["lake", "env", "lean", "-DwarningAsError=true",
                       f"Mettapedia/Validation/SaturatedModels/{module}.lean"], cwd=project)
            text = " ".join(out.split())
            for t in names:
                start = f"'Mettapedia.Validation.SaturatedModels.{module}.{t}' depends on axioms: ["
                if start not in text or not set(text.split(start)[1].split("]")[0].split(", ")) <= AXIOMS:
                    raise SystemExit(f"{t}: {out}")
                print(f"theorem {module}.{t}: standard axioms only")
        # altered histories, witnesses and checkers, each refused for the stated reason
        print(run([*py, str(HERE / "mutate_history.py"), str(project)], cwd=project).splitlines()[-1])
        # altered copies of the separation theorems, each refused inside the named theorem
        print(run([*py, str(HERE / "mutate_separations.py"), str(project)], cwd=project).splitlines()[-1])
        checker = ["lake", "env", "lean", "--run", "Mettapedia/Tools/Formats/SaturatedModels/ClockedProblems.lean"]
        for system in ("machine", "compare", "parity"):
            for k in ("111", "011"):
                name = f"{system}-{k}"
                files = [f"family/{name}.p", f"family/runs/{name}.tptp", f"family/runs/{name}_active.txt"]
                if name == "machine-111":
                    files = ["universal.p", "vampire_universal.tptp", "vampire_universal_active.txt"]
                out = run([*checker, "check", system, k, *(str(HERE / f) for f in files)], cwd=project)
                if out.count(": pass\n") != 4:
                    raise SystemExit(out)
                print(f"{name}: problem, report, active clauses and order pass")
        for problem in sorted((HERE / "out" / "restarts").glob("*.p")):  # there after ../../make_runs.py
            name = problem.stem
            files = [problem, problem.with_name(f"{name}.fixed.txt"), problem.with_name(f"{name}.fixed-trace.txt")]
            out = run([*checker, "check", name, "111", *map(str, files)], cwd=project)
            if out.count(": pass\n") != 4:
                raise SystemExit(out)
            print(f"{name}: problem, report, active clauses and order pass")
        print(run([*py, "test_checks.py", "env", "-C", str(project), *checker]).splitlines()[-1])
    if args.vampire:
        binary = shutil.which(args.vampire)
        if not binary:
            parser.error("Vampire executable not found")
        out = run([Path(binary).resolve(), "--mode", "vampire", "-t", "20", "-m", "3000",
                   "-to", "lpo", "-sp", "frequency", "-s", "11", "-av", "off",
                   "-updr", "off", "-fde", "none", "-bce", "off", "universal.p"])
        saved = (HERE / "vampire_universal.tptp").read_text()
        end = "% SZS output end Definitions and Model Updates."
        if end not in out or out.split(end)[0] != saved.split(end)[0]:
            raise SystemExit("output differs from the checked run; review the new clauses")
        print("live run: same output as the recorded one")
    else:
        print("live run skipped")


if __name__ == "__main__":
    main()
