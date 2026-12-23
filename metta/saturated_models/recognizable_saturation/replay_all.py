"""Check again everything stored about the clocked problems, in one run.

  python3 -I -B replay_all.py WORK [--python-only] [--lean-root DIR] [--manifest FILE]

WORK must be missing or empty; everything that is generated goes there. No prover, solver or MeTTa
program is started: recorded answers are checked by the Lean kernel, by programs compiled from Lean,
and by the Python programs in these directories. Needed are Python 3.11 or later and, unless
--python-only is given, the Lean project of this repository with its dependencies in place.

The Lean statements are printed again and compared with `theorems.txt`, and each may depend on the
three standard axioms only. With --manifest, SHA-256 digests of the listed files are compared first.

Not included, because it needs a SAT solver to make 6.9 GB of proofs again: the exclusion of sizes
for Law 1486, ../smallest_models/replay.py.
"""
import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
TOP = HERE.parents[2]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SAT = "Mettapedia.Logic.SaturatedModels."
MODULES = [
    *(SAT + "RecognizableSaturation." + m for m in (
        "TreeSystems", "ClockedLadder", "ClockedInstances", "ClockedTerms", "ClockedSaturation", "ClauseReading",
        "ClauseVariants", "SelectedSuperposition", "ClauseRun", "FiniteTables", "ClockedReadout",
        "ExchangeExtension", "HornEquations", "EquationReading", "UniformExtraction")),
    *(SAT + "AsymmetricImages." + m for m in ("Law1486Graph", "Law1486Cases", "Law1486Sizes", "Law1486Minimum")),
    *("Mettapedia.Tools.Formats.SaturatedModels." + m for m in ("ClauseText", "ActiveTrace", "FileChars"))]
SUPER = "Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition."
CASE = SAT + "RecognizableSaturation.ExchangeCase."
LAW = SAT + "AsymmetricImages.Law1486."
THEOREMS = [
    *("ClockedMachine." + t for t in (
        "Theory.no_computable_answers", "computable_model_iff", "weak_computable_model", "theory_dist_redundant",
        "finite_model_iff", "Core.separable_of_finite", "data_theory_iff", "entails_sep_iff", "entails_not_sep_iff",
        "independent_of_silent", "readout_iff_forced", "service_silent_infinitely_often", "least_sep_not_computable",
        "models_iff", "machine_no_computable_answers", "machine_ladder", "machine_no_finite_core", "compare_computable",
        "compare_no_finite_core", "parity_finite", "machine_two_models", "no_exhaustion_test", "published_iff_forced",
        "restart_separable", "restart_computable_model", "no_uniform_answer", "no_complete_format", "machine_family",
        "Equations.theory", "encode_equations", "valid_sep_iff", "valid_isFalse_iff", "machine_equations",
        "Clauses.saturated", "Clauses.theory_of_saturation", "Clauses.same_saturation_different_models",
        "Reading.satisfies_input_iff", "Reading.valid_out_iff", "Reading.run_sound",
        "Reading.satisfies_equations_iff", "Reading.equations_read_of_check", "Reading.encode_iff",
        "Reading.no_model_of_lrat", "Reading.satisfies_of_checkTables", "Reading.stable_iff_eval",
        "Reading.cycle_satisfied_not_stable")),
    SUPER + "selected_models",
    *(CASE + t for t in ("conservative", "separation_lost", "no_extension")),
    *(LAW + t for t in ("net_of_law", "source_of_failure", "table18_law", "minimum1486", "minimum2126",
                        "minimum_of_proofs"))]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("work", type=Path)
    ap.add_argument("--python-only", action="store_true")
    ap.add_argument("--lean-root", type=Path, default=TOP / "lean" / "mettapedia")
    ap.add_argument("--manifest", type=Path)
    a = ap.parse_args()
    work = a.work.resolve()
    if work.exists() and any(work.iterdir()):
        ap.error("WORK is not empty")
    work.mkdir(parents=True, exist_ok=True)
    lean = a.lean_root.resolve()
    results = []

    def step(name, cmd, cwd, expect, status=0):
        """Run one check; `expect` must match the end of the output."""
        t = time.monotonic()
        p = subprocess.run([str(c) for c in cmd], cwd=cwd, capture_output=True, text=True)
        (work / f"{len(results) + 1:02d}-{re.sub(r'[^a-z0-9]+', '-', name.lower())}.txt").write_text(p.stdout + p.stderr)
        last = (p.stdout.strip().splitlines() or [""])[-1]
        ok = p.returncode == status and re.search(expect, last) is not None
        results.append({"check": name, "ok": ok, "seconds": round(time.monotonic() - t, 1), "last line": last})
        print(f"{'ok  ' if ok else 'FAIL'} {name} ({results[-1]['seconds']} s): {last}", flush=True)
        return p.stdout if ok else None

    if a.manifest:
        bad = []
        lines = [l.split("  ", 1) for l in a.manifest.read_text().splitlines() if l and not l.startswith("#")]
        for digest, name in lines:
            f = TOP / name
            if not f.is_file() or hashlib.sha256(f.read_bytes()).hexdigest() != digest:
                bad.append(name)
        ok = bool(lines) and not bad
        results.append({"check": "digests", "ok": ok, "different": bad})
        print(f"{'ok  ' if ok else 'FAIL'} digests: {len(lines)} files, {len(bad)} different", *bad[:10], flush=True)

    py = [sys.executable, "-I", "-B"]
    opt = ["--python-only"] if a.python_only else ["--lean-root", lean]
    step("clocked machine", [*py, "replay.py", *opt], HERE / "clocked_machine", "live run skipped")

    shutil.copytree(HERE / "finite_search" / "recorded", work / "finite_search")
    encoder = [] if a.python_only else ["--encoder", "lake env lean --run Mettapedia/Tools/Formats/SaturatedModels/FiniteModels.lean",
                                        "--encoder-dir", lean]
    step("finite search", [*py, "replay.py", work / "finite_search", *encoder], HERE / "finite_search", r"\b0 with a refusal")
    for name, where, cmd, expect in (
            ("finite search, alterations", "finite_search", ["test_exact.py"], r"\b0 wrong"),
            ("mixed evidence", "mixed", ["check.py"], ""),
            ("mixed evidence, alterations", "mixed", ["test_mixed.py"], r"\b0 wrong"),
            ("quotients", "quotients", ["quotients.py"], r"\b0 not as expected"),
            ("quotients, alterations", "quotients", ["test_quotients.py"], r"\b0 wrong"),
            ("unit equations, translation", "unit_equations", ["test_encode.py"], r"\b0 wrong"),
            ("survey, controls and stored results", "horn_survey", ["test_survey.py"], r"\b0 wrong"),
            ("tables for Law 1486", "../smallest_models", ["check_tables.py"], "11: 68, 18: 10")):
        step(name, [*py, *cmd], HERE / where, expect)

    if not a.python_only:
        step("Lean library", ["lake", "build", *MODULES], lean, "Build completed successfully")
        # Compiled afresh: the build does not notice a changed text file.
        out = step("unit equations, file read by the kernel", ["lake", "env", "lean", "-DwarningAsError=true",
                   "Mettapedia/Validation/SaturatedModels/ClockedEquations.lean"], lean, r"Quot\.sound\]$")
        found = re.findall(r"\.(equations_checked|equation_file)' depends on axioms: \[([^\]]*)\]", " ".join((out or "").split()))
        if [n for n, x in found if set(x.split(", ")) <= AXIOMS] != ["equations_checked", "equation_file"]:
            results[-1]["ok"] = False
            print("FAIL unit equations: other axioms than the standard ones")
        audit = work / "Statements.lean"
        audit.write_text("".join(f"import {m}\n" for m in MODULES) + "set_option format.width 110\n"
                         + "".join(f"#check @{t}\n#print axioms {t}\n" for t in THEOREMS))
        t = time.monotonic()
        p = subprocess.run(["lake", "env", "lean", str(audit)], cwd=lean, capture_output=True, text=True)
        out = re.sub(r"^\S*Statements\.lean:\d+:\d+: (info: )?", "", p.stdout, flags=re.M)
        (work / "theorems.txt").write_text(out)
        used = re.findall(r"'(\S+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", out)
        clean = [n for n, x in used if {y.strip() for y in x.split(",") if y.strip()} <= AXIOMS]
        same = (HERE / "theorems.txt").is_file() and (HERE / "theorems.txt").read_text() == out
        ok = p.returncode == 0 and clean == THEOREMS and same
        results.append({"check": "statements and axioms", "ok": ok, "seconds": round(time.monotonic() - t, 1),
                        "last line": f"{len(clean)} of {len(THEOREMS)} theorems use standard axioms only; "
                                     f"statements {'as stored' if same else 'differ from theorems.txt'}"})
        print(f"{'ok  ' if ok else 'FAIL'} statements and axioms: {results[-1]['last line']}")
        if p.returncode:
            print(p.stdout[-1500:], p.stderr[-1500:])
    (work / "report.json").write_text(json.dumps(results, indent=1) + "\n")
    bad = [r["check"] for r in results if not r["ok"]]
    print(f"{len(results)} checks, {len(bad)} failed" + (f": {', '.join(bad)}" if bad else ""))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
