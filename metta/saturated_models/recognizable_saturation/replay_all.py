"""Run every check about the clocked problems.

  python3 -I -B replay_all.py WORK [--python-only] [--lean-root DIR]

WORK must be missing or empty; everything that is generated goes there. No prover, solver or MeTTa
program is started: the runs are checked by the Lean kernel, by programs compiled from Lean, and by the
Python programs in these directories. Needed are Python 3.11 or later and, unless --python-only is
given, the Lean project of this repository with its dependencies in place.

The runs that Lean theorems are about are in the repository. The other answers of provers and solvers
are not; `../make_runs.py` makes them, and a check without its answers is reported as skipped.
Each listed Lean theorem may depend on the three standard axioms only; WORK gets the statements.

Not included, because it needs a SAT solver to make 6.9 GB of proofs again: the exclusion of sizes
for Law 1486, ../smallest_models/replay.py.
"""
import argparse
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
        "ExchangeExtension", "HornEquations", "EquationReading", "UniformExtraction", "SecondMachine",
        "PrintedSteps", "FiniteValues", "CandidateLocality", "CandidateEvaluation", "CandidateTable",
        "CandidateInstances", "FiniteDownsets", "ClockedCoding", "AnswerLists", "AnswerPrimrec",
        "SizeOrder", "KnuthBendixOrders", "UnitRewriting", "UnitTables", "PathOrderPrimrec",
        "MissingVariables", "ReadSeparations", "GeneralTerms", "GeneralTriples", "GeneralKBO", "GeneralUnits",
        "GeneralMissing", "GeneralSeparations", "MachineGeneral", "GeneralLifting", "SelectionLifting", "MachineLifting")),
    *(SAT + "AsymmetricImages." + m for m in ("Law1486Graph", "Law1486Cases", "Law1486Sizes", "Law1486Minimum")),
    *("Mettapedia.Tools.Formats.SaturatedModels." + m for m in ("ClauseText", "ActiveTrace", "FileChars"))]
# tasks for the clauses with atoms for values, and the verdict of each
VALUES = {"aliases.p:2": "model", "both-signs.p:2": "model", "exchange-bac.p:2": "excluded",
          "exchange-bac.p:3": "excluded", "exchange-bc.p:2": "model", "squares.json:2": "excluded",
          "squares.json:4": "model", "../clocked_machine/universal.p:2": "excluded", "clock-two-points.p:2": "model",
          "../clocked_machine/nodist.p:2": "excluded"}
SUPER = "Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition."
CASE = SAT + "RecognizableSaturation.ExchangeCase."
LAW = SAT + "AsymmetricImages.Law1486."
GEN = SAT + "RecognizableSaturation."
THEOREMS = [
    *("Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine." + t for t in (
        "Theory.no_computable_answers", "computable_model_iff", "weak_computable_model", "theory_dist_redundant",
        "System.fire_spec", "System.Deterministic.next_of_step", "System.next_of_stuck", "System.step_or_stuck",
        "System.primrec_next", "data_computable",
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
        "Reading.cycle_satisfied_not_stable", "separable_of_tag", "machine2_no_computable", "machine2_facts",
        "Reading.conclusion_sound", "Reading.checkHistory_sound", "Reading.historyCheck_sound",
        "Reading.codeV_satisfies", "Reading.decodeV_satisfies", "Reading.encodeV_iff", "Reading.no_model_of_lratV",
        "Clauses.answer_iff", "Clauses.no_saturation", "Clauses.producesT_eq", "Clauses.evaluateT_eq",
        "Clauses.mem_cutListT_iff", "Clauses.answer_iff_answerT", "Clauses.computable_answerT",
        "Clauses.computablePred_answer", "Clauses.no_saturation_effective", "Clauses.no_saturation_by_size",
        "Clauses.no_saturation_bounded", "Clauses.empty_clause_escape", "Clauses.primrecRel_kboLt",
        "Clauses.code_le_kbo", "Clauses.no_saturation_kbo", "Clauses.no_saturation_kbo_order",
        "Clauses.candidate_ordRule", "Clauses.ordRule_joins", "Clauses.joins_iff_ordNormal", "Clauses.rootStep_sound",
        "Clauses.rootStep_complete", "Clauses.valid_normal", "Clauses.exists_extension", "Clauses.computable_units",
        "Clauses.no_saturation_negative", "Clauses.lpo_uniform", "Clauses.lpoN_code", "Clauses.primrecRel_lpo",
        "Clauses.computable_units_lpo", "Clauses.no_saturation_negative_lpo", "Clauses.producesB_iff_partial",
        "Clauses.candsAt_complete", "Clauses.ruleTD_iff", "Clauses.validM_normal", "Clauses.exists_extensionM",
        "Clauses.computable_noMissing", "Clauses.no_saturation_noMissing", "Clauses.no_saturation_noMissing_lpo",
        "Reading.groundSet_eq", "Reading.theory_of_instances", "Reading.no_saturation_kbo_read",
        "Reading.no_saturation_negative_read", "Reading.no_saturation_noMissing_read",
        "Reading.candidate_not_computable_read")),
    SUPER + "selected_models", SUPER + "negative_selection_models", SUPER + "horn_negative_selection",
    SUPER + "horn_negative_selection_initial", SUPER + "below_cut", SUPER + "candidate_cut_iff", SUPER + "joins_cut_iff",
    SUPER + "candidate_iff_least", SUPER + "joins_iff_normal", SUPER + "normal_below_iff", SUPER + "producesB_iff",
    SUPER + "evaluate_good", SUPER + "evaluate_joins", SUPER + "mem_cutList_iff", SUPER + "instances_joins_iff",
    SUPER + "instances_model",
    *(CASE + t for t in ("conservative", "separation_lost", "no_extension")),
    *(LAW + t for t in ("transport_guarded",)),
    *("Mettapedia.Tools.Formats.SaturatedModels.ClauseText." + t for t in ("parse_iff", "parse_print")),
    *(LAW + t for t in ("net_of_law", "source_of_failure", "table18_law", "minimum1486", "minimum2126",
                        "minimum_of_proofs")),
    *(GEN + "GeneralTerms." + t for t in ("FiniteSig.decodeT_code", "FiniteSig.code_of_decodeT",
                                          "FiniteSig.primrec_valid", "FiniteSig.primrec_code", "FiniteSig.primrec_decodeT",
                                          "FiniteSig.primrec_argList", "FiniteSig.primrec_app",
                                          "FiniteSig.primrec_replaceArgs", "FiniteSig.primrec_subterms",
                                          "FiniteSig.primrec_termInst", "primrec_foldN", "FiniteSig.termPrimrec")),
    *(GEN + "General." + t for t in ("producesT_eq", "evaluateT_eq", "mem_cutListT_iff", "computable_candidate_below",
                                     "computable_candidate_below_finite", "computable_candidate_bounded",
                                     "primrecRel_kboLt", "code_le_kbo", "computable_candidate_kbo",
                                     "computable_candidate_kbo_order", "joins_iff_ordNormal", "rootStep_sound",
                                     "rootStep_complete", "valid_normal", "exists_extension", "computable_units",
                                     "computable_units_finite", "producesB_iff_partial", "candsAt_complete",
                                     "ruleTD_iff", "validM_normal", "exists_extensionM", "computable_noMissing",
                                     "computable_noMissing_finite", "no_saturation_kbo", "no_saturation_negative",
                                     "no_saturation_noMissing", "inst_toV", "groundInstances_eq",
                                     "NoComputableModel.mono", "no_run_kbo", "no_run_noMissing", "inducedSel_spec",
                                     "RedundantNSelInference.of_mem", "NSelSaturated.selSaturated", "no_run_negative",
                                     "no_run_kbo_sel", "no_run_noMissing_sel")),
    *("Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses." + t for t in ("gN_code", "mN_code", "primrec_toG", "primrec_ofG",
                                              "noComputableModel_machine", "no_saturation_noMissing_general",
                                              "no_saturation_negative_general", "noComputableModel_machine_of",
                                              "no_run_kbo_machine", "no_run_negative_machine"))]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("work", type=Path)
    ap.add_argument("--python-only", action="store_true")
    ap.add_argument("--lean-root", type=Path, default=TOP / "lean" / "mettapedia")
    a = ap.parse_args()
    work = a.work.resolve()
    if work.exists() and any(work.iterdir()):
        ap.error("WORK is not empty")
    work.mkdir(parents=True, exist_ok=True)
    lean = a.lean_root.resolve()
    results, skipped = [], []

    def step(name, cmd, cwd, expect, status=0, answers=None):
        """Run one check; `expect` must match the end of the output. Without its `answers` it is skipped."""
        if answers and not (cwd / answers).exists():
            skipped.append(name)
            print(f"--   {name}: skipped, {answers} is not there (make_runs.py)", flush=True)
            return None
        t = time.monotonic()
        p = subprocess.run([str(c) for c in cmd], cwd=cwd, capture_output=True, text=True)
        (work / f"{len(results) + 1:02d}-{re.sub(r'[^a-z0-9]+', '-', name.lower())}.txt").write_text(p.stdout + p.stderr)
        last = (p.stdout.strip().splitlines() or [""])[-1]
        ok = p.returncode == status and re.search(expect, last) is not None
        results.append({"check": name, "ok": ok, "seconds": round(time.monotonic() - t, 1), "last line": last})
        print(f"{'ok  ' if ok else 'FAIL'} {name} ({results[-1]['seconds']} s): {last}", flush=True)
        return p.stdout if ok else None

    py = [sys.executable, "-I", "-B"]
    opt = ["--python-only"] if a.python_only else ["--lean-root", lean]
    step("clocked machine", [*py, "replay.py", *opt], HERE / "clocked_machine", "live run skipped")

    search = HERE / "finite_search" / "out"
    if (search / "search").is_dir():
        shutil.copytree(search / "search", work / "finite_search")
    encoder = [] if a.python_only else ["--encoder", "lake env lean --run Mettapedia/Tools/Formats/SaturatedModels/FiniteModels.lean",
                                        "--encoder-dir", lean]
    step("finite search", [*py, "replay.py", work / "finite_search", *encoder], HERE / "finite_search", r"\b0 with a refusal", answers="out/search")
    for name, where, cmd, expect, answers in (
            ("finite search, alterations", "finite_search", ["test_exact.py"], r"\b0 wrong", "out/search"),
            ("mixed evidence", "mixed", ["check.py"], "", "out/evidence.json"),
            ("mixed evidence, alterations", "mixed", ["test_mixed.py"], r"\b0 wrong", "out/evidence.json"),
            ("quotients", "quotients", ["quotients.py"], r"\b0 not as expected", None),
            ("quotients, alterations", "quotients", ["test_quotients.py"], r"\b0 wrong", None),
            ("unit equations, translation", "unit_equations", ["test_encode.py"], r"\b0 wrong", None),
            ("survey, controls", "horn_survey", ["test_survey.py"], r"\b0 wrong", None),
            ("tables for Law 1486", "../smallest_models", ["check_tables.py"], "11: 68, 18: 10", None)):
        step(name, [*py, *cmd], HERE / where, expect, answers=answers)

    if not a.python_only:
        step("Lean library", ["lake", "build", *MODULES], lean, "Build completed successfully")
        if (search / "values").is_dir():
            shutil.copytree(search / "values", work / "values")
        step("finite search, atoms for values", [*py, "values.py", work / "values", *VALUES, "--lean-root", lean,
             "--expect", *(f"{Path(k).name}={v}" for k, v in VALUES.items())], HERE / "finite_search",
             r"\b0 against the expectation", answers="out/values")
        step("finite search, atoms for values, alterations", [*py, "test_values.py", "--lean-root", lean],
             HERE / "finite_search", r"\b0 wrong", answers="out/values")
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
        ok = p.returncode == 0 and clean == THEOREMS
        results.append({"check": "axioms", "ok": ok, "seconds": round(time.monotonic() - t, 1),
                        "last line": f"{len(clean)} of {len(THEOREMS)} theorems use standard axioms only"})
        print(f"{'ok  ' if ok else 'FAIL'} axioms: {results[-1]['last line']}")
        if p.returncode:
            print(p.stdout[-1500:], p.stderr[-1500:])
    (work / "report.json").write_text(json.dumps(results, indent=1) + "\n")
    bad = [r["check"] for r in results if not r["ok"]]
    print(f"{len(results)} checks, {len(bad)} failed" + (f": {', '.join(bad)}" if bad else "")
          + (f"; {len(skipped)} skipped" if skipped else ""))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
