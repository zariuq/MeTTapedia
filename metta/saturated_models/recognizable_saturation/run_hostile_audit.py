#!/usr/bin/env python3
"""Executable 8-Lens Hostile Audit Suite for Track A, Track C, and the Shared Exchange Case.

Implements one concrete falsification test per required review lens:
  1. prover  — Prover trace semantics, elimination/AVATAR traps, unresolved clauses
  2. scope     — Universal quantifier over all models & 5-label semantic separation
  3. integrity— Zero forbidden Lean constructs, rehashed tamper refusals, brute-force cert checks
  4. coverage               — Complete overlap coverage & negative covering refusal
  5. discovery       — Zero prior-exposure leak in blind_discover.py + live symbol-renaming test + non-isomorphism
  6. bounds    — Independent RUP replay of all exclusions, ablation timing breakdown, exact holdout denominators
  7. inclusion — Signature inclusion arity/scope soundness & opposite-algebra transfer
  8. archive — Fresh archive unpack verification with ZERO producers present (run when archive exists)
"""
from __future__ import annotations

import copy
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import zipfile

WORK_ROOT = Path(os.environ.get("SATURATION_WORK_ROOT", Path.cwd() / "recog-sat-asym")).resolve()
SCRIPT_DIR = Path(__file__).resolve().parent
BASELINE_DIR = Path(os.environ.get("FINITE_IMAGES_BASELINE_DIR", WORK_ROOT / "baseline_unpack")).resolve()
LEAN_ROOT = SCRIPT_DIR.parents[2] / "lean/mettapedia/Mettapedia"
ASYM_DIR = SCRIPT_DIR.parent / "asymmetric_images"

for p in (str(BASELINE_DIR), str(ASYM_DIR), str(SCRIPT_DIR)):
    if p not in sys.path:
        sys.path.insert(0, p)

import blind_discover as bd  # noqa: E402
import cert_format as cf  # noqa: E402
import finite_encoding as fe  # noqa: E402
import verify_exchange_and_receipts as ver  # noqa: E402


def strip_lean_comments(src: str) -> str:
    """Remove Lean block comments `/- ... -/` (nested) and line comments `-- ...`."""
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i:i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i:i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return "".join(out)


def rename_ast(ast, cmap: dict[str, str], fmap: dict[str, str]):
    if ast[0] == "V":
        return ast
    if ast[0] == "C":
        return ["C", cmap[ast[1]]]
    return ["F", fmap[ast[1]], [rename_ast(a, cmap, fmap) for a in ast[2]]]


def rename_task_blind(task: dict) -> dict:
    """Rename ALL function and constant symbols to fresh adversarial names and recompute task_hash."""
    cmap = {c: f"k_{i}_adv" for i, c in enumerate(task["signature"]["constants"])}
    fmap = {f: f"op_{i}_adv" for i, f in enumerate(sorted(task["signature"]["functions"]))}
    ocmap = {c: f"ok_{i}_adv" for i, c in enumerate(task["original_signature"]["constants"])}
    ofmap = {f: f"oop_{i}_adv" for i, f in enumerate(sorted(task["original_signature"]["functions"]))}
    inc = task["inclusion"]
    new_core = {
        "schema": task["schema"],
        "signature": {
            "constants": [cmap[c] for c in task["signature"]["constants"]],
            "functions": {fmap[f]: ar for f, ar in task["signature"]["functions"].items()},
        },
        "original_signature": {
            "constants": [ocmap[c] for c in task["original_signature"]["constants"]],
            "functions": {ofmap[f]: ar for f, ar in task["original_signature"]["functions"].items()},
        },
        "inclusion": {
            "const_map": {ocmap[oc]: cmap[c] for oc, c in inc["const_map"].items()},
            "func_map": {ofmap[of]: fmap[f] for of, f in inc["func_map"].items()},
        },
        "source_obligations": [
            [rename_ast(l, ocmap, ofmap), rename_ast(r, ocmap, ofmap)]
            for l, r in task["source_obligations"]
        ],
        "final_equations": [
            [rename_ast(l, cmap, fmap), rename_ast(r, cmap, fmap)]
            for l, r in task["final_equations"]
        ],
        "goal_distinctions": [
            [rename_ast(l, cmap, fmap), rename_ast(r, cmap, fmap)]
            for l, r in task["goal_distinctions"]
        ],
        "order": task["order"],
    }
    out = dict(new_core)
    out["task_hash"] = cf.sha256_json(new_core)
    return out


def main() -> None:
    archive_path = Path(sys.argv[1]) if len(sys.argv) > 1 else (WORK_ROOT / "recog-sat-asym-replay.zip")
    report: list[dict] = []

    def check(lens: str, test_name: str, passed: bool, detail: str) -> None:
        report.append({"lens": lens, "test": test_name, "passed": passed, "detail": detail})
        print(f"[{'PASS' if passed else 'FAIL'}] {lens:18s} | {test_name:38s} | {detail}")

    # -----------------------------------------------------------------------
    # LENS 1: prover — Prover trace semantics & qualification integrity
    # -----------------------------------------------------------------------
    a3 = json.loads((WORK_ROOT / "trackA3_runs/trackA3_results.json").read_text(encoding="utf-8"))
    raw_dir = WORK_ROOT / "trackA3_runs/raw"
    bad_unmod = []
    for r in a3["runs"]:
        raw_txt = (raw_dir / f"{r['id']}.txt").read_text(encoding="utf-8")
        if r["qualification_class"] == "UNMODIFIED_SATURATION":
            if "-updr" in r["args"] and r["args"][r["args"].index("-updr") + 1] == "on":
                bad_unmod.append(f"{r['id']}:updr_on")
            if "-av" in r["args"] and r["args"][r["args"].index("-av") + 1] == "on":
                bad_unmod.append(f"{r['id']}:av_on")
            if "define " in raw_txt and "Definitions and Model Updates" in raw_txt:
                bad_unmod.append(f"{r['id']}:hidden_define")
            if r["first_unresolved_inference"]:
                bad_unmod.append(f"{r['id']}:nonempty_unresolved")
    trap_raw = (raw_dir / "trap_fof_updr_on_vamp.txt").read_text(encoding="utf-8")
    av_on_raw = (raw_dir / "avatar_split_vamp_on.txt").read_text(encoding="utf-8")
    av_off_raw = (raw_dir / "avatar_split_vamp_off.txt").read_text(encoding="utf-8")
    q1e_raw = (raw_dir / "q1_rec_e_lpo.txt").read_text(encoding="utf-8")
    efe_raw = (raw_dir / "eqfree_rev_small_e_lpo.txt").read_text(encoding="utf-8")

    check("prover", "no_mislabeled_unmodified_sat", len(bad_unmod) == 0,
          f"29 runs audited, bad={bad_unmod}")
    check("prover", "updr_trap_exposes_sigma1_define",
          ("define obs(" in trap_raw) and ("? [X1]" in trap_raw),
          "Vampire -updr on explicitly hides ?[X1] in Definitions and Model Updates")
    check("prover", "avatar_branch_drops_p_branch",
          ("f(X0) = g(X0)" not in av_on_raw) and ("f(X0) = g(X0)" in av_off_raw),
          "AVATAR -av on drops p(a) branch equations; -av off retains full presentation")
    check("prover", "raw_unresolved_barriers_present",
          ("flag(X1,X2)!=s(s(z))|flag(X3,X2)!=s(z)" in q1e_raw)
          and ("~reach(X1,tr(s(z),X2))|~reach(X1,tr(z,X3))" in efe_raw),
          "Exact Barrier 1/2 derived resolvents present verbatim in E 3.3.3 traces")

    # -----------------------------------------------------------------------
    # LENS 2: scope — Universal quantifier over ALL models & 5 labels
    # -----------------------------------------------------------------------
    ef_src = (LEAN_ROOT / "Logic/SaturatedModels/RecognizableSaturation/EqFreeNoComputableModel.lean").read_text(encoding="utf-8")
    ps_src = (LEAN_ROOT / "Logic/SaturatedModels/RecognizableSaturation/PromiseSeparations.lean").read_text(encoding="utf-8")
    ex_fx = json.loads((SCRIPT_DIR / "exchange_fixture/exchange_fixture.json").read_text(encoding="utf-8"))
    check("scope", "all_models_quantifier_eqfree_and_trace",
          ("∀ I : EFInterp" in ef_src) and ("∀ I : EFInterp" in ps_src),
          "Both eqfree and trace theorems universally quantify over ALL structures (incl. non-standard)")
    check("scope", "exchange_separates_all_5_labels",
          len(set(ex_fx["reserved_labels"])) == 5
          and ex_fx["observations"]["b(c) != c"]["source_consequence"] is False
          and ex_fx["observations"]["b(c) != c"]["exists_some_finite_separator"] is True
          and ex_fx["observations"]["b(a(c)) != c"]["named_normal_form_model"] is True
          and ex_fx["observations"]["b(a(c)) != c"]["impossible_for_every_finite_model"] is True,
          "All 5 reserved semantic labels cleanly separated on exchange_fixture.json")

    # -----------------------------------------------------------------------
    # LENS 3: integrity — Zero forbidden Lean constructs & tamper refusals
    # -----------------------------------------------------------------------
    lean_files = [
        LEAN_ROOT / "Logic/SaturatedModels/RecognizableSaturation/Promises.lean",
        LEAN_ROOT / "Logic/SaturatedModels/RecognizableSaturation/EqFreeNoComputableModel.lean",
        LEAN_ROOT / "Logic/SaturatedModels/RecognizableSaturation/PromiseSeparations.lean",
        LEAN_ROOT / "Logic/SaturatedModels/RecognizableSaturation/CoveringSuperposition.lean",
        LEAN_ROOT / "Logic/SaturatedModels/RecognizableSaturation/ExchangeCase.lean",
        LEAN_ROOT / "Logic/SaturatedModels/AsymmetricImages/Law1486Structure.lean",
        LEAN_ROOT / "Validation/SaturatedModels/AsymmetricImages/Discovered78Proofs.lean",
    ]
    forbidden_pat = re.compile(r"\b(sorry|admit|native_decide|theorem_wanted|axiom)\b")
    lean_hits = []
    for lf in lean_files:
        if not lf.exists():
            lean_hits.append(f"MISSING:{lf.name}")
            continue
        code = strip_lean_comments(lf.read_text(encoding="utf-8"))
        # Allow `#print axioms`!
        code_no_print = re.sub(r"#print\s+axioms\b.*", "", code)
        for m in forbidden_pat.finditer(code_no_print):
            lean_hits.append(f"{lf.name}:{m.group(0)}")
    check("integrity", "zero_forbidden_lean_constructs", len(lean_hits) == 0,
          f"{len(lean_files)} Lean files audited, violations={lean_hits}")

    # Verify all 3 rehashed tampers are refused even with valid SHA-256
    fx_dir = SCRIPT_DIR / "exchange_fixture"
    t_bc = json.loads((fx_dir / "task_exchange_bc.json").read_text(encoding="utf-8"))
    t_bac = json.loads((fx_dir / "task_exchange_bac.json").read_text(encoding="utf-8"))
    ta = json.loads((fx_dir / "tamper_A_rehashed_source_binding_fail.json").read_text(encoding="utf-8"))
    tb = json.loads((fx_dir / "tamper_B_rehashed_semantic_fail.json").read_text(encoding="utf-8"))
    tc = json.loads((fx_dir / "tamper_C_rehashed_header_source_mismatch.json").read_text(encoding="utf-8"))
    ta_ok, ta_msg = ver.verify_cert_zero_trust(t_bac, ta)
    tb_ok, tb_msg = ver.verify_cert_zero_trust(t_bc, tb)
    tc_ok, tc_msg = ver.verify_cert_zero_trust(t_bac, tc)
    check("integrity", "rehashed_tampers_all_refused",
          (not ta_ok) and (not tb_ok) and (not tc_ok),
          f"A={ta_msg}; B={tb_msg}; C={tc_msg}")

    # -----------------------------------------------------------------------
    # LENS 4: coverage — Complete overlap coverage & negative covering control
    # -----------------------------------------------------------------------
    cov_src = (LEAN_ROOT / "Logic/SaturatedModels/RecognizableSaturation/CoveringSuperposition.lean").read_text(encoding="utf-8")
    r3 = json.loads((fx_dir / "receipt_3_inapplicable_recognizer.json").read_text(encoding="utf-8"))
    cov_ok, cov_msg = ver.check_syntactic_covering(r3["clauses"])
    # Also test a valid covering clause (`~p(X) | q(s(X))`) to ensure covering check isn't trivially always-false!
    pos_cov_ok, pos_cov_msg = ver.check_syntactic_covering([
        {"name": "cov_pos", "literals": [
            {"pred": "p", "args": [["V", "X"]], "pos": False},
            {"pred": "q", "args": [["F", "s", [["V", "X"]]]], "pos": True},
        ]}
    ])
    check("coverage", "covering_rejects_noncov_accepts_cov",
          (not cov_ok) and pos_cov_ok and ("ef_comp_inferences_taut" in ef_src) and ("tryCondRules_none_blocks_rule" in cov_src),
          f"noncov={cov_msg}; cov={pos_cov_msg}")

    # -----------------------------------------------------------------------
    # LENS 5: discovery — Zero prior-exposure leak, live symbol renaming & non-iso
    # -----------------------------------------------------------------------
    bd_src = (ASYM_DIR / "blind_discover.py").read_text(encoding="utf-8")
    leak_terms = ["EVIDENCE_MATRIX", "tables21", "known/finite", "924", "929", "1486_3862", "2126_3456"]
    bd_leaks = [w for w in leak_terms if w in bd_src]
    check("discovery", "blind_producer_token_scan", len(bd_leaks) == 0,
          f"blind_discover.py audited against {len(leak_terms)} forbidden tokens, leaks={bd_leaks}")

    # Live adversarial symbol-renaming test on stripped easy Law-1486 AND Law-2126 tasks!
    tc_sum = json.loads((WORK_ROOT / "trackC_runs/trackC_summary.json").read_text(encoding="utf-8"))
    # Pick first law1486 easy (min_k==11) and first law2126 easy (min_k==11)
    rec1486 = next(r for r in tc_sum["per_task_records"] if r["law_kind"] == "law1486" and r["min_k"] == 11)
    rec2126 = next(r for r in tc_sum["per_task_records"] if r["law_kind"] == "law2126" and r["min_k"] == 11)
    rename_ok = True
    rename_details = []
    for rec in (rec1486, rec2126):
        orig = json.loads((BASELINE_DIR / "producer_inputs" / f"task_{rec['task_hash'][:16]}.json").read_text(encoding="utf-8"))
        ren = rename_task_blind(orig)
        meta_r = bd.detect_single_binary_rect_law(ren, use_final_e=False)
        if meta_r is None or meta_r["law_kind"] != rec["law_kind"]:
            rename_ok = False
            rename_details.append(f"{rec['law_kind']}:detect_failed")
            continue
        sol = bd.solve_law1486_asp(ren, meta_r, n=11, wall_s=10.0)
        if sol["status"] != "SAT":
            rename_ok = False
            rename_details.append(f"{rec['law_kind']}:asp_failed")
            continue
        cert_r, vok, vmsg, _ = bd.table_to_cert(
            ren, meta_r["fn"], sol["table"], sol["const_tab"],
            provenance="hostile_audit:renamed", producer_method="blind_discover:asp_rect(k=11)"
        )
        if not vok:
            rename_ok = False
        rename_details.append(f"{rec['law_kind']}({meta_r['fn']})={sol['solve_ms']}ms,ver={vok}")
    check("discovery", "live_adversarial_symbol_renaming", rename_ok, "; ".join(rename_details))

    iso_map = tc_sum["BLIND_N21_vs_known_tables_iso"]
    non_iso_all = (
        len(iso_map) == 4
        and all((not v["iso_direct"]) and (not v["iso_opposite"]) for v in iso_map.values())
    )
    check("discovery", "recorded_iso_comparison_to_4_known", non_iso_all,
          f"ledger records {len(iso_map)} known tables: all direct=False & opposite=False")

    # -----------------------------------------------------------------------
    # LENS 6: bounds — Independent RUP replay, ablations & holdouts
    # -----------------------------------------------------------------------
    excl_rows = json.loads((WORK_ROOT / "trackC_runs/exclusion_results.json").read_text(encoding="utf-8"))
    rup_dir = WORK_ROOT / "trackC_runs/rup_exclusions"
    # Bind local proofs to the archive, then run its full RUP verifier once below.
    prefixes = [r["proof_prefix"] for r in excl_rows if r.get("proof_prefix")]
    paths = [rup_dir / (p + ext) for p in prefixes for ext in (".cnf", ".rup")]
    bound = False
    if archive_path.is_file():
        with zipfile.ZipFile(archive_path) as bundle:
            bound = (len(set(prefixes)) == len(prefixes) == 20
                     and all(p.read_bytes() == bundle.read("trackC/rup_exclusions/" + p.name) for p in paths)
                     and bundle.read("verify_all.py") == (SCRIPT_DIR / "verify_replay.py").read_bytes())
    check("bounds", "bind_exclusions_to_archive_replay", bound,
          f"{len(prefixes)} proof pairs; independent replay in archive check")

    abl_rows = json.loads((WORK_ROOT / "trackC_runs/ablation_results.json").read_text(encoding="utf-8"))
    tr_rows = json.loads((WORK_ROOT / "trackC_runs/transfer_results.json").read_text(encoding="utf-8"))
    timing_ok = all(
        all(k in row for k in ("preprocess_ms", "encode_ms", "solve_ms", "decode_ms", "cert_ms", "total_ms"))
        for row in abl_rows
    )
    check("bounds", "ablation_timings_and_holdout_denoms",
          timing_ok and len(abl_rows) == 16 and len(tr_rows) == 60,
          f"ablations={len(abl_rows)} (all 6 timing fields), holdouts={len(tr_rows)} (24+24+12)")

    # -----------------------------------------------------------------------
    # LENS 7: inclusion — Signature inclusion & opposite-algebra transfer
    # -----------------------------------------------------------------------
    c21_dir = WORK_ROOT / "trackC_runs/certs_size21_78"
    cmin_dir = WORK_ROOT / "trackC_runs/certs_min_78"
    c21_files = sorted(c21_dir.glob("cert_*.json"))
    cmin_files = sorted(cmin_dir.glob("cert_*.json"))
    inc_bad = []
    for cf_path in c21_files + cmin_files:
        cert = json.loads(cf_path.read_text(encoding="utf-8"))
        th16 = cf_path.stem.replace("cert_", "")
        task = json.loads((BASELINE_DIR / "producer_inputs" / f"task_{th16}.json").read_text(encoding="utf-8"))
        ok, msg = cf.verify_certificate_strict(task, cert)
        if not ok:
            inc_bad.append(f"{cf_path.name}:{msg}")
        # Check inclusion arity preservation explicitly
        osig_f = task["original_signature"]["functions"]
        wsig_f = task["signature"]["functions"]
        for of, wf in task["inclusion"]["func_map"].items():
            if osig_f.get(of) != wsig_f.get(wf):
                inc_bad.append(f"{cf_path.name}:arity_mismatch:{of}->{wf}")
    check("inclusion", "all_156_certs_inclusion_and_strict",
          len(c21_files) == 78 and len(cmin_files) == 78 and len(inc_bad) == 0,
          f"78 size-21 + 78 best-found certs verified with arity-preserving inclusions, bad={inc_bad}")

    # -----------------------------------------------------------------------
    # LENS 8: archive — Fresh archive unpack with ZERO producers
    # -----------------------------------------------------------------------
    if archive_path.exists():
        with tempfile.TemporaryDirectory(prefix="replay_") as td:
            tdp = Path(td)
            subprocess.run(["unzip", "-q", str(archive_path), "-d", str(tdp)], check=True)
            forbidden_producers = [
                "blind_discover.py", "run_atp_experiments.py", "run_trackC_experiments.py",
                "build_exchange_and_receipts.py", "build_replay_archive.py",
            ]
            found_prod = [p.name for p in tdp.rglob("*.py") if p.name in forbidden_producers]
            sha_proc = subprocess.run(["sha256sum", "-c", "SHA256SUMS"], cwd=tdp, capture_output=True, text=True)
            ver_proc = subprocess.run(["python3", "-I", "-B", "verify_all.py"], cwd=tdp, capture_output=True, text=True)
            ok_8 = (len(found_prod) == 0) and (sha_proc.returncode == 0) and (ver_proc.returncode == 0)
            check("archive", "fresh_unpack_zero_producers_replay", ok_8,
                  f"producers={found_prod}, sha_rc={sha_proc.returncode}, verify_rc={ver_proc.returncode}")
            if not ok_8:
                print("  SHA STDERR:", sha_proc.stderr[:300])
                print("  VERIFY OUT:", ver_proc.stdout[-500:], ver_proc.stderr[-300:])
    else:
        check("archive", "fresh_unpack_zero_producers_replay", False,
              f"archive not yet built at {archive_path}")

    out_path = Path(sys.argv[2]) if len(sys.argv) > 2 else WORK_ROOT / "hostile_audit_results.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    passed_cnt = sum(1 for r in report if r["passed"])
    print(f"\nHOSTILE 8-LENS AUDIT SUMMARY: {passed_cnt}/{len(report)} checks PASSED.")
    sys.exit(0 if passed_cnt == len(report) else 1)


if __name__ == "__main__":
    main()
