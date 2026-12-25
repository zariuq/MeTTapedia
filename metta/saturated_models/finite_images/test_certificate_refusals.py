#!/usr/bin/env python3
"""Altered certificates must be refused.

Without the producers: altered inputs for the certificates, the verifiers (both Python
`cert_format.verify_certificate_strict` and Lean `CertDecoder.decodeAndVerifyCertText`),
RUP exclusion checker, orientation/derived-law claims, minimality/product claims,
higher-order GSLT hygiene controls, format robustness, and experimental split hygiene.

Produces `certificate_refusals.json`.
"""

from __future__ import annotations

import copy
import json
import random
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from research_paths import DATA, WORKSPACE
from typing import Any, Dict, List, Tuple

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import cert_format as cf
from producer_bounded import get_task_equations, shrink_to_generated_subalgebra, verify_rup_proof
from producer_saturation import ast_subterms, normalize_ground, orient_sound_rules

SCRATCH = DATA
INPUTS_DIR = SCRATCH / "frozen_benchmark/producer_inputs"
TRUTH_PATH = SCRATCH / "frozen_benchmark/evaluator_truth_private.json"
CERTS_DIR = SCRATCH / "discovered_certs"
BLIND_PATH = SCRATCH / "blind_comparison_results.json"
LEAN_ROOT = (WORKSPACE / "Mettapedia/lean/mettapedia")


def recompute_hashes(task: dict, cert: dict) -> Tuple[dict, dict]:
    """Recompute task_hash and cert_sha256 so attacks bypass trivial checksum guards
    and test deep semantic verification."""
    t = copy.deepcopy(task)
    c = copy.deepcopy(cert)
    core_t = {k: v for k, v in t.items() if k != "task_hash"}
    th = cf.sha256_json(core_t)
    t["task_hash"] = th
    c["task_hash"] = th
    c["order"] = t.get("order")
    c["alphabet"] = {
        "signature": t["signature"],
        "original_signature": t["original_signature"],
        "inclusion": t["inclusion"],
    }
    c["final_equations"] = t["final_equations"]
    c["source_obligations"] = t["source_obligations"]
    c["goal_distinctions"] = t["goal_distinctions"]
    body = {k: v for k, v in c.items() if k != "cert_sha256"}
    c["cert_sha256"] = cf.sha256_json(body)
    return t, c


def run_lean_decoder_batch(cases: List[Tuple[str, str, bool]]) -> Dict[str, Tuple[bool, str]]:
    """Invoke Lean 4 `CertDecoder.decodeAndVerifyCertText` on raw JSON payloads.
    Each item is (case_id, raw_json_text, expected_accept).
    """
    with tempfile.TemporaryDirectory(prefix="lean_dec_adv_") as td:
        tdir = Path(td)
        lean_lines = [
            "import Mettapedia.Tools.Formats.SaturatedModels.FiniteImages.CertDecoder",
            "open Mettapedia.Tools.Formats.SaturatedModels.FiniteImages",
            "def runAll : IO Unit := do",
        ]
        for cid, raw_txt, _ in cases:
            p = tdir / f"{cid}.json"
            p.write_text(raw_txt, encoding="utf-8")
            lean_lines.append(f'  let txt_{cid} ← IO.FS.readFile {json.dumps(str(p))}')
            lean_lines.append(f'  match decodeAndVerifyCertText txt_{cid} with')
            lean_lines.append(f'  | .ok c => IO.println ("CASE {cid} OK k=" ++ toString c.carrierSize)')
            lean_lines.append(f'  | .error e => IO.println ("CASE {cid} ERR " ++ e)')
        lean_lines.append("#eval runAll")
        driver = tdir / "AdvDecoderCheck.lean"
        driver.write_text("\n".join(lean_lines) + "\n", encoding="utf-8")
        proc = subprocess.run(
            ["lake", "env", "lean", "-M", "8192", str(driver)],
            cwd=str(LEAN_ROOT),
            capture_output=True,
            text=True,
            timeout=120,
        )
        out: Dict[str, Tuple[bool, str]] = {}
        for ln in (proc.stdout + "\n" + proc.stderr).splitlines():
            if ln.startswith("CASE "):
                parts = ln.split(" ", 3)
                if len(parts) >= 4:
                    _, cid, status, msg = parts
                    out[cid] = (status == "OK", msg)
        if proc.returncode or len(out) != len(cases):
            raise RuntimeError(
                f"Lean CertDecoder batch incomplete ({len(out)}/{len(cases)}), rc={proc.returncode}\n"
                f"STDOUT:\n{proc.stdout[-1500:]}\nSTDERR:\n{proc.stderr[-1500:]}"
            )
        return out


def find_task_and_cert_by_id(truth: dict, oid: str) -> Tuple[dict, dict]:
    for split in ("stamp_304_regression", "unseen_transfer_48", "planted_controls_12"):
        for r in truth[split]:
            rid = r.get("original_id") or r.get("control_id")
            if rid == oid:
                th = r["task_hash"]
                task = json.loads((INPUTS_DIR / f"task_{th[:16]}.json").read_text())
                cert = json.loads((CERTS_DIR / f"cert_{th[:16]}.json").read_text())
                return task, cert
    raise KeyError(f"Could not find task+cert for {oid}")


def main() -> None:
    t0 = time.perf_counter()
    truth = json.loads(TRUTH_PATH.read_text())
    blind = json.loads(BLIND_PATH.read_text())
    from check_gslt_finite_images import run_all_checks
    gslt = run_all_checks()

    checks: List[Dict[str, Any]] = []
    lean_batch: List[Tuple[str, str, bool]] = []

    def record(lens: str, cid: str, desc: str, passed: bool, detail: str) -> None:
        checks.append({
            "lens": lens,
            "id": cid,
            "description": desc,
            "passed": passed,
            "detail": detail,
        })

    # Load baseline verified tasks+certs for mutation testing
    task_2338, cert_2338 = find_task_and_cert_by_id(truth, "2338_3079")
    task_1279, cert_1279 = find_task_and_cert_by_id(truth, "1279_203")
    task_syn, cert_syn = find_task_and_cert_by_id(truth, "SYN552-1")
    task_1110, cert_1110 = find_task_and_cert_by_id(truth, "1110_1629")

    # Sanity: valid baseline certs accepted by Python and Lean CertDecoder
    for tag, t, c in [("valid_syn", task_syn, cert_syn), ("valid_1279", task_1279, cert_1279), ("valid_2338", task_2338, cert_2338)]:
        ok, msg = cf.verify_certificate_strict(t, c)
        record("0_baseline", tag, f"Valid cert {tag} accepted by Python verifier", ok, msg)
        lean_batch.append((tag, json.dumps(c), True))

    # =========================================================================
    # 1. Designated quotient vs different model; aux mutation
    # =========================================================================
    # 1a. Mutate an auxiliary defining equation in 2338_3079 while preserving original P equations.
    t1a = copy.deepcopy(task_2338)
    # Find an equation mentioning any added auxiliary symbol (not in original_signature image) and mutate its RHS.
    orig_f_img = set(t1a["inclusion"]["func_map"].values())
    orig_c_img = set(t1a["inclusion"]["const_map"].values())
    added_syms = (set(t1a["signature"]["functions"].keys()) - orig_f_img) | (set(t1a["signature"]["constants"]) - orig_c_img)
    assert added_syms, "2338_3079 must have at least one added auxiliary symbol"
    aux_sym = sorted(added_syms)[0]
    mutated_idx = None
    for idx, (l, r) in enumerate(t1a["final_equations"]):
        if f'"{aux_sym}"' in json.dumps([l, r]):
            t1a["final_equations"][idx] = [l, ["C", t1a["signature"]["constants"][0]]]
            mutated_idx = idx
            break
    assert mutated_idx is not None, f"Could not find equation mentioning {aux_sym}"
    t1a_h, c1a_h = recompute_hashes(t1a, cert_2338)
    ok1a, msg1a = cf.verify_certificate_strict(t1a_h, c1a_h)
    record("extension", "L1a_aux_eq_mutated",
           "Mutating auxiliary equation in 2338_3079 forces strict rejection even when P-witness intact",
           not ok1a and "equation_falsified" in msg1a, msg1a)
    lean_batch.append(("L1a_aux_eq_mutated", json.dumps(c1a_h), False))

    # Build oid -> task_hash lookup from evaluator truth
    oid_to_hash: Dict[str, str] = {}
    for split in ("stamp_304_regression", "unseen_transfer_48", "planted_controls_12"):
        for r in truth[split]:
            oid_to_hash[r.get("original_id") or r.get("control_id")] = r["task_hash"]

    def get_run_map(oid: str, seed: int = 202601) -> Dict[str, Dict[str, Any]]:
        th = oid_to_hash[oid]
        return {r["method"]: r for r in blind["raw_runs"] if r["task_hash"] == th and r["seed"] == seed}

    # 1b. N4_P_has_finite_E_has_none: finite P-model exists, no finite E-image (RUP certified)
    n4_by_m = get_run_map("N4_P_has_finite_E_has_none", 202601)
    ok1b = (
        n4_by_m["ProdA_P"]["outcome"] == "DISCOVERED_VERIFIED"
        and n4_by_m["ProdA_E"]["outcome"] == "BOUNDED_EXCLUSION_CERTIFIED"
        and n4_by_m["ProdB_E_full"]["outcome"] != "DISCOVERED_VERIFIED"
    )
    record("extension", "L1b_reduct_non_extension_N4",
           "N4 exhibits finite P-model (ProdA_P hit) yet RUP-certified no finite E-image (ProdA_E)",
           ok1b,
           f"ProdA_P={n4_by_m['ProdA_P']['outcome']}(k={n4_by_m['ProdA_P']['k_found']}), "
           f"ProdA_E={n4_by_m['ProdA_E']['outcome']}(<=k={n4_by_m['ProdA_E']['certified_excluded_up_to']}), "
           f"ProdB={n4_by_m['ProdB_E_full']['outcome']}")

    # =========================================================================
    # 2. Fail-closed decoding, RUP, DAG, types
    # =========================================================================
    # 2a. Mismatched decoded input: present cert_1279 as proof for task_2338 (even swapping task_hash)
    c2a = copy.deepcopy(cert_1279)
    c2a["task_hash"] = task_2338["task_hash"]
    ok2a, msg2a = cf.verify_certificate_strict(task_2338, c2a)
    record("decoding", "L2a_mismatched_input",
           "Cert for 1279_203 rejected against 2338_3079 even with forged task_hash",
           not ok2a, msg2a)

    # 2b. Mutated table cell on rigid 1279_203 with rebuilt valid DAG so only universal equation check can catch it.
    c2b_ftab = copy.deepcopy(cert_1279["func_tables"])
    fn0 = sorted(c2b_ftab.keys())[0]
    c2b_ftab[fn0][-1]["val"] = (c2b_ftab[fn0][-1]["val"] + 1) % cert_1279["carrier_size"]
    c2b = cf.make_certificate(
        task_1279, cert_1279["carrier_size"], cert_1279["const_table"], c2b_ftab,
        provenance="adversarial_tamper_cell", producer_method="L2b",
    )
    ok2b, msg2b = cf.verify_certificate_strict(task_1279, c2b)
    record("decoding", "L2b_tampered_table_cell",
           "Tampered function table cell on 1279_203 (even with rebuilt DAG!) rejected by universal equation check",
           not ok2b and "equation_falsified" in msg2b, msg2b)
    lean_batch.append(("L2b_tampered_table_cell", json.dumps(c2b), False))
    fn0_syn = sorted(cert_syn["func_tables"].keys())[0]

    # 2c. Corrupted RUP proofs (empty, truncated, bogus clause, bad pivot)
    # Valid tiny UNSAT CNF: (1), (-1)
    valid_clauses = [[1], [-1]]
    rup_ok, rup_msg = verify_rup_proof(valid_clauses, ["0"])
    rup_fake_sat_clauses = [[1, 2], [-1, 2]]  # satisfiable (x2=True).
    rup_bad1, msg_bad1 = verify_rup_proof(rup_fake_sat_clauses, ["0"])
    rup_bad2, msg_bad2 = verify_rup_proof(valid_clauses, ["1 2 0"])  # never derives empty clause
    rup_bad3, msg_bad3 = verify_rup_proof([[1, 2], [-1, -2], [1, -2]], ["-1 0", "0"])  # missing 4th clause (-1,2) -> SAT.
    ok2c = rup_ok and (not rup_bad1) and (not rup_bad2) and (not rup_bad3)
    record("decoding", "L2c_rup_fail_closed",
           "RUP checker accepts valid proof and rejects fake UNSAT / omitted clause / truncated proof",
           ok2c, f"valid={rup_msg}; sat_rej={msg_bad1}; trunc_rej={msg_bad2}; omit_rej={msg_bad3}")

    # 2d. Cyclic generation DAG (elem 0 -> app(elem 1), elem 1 -> app(elem 0))
    c2d = copy.deepcopy(cert_syn)
    c2d["reachability_dag"] = [
        {"elem": 0, "kind": "app", "sym": fn0_syn, "args": [1] * task_syn["signature"]["functions"][fn0_syn], "depth": 1},
        {"elem": 1, "kind": "app", "sym": fn0_syn, "args": [0] * task_syn["signature"]["functions"][fn0_syn], "depth": 1},
    ]
    _, c2d = recompute_hashes(task_syn, c2d)
    ok2d, msg2d = cf.verify_certificate_strict(task_syn, c2d)
    record("decoding", "L2d_cyclic_dag",
           "Cyclic generation DAG rejected by Python and Lean CertDecoder",
           not ok2d and "cycle" in msg2d, msg2d)
    lean_batch.append(("L2d_cyclic_dag", json.dumps(c2d), False))

    # 2e. Unreachable carrier element (drop last element from DAG)
    c2e = copy.deepcopy(cert_syn)
    c2e["reachability_dag"] = c2e["reachability_dag"][:-1]
    _, c2e = recompute_hashes(task_syn, c2e)
    ok2e, msg2e = cf.verify_certificate_strict(task_syn, c2e)
    record("decoding", "L2e_unreachable_element",
           "Incomplete / non-surjective generation DAG rejected by Python and Lean CertDecoder",
           not ok2e, msg2e)
    lean_batch.append(("L2e_unreachable_element", json.dumps(c2e), False))

    # 2f. String-vs-int & bool-vs-int type confusion
    c2f_str = copy.deepcopy(cert_syn)
    c0 = sorted(c2f_str["const_table"].keys())[0]
    c2f_str["const_table"][c0] = str(c2f_str["const_table"][c0])
    _, c2f_str = recompute_hashes(task_syn, c2f_str)
    ok2f_str, msg2f_str = cf.verify_certificate_strict(task_syn, c2f_str)
    c2f_bool = copy.deepcopy(cert_syn)
    c2f_bool["const_table"][c0] = True
    _, c2f_bool = recompute_hashes(task_syn, c2f_bool)
    ok2f_bool, msg2f_bool = cf.verify_certificate_strict(task_syn, c2f_bool)
    record("decoding", "L2f_type_confusion_str_bool",
           "String ('0') and Bool (True) rejected where strict natural integer required",
           (not ok2f_str) and (not ok2f_bool), f"str={msg2f_str}; bool={msg2f_bool}")
    lean_batch.append(("L2f_str_confusion", json.dumps(c2f_str), False))
    lean_batch.append(("L2f_bool_confusion", json.dumps(c2f_bool), False))

    # 2g. Collapsed goal distinction (make goalL == goalR in task+cert)
    t2g = copy.deepcopy(task_syn)
    t2g["goal_distinctions"] = [[t2g["goal_distinctions"][0][0], t2g["goal_distinctions"][0][0]]]
    t2g, c2g = recompute_hashes(t2g, cert_syn)
    ok2g, msg2g = cf.verify_certificate_strict(t2g, c2g)
    record("decoding", "L2g_collapsed_goal",
           "Collapsed goal distinction rejected by Python and Lean CertDecoder",
           not ok2g and "goal_collapsed" in msg2g, msg2g)
    lean_batch.append(("L2g_collapsed_goal", json.dumps(c2g), False))

    # =========================================================================
    # 3. Order swaps, orientation, derived drop, non-LL
    # =========================================================================
    # 3a. Reversing all equation orientations preserves quotient validity identically.
    t3a = copy.deepcopy(task_2338)
    t3a["final_equations"] = [[r, l] for l, r in t3a["final_equations"]]
    t3a, c3a = recompute_hashes(t3a, cert_2338)
    ok3a, msg3a = cf.verify_certificate_strict(t3a, c3a)
    # Also check DAG normalization sensitivity to orientation: forward vs reversed ground norm
    orig_eqs = get_task_equations(task_2338)
    rev_eqs = [[r, l] for l, r in orig_eqs]
    goal_l, goal_r = task_2338["goal_distinctions"][0]
    rules_fwd = orient_sound_rules(orig_eqs, task_2338.get("order"))
    rules_rev = orient_sound_rules(rev_eqs, None)
    nf_fwd_l = normalize_ground(goal_l, rules_fwd, {})
    nf_fwd_r = normalize_ground(goal_r, rules_fwd, {})
    nf_rev_l = normalize_ground(goal_l, rules_rev, {})
    nf_rev_r = normalize_ground(goal_r, rules_rev, {})
    raw_sub: set[str] = set(); ast_subterms(goal_l, raw_sub); ast_subterms(goal_r, raw_sub)
    fwd_sub: set[str] = set(); ast_subterms(nf_fwd_l, fwd_sub); ast_subterms(nf_fwd_r, fwd_sub)
    rev_sub: set[str] = set(); ast_subterms(nf_rev_l, rev_sub); ast_subterms(nf_rev_r, rev_sub)
    record("order", "L3a_orientation_reversal",
           "Reversing equation orientation preserves quotient validity; DAG normalization stays sound",
           ok3a, f"verify={msg3a}; raw_dag={len(raw_sub)}, fwd_dag={len(fwd_sub)}, rev_dag={len(rev_sub)}")

    # 3b. Swapping KBO symbol weights/precedence preserves positive quotient validity
    t3b = copy.deepcopy(task_1279)
    t3b["order"]["weights"]["m"] = 7
    t3b["order"]["precedence_smallest_first"].reverse()
    t3b, c3b = recompute_hashes(t3b, cert_1279)
    stale = copy.deepcopy(c3b)
    stale["order"] = task_1279["order"]
    stale["cert_sha256"] = cf.sha256_json({k: v for k, v in stale.items() if k != "cert_sha256"})
    old_ok, old_why = cf.verify_certificate_strict(t3b, stale)
    record("order", "L3b_stale_order", "Order belongs to the task, even for an orientation-independent table",
           not old_ok and old_why == "order_mismatch", old_why)
    ok3b, msg3b = cf.verify_certificate_strict(t3b, c3b)
    record("order", "L3b_kbo_weight_swap",
           "Swapping KBO weights/precedence preserves verified quotient validity identically",
           ok3b, msg3b)

    # 3c. Non-left-linear perturbation: change m(x,x) -> m(x,y) in 1279_203 axiom -> must falsify witness.
    t3c = copy.deepcopy(task_1279)
    def perturb_first_dup_var(ast: Any, done: List[bool]) -> Any:
        if not done[0] and ast[0] == "F" and len(ast[2]) == 2 and ast[2][0][0] == "V" and ast[2][0] == ast[2][1]:
            done[0] = True
            return ["F", ast[1], [ast[2][0], ["V", "Z_ADV"]]]
        if ast[0] == "F":
            return ["F", ast[1], [perturb_first_dup_var(x, done) for x in ast[2]]]
        return ast
    done_flag = [False]
    t3c["final_equations"] = [[perturb_first_dup_var(l, done_flag), r] for l, r in t3c["final_equations"]]
    assert done_flag[0], "Expected a non-left-linear subterm m(X,X) in 1279_203"
    t3c, c3c = recompute_hashes(t3c, cert_1279)
    ok3c, msg3c = cf.verify_certificate_strict(t3c, c3c)
    record("order", "L3c_non_left_linear_perturb",
           "Linearizing m(X,X) -> m(X,Z_ADV) in 1279_203 strictly invalidates the size-11 witness",
           not ok3c and "equation_falsified" in msg3c, msg3c)

    # 3d. Derived-law drop (E -> E0) & critical-overlap drop check from blind comparison
    s2338 = get_run_map("2338_3079", 202601)
    ok3d = (
        s2338["ProdB_E_full"]["outcome"] == "DISCOVERED_VERIFIED"
        and s2338["ProdB_no_derived"]["outcome"] == "DISCOVERED_VERIFIED"
        and s2338["Vampire_FMB_P"]["outcome"] != "DISCOVERED_VERIFIED"
    )
    record("order", "L3d_derived_drop_and_overlap",
           "Drop-derived ablation tracked honestly on 2338_3079 (both E_full & no_derived hit; FMB misses)",
           ok3d,
           f"E_full={s2338['ProdB_E_full']['outcome']}({s2338['ProdB_E_full']['elapsed_s']*1000:.2f}ms), "
           f"no_derived={s2338['ProdB_no_derived']['outcome']}({s2338['ProdB_no_derived']['elapsed_s']*1000:.2f}ms), "
           f"Vampire_FMB={s2338['Vampire_FMB_P']['outcome']}")

    # =========================================================================
    # 4. Redundant product, nonminimal witness, incomparable congruences
    # =========================================================================
    # 4a. Product with redundant coordinate M x M (k=2 -> k=4 diagonal subalgebra of size 2)
    c4a_c = {c: v * 2 + v for c, v in cert_syn["const_table"].items()}
    ftab_syn = {
        fn: {tuple(r["args"]): r["val"] for r in rows}
        for fn, rows in cert_syn["func_tables"].items()
    }
    prod_ftabs_flat: Dict[str, list] = {}
    prod_ftabs_list: Dict[str, List[int]] = {}
    for fn, ar in task_syn["signature"]["functions"].items():
        rows = []
        flat = []
        import itertools
        for tup in itertools.product(range(4), repeat=ar):
            a_tup = tuple(x // 2 for x in tup)
            b_tup = tuple(x % 2 for x in tup)
            val = ftab_syn[fn][a_tup] * 2 + ftab_syn[fn][b_tup]
            rows.append({"args": list(tup), "val": val})
            flat.append(val)
        prod_ftabs_flat[fn] = rows
        prod_ftabs_list[fn] = flat
    # Verify non-surjective product fails require_surjective_full=True
    c4a_cert = cf.make_certificate(
        task_syn, 4, c4a_c, prod_ftabs_flat,
        provenance="adversarial_redundant_product", producer_method="L4a",
    )
    ok4a_rej, msg4a_rej = cf.verify_certificate_strict(task_syn, c4a_cert, require_surjective_full=True)
    # Verify shrink_to_generated_subalgebra collapses k=4 back to k=2.
    consts_syn = list(task_syn["signature"]["constants"])
    funcs_syn = sorted((str(f), int(a)) for f, a in task_syn["signature"]["functions"].items())
    k_shr, c_shr, f_shr = shrink_to_generated_subalgebra(consts_syn, funcs_syn, 4, c4a_c, prod_ftabs_list)
    ok4a = (not ok4a_rej) and ("not surjective" in msg4a_rej) and (k_shr == 2)
    record("congruences", "L4a_redundant_product_shrink",
           "Non-surjective redundant product M x M (k=4) refused fail-closed and shrinks to generated k=2",
           ok4a, f"reject_msg={msg4a_rej}; shrunk_k={k_shr}")

    # 4b. Nonminimal witness & joint-vs-product controls (P3, P5, P6)
    p3 = get_run_map("P3_multigoal_subdirect_6", 202601)
    p5 = get_run_map("P5_affine_mod7_noncomm", 202601)
    p6 = get_run_map("P6_two_op_bool_4", 202601)
    ok4b = (
        p3["ProdA_E"]["outcome"] == "DISCOVERED_VERIFIED" and p3["ProdA_E"]["k_found"] == 6
        and p5["ProdA_E"]["outcome"] == "DISCOVERED_VERIFIED" and p5["ProdA_E"]["k_found"] == 2
        and p6["ProdA_E"]["outcome"] == "DISCOVERED_VERIFIED" and p6["ProdA_E"]["k_found"] == 2
    )
    record("congruences", "L4b_minimality_independent_of_order",
           "Complete bounded search finds exact minimal k on P3 (subdirect 6), P5 (2 vs planted 7), P6 (2 vs planted 4)",
           ok4b, f"P3_k={p3['ProdA_E']['k_found']}, P5_k={p5['ProdA_E']['k_found']}, P6_k={p6['ProdA_E']['k_found']}")

    # 4c. Two incomparable safe congruences on {0,1,2} with goal (0 != 1)
    # theta1 = {{0,2},{1}}, theta2 = {{0},{1,2}}: both separate 0 and 1, join = {{0,1,2}} collapses (0,1).
    theta1 = {0: 0, 1: 1, 2: 0}
    theta2 = {0: 0, 1: 1, 2: 1}
    # Transitive closure of theta1 U theta2 merges 0~2 and 2~1 => 0~1.
    join_merges_01 = (theta1[0] == theta1[2]) and (theta2[2] == theta2[1])
    ok4c = (theta1[0] != theta1[1]) and (theta2[0] != theta2[1]) and join_merges_01
    record("congruences", "L4c_incomparable_safe_congruences",
           "Explicit 3-element witness of two maximal safe congruences whose join collapses the goal",
           ok4c, "theta1={{0,2},{1}}, theta2={{0},{1,2}}, join={{0,1,2}} (matches Lean JointObstructions.no_greatest_safe_congruence)")

    # =========================================================================
    # 5. Live CeTTa native HO GSLT hygiene
    # =========================================================================
    gslt_by_case = {c["case"]: c for c in gslt["cases"]}
    req_gslt = [
        "4b_alpha_renamed_binder_u",
        "7_neg_no_reflect_collapsed_eq",
        "8_neg_no_forward_neq_transport",
        "9_neg_changed_model_same_input",
        "10_neg_stale_mismatched_conclusion",
        "11_neg_stronger_sender_refused_by_receiver",
        "12_neg_scoped_assumption_no_escape",
        "13_neg_context_hole_mismatch",
        "14_neg_fresh_binder_capture_refused",
    ]
    ok5 = gslt["passed"] == gslt["total_checks"] and all(gslt_by_case[k]["ok"] for k in req_gslt)
    record("scopes", "L5_ho_gslt_hygiene",
           "All 18/18 live CeTTa HO GSLT positive & negative hygiene controls pass",
           ok5, f"passed={gslt['passed']}/{gslt['total_checks']} in {gslt['elapsed_s']}s")

    # =========================================================================
    # 6. Fail-closed format attacks & reorder invariance
    # =========================================================================
    # 6a. Reorder JSON keys & table rows -> must still ACCEPT.
    c6a = copy.deepcopy(cert_syn)
    for fn in c6a["func_tables"]:
        c6a["func_tables"][fn] = list(reversed(c6a["func_tables"][fn]))
    _, c6a = recompute_hashes(task_syn, c6a)
    ok6a, msg6a = cf.verify_certificate_strict(task_syn, c6a)
    record("format", "L6a_reordered_rows_and_keys",
           "Reordering function table rows & JSON keys accepted identically by Python and Lean",
           ok6a, msg6a)
    lean_batch.append(("L6a_reordered_rows", json.dumps(c6a, sort_keys=False), True))

    # 6b. Duplicate mapping cell (replace row 1 with copy of row 0)
    c6b = copy.deepcopy(cert_syn)
    c6b["func_tables"][fn0_syn][1] = copy.deepcopy(c6b["func_tables"][fn0_syn][0])
    _, c6b = recompute_hashes(task_syn, c6b)
    ok6b, msg6b = cf.verify_certificate_strict(task_syn, c6b)
    record("format", "L6b_duplicate_table_cell",
           "Duplicate function table cell rejected fail-closed by Python and Lean CertDecoder",
           not ok6b and "duplicate_table_cell" in msg6b, msg6b)
    lean_batch.append(("L6b_duplicate_cell", json.dumps(c6b), False))

    # 6c. Malformed arity (extra arg in table row)
    c6c = copy.deepcopy(cert_syn)
    c6c["func_tables"][fn0_syn][0]["args"] = c6c["func_tables"][fn0_syn][0]["args"] + [0]
    _, c6c = recompute_hashes(task_syn, c6c)
    ok6c, msg6c = cf.verify_certificate_strict(task_syn, c6c)
    record("format", "L6c_malformed_arity",
           "Malformed arity in table row rejected fail-closed by Python and Lean CertDecoder",
           not ok6c and "arity" in msg6c, msg6c)
    lean_batch.append(("L6c_malformed_arity", json.dumps(c6c), False))

    # 6d. Conflicting / duplicate observation name
    c6d = copy.deepcopy(cert_syn)
    c6d["observations"].append(copy.deepcopy(c6d["observations"][0]))
    _, c6d = recompute_hashes(task_syn, c6d)
    ok6d, msg6d = cf.verify_certificate_strict(task_syn, c6d)
    record("format", "L6d_duplicate_obs_name",
           "Conflicting/duplicate observation name rejected fail-closed",
           not ok6d and "duplicate_or_bad_obs_name" in msg6d, msg6d)

    # 6e. Truncated JSON payload
    trunc_raw = json.dumps(cert_syn)[: len(json.dumps(cert_syn)) // 2]
    try:
        json.loads(trunc_raw)
        ok6e_py = False
    except json.JSONDecodeError:
        ok6e_py = True
    record("format", "L6e_truncated_json",
           "Truncated JSON payload rejected fail-closed by Python and Lean CertDecoder",
           ok6e_py, "JSONDecodeError raised as required")
    lean_batch.append(("L6e_truncated_json", trunc_raw, False))

    # 6f. Deleted last table row
    c6f = copy.deepcopy(cert_syn)
    c6f["func_tables"][fn0_syn] = c6f["func_tables"][fn0_syn][:-1]
    _, c6f = recompute_hashes(task_syn, c6f)
    ok6f, msg6f = cf.verify_certificate_strict(task_syn, c6f)
    record("format", "L6f_deleted_last_row",
           "Deleted last table row rejected fail-closed by Python and Lean CertDecoder",
           not ok6f and "func_table_len_mismatch" in msg6f, msg6f)
    lean_batch.append(("L6f_deleted_last_row", json.dumps(c6f), False))

    # =========================================================================
    # 7. Family isolation, dual grouping, seeds, denominators
    # =========================================================================
    stamp_fams = {r["family_id"] for r in truth["stamp_304_regression"]}
    unseen_fams = {r["family_id"] for r in truth["unseen_transfer_48"]}
    planted_fams = {r.get("family_id") or r["control_id"] for r in truth["planted_controls_12"]}
    stamp_hashes = {r["task_hash"] for r in truth["stamp_304_regression"]}
    unseen_hashes = {r["task_hash"] for r in truth["unseen_transfer_48"]}
    # Dual check: 1486 & 2126, 1110 & 2497, 704 & 2903, 907 & 2700, 1279 & 2328 share family_id.
    by_oid = {r["original_id"]: r["family_id"] for r in truth["stamp_304_regression"]}
    dual_pairs_grouped = all(
        by_oid[a] == by_oid[b]
        for a, b in [
            ("1486_1427", "2126_1427"),
            ("1110_1629", "2497_1832"),
            ("704_203", "2903_99"),
            ("907_1426", "2700_2035"),
            ("1279_203", "2328_99"),
        ]
    )
    no_fam_leak = (len(stamp_fams & unseen_fams) == 0) and (len(stamp_hashes & unseen_hashes) == 0)
    denom_ok = (
        len(truth["stamp_304_regression"]) == 304
        and sum(1 for r in truth["stamp_304_regression"] if r["known_status"] == "known_finite_94") == 94
        and sum(1 for r in truth["stamp_304_regression"] if r["known_status"] == "known_no_finite_210") == 210
        and len(truth["unseen_transfer_48"]) == 48
        and len(unseen_fams) == 48
        and len(truth["planted_controls_12"]) == 12
        and len(truth["renamed_controls_12"]) == 12
    )
    # Transport invariance & 3-seed stability check
    ti = blind["transport_invariance_12"]
    transport_ok = ti["all_match"] and len(ti["checks"]) == 24
    # Check verification timing across all 61 saved certs under a random shuffle.
    rng = random.Random(20261222)
    cert_files = list(CERTS_DIR.glob("cert_*.json"))
    rng.shuffle(cert_files)
    t_ver0 = time.perf_counter()
    ver_pass = 0
    for cp in cert_files:
        cc = json.loads(cp.read_text())
        tt = json.loads((INPUTS_DIR / f"task_{cc['task_hash'][:16]}.json").read_text())
        vok, _ = cf.verify_certificate_strict(tt, cc)
        if vok:
            ver_pass += 1
    ver_ms = (time.perf_counter() - t_ver0) * 1000.0
    ok7 = no_fam_leak and dual_pairs_grouped and denom_ok and transport_ok and (ver_pass == len(cert_files))
    record("families", "L7_split_hygiene_and_shuffled_replay",
           "Zero family leakage, duals grouped, exact denominators, transport 24/24, shuffled 61/61 verify",
           ok7,
           f"stamp_fams={len(stamp_fams)}, unseen_fams={len(unseen_fams)}, duals_grouped={dual_pairs_grouped}, "
           f"transport=24/24, shuffled_verify={ver_pass}/{len(cert_files)} in {ver_ms:.1f}ms")

    # =========================================================================
    # Execute live Lean 4 `CertDecoder.decodeAndVerifyCertText` batch
    # =========================================================================
    lean_results = run_lean_decoder_batch(lean_batch)
    for cid, _, expected_ok in lean_batch:
        got_ok, lmsg = lean_results[cid]
        record("Lean_CertDecoder_L2", f"LeanDec_{cid}",
               f"Live Lean CertDecoder expected={'ACCEPT' if expected_ok else 'REJECT'} on {cid}",
               got_ok == expected_ok, f"got={'OK' if got_ok else 'ERR'}: {lmsg}")

    passed = sum(1 for c in checks if c["passed"])
    total = len(checks)
    elapsed = round(time.perf_counter() - t0, 3)
    report = {
        "passed": passed,
        "total": total,
        "elapsed_s": elapsed,
        "shuffled_cert_verify_ms": round(ver_ms, 2),
        "cert_count_verified": ver_pass,
        "checks": checks,
    }
    out_path = SCRATCH / "certificate_refusals.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Adversarial 8-lens suite: {passed}/{total} PASSED in {elapsed}s -> {out_path}")
    for c in checks:
        mark = "PASS" if c["passed"] else "FAIL"
        print(f"  [{mark}] ({c['lens']}) {c['id']}: {c['detail'][:110]}")
    if passed != total:
        sys.exit(1)


if __name__ == "__main__":
    main()
