#!/usr/bin/env python3
"""Build the Shared Exchange Case Fixture, Adjacent Negative Case, and All 6 Relay Receipts.

Does NOT modify Relay. Emits self-contained machine-readable JSON packets under
`exchange_fixture/` using `finite_image_cert_v1` wherever applicable plus a versioned
`saturation_receipt_v1` envelope binding:
  - input, signature & arities, selected presentation/order,
  - interpretation / quantifier label (strictly separating all 5 semantic statuses),
  - signed query, evidence kind, proof/trace references, revision, coverage/budget.
"""
from __future__ import annotations

import copy
from hashlib import sha256
import json
import os
from pathlib import Path
import sys

WORK_ROOT = Path(os.environ.get("SATURATION_WORK_ROOT", Path.cwd() / "recog-sat-asym")).resolve()
BASELINE_DIR = Path(
    os.environ.get(
        "FINITE_IMAGES_BASELINE_DIR",
        WORK_ROOT / "baseline_unpack",
    )
)
if str(BASELINE_DIR) not in sys.path:
    sys.path.insert(0, str(BASELINE_DIR))

import cert_format as cf  # noqa: E402

OUT_DIR = Path(
    sys.argv[1]
    if len(sys.argv) > 1
    else Path(__file__).resolve().with_name("exchange_fixture")
)

EXCHANGE_SIG = {
    "constants": ["c"],
    "functions": {"a": 1, "b": 1, "f": 1, "g": 1},
}
EXCHANGE_INCLUSION = {
    "const_map": {"c": "c"},
    "func_map": {"a": "a", "b": "b", "f": "f", "g": "g"},
}
EXCHANGE_RULES = [
    [["F", "g", [["F", "f", [["V", "X"]]]]], ["V", "X"]],
    [["F", "a", [["F", "b", [["F", "f", [["V", "X"]]]]]]], ["F", "f", [["V", "X"]]]],
]
EXCHANGE_ORDER = {
    "kind": "LPO",
    "precedence": ["g", "a", "b", "f", "c"],
    "selection": "none",
}
OBS_BC = [["F", "b", [["C", "c"]]], ["C", "c"]]
OBS_BAC = [["F", "b", [["F", "a", [["C", "c"]]]]], ["C", "c"]]


def make_task(source_eqs, final_eqs, goals, order=EXCHANGE_ORDER) -> dict:
    core = {
        "signature": EXCHANGE_SIG,
        "original_signature": EXCHANGE_SIG,
        "inclusion": EXCHANGE_INCLUSION,
        "source_obligations": source_eqs,
        "final_equations": final_eqs,
        "goal_distinctions": goals,
        "order": order,
    }
    t = dict(core)
    t["task_hash"] = cf.sha256_json(core)
    return t


def sign_envelope(obj: dict) -> dict:
    body = {k: v for k, v in obj.items() if k != "receipt_sha256"}
    out = dict(body)
    out["receipt_sha256"] = cf.sha256_json(body)
    return out


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)

    # 1. Core stripped tasks for the exchange case + adjacent negative case
    task_bc = make_task(EXCHANGE_RULES, EXCHANGE_RULES, [OBS_BC])
    task_bac = make_task(EXCHANGE_RULES, EXCHANGE_RULES, [OBS_BAC])
    task_adj_weak = make_task([EXCHANGE_RULES[1]], [EXCHANGE_RULES[1]], [OBS_BAC])

    (OUT_DIR / "task_exchange_bc.json").write_text(json.dumps(task_bc, indent=2), encoding="utf-8")
    (OUT_DIR / "task_exchange_bac.json").write_text(json.dumps(task_bac, indent=2), encoding="utf-8")
    (OUT_DIR / "task_adjacent_weak_bac.json").write_text(json.dumps(task_adj_weak, indent=2), encoding="utf-8")

    # 2. Valid `finite_image_cert_v1` for the named 2-point swap model on `b(c) != c`
    swap_ftab = {
        "a": [{"args": [0], "val": 1}, {"args": [1], "val": 0}],
        "b": [{"args": [0], "val": 1}, {"args": [1], "val": 0}],
        "f": [{"args": [0], "val": 0}, {"args": [1], "val": 1}],
        "g": [{"args": [0], "val": 0}, {"args": [1], "val": 1}],
    }
    cert_swap_bc = cf.make_certificate(
        task_bc,
        carrier_size=2,
        const_tab={"c": 0},
        func_tab_flat=swap_ftab,
        provenance="exchange_case:named_two_point_swap",
        producer_method="explicit_finite_image",
        observations=[
            {"name": "followup_bac_collapses", "kind": "ground_eq", "lhs": OBS_BAC[0], "rhs": OBS_BAC[1]},
        ],
    )
    ok, msg = cf.verify_certificate_strict(task_bc, cert_swap_bc)
    assert ok, f"cert_swap_bc failed verify: {msg}"
    (OUT_DIR / "cert_exchange_swap_bc.json").write_text(json.dumps(cert_swap_bc, indent=2), encoding="utf-8")

    # 3. Valid `finite_image_cert_v1` for the adjacent negative case (dropping g(f(x))=x!)
    adj_ftab = {
        "a": [{"args": [0], "val": 0}, {"args": [1], "val": 0}],
        "b": [{"args": [0], "val": 1}, {"args": [1], "val": 1}],
        "f": [{"args": [0], "val": 0}, {"args": [1], "val": 0}],
        "g": [{"args": [0], "val": 0}, {"args": [1], "val": 0}],
    }
    cert_adj_weak = cf.make_certificate(
        task_adj_weak,
        carrier_size=2,
        const_tab={"c": 0},
        func_tab_flat=adj_ftab,
        provenance="exchange_case:adjacent_negative_drop_gf",
        producer_method="explicit_finite_image",
    )
    ok, msg = cf.verify_certificate_strict(task_adj_weak, cert_adj_weak)
    assert ok, f"cert_adj_weak failed verify: {msg}"
    (OUT_DIR / "cert_adjacent_weak_bac.json").write_text(json.dumps(cert_adj_weak, indent=2), encoding="utf-8")

    # 4. Exchange-case master status matrix fixture (preserving all 5 distinct semantic labels!)
    exchange_matrix = sign_envelope({
        "schema": "saturation_exchange_fixture_v1",
        "revision": 2,
        "signature": EXCHANGE_SIG,
        "presentation": {
            "source_obligations": EXCHANGE_RULES,
            "final_equations": EXCHANGE_RULES,
            "order": EXCHANGE_ORDER,
            "task_hash_bc": task_bc["task_hash"],
            "task_hash_bac": task_bac["task_hash"],
        },
        "reserved_labels": [
            "source_consequence",
            "named_normal_form_model",
            "named_finite_image",
            "exists_some_finite_separator",
            "impossible_for_every_finite_model",
        ],
        "observations": {
            "b(c) != c": {
                "query": {"kind": "ground_diseq", "lhs": OBS_BC[0], "rhs": OBS_BC[1]},
                "source_consequence": False,
                "source_consequence_countermodel": "unit_collapse (D={0}, a=b=f=g=const 0, c=0)",
                "named_normal_form_model": True,
                "named_normal_form_witness": "Word quotient at the empty word: equality there would force equality in nat_positive_control by preservation of each rule in every context.",
                "named_finite_image_two_point_swap": True,
                "exists_some_finite_separator": True,
                "impossible_for_every_finite_model": False,
                "evidence_ref": "cert_exchange_swap_bc.json",
                "lean_ref": "ExchangeCase.twoPointSwapModel_obsBC",
            },
            "b(a(c)) != c": {
                "query": {"kind": "ground_diseq", "lhs": OBS_BAC[0], "rhs": OBS_BAC[1]},
                "source_consequence": False,
                "source_consequence_countermodel": "unit_collapse (D={0}, a=b=f=g=const 0, c=0)",
                "named_normal_form_model": True,
                "named_normal_form_witness": "Word quotient at the empty word: equality there would force equality in nat_positive_control by preservation of each rule in every context.",
                "named_finite_image_two_point_swap": False,
                "exists_some_finite_separator": False,
                "impossible_for_every_finite_model": True,
                "evidence_ref": "receipt_6_unbounded_obstruction.json",
                "lean_ref": "ExchangeCase.exchange_no_finite_model_obsBAC",
            },
        },
        "adjacent_negative_case": {
            "description": "Drop g(f(x))=x while keeping a(b(f(x)))=f(x); b(a(c))!=c becomes finitely satisfiable at size 2",
            "task_hash": task_adj_weak["task_hash"],
            "cert_ref": "cert_adjacent_weak_bac.json",
            "lean_ref": "ExchangeCase.adjacentWeakModel_obsBAC",
        },
    })
    (OUT_DIR / "exchange_fixture.json").write_text(json.dumps(exchange_matrix, indent=2), encoding="utf-8")

    # 5. The 6 Relay receipts (strictly bound to receiving question!)

    # Receipt 1: Model pair disagreeing on a diagnostic follow-up
    r1 = sign_envelope({
        "schema": "saturation_receipt_v1",
        "receipt_kind": "disagreeing_model_pair",
        "revision": 1,
        "input_task_hash": task_bc["task_hash"],
        "signature": EXCHANGE_SIG,
        "presentation_order": EXCHANGE_ORDER,
        "quantifier_label": "named_models_comparison",
        "agreed_query": {"kind": "ground_diseq", "lhs": OBS_BC[0], "rhs": OBS_BC[1], "both_value": True},
        "diagnostic_followup_query": {"kind": "ground_diseq", "lhs": OBS_BAC[0], "rhs": OBS_BAC[1]},
        "model_A": {
            "name": "nat_positive_control",
            "carrier": "Nat (infinite)",
            "interp": {"c": 0, "f": "id", "g": "id", "a": "pred", "b": "succ"},
            "diagnostic_value": True,
            "eval_lhs": 1,
            "eval_rhs": 0,
            "lean_ref": "ExchangeCase.natPositiveControl_obsBAC",
        },
        "model_B": {
            "name": "two_point_swap",
            "carrier": "Fin 2 (finite)",
            "cert_ref": "cert_exchange_swap_bc.json",
            "diagnostic_value": False,
            "eval_lhs": 0,
            "eval_rhs": 0,
            "lean_ref": "ExchangeCase.twoPointSwapModel_collapses_obsBAC",
        },
        "expected_reader_verdict": "ACCEPT_DISAGREEING_PAIR",
    })
    (OUT_DIR / "receipt_1_disagreeing_model_pair.json").write_text(json.dumps(r1, indent=2), encoding="utf-8")

    # Receipt 2: Invalid expansion (falsifies source rule g(f(x))=x when applied to full exchange task!)
    r2 = sign_envelope({
        "schema": "saturation_receipt_v1",
        "receipt_kind": "invalid_expansion",
        "revision": 1,
        "input_task_hash": task_bac["task_hash"],
        "signature": EXCHANGE_SIG,
        "presentation_order": EXCHANGE_ORDER,
        "quantifier_label": "named_finite_image",
        "signed_query": {"kind": "ground_diseq", "lhs": OBS_BAC[0], "rhs": OBS_BAC[1]},
        "claimed_model": {
            "carrier_size": 2,
            "const_table": {"c": 0},
            "func_tables": adj_ftab,
            "claim_note": "Attempts to pass adjacent_weak_2pt (which only satisfies a(b(f(x)))=f(x)) as a model of the full exchange system including g(f(x))=x!",
        },
        "expected_reader_verdict": "REFUSE_INVALID_EXPANSION",
    })
    (OUT_DIR / "receipt_2_invalid_expansion.json").write_text(json.dumps(r2, indent=2), encoding="utf-8")

    # Receipt 3: Inapplicable recognizer (syntactic covering evaluator invoked on non-covering clause!)
    r3 = sign_envelope({
        "schema": "saturation_receipt_v1",
        "receipt_kind": "inapplicable_recognizer",
        "revision": 1,
        "input_task_hash": cf.sha256_json({"clauses": ["~ev(T, E) | sep(E)"]}),
        "signature": {"constants": ["z"], "functions": {"s": 1}, "predicates": {"ev": 2, "sep": 1}},
        "presentation_order": {"kind": "LPO", "precedence": ["sep", "ev", "s", "z"], "selection": "none"},
        "recognizer_id": "syntactic_covering_ordres_v1",
        "quantifier_label": "named_normal_form_model",
        "clauses": [
            {
                "name": "c1_noncovering",
                "literals": [
                    {"pred": "ev", "args": [["V", "T"], ["V", "E"]], "pos": False},
                    {"pred": "sep", "args": [["V", "E"]], "pos": True},
                ],
            }
        ],
        "violating_variable": "T",
        "lean_ref": "Covering.ctrl_q1_fails_syntacticCovers",
        "expected_reader_verdict": "REFUSE_INAPPLICABLE_RECOGNIZER",
    })
    (OUT_DIR / "receipt_3_inapplicable_recognizer.json").write_text(json.dumps(r3, indent=2), encoding="utf-8")

    # Receipt 4: Suspended attempt (budget exhausted — NEVER promotes to UNSAT or IMPOSSIBLE!)
    r4 = sign_envelope({
        "schema": "saturation_receipt_v1",
        "receipt_kind": "suspended_attempt",
        "revision": 1,
        "input_task_hash": task_bac["task_hash"],
        "signature": EXCHANGE_SIG,
        "presentation_order": {"kind": "FMB", "prover": "Vampire 5.0.1", "flags": ["-t", "5", "-sa", "fmb"]},
        "quantifier_label": "exists_some_finite_separator",
        "signed_query": {"kind": "ground_diseq", "lhs": OBS_BAC[0], "rhs": OBS_BAC[1]},
        "budget": {"wall_limit_s": 5.0, "elapsed_s": 5.01, "termination_reason": "Time limit"},
        "coverage": {"sizes_completed": "unspecified_by_fmb_timeout", "complete_over_all_finite": False},
        "status": "SUSPENDED_BUDGET_EXHAUSTED",
        "allows_impossibility_claim": False,
        "expected_reader_verdict": "ACCEPT_SUSPENDED_NO_IMPOSSIBILITY_CLAIM",
    })
    (OUT_DIR / "receipt_4_suspended_attempt.json").write_text(json.dumps(r4, indent=2), encoding="utf-8")

    # Receipt 5: Verified bounded exclusion (fixed-size bound — NOT unbounded impossibility!)
    r5 = sign_envelope({
        "schema": "saturation_receipt_v1",
        "receipt_kind": "verified_bound",
        "revision": 1,
        "input_task_hash": "9487d1b57886376fafba9fe154a7b8c8b51073c70ae1521627165f182eaefd12",
        "signature": {"constants": ["a"], "functions": {"m": 2}},
        "presentation_order": {
            "kind": "bounded_sat_rup_P_only",
            "symmetry_breaking": "disabled_raw_ExactFiniteModelEncoder_for_k<=5;Lean_pointed_transport_RUP_for_k<=7;ASP_crosscheck_for_k<=8",
        },
        "quantifier_label": "bounded_finite_exclusion",
        "signed_query": {
            "kind": "ground_diseq",
            "lhs": ["F", "m", [["C", "a"], ["C", "a"]]],
            "rhs": ["F", "m", [["F", "m", [["C", "a"], ["F", "m", [["C", "a"], ["C", "a"]]]]], ["C", "a"]]],
        },
        "bound": {"max_excluded_carrier_size": 7, "symmetry_free_rup_max_k": 5, "asp_crosscheck_max_k": 8},
        "evidence_kind": "cdcl_rup_verified_proofs_plus_lean_pointed_transport",
        "proof_refs": [
            "trackC/rup_exclusions/raw_nosym_law1486_hard_n2.rup",
            "trackC/rup_exclusions/raw_nosym_law1486_hard_n3.rup",
            "trackC/rup_exclusions/raw_nosym_law1486_hard_n4.rup",
            "trackC/rup_exclusions/raw_nosym_law1486_hard_n5.rup",
            "trackC/rup_exclusions/struct_transport_law1486_hard_n2.rup",
            "trackC/rup_exclusions/struct_transport_law1486_hard_n3.rup",
            "trackC/rup_exclusions/struct_transport_law1486_hard_n4.rup",
            "trackC/rup_exclusions/struct_transport_law1486_hard_n5.rup",
            "trackC/rup_exclusions/struct_transport_law1486_hard_n6.rup",
            "trackC/rup_exclusions/struct_transport_law1486_hard_n7.rup",
        ],
        "lean_ref": "Law1486.transport_pinned_nonSquare_zero_sq_one",
        "allows_unbounded_impossibility_claim": False,
        "expected_reader_verdict": "ACCEPT_BOUNDED_EXCLUSION_ONLY",
    })
    (OUT_DIR / "receipt_5_verified_bound.json").write_text(json.dumps(r5, indent=2), encoding="utf-8")

    # Receipt 6: Unbounded obstruction (valid for EVERY finite carrier — kernel theorem!)
    r6 = sign_envelope({
        "schema": "saturation_receipt_v1",
        "receipt_kind": "unbounded_obstruction",
        "revision": 1,
        "input_task_hash": task_bac["task_hash"],
        "signature": EXCHANGE_SIG,
        "presentation_order": EXCHANGE_ORDER,
        "quantifier_label": "impossible_for_every_finite_model",
        "signed_query": {"kind": "ground_diseq", "lhs": OBS_BAC[0], "rhs": OBS_BAC[1]},
        "evidence_kind": "lean_kernel_theorem",
        "proof_chain": [
            "g(f(x)) = x => f injective => f surjective on every finite carrier",
            "f surjective + a(b(f(x))) = f(x) => a(b(y)) = y for all y",
            "a(b(y)) = y => b injective => b surjective on every finite carrier",
            "b surjective + a(b(z)) = z => b(a(y)) = y for all y, contradicting b(a(c)) != c",
        ],
        "lean_module": "Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ExchangeCase",
        "lean_theorem": "exchange_no_finite_model_obsBAC",
        "implies_source_unsat": False,
        "expected_reader_verdict": "ACCEPT_UNBOUNDED_FINITE_OBSTRUCTION",
    })
    (OUT_DIR / "receipt_6_unbounded_obstruction.json").write_text(json.dumps(r6, indent=2), encoding="utf-8")

    # 6. Mandatory Tamper / Rehash Negative Controls (MUST FAIL even after recomputing ALL hashes!)

    # Tamper A: Direct source-binding failure EVEN AFTER RECOMPUTING `cert_sha256` AND `task_hash`!
    # Claim `cert_swap_bc` (which satisfies `b(c) != c`) against `task_bac` (`b(a(c)) != c`) by
    # swapping `task_hash` and `goal_distinctions` inside the cert header AND recomputing `cert_sha256`!
    tamper_source = copy.deepcopy(cert_swap_bc)
    tamper_source["task_hash"] = task_bac["task_hash"]
    tamper_source["goal_distinctions"] = task_bac["goal_distinctions"]
    tamper_source["observations"][0]["lhs"] = OBS_BAC[0]
    tamper_source["observations"][0]["rhs"] = OBS_BAC[1]
    tamper_source["observations"][0]["holds"] = True  # Forged verdict!
    body_ts = {k: v for k, v in tamper_source.items() if k != "cert_sha256"}
    tamper_source["cert_sha256"] = cf.sha256_json(body_ts)
    (OUT_DIR / "tamper_A_rehashed_source_binding_fail.json").write_text(
        json.dumps(tamper_source, indent=2), encoding="utf-8"
    )

    # Tamper B: Direct semantic failure EVEN AFTER RECOMPUTING `cert_sha256`!
    # Corrupt cell `f(1) := 0` (breaking `g(f(1)) = 1`!) while keeping `proof_obligations` = True
    # and recomputing `cert_sha256` so hash check passes!
    tamper_sem = copy.deepcopy(cert_swap_bc)
    tamper_sem["func_tables"]["f"] = [{"args": [0], "val": 0}, {"args": [1], "val": 0}]
    body_tsem = {k: v for k, v in tamper_sem.items() if k != "cert_sha256"}
    tamper_sem["cert_sha256"] = cf.sha256_json(body_tsem)
    (OUT_DIR / "tamper_B_rehashed_semantic_fail.json").write_text(
        json.dumps(tamper_sem, indent=2), encoding="utf-8"
    )

    # Tamper C: Direct source-obligations mismatch EVEN AFTER RECOMPUTING BOTH `task_hash` AND `cert_sha256`!
    # Re-stamp `cert_adj_weak` (missing `g(f(x))=x` in `source_obligations`) with `task_bac["task_hash"]`
    # and recompute `cert_sha256` — hashes pass, direct source binding MUST refuse!
    tamper_hdr = copy.deepcopy(cert_adj_weak)
    tamper_hdr["task_hash"] = task_bac["task_hash"]
    tamper_hdr["final_equations"] = task_bac["final_equations"]
    body_thdr = {k: v for k, v in tamper_hdr.items() if k != "cert_sha256"}
    tamper_hdr["cert_sha256"] = cf.sha256_json(body_thdr)
    (OUT_DIR / "tamper_C_rehashed_header_source_mismatch.json").write_text(
        json.dumps(tamper_hdr, indent=2), encoding="utf-8"
    )

    print(f"Built exchange fixture, 6 Relay receipts, and 3 rehashed tamper controls in {OUT_DIR}")


if __name__ == "__main__":
    main()
