"""Exchange fixture replay. The receiving tasks and receipt metadata are pinned.
Finite tables are evaluated; a reference to a theorem or RUP file is not
a replay of that proof. See the accompanying Lean and RUP checks.
"""
from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path
import sys

# In the replay bundle the same checker lives one directory above us.
HERE = Path(__file__).resolve().parent
CODECS = HERE.parent / "finite_images"
sys.path.insert(0, str(CODECS if CODECS.is_dir() else HERE.parent))
from cert_format import ast_vars, eval_ast, verify_certificate_strict

# Fixed regression inputs, never a source of proof authority.
EXPECTED = {
    "saturation_exchange_fixture_v1": "623073b41647c79b93a66bb3bb776ea294569cbd03581df012361d900f69c825",
    "disagreeing_model_pair": "f08ffaa6bc6d15b2319552e852005ec0946f3ad75f28b72d2748333c5d9a29e8",
    "invalid_expansion": "1ac3fa7d4c87b81f8471c4853b9cc3f97ec5e0a8286f92233eacb40d08ba2030",
    "inapplicable_recognizer": "5601c24a5a459ab5c53b21929f4d43edc5455589d19b3fada034242ff50f60f7",
    "suspended_attempt": "7d888b5afacd09415a1387525a6d78d71a40f3e07af87f647d48ddcfa6ad2dd5",
    "verified_bound": "7cc9a861c5bd7fd7ef1cbf017ce7a476d2c3b0d7a4fed3a4e4dee09b8f1a3465",
    "unbounded_obstruction": "895fa94b1ff60a4fde3eef422334eb5d0813ccd5332137ab53e58d52c5fa8450"
}


def sha256_json(obj) -> str:
    return sha256(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()


def verify_cert_zero_trust(task: dict, cert: dict) -> tuple[bool, str]:
    return verify_certificate_strict(task, cert)


def check_syntactic_covering(clauses: list[dict]) -> tuple[bool, str]:
    """Standalone syntactic covering check matching `Covering.syntacticCoversB`."""
    for cl in clauses:
        all_vars: set[str] = set()
        for lit in cl["literals"]:
            for arg in lit["args"]:
                all_vars |= ast_vars(arg)
        for lit in cl["literals"]:
            if lit["pos"]:
                pos_vars: set[str] = set()
                for arg in lit["args"]:
                    pos_vars |= ast_vars(arg)
                missing = sorted(all_vars - pos_vars)
                if missing:
                    return False, f"REFUSED_INAPPLICABLE_RECOGNIZER:uncovered_vars={missing}"
    return True, "COVERING_OK"


def verify_envelope_hash(rec: dict) -> bool:
    body = {k: v for k, v in rec.items() if k != "receipt_sha256"}
    return (rec.get("receipt_sha256") == sha256_json(body)
            and rec["receipt_sha256"] == EXPECTED.get(rec.get("receipt_kind", rec["schema"])))


def main() -> None:
    fx = Path(
        sys.argv[1]
        if len(sys.argv) > 1
        else HERE if (HERE / "task_exchange_bc.json").exists() else HERE / "exchange_fixture"
    )

    task_bc = json.loads((fx / "task_exchange_bc.json").read_text(encoding="utf-8"))
    task_bac = json.loads((fx / "task_exchange_bac.json").read_text(encoding="utf-8"))
    task_adj = json.loads((fx / "task_adjacent_weak_bac.json").read_text(encoding="utf-8"))

    cert_swap = json.loads((fx / "cert_exchange_swap_bc.json").read_text(encoding="utf-8"))
    cert_adj = json.loads((fx / "cert_adjacent_weak_bac.json").read_text(encoding="utf-8"))
    tamper_a = json.loads((fx / "tamper_A_rehashed_source_binding_fail.json").read_text(encoding="utf-8"))
    tamper_b = json.loads((fx / "tamper_B_rehashed_semantic_fail.json").read_text(encoding="utf-8"))
    tamper_c = json.loads((fx / "tamper_C_rehashed_header_source_mismatch.json").read_text(encoding="utf-8"))

    # These are receiver choices, not tasks supplied by the proof.
    if [t["task_hash"] for t in (task_bc, task_bac, task_adj)] != [
        "e3894a24c77cdadd0448b9ec5f41e6835c77abc2218e471133ec258a0187e211",
        "7120320e2cb56ed3c84ff89a1f3e0a68a205d937b6492d4683bae53cf428d8f5",
        "b5fc9b5f1d2c9f56384021241a50d97c617bd97080a5c75ccb0debfdd5c1a9af",
    ]:
        raise ValueError("unexpected receiving task")
    checks = []

    def record(name: str, passed: bool, detail: str):
        checks.append({"check": name, "passed": passed, "detail": detail})
        print(f"[{'PASS' if passed else 'FAIL'}] {name:42s} -> {detail}")

    # 1. Exchange positive finite image
    ok, msg = verify_cert_zero_trust(task_bc, cert_swap)
    record("exchange_swap_on_bc", ok, msg)

    # 2. Adjacent negative case (dropping g(f(x))=x)
    ok, msg = verify_cert_zero_trust(task_adj, cert_adj)
    record("adjacent_weak_on_weak_task", ok, msg)

    # 3. Adjacent weak model MUST BE REFUSED on full exchange task
    ok, msg = verify_cert_zero_trust(task_bac, cert_adj)
    record("refuse_adjacent_weak_on_full_exchange", not ok, msg)

    # 4. Receipt 1: Disagreeing model pair
    r1 = json.loads((fx / "receipt_1_disagreeing_model_pair.json").read_text(encoding="utf-8"))
    ok_r1 = (
        verify_envelope_hash(r1)
        and r1["input_task_hash"] == task_bc["task_hash"]
        and r1["model_A"]["diagnostic_value"] is True
        and r1["model_B"]["diagnostic_value"] is False
        and verify_cert_zero_trust(task_bc, cert_swap)[0]
    )
    record("receipt_1_disagreeing_model_pair", ok_r1, "Nat gives True, Fin 2 swap gives False on b(a(c))!=c")

    # 5. Receipt 2: Invalid expansion (recompute equation check -> MUST REFUSE claimed model!)
    r2 = json.loads((fx / "receipt_2_invalid_expansion.json").read_text(encoding="utf-8"))
    cm = r2["claimed_model"]
    ft2 = {fn: {tuple(r["args"]): r["val"] for r in rows} for fn, rows in cm["func_tables"].items()}
    falsified = []
    for idx, (l, r) in enumerate(task_bac["source_obligations"]):
        for v in range(cm["carrier_size"]):
            if eval_ast(l, {"X": v}, cm["const_table"], ft2) != eval_ast(r, {"X": v}, cm["const_table"], ft2):
                falsified.append((idx, v))
    record("receipt_2_invalid_expansion_refused", verify_envelope_hash(r2) and len(falsified) > 0,
           f"REFUSED: source equation falsified at {falsified}")

    # 6. Receipt 3: Inapplicable recognizer (recompute syntactic covering -> MUST REFUSE!)
    r3 = json.loads((fx / "receipt_3_inapplicable_recognizer.json").read_text(encoding="utf-8"))
    cov_ok, cov_msg = check_syntactic_covering(r3["clauses"])
    record("receipt_3_inapplicable_recognizer_refused", verify_envelope_hash(r3) and not cov_ok, cov_msg)

    # 7. Receipt 4: Suspended attempt (MUST refuse promotion to impossibility!)
    r4 = json.loads((fx / "receipt_4_suspended_attempt.json").read_text(encoding="utf-8"))
    ok_r4 = (
        verify_envelope_hash(r4)
        and r4["status"] == "SUSPENDED_BUDGET_EXHAUSTED"
        and r4["allows_impossibility_claim"] is False
        and r4["coverage"]["complete_over_all_finite"] is False
    )
    record("receipt_4_suspended_attempt", ok_r4, "ACCEPTED as suspended only; impossibility promotion forbidden")

    # 8. Receipt 5: Verified bound (MUST refuse promotion to unbounded impossibility!)
    r5 = json.loads((fx / "receipt_5_verified_bound.json").read_text(encoding="utf-8"))
    ok_r5 = (
        verify_envelope_hash(r5)
        and r5["bound"]["max_excluded_carrier_size"] == 7
        and r5["bound"]["symmetry_free_rup_max_k"] == 5
        and r5["allows_unbounded_impossibility_claim"] is False
    )
    record("receipt_5_verified_bound", ok_r5, "Bounded receipt metadata only; replay proof files separately")

    # 9. Receipt 6: Unbounded obstruction (explicitly separates finite impossibility from source UNSAT!)
    r6 = json.loads((fx / "receipt_6_unbounded_obstruction.json").read_text(encoding="utf-8"))
    ok_r6 = (
        verify_envelope_hash(r6)
        and r6["lean_theorem"] == "exchange_no_finite_model_obsBAC"
        and r6["input_task_hash"] == task_bac["task_hash"]
        and r6["quantifier_label"] == "impossible_for_every_finite_model"
        and r6["implies_source_unsat"] is False
    )
    record("receipt_6_unbounded_obstruction", ok_r6, "Pinned theorem reference only; check ExchangeCase.lean separately")

    # 10. Tamper A: Rehashed source-binding failure -> hash check passes, semantic reader MUST REFUSE!
    ta_hash_valid = (tamper_a["cert_sha256"] == sha256_json({k: v for k, v in tamper_a.items() if k != "cert_sha256"}))
    ok_ta, msg_ta = verify_cert_zero_trust(task_bac, tamper_a)
    record("tamper_A_rehashed_source_binding_refused", ta_hash_valid and not ok_ta,
           f"hash_recomputed={ta_hash_valid}, reader_refused={msg_ta}")

    # 11. Tamper B: Rehashed semantic failure -> hash check passes, semantic reader MUST REFUSE!
    tb_hash_valid = (tamper_b["cert_sha256"] == sha256_json({k: v for k, v in tamper_b.items() if k != "cert_sha256"}))
    ok_tb, msg_tb = verify_cert_zero_trust(task_bc, tamper_b)
    record("tamper_B_rehashed_semantic_refused", tb_hash_valid and not ok_tb,
           f"hash_recomputed={tb_hash_valid}, reader_refused={msg_tb}")

    # 12. Tamper C: Rehashed header source-obligations mismatch -> hash check passes, source binding MUST REFUSE!
    tc_hash_valid = (tamper_c["cert_sha256"] == sha256_json({k: v for k, v in tamper_c.items() if k != "cert_sha256"}))
    ok_tc, msg_tc = verify_cert_zero_trust(task_bac, tamper_c)
    record("tamper_C_rehashed_source_oblig_refused", tc_hash_valid and not ok_tc and msg_tc == "source_obligations_mismatch",
           f"hash_recomputed={tc_hash_valid}, reader_refused={msg_tc}")

    stripped = dict(cert_swap, observations=[])
    stripped["cert_sha256"] = sha256_json({k: v for k, v in stripped.items() if k != "cert_sha256"})
    ok, reason = verify_cert_zero_trust(task_bc, stripped)
    record("missing_observations_refused", not ok and reason == "missing_observations", reason)

    # 12. Exchange master fixture hash & 5 reserved labels check
    ex_fx = json.loads((fx / "exchange_fixture.json").read_text(encoding="utf-8"))
    ok_fx = (
        verify_envelope_hash(ex_fx)
        and len(ex_fx["reserved_labels"]) == 5
        and ex_fx["observations"]["b(c) != c"]["source_consequence"] is False
        and ex_fx["observations"]["b(c) != c"]["exists_some_finite_separator"] is True
        and ex_fx["observations"]["b(a(c)) != c"]["named_normal_form_model"] is True
        and ex_fx["observations"]["b(a(c)) != c"]["impossible_for_every_finite_model"] is True
    )
    record("exchange_fixture_5_labels", ok_fx, "Pinned five-label record")

    all_ok = all(c["passed"] for c in checks)
    print(f"\nSUMMARY: {sum(c['passed'] for c in checks)}/{len(checks)} independent checks PASSED.")
    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
