#!/usr/bin/env python3
"""
Compile & verify `FiniteImageTransport.module` through CeTTa's native higher-order
GSLT -> Transform compiler (`lib/tcalc_gslt_transform.metta`) and `cetta --lang tcalc`.

Verifies every required §5 and §6.5 positive & negative control strictly with
conclusion-bound `(read-judgment receipt (conclusion ...))` replay using only
the receiving theory:
  1. Two-stage compression positive transport (A -> D1 -> D2);
  2. Two-stage compression distinction reflection (D2 -> D1 -> A);
  3. Forced distinction in D1 (STAMP 1279_203: a != (a(aa))a) reflecting to A;
  4. Native higher-order context congruence + transport `(z. ...)` & alpha-renaming `(u. ...)`;
  5. Native higher-order universal substitution (`fresh x:Term in { ... }`);
  6. Scoped hypothetical implication (`with eqAssum in { ... }`);
  7. NEGATIVE: Collapsed distinction in D1 cannot reflect equality back to A;
  8. NEGATIVE: Distinction in A cannot transport forward across non-injective q1 to D1;
  9. NEGATIVE: Changed model with same input refuses receipt from D1;
 10. NEGATIVE: Stale/mutated conclusion refused by receiving theory;
 11. NEGATIVE: Stronger sender theory (extra a=b) receipt refused by weaker receiving theory;
 12. NEGATIVE: Scoped assumption escape refused;
 13. NEGATIVE: Context hole mismatch / duplicate-hole violation refused;
 14. NEGATIVE: Variable capture in `fresh x` universal rule refused.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Dict, List, Tuple

HERE = Path(__file__).resolve().parent
MOD_PATH = HERE / "FiniteImageTransport.module"

DEFAULT_CETTA_ROOT = HERE.parents[3] / "hyperon" / "cetta-relay-20261216"
CETTA_ROOT = Path(os.environ.get("CETTA_ROOT", str(DEFAULT_CETTA_ROOT))).resolve()
CETTA = CETTA_ROOT / "cetta"
GSLT_TRANSFORM_LIB = CETTA_ROOT / "lib/tcalc_gslt_transform.metta"


def compile_theory(work: Path, theory: str) -> Tuple[bool, str, Path]:
    out_tcalc = work / f"{theory}.tcalc"
    driver = work / f"compile_{theory}.metta"
    driver.write_text(
        f'!(import! &self {json.dumps(str(GSLT_TRANSFORM_LIB))})\n'
        f'!(case (gslt:compile-transform {json.dumps(str(MOD_PATH))} {json.dumps(theory)} LNil)\n'
        f'  (((Compiled $rules $frames $text)\n'
        f'    (let $w (fs:write {json.dumps(str(out_tcalc))} $text) (compiled {json.dumps(theory)} $rules $frames)))\n'
        f'   ($err $err)))\n'
    )
    res = subprocess.run([str(CETTA), str(driver)], capture_output=True, text=True, timeout=60)
    out = (res.stdout + "\n" + res.stderr).strip()
    ok = res.returncode == 0 and f'(compiled "{theory}" ' in out and out_tcalc.exists()
    return ok, out, out_tcalc


def run_tcalc(work: Path, program_text: str, queries: List[str], tag: str) -> Tuple[int, List[str], str]:
    qpath = work / f"run_{tag}.tcalc"
    qpath.write_text(program_text + "\n" + "\n".join(queries) + "\n")
    res = subprocess.run([str(CETTA), "--lang", "tcalc", str(qpath)], capture_output=True, text=True, timeout=60)
    return res.returncode, res.stdout.splitlines(), res.stderr.strip()


def derive_and_replay(work: Path, program_text: str, derive_cmd: str, tag: str) -> Tuple[bool, str, str]:
    rc, lines, err = run_tcalc(work, program_text, [derive_cmd], f"derive_{tag}")
    if rc != 0:
        return False, f"derive rc={rc} err={err}", ""
    answered = [ln for ln in lines if ln.startswith("(queried ") and ln.endswith(" answered)")]
    receipts = [ln for ln in lines if ln.startswith("(derivation ")]
    if len(answered) != 1 or len(receipts) != 1:
        return False, f"expected 1 answer & receipt, got ans={len(answered)} rec={len(receipts)} tail={lines[-4:]}", ""
    goal = derive_cmd.removeprefix("(derive ")[:-1]
    r_rc, r_lines, r_err = run_tcalc(work, program_text, [
        f"(read-judgment {receipts[0]} (conclusion ({goal})))"
    ], f"replay_{tag}")
    checked = [ln for ln in r_lines if ln.startswith("(judgment-proof checked ")]
    if r_rc != 0 or len(checked) != 1:
        return False, f"replay failed rc={r_rc} lines={r_lines[-4:]} err={r_err}", receipts[0]
    return True, checked[0][:100], receipts[0]


def replay_must_fail(work: Path, receiver_text: str, receipt: str, goal: str, tag: str) -> Tuple[bool, str]:
    r_rc, r_lines, r_err = run_tcalc(work, receiver_text, [
        f"(read-judgment {receipt} (conclusion ({goal})))"
    ], f"refuse_replay_{tag}")
    verdicts = [x for x in r_lines if x.startswith("(judgment-proof ")]
    if r_rc == 0 and not r_err and verdicts == ["(judgment-proof invalid)"]:
        return True, verdicts[0]
    return False, f"expected invalid receipt, got rc={r_rc}, {verdicts}, {r_err[:100]}"


def derive_must_refuse(work: Path, program_text: str, derive_cmd: str, tag: str) -> Tuple[bool, str]:
    rc, lines, err = run_tcalc(work, program_text, [derive_cmd], f"refuse_{tag}")
    verdicts = [x for x in lines if x.startswith("(queried ")]
    name = derive_cmd.split()[1]
    if rc == 0 and not err and verdicts == [f"(queried {name} refused)"]:
        return True, verdicts[0]
    return False, f"expected explicit refusal, got rc={rc}, {verdicts}, {err[:100]}"


def run_all_checks() -> Dict[str, object]:
    t0 = time.perf_counter()
    results: List[Dict[str, object]] = []
    with tempfile.TemporaryDirectory(prefix="fi_gslt_") as td:
        work = Path(td)

        compiled: Dict[str, str] = {}
        for th in ("RunStampCompression", "RunChangedModel", "RunSenderStronger"):
            ok, out, path = compile_theory(work, th)
            if not ok:
                raise ValueError(f"Failed to compile {th}: {out}")
            compiled[th] = path.read_text()
            results.append({"case": f"compile_{th}", "kind": "compile", "ok": True, "detail": out.splitlines()[-1]})

        prog_sc = compiled["RunStampCompression"]
        prog_chg = compiled["RunChangedModel"]
        prog_strong = compiled["RunSenderStronger"]

        t_a = '("A")'
        t_b = '("B")'
        t_s = '("M" ("M" ("A") ("A")) ("M" ("A") ("A")))'
        t_t = '("M" ("M" ("A") ("M" ("A") ("A"))) ("A"))'
        t_ax_lhs = '("M" ("A") ("M" ("M" ("M" ("A") ("A")) ("A")) ("A")))'

        # 1. Two-stage compression positive transport: A -> D1 -> D2
        ok, detail, _ = derive_and_replay(
            work, prog_sc,
            f'(derive eqIn ("MD2") ("EqTransport2" ("Q1") ("Q2") ("P1279Ax" {t_a} {t_a})) ("Img" ("Q2") ("Img" ("Q1") {t_ax_lhs})) ("Img" ("Q2") ("Img" ("Q1") {t_a})))',
            "two_stage_pos",
        )
        results.append({"case": "1_two_stage_positive_transport", "kind": "positive", "ok": ok, "detail": detail})

        # 2. Two-stage compression distinction reflection: D2 -> D1 -> A
        ok, detail, _ = derive_and_replay(
            work, prog_sc,
            f'(derive neqIn ("MA") ("NeqReflect2" ("Q1") ("Q2") ("PTableNeq")) {t_a} {t_b})',
            "two_stage_neq",
        )
        results.append({"case": "2_two_stage_distinction_reflect", "kind": "positive", "ok": ok, "detail": detail})

        # 3. Forced distinction in D1 (1279_203: a != (a(aa))a) reflecting to A
        ok, detail, rec_forced = derive_and_replay(
            work, prog_sc,
            f'(derive neqIn ("MA") ("NeqReflect" ("Q1") ("PTableNeq")) {t_a} {t_t})',
            "forced_distinction_1279",
        )
        results.append({"case": "3_forced_distinction_1279_203", "kind": "positive", "ok": ok, "detail": detail})

        # 4a. Native HO context congruence + transport (binder z)
        ok, detail, _ = derive_and_replay(
            work, prog_sc,
            f'(derive eqIn ("MD1") ("EqCongTransport" ("Q1") (z. ("M" z ("B"))) {t_ax_lhs} {t_a} ("P1279Ax" {t_a} {t_a})) ("Img" ("Q1") ("M" {t_ax_lhs} ("B"))) ("Img" ("Q1") ("M" {t_a} ("B"))))',
            "ho_cong_transport_z",
        )
        results.append({"case": "4a_ho_context_transport_z", "kind": "positive", "ok": ok, "detail": detail})

        # 4b. Alpha-renamed binder (u instead of z)
        ok, detail, _ = derive_and_replay(
            work, prog_sc,
            f'(derive eqIn ("MD1") ("EqCongTransport" ("Q1") (u. ("M" u ("B"))) {t_ax_lhs} {t_a} ("P1279Ax" {t_a} {t_a})) ("Img" ("Q1") ("M" {t_ax_lhs} ("B"))) ("Img" ("Q1") ("M" {t_a} ("B"))))',
            "ho_cong_transport_alpha_u",
        )
        results.append({"case": "4b_alpha_renamed_binder_u", "kind": "positive", "ok": ok, "detail": detail})

        # 5. Native HO universal substitution (fresh x:Term in { ... })
        ok, detail, _ = derive_and_replay(
            work, prog_sc,
            f'(derive eqIn ("MA") ("EqSubst" (x. ("M" x ("M" ("M" ("M" x x) x) x))) (x. x) (x. ("P1279Ax" x x)) {t_b}) ("M" {t_b} ("M" ("M" ("M" {t_b} {t_b}) {t_b}) {t_b})) {t_b})',
            "ho_universal_subst",
        )
        results.append({"case": "5_ho_universal_subst_fresh", "kind": "positive", "ok": ok, "detail": detail})

        # 6. Scoped hypothetical implication (`with eqAssum in { ... }`)
        ok, detail, _ = derive_and_replay(
            work, prog_sc,
            f'(derive eqImp ("MA") ("EqConditional" {t_a} {t_b} ("EqCong" (z. ("M" z ("A"))) {t_a} {t_b} ("EqAssumP"))) {t_a} {t_b} ("M" {t_a} ("A")) ("M" {t_b} ("A")))',
            "scoped_hypothetical_imp",
        )
        results.append({"case": "6_scoped_hypothetical_imp", "kind": "positive", "ok": ok, "detail": detail})

        # 7. NEGATIVE: Collapsed distinction in D1 (q1(s)=q1(t)) must not reflect equality back to A.
        ok, detail = derive_must_refuse(
            work, prog_sc,
            f'(derive eqIn ("MA") ("PTableEq") {t_s} {t_t})',
            "no_reflect_collapsed_eq",
        )
        results.append({"case": "7_neg_no_reflect_collapsed_eq", "kind": "negative", "ok": ok, "detail": detail})

        # 8. NEGATIVE: Distinction in A (ObsADistinct: s != t in A) must not transport forward to D1.
        ok, detail = derive_must_refuse(
            work, prog_sc,
            f'(derive neqIn ("MD1") ("PTableNeq") ("Img" ("Q1") {t_s}) ("Img" ("Q1") {t_t}))',
            "no_forward_neq_transport",
        )
        results.append({"case": "8_neg_no_forward_neq_transport", "kind": "negative", "ok": ok, "detail": detail})

        # 9. NEGATIVE: Changed model with same input refuses receipt from StampCompression.
        ok, detail = replay_must_fail(
            work, prog_chg, rec_forced,
            f'neqIn ("MA") ("NeqReflect" ("Q1") ("PTableNeq")) {t_a} {t_t}',
            "changed_model_same_input",
        )
        results.append({"case": "9_neg_changed_model_same_input", "kind": "negative", "ok": ok, "detail": detail})

        # 10. NEGATIVE: Stale/mismatched conclusion refused by receiving theory.
        ok, detail = replay_must_fail(
            work, prog_sc, rec_forced,
            f'neqIn ("MA") ("NeqReflect" ("Q1") ("PTableNeq")) {t_a} {t_b}',
            "stale_mismatched_conclusion",
        )
        results.append({"case": "10_neg_stale_mismatched_conclusion", "kind": "negative", "ok": ok, "detail": detail})

        # 11. NEGATIVE: Stronger ambient assumption in SenderStronger refused by weaker receiving theory.
        ok_s, det_s, rec_strong = derive_and_replay(
            work, prog_strong,
            f'(derive eqIn ("MD1") ("EqTransport" ("Q1") ("PExtraAssum")) ("Img" ("Q1") {t_a}) ("Img" ("Q1") {t_b}))',
            "sender_stronger_proof",
        )
        assert ok_s, f"SenderStronger should derive its own extra-assumption theorem: {det_s}"
        ok, detail = replay_must_fail(
            work, prog_sc, rec_strong,
            f'eqIn ("MD1") ("EqTransport" ("Q1") ("PExtraAssum")) ("Img" ("Q1") {t_a}) ("Img" ("Q1") {t_b})',
            "stronger_sender_assumption_rejected",
        )
        results.append({"case": "11_neg_stronger_sender_refused_by_receiver", "kind": "negative", "ok": ok, "detail": detail})

        # 12. NEGATIVE: Scoped assumption must not escape `with eqAssum`.
        ok, detail = derive_must_refuse(
            work, prog_sc,
            f'(derive eqIn ("MA") ("EqAssumP") {t_a} {t_b})',
            "scoped_assum_escape",
        )
        results.append({"case": "12_neg_scoped_assumption_no_escape", "kind": "negative", "ok": ok, "detail": detail})

        # 13. NEGATIVE: Context hole mismatch / duplicate-hole violation refused.
        ok, detail = derive_must_refuse(
            work, prog_sc,
            f'(derive eqIn ("MD1") ("EqCongTransport" ("Q1") (z. ("M" z z)) {t_ax_lhs} {t_a} ("P1279Ax" {t_a} {t_a})) ("Img" ("Q1") ("M" {t_ax_lhs} ("B"))) ("Img" ("Q1") ("M" {t_a} ("B"))))',
            "binder_context_mismatch",
        )
        results.append({"case": "13_neg_context_hole_mismatch", "kind": "negative", "ok": ok, "detail": detail})

        # 14. NEGATIVE: Variable capture attempt (substituting free var mismatch under `fresh x`) refused.
        ok, detail = derive_must_refuse(
            work, prog_sc,
            f'(derive eqIn ("MA") ("EqSubst" (x. ("M" x ("A"))) (x. x) (x. ("P1279Ax" x ("A"))) {t_b}) ("M" {t_b} ("A")) {t_b})',
            "binder_capture_mismatch",
        )
        results.append({"case": "14_neg_fresh_binder_capture_refused", "kind": "negative", "ok": ok, "detail": detail})

    all_ok = all(r["ok"] for r in results)
    summary = {
        "module": str(MOD_PATH.name),
        "all_passed": all_ok,
        "total_checks": len(results),
        "passed": sum(1 for r in results if r["ok"]),
        "elapsed_s": round(time.perf_counter() - t0, 3),
        "cases": results,
    }
    for r in results:
        tag = "PASS" if r["ok"] else "FAIL"
        print(f"  [{tag}] {r['case']:44s} ({r['kind']:8s}) {r['detail']}")
    print(f"\nGSLT/Transform suite: {summary['passed']}/{summary['total_checks']} passed ({summary['elapsed_s']}s)")
    if not all_ok:
        sys.exit(1)
    return summary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="optional file for a fresh result")
    args = parser.parse_args()
    out = run_all_checks()
    if args.out:
        with args.out.open("x") as stream:
            json.dump(out, stream, indent=2)
