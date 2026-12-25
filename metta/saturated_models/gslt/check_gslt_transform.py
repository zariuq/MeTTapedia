#!/usr/bin/env python3
"""Compile & run higher-order GSLT proof calculi through CeTTa's GSLT -> Transform
compiler (`lib/tcalc_gslt_transform.metta`) and verify `(derive ...)` +
conclusion-bound `(read-judgment ...)` replay + negative controls in `cetta --lang tcalc`.
"""

from __future__ import annotations

import json
import os
import subprocess
import tempfile
import sys
import time
from pathlib import Path
from typing import List, Tuple

HERE = Path(__file__).resolve().parent
CETTA_ROOT = Path(os.environ.get("CETTA_ROOT", HERE / "../../../../hyperon/cetta-shared-opt-audit-20260807")).resolve()
CETTA = CETTA_ROOT / "cetta"
GSLT_TRANSFORM_LIB = CETTA_ROOT / "lib/tcalc_gslt_transform.metta"
WORK: Path


def compile_theory(mod_path: Path, theory: str, out_tcalc: Path) -> Tuple[bool, str, float]:
    t0 = time.time()
    WORK.mkdir(parents=True, exist_ok=True)
    driver = WORK / f"compile_{theory}.metta"
    driver.write_text(
        f'!(import! &self {json.dumps(str(GSLT_TRANSFORM_LIB))})\n'
        f'!(case (gslt:compile-transform {json.dumps(str(mod_path))} {json.dumps(theory)} LNil)\n'
        f'  (((Compiled $rules $frames $text)\n'
        f'    (let $w (fs:write {json.dumps(str(out_tcalc))} $text) (compiled {json.dumps(theory)} $rules $frames)))\n'
        f'   ($err $err)))\n'
    )
    res = subprocess.run([str(CETTA), str(driver)], capture_output=True, text=True, timeout=60)
    dt = (time.time() - t0) * 1000.0
    out = (res.stdout + "\n" + res.stderr).strip()
    ok = res.returncode == 0 and f'(compiled "{theory}" ' in out and out_tcalc.exists()
    return ok, out, dt


def run_tcalc(program_text: str, queries: List[str], tag: str) -> Tuple[int, List[str], str]:
    qpath = WORK / f"run_{tag}.tcalc"
    qpath.write_text(program_text + "\n" + "\n".join(queries) + "\n")
    res = subprocess.run([str(CETTA), "--lang", "tcalc", str(qpath)], capture_output=True, text=True, timeout=60)
    lines = res.stdout.splitlines()
    return res.returncode, lines, res.stderr.strip()


def derive_and_replay(program_text: str, derive_cmd: str, tag: str) -> Tuple[bool, str, str]:
    rc, lines, err = run_tcalc(program_text, [derive_cmd], f"derive_{tag}")
    if rc != 0:
        return False, f"rc={rc} err={err}", ""
    answered = [ln for ln in lines if ln.startswith("(queried ") and ln.endswith(" answered)")]
    receipts = [ln for ln in lines if ln.startswith("(derivation ")]
    if not answered or not receipts:
        return False, f"not answered: {lines[-5:]}", ""
    # Replay against the requested conclusion, not whatever the receipt proves.
    goal = derive_cmd.removeprefix("(derive ")[:-1]
    if " (out " in goal:
        goal = goal.replace(" (out ", " ", 1)[:-1]
    if len(receipts) != 1 or len(answered) != 1:
        return False, "ambiguous evidence", ""
    r_rc, r_lines, r_err = run_tcalc(program_text, [
        f"(read-judgment {receipts[0]} (conclusion ({goal})))"], f"replay_{tag}")
    checked = [ln for ln in r_lines if ln.startswith("(judgment-proof checked ")]
    if r_rc != 0 or len(checked) != 1:
        return False, f"replay failed rc={r_rc} lines={r_lines} err={r_err}", receipts[0]
    ev_lines = [ln for ln in lines if ln.startswith("(evidence ")]
    return True, f"steps={len(ev_lines)} -> {checked[0][:90]}", receipts[0]


def must_refuse(program_text: str, query_cmd: str, tag: str) -> Tuple[bool, str]:
    rc, lines, err = run_tcalc(program_text, [query_cmd], f"neg_{tag}")
    refused = [ln for ln in lines if ln.startswith("(queried ") and ln.endswith(" refused)")]
    answered = [ln for ln in lines if ln.startswith("(queried ") and ln.endswith(" answered)")]
    if rc == 0 and refused and not answered:
        return True, refused[0]
    return False, f"UNEXPECTED rc={rc} lines={lines[-6:]} err={err}"


def main() -> int:
    global WORK
    with tempfile.TemporaryDirectory(prefix="gslt-") as directory:
        WORK = Path(directory)
        return run_suite()


def run_suite() -> int:
    passed = 0
    failed = 0

    def record(name: str, ok: bool, detail: str) -> None:
        nonlocal passed, failed
        print(f"[{'PASS' if ok else 'FAIL'}] {name:46s}: {detail}")
        if ok:
            passed += 1
        else:
            failed += 1

    fb_mod = HERE / "FiniteBijectivity.module"
    gj_mod = HERE / "OrderedCompletionGJ.module"

    print("=== 1. Compiling Higher-Order GSLT Modules -> Transform (.tcalc) ===")
    compiled: dict[str, str] = {}
    for mod, theory in [
        (fb_mod, "Run477"),
        (fb_mod, "Run3588"),
        (fb_mod, "Run906"),
        (fb_mod, "RunCancel"),
        (gj_mod, "RunReg1"),
        (gj_mod, "RunCommIdem"),
    ]:
        out_path = WORK / f"{theory}.tcalc"
        ok, out, dt = compile_theory(mod, theory, out_path)
        last = out.splitlines()[-1] if out.splitlines() else out
        record(f"GSLT_compile_{theory}", ok, f"{dt:.1f}ms -> {last}")
        if ok:
            compiled[theory] = out_path.read_text()

    if len(compiled) < 6:
        print(f"\nSUMMARY: {passed}/{passed + failed} passed, {failed} failed (stopping early)")
        return 1

    print("\n=== 2. FiniteBijectivity Higher-Order GSLT -> Transform Live Derive & Replay ===")
    # T1: STAMP 477_1426 via PRotate (native binders ^u, ^x)
    pf477 = (
        '("PRotate" '
        '  (u. ("M" ("A") u)) '
        '  (u. ("M" u ("M" ("A") ("M" ("A") ("A"))))) '
        '  (x. ("PSymm" ("PAx477" x ("A")))) '
        '  ("A"))'
    )
    ok, det, _ = derive_and_replay(compiled["Run477"], f"(derive noFiniteModel {pf477})", "477")
    record("T1_477_1426_PRotate_derive_and_replay", ok, det)

    # T2: STAMP 3588_1426 via PRotateImage2 (native 2-ary image binder ^u.^v, automatic capture avoidance)
    # Axiom 3588: M(x, y) = M(z, M(M(x, y), z))
    # H(u, v) = M(u, v)
    # F(x) = M(b, x)  = H(b, x)   -> aF1(x) = b, aF2(x) = x
    # G(x) = M(x, b)  = H(x, b)   -> aG1(x) = x, aG2(x) = b
    # F(G(H(u, v))) = M(b, M(M(u, v), b)) = M(u, v) = H(u, v) by PSymm(PAx3588(u, v, b)).
    # Rotated at (a, a): G(F(H(a, a))) = M(M(b, M(a, a)), b) = M(a, a) == Goal3588.
    pf3588 = (
        '("PRotateImage2" '
        '  (x. ("M" ("B") x)) '
        '  (x. ("M" x ("B"))) '
        '  (u. (v. ("M" u v))) '
        '  (x. ("B")) '
        '  (x. x) '
        '  (x. x) '
        '  (x. ("B")) '
        '  (u. (v. ("PSymm" ("PAx3588" u v ("B"))))) '
        '  ("A") ("A"))'
    )
    ok, det, _ = derive_and_replay(compiled["Run3588"], f"(derive noFiniteModel {pf3588})", "3588")
    record("T2_3588_PRotateImage2_derive_and_replay", ok, det)

    # T2b: STAMP 906_3862 via PBinarySwapFiber (all 5 side conditions automatic by HO binder scope)
    # Axiom 906: M(y, M(M(y, x), M(x, x))) = x
    # L(y, x) = M(y, x), G(y, x) = M(M(y, x), M(x, x)), f(x, z) = M(z, M(x, x))
    # s = M(a, a), t = M(a, s):
    #   h1 = PRotate on L_a at a: M(t, M(s, s)) = a
    #   h2 = PAx906(a, t):        M(t, M(M(t, a), s)) = a
    #   coll = PCancelL on L_t:   M(s, s) = M(M(t, a), s)  i.e.  f(a, L(a, a)) = f(a, L(t, a))
    #   PBinarySwapFiber =>       L(a, a) = L(t, a)  ==  M(a, a) = M(M(a, M(a, a)), a) == Goal906.
    s906 = '("M" ("A") ("A"))'
    t906 = f'("M" ("A") {s906})'
    pf_h1_906 = (
        '("PRotate" '
        '  (z. ("M" ("A") z)) '
        '  (z. ("M" ("M" ("A") z) ("M" z z))) '
        '  (x. ("PAx906" x ("A"))) '
        '  ("A"))'
    )
    pf_h2_906 = f'("PAx906" ("A") {t906})'
    pf_coll_906 = (
        f'("PCancelL" '
        f'  (z. ("M" {t906} z)) '
        f'  (z. ("M" ("M" {t906} z) ("M" z z))) '
        f'  ("M" {s906} {s906}) '
        f'  ("M" ("M" {t906} ("A")) {s906}) '
        f'  (x. ("PAx906" x {t906})) '
        f'  ("PTrans" {pf_h1_906} ("PSymm" {pf_h2_906})))'
    )
    pf906 = (
        f'("PBinarySwapFiber" '
        f'  (y. (x. ("M" y x))) '
        f'  (y. (x. ("M" ("M" y x) ("M" x x)))) '
        f'  (x. (z. ("M" z ("M" x x)))) '
        f'  ("A") ("A") {t906} '
        f'  (y. (x. ("PAx906" x y))) '
        f'  (y. (x. ("PAx906" x y))) '
        f'  {pf_coll_906})'
    )
    ok, det, _ = derive_and_replay(compiled["Run906"], f"(derive noFiniteModel {pf906})", "906")
    record("T2b_906_PBinarySwapFiber_derive_and_replay", ok, det)

    # T3: PCancelL + PCong + PTrans on CancelExample
    pf_cancel = (
        '("PCancelL" '
        '  (x. ("F" x)) '
        '  (x. ("G" x)) '
        '  ("A") ("B") '
        '  (x. ("PAxFG" x)) '
        '  ("PAxColl"))'
    )
    ok, det, _ = derive_and_replay(compiled["RunCancel"], f"(derive noFiniteModel {pf_cancel})", "cancel")
    record("T3_CancelExample_PCancelL_derive_and_replay", ok, det)

    # T3b: Higher-order single-rule PCong (arbitrary context ^z. M(z, z)).
    pf_cong = f'("PCong" (z. ("M" z z)) {pf_cancel})'
    ok, det, _ = derive_and_replay(
        compiled["RunCancel"],
        f'(derive proves {pf_cong} (out ("M" ("A") ("A")) ("M" ("B") ("B"))))',
        "cong",
    )
    record("T3b_HO_PCong_multi_hole_derive_and_replay", ok, det)

    print("\n=== 3. OrderedCompletionGJ Higher-Order GSLT -> Transform Live Derive & Replay ===")
    # T4: Regression problem 1 (m(a, X) = m(X, a)): open-axiom GJUniversal proof via GJSplit + GJVarElim + GJStepL.
    # Under fresh x:Term, prove gj(M(a, x), M(x, a)):
    #   GJSplit a x:
    #     branch a > x: GJStepL (z. z) (M a x) (M x a) (OrdKBOLexSwap (OrdBase)) (GJRefl)
    #     branch a = x: GJVarElim (z. M z x) (z. M x z) a x (EqBase) (GJRefl)
    #     branch x > a: GJStepR (z. z) (M x a) (M a x) (OrdKBOLexSwap (OrdBase)) (GJRefl)
    gj_reg1 = (
        '("GJUniversal" (x. '
        '  ("GJSplit" ("A") x '
        '    ("GJStepL" (z. z) ("M" ("A") x) ("M" x ("A")) ("OrdKBOLexSwap" ("OrdBase")) ("GJRefl")) '
        '    ("GJVarElim" (z. ("M" z x)) (z. ("M" x z)) ("A") x ("EqBase") ("GJRefl")) '
        '    ("GJStepR" (z. z) ("M" x ("A")) ("M" ("A") x) ("OrdKBOLexSwap" ("OrdBase")) ("GJRefl")))))'
    )
    ok, det, _ = derive_and_replay(
        compiled["RunReg1"],
        f'(derive gjAll1 {gj_reg1} (x. ("M" ("A") x)) (x. ("M" x ("A"))))',
        "reg1_gj",
    )
    record("T4_Reg1_GJSplit_GJVarElim_derive_and_replay", ok, det)

    # T5: CommIdemMagma: universal 2-var GJ proof of CP m(m(x, y), m(y, x)) ~ m(x, y) under GJSplit x y.
    # Wait: simplify cleanly — prove universal open-axiom comm m(x, y) = m(y, x) and CP m(m(x,y), m(y,x)) ~ m(x,y).
    # Under x > y:
    #   LHS = M(M(x,y), M(y,x)):
    #     StepL at context (z. M(z, M(y,x))) rewriting M(x,y) -> M(y,x) via OrdKBOLexSwap(OrdBase) -> M(M(y,x), M(y,x))
    #     StepL at root (z. z) rewriting M(M(y,x), M(y,x)) -> M(y,x) via OrdDirect(KBOIdemDrop) -> M(y,x)
    #   RHS = M(x,y):
    #     StepR at root (z. z) rewriting M(x,y) -> M(y,x) via OrdKBOLexSwap(OrdBase) -> M(y,x).
    # Under x = y:
    #   GJVarElim (z. M(M(z,y), M(y,z))) (z. M(z,y)) x y EqBase:
    #     LHS = M(M(y,y), M(y,y)) -> StepL at root -> M(y,y) == RHS.
    # Under y > x:
    #   LHS = M(M(x,y), M(y,x)):
    #     StepL at context (z. M(M(x,y), z)) rewriting M(y,x) -> M(x,y) via OrdKBOLexSwap(OrdBase) -> M(M(x,y), M(x,y))
    #     StepL at root (z. z) -> M(x,y) == RHS.
    gj_comm_idem = (
        '("GJUniversal2" (x. (y. '
        '  ("GJSplit" x y '
        '    ("GJStepL" (z. ("M" z ("M" y x))) ("M" x y) ("M" y x) ("OrdKBOLexSwap" ("OrdBase")) '
        '      ("GJStepL" (z. z) ("M" ("M" y x) ("M" y x)) ("M" y x) ("OrdDirect") '
        '        ("GJStepR" (z. z) ("M" x y) ("M" y x) ("OrdKBOLexSwap" ("OrdBase")) ("GJRefl")))) '
        '    ("GJVarElim" (z. ("M" ("M" z y) ("M" y z))) (z. ("M" z y)) x y ("EqBase") '
        '      ("GJStepL" (z. z) ("M" ("M" y y) ("M" y y)) ("M" y y) ("OrdDirect") ("GJRefl"))) '
        '    ("GJStepL" (z. ("M" ("M" x y) z)) ("M" y x) ("M" x y) ("OrdKBOLexSwap" ("OrdBase")) '
        '      ("GJStepL" (z. z) ("M" ("M" x y) ("M" x y)) ("M" x y) ("OrdDirect") ("GJRefl")))))))'
    )
    ok, det, _ = derive_and_replay(
        compiled["RunCommIdem"],
        f'(derive gjAll2 {gj_comm_idem} (x. (y. ("M" ("M" x y) ("M" y x)))) (x. (y. ("M" x y))))',
        "comm_idem_cp",
    )
    record("T5_CommIdem_2var_HO_context_CP_derive_replay", ok, det)

    # T6: GJInfeasible branch pruning (nested GJSplit where inconsistent branch x > y and y > x is pruned by OrdTrans)
    gj_infeas = (
        '("GJUniversal2" (x. (y. '
        '  ("GJSplit" x y '
        '    ("GJSplit" y x '
        '      ("GJInfeasible" x ("OrdTrans" y ("OrdBase") ("OrdBase"))) '
        '      ("GJInfeasible" x ("OrdEqR" y ("OrdBase") ("EqBase"))) '
        '      ("GJStepL" (z. z) ("M" x y) ("M" y x) ("OrdKBOLexSwap" ("OrdBase")) ("GJRefl"))) '
        '    ("GJVarElim" (z. ("M" z y)) (z. ("M" y z)) x y ("EqBase") ("GJRefl")) '
        '    ("GJStepR" (z. z) ("M" y x) ("M" x y) ("OrdKBOLexSwap" ("OrdBase")) ("GJRefl"))))))'
    )
    ok, det, _ = derive_and_replay(
        compiled["RunCommIdem"],
        f'(derive gjAll2 {gj_infeas} (x. (y. ("M" x y))) (x. (y. ("M" y x))))',
        "infeas_prune",
    )
    record("T6_GJInfeasible_cycle_pruning_derive_replay", ok, det)

    print("\n=== 4. Adversarial Negative Controls in Native Transform ===")
    # N1: Forged PRotate (swapped F)
    bad_477 = (
        '("PRotate" (u. ("M" u ("A"))) (u. ("M" u ("M" ("A") ("M" ("A") ("A"))))) '
        '  (x. ("PSymm" ("PAx477" x ("A")))) ("A"))'
    )
    ok, det = must_refuse(compiled["Run477"], f"(query noFiniteModel {bad_477})", "bad_477")
    record("N1_forged_PRotate_refused", ok, det)

    # N2: Forged PRotateImage2 (F not factoring through H)
    bad_3588 = (
        '("PRotateImage2" '
        '  (x. x) '
        '  (x. ("M" x ("B"))) '
        '  (u. (v. ("M" u v))) '
        '  (x. ("B")) (x. x) (x. x) (x. ("B")) '
        '  (u. (v. ("PSymm" ("PAx3588" u v ("B"))))) ("A") ("A"))'
    )
    ok, det = must_refuse(compiled["Run3588"], f"(query noFiniteModel {bad_3588})", "bad_3588")
    record("N2_forged_PRotateImage2_not_in_image_refused", ok, det)

    # N3: Forged PCancelL (swapped u/v goal mismatch)
    bad_cancel = (
        '("PCancelL" (x. ("F" x)) (x. ("G" x)) ("B") ("A") (x. ("PAxFG" x)) ("PAxColl"))'
    )
    ok, det = must_refuse(compiled["RunCancel"], f"(query noFiniteModel {bad_cancel})", "bad_cancel")
    record("N3_forged_PCancelL_refused", ok, det)

    # N4: Forged GJSplit (trying GJRefl on unjoined < branch)
    bad_reg1 = (
        '("GJUniversal" (x. '
        '  ("GJSplit" ("A") x '
        '    ("GJStepL" (z. z) ("M" ("A") x) ("M" x ("A")) ("OrdKBOLexSwap" ("OrdBase")) ("GJRefl")) '
        '    ("GJVarElim" (z. ("M" z x)) (z. ("M" x z)) ("A") x ("EqBase") ("GJRefl")) '
        '    ("GJRefl"))))'
    )
    ok, det = must_refuse(
        compiled["RunReg1"],
        f'(query gjAll1 {bad_reg1} (x. ("M" ("A") x)) (x. ("M" x ("A"))))',
        "bad_reg1",
    )
    record("N4_forged_GJSplit_branch_refused", ok, det)

    # N5: Forged GJStepL using OrdBase outside any `with gtAssum` scope.
    bad_scope = (
        '("GJUniversal" (x. '
        '  ("GJStepL" (z. z) ("M" ("A") x) ("M" x ("A")) ("OrdKBOLexSwap" ("OrdBase")) ("GJRefl"))))'
    )
    ok, det = must_refuse(
        compiled["RunReg1"],
        f'(query gjAll1 {bad_scope} (x. ("M" ("A") x)) (x. ("M" x ("A"))))',
        "bad_scope",
    )
    record("N5_forged_OrdBase_outside_scope_refused", ok, det)

    # N6: Forged GJInfeasible without a cycle.
    bad_infeas = (
        '("GJUniversal2" (x. (y. '
        '  ("GJSplit" x y '
        '    ("GJInfeasible" x ("OrdBase")) '
        '    ("GJVarElim" (z. ("M" z y)) (z. ("M" y z)) x y ("EqBase") ("GJRefl")) '
        '    ("GJStepR" (z. z) ("M" y x) ("M" x y) ("OrdKBOLexSwap" ("OrdBase")) ("GJRefl"))))))'
    )
    ok, det = must_refuse(
        compiled["RunCommIdem"],
        f'(query gjAll2 {bad_infeas} (x. (y. ("M" x y))) (x. (y. ("M" y x))))',
        "bad_infeas",
    )
    record("N6_forged_GJInfeasible_no_cycle_refused", ok, det)

    # N7: Forged PBinarySwapFiber (wrong collision proof)
    bad_906 = (
        f'("PBinarySwapFiber" '
        f'  (y. (x. ("M" y x))) '
        f'  (y. (x. ("M" ("M" y x) ("M" x x)))) '
        f'  (x. (z. ("M" z ("M" x x)))) '
        f'  ("A") ("A") {t906} '
        f'  (y. (x. ("PAx906" x y))) '
        f'  (y. (x. ("PAx906" x y))) '
        f'  ("PRefl" ("M" {s906} {s906})))'
    )
    ok, det = must_refuse(compiled["Run906"], f"(query noFiniteModel {bad_906})", "bad_906")
    record("N7_forged_PBinarySwapFiber_refused", ok, det)

    print("=" * 84)
    print(f"GSLT -> TRANSFORM PROOF CALCULUS SUMMARY: {passed}/{passed + failed} passed, {failed} failed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
