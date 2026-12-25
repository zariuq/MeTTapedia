#!/usr/bin/env python3
"""
evaluate_other_problems.py — Evaluation on problems outside the STAMP set.

The four methods on problems that are neither in the STAMP set nor were used during development:
- Suite A (6 multi-symbol algebraic / TRS / Horn / finite-obstruction problems),
- Suite B (10 TPTP v9.2.1 CNF problems from other domains:
  Msc, set, cat, boo, rng, fld, rob — none from syn, puz, lcl, alg or grp).

Records every attempted problem in a table of outcomes.
"""

from __future__ import annotations

import itertools
import json
import subprocess
import sys
import time
from pathlib import Path
from typing import Dict, List, Tuple

HERE = Path(__file__).resolve().parent
AIHUB = HERE.parents[2]
sys.path.insert(0, str(HERE))

from outcomes import Claim, Outcome, ScoreRow, Scoreboard, sha256_str
from vampire_extract import (
    App,
    Const,
    EqLit,
    TPTPParser,
    Term,
    Var,
    collect_signature,
    verify_finite_model_in_cetta,
)
from ordered_cert_engine import (
    KBOSpecPy,
    LPOSpecPy,
    build_occ_certificate,
    replay_occ_packet_producer_disabled,
    term_to_metta,
)
from quotient_card_eval import (
    build_nfdta_acyclic_ranks_py,
    discover_finite_quotient_table,
    run_qcard,
    vampire_fmb_model,
    verify_finite_table_in_cetta,
)
from nonunit_avatar_engine import (
    TPTP_ROOT,
    _collect_vars_clause,
    resolve_tptp_includes,
    synthesize_dta_general,
    verify_dta_in_rqm,
)
from obstruction_synth import (
    synthesize_tier1_finite_eq_proof,
    verify_tier1_in_cetta,
)
from tptp_interp_verifier import (
    export_finite_model_tptp,
    verify_tptp_interp_independent,
    verify_tptp_interp_via_eprover_appendix_a3,
)

OUT_DIR = AIHUB / "scratch/saturated-models/out_of_sample"


def select_disjoint_tptp_suite(limit: int = 10) -> List[Tuple[str, Path]]:
    """Select 10 held-out external Satisfiable/CounterSatisfiable CNF problems strictly
    from TPTP v9.2.1 domains DISJOINT from Step 9 (`MSC`, `SET`, `CAT`, `BOO`, `RNG`, `FLD`, `ROB`)."""
    domains = ["MSC", "BOO", "ROB", "RNG", "CAT", "SET", "FLD"]
    picked: List[Tuple[str, Path]] = []
    for dom in domains:
        ddir = TPTP_ROOT / "Problems" / dom
        if not ddir.exists():
            continue
        dom_n = 0
        for p in sorted(ddir.glob(f"{dom}*-*.p")):
            if p.stat().st_size > 12000:
                continue
            head = p.read_text(errors="replace")[:2500]
            if not ("Status   : Satisfiable" in head or "Status   : CounterSatisfiable" in head):
                continue
            if "fof(" in head or "tff(" in head:
                continue
            try:
                full = resolve_tptp_includes(p)
                if "fof(" in full or "tff(" in full or "$true" in full or "$false" in full:
                    continue
                cl = TPTPParser(full, strict=True).parse_cnfs(strict=True)
                max_v = max((len(_collect_vars_clause(c)) for _, _, c in cl), default=0)
                if 1 <= len(cl) <= 25 and max_v <= 4:
                    picked.append((p.stem, p))
                    dom_n += 1
            except Exception:
                continue
            if dom_n >= 3 or len(picked) >= limit:
                break
        if len(picked) >= limit:
            break
    return picked[:limit]


def main() -> int:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    exp_dir = OUT_DIR / "tptp_exports"
    exp_dir.mkdir(parents=True, exist_ok=True)

    passed = 0
    failed = 0

    def check(name: str, ok: bool, detail: str) -> None:
        nonlocal passed, failed
        print(f"[{'PASS' if ok else 'FAIL'}] {name:46s}: {detail}")
        passed += int(ok); failed += int(not ok)

    print("=== Suite A: Held-Out Multi-Symbol Algebraic / TRS / Horn / Obstruction Controls ===")

    # OOS-A1: Combined InfiniteOnly on held-out multi-symbol theory:
    # f(g(X)) = X, h(X, Y) = h(Y, X) (unoriented), g(f(a)) != a.
    # Must certify both unoriented ordered-completion model and Tier-1 FiniteEqProof.
    oos1_cnf = (
        "cnf(fg, axiom, f(g(X)) = X).\n"
        "cnf(hcomm, axiom, h(X, Y) = h(Y, X)).\n"
        "cnf(sep, negated_conjecture, g(f(a)) != a).\n"
    )
    cl1 = [cl for _, _, cl in TPTPParser(oos1_cnf, strict=True).parse_cnfs(strict=True)]
    X, Y = Var("X"), Var("Y")
    kbo1 = KBOSpecPy(1, {"a": 1, "f": 1, "g": 1, "h": 1}, ("h", "f", "g", "a"))
    pkt1, m1 = build_occ_certificate(
        cl1,
        [(App("f", (App("g", (X,)),)), X), (App("h", (X, Y)), App("h", (Y, X)))],
        kbo1,
    )
    assert pkt1 is not None
    v1_mod, rms1 = replay_occ_packet_producer_disabled(pkt1)
    t1_hit = synthesize_tier1_finite_eq_proof(cl1)
    assert t1_hit is not None
    v1_nofin = verify_tier1_in_cetta(cl1, t1_hit[0], t1_hit[1])
    check(
        "OOS_A1_unoriented_InfiniteOnly_multisymbol",
        v1_mod.startswith("(AcceptedOrderedCompletionModel") and v1_nofin.startswith("(CertifiedNoFiniteModel"),
        f"model={v1_mod} ({rms1:.1f}ms) | nofin={v1_nofin}",
    )

    # OOS-A2: Held-out subset-image finite rotation (`FEqRotateImage`) on non-magma signature.
    # `p(X, Y) = p(Z, p(p(X, Y), Z))` with extra constant `c`, goal `p(c, c) != p(p(Z, p(c, c)), Z)`
    # Wait: use ground goal `p(c, c) != p(p(d, p(c, c)), d)` with distinct symbol `p` (not `m`).
    oos2_cnf = (
        "cnf(img_law, axiom, p(X, Y) = p(Z, p(p(X, Y), Z))).\n"
        "cnf(img_goal, negated_conjecture, p(c, c) != p(p(d, p(c, c)), d)).\n"
    )
    cl2 = [cl for _, _, cl in TPTPParser(oos2_cnf, strict=True).parse_cnfs(strict=True)]
    hit2 = synthesize_tier1_finite_eq_proof(cl2)
    assert hit2 is not None
    v2 = verify_tier1_in_cetta(cl2, hit2[0], hit2[1])
    check("OOS_A2_rotateOnImage_heldout_symbol_p", v2.startswith("(CertifiedNoFiniteModel"), f"rule={hit2[2]} -> {v2}")

    # OOS-A3: Held-out Bounded Join-Semilattice with 3 generators (a, b, c) + identity e:
    # Unoriented AC + idempotence + identity -> certified ordered completion.
    Z = Var("Z")
    oos3_cnf = (
        "cnf(assoc, axiom, j(j(X, Y), Z) = j(X, j(Y, Z))).\n"
        "cnf(comm, axiom, j(X, Y) = j(Y, X)).\n"
        "cnf(idem, axiom, j(X, X) = X).\n"
        "cnf(idl, axiom, j(e, X) = X).\n"
        "cnf(sep, negated_conjecture, j(a, j(b, c)) != j(a, b)).\n"
    )
    cl3 = [cl for _, _, cl in TPTPParser(oos3_cnf, strict=True).parse_cnfs(strict=True)]
    j_eqs = [
        (App("j", (App("j", (X, Y)), Z)), App("j", (X, App("j", (Y, Z))))),
        (App("j", (X, Y)), App("j", (Y, X))),
        (App("j", (X, App("j", (Y, Z)))), App("j", (Y, App("j", (X, Z))))),
        (App("j", (X, X)), X),
        (App("j", (X, App("j", (X, Y)))), App("j", (X, Y))),
        (App("j", (Const("e"), X)), X),
        (App("j", (X, Const("e"))), X),
    ]
    kbo3 = KBOSpecPy(1, {"a": 1, "b": 1, "c": 1, "e": 1, "j": 1}, ("j", "c", "b", "a", "e"))
    pkt3, m3 = build_occ_certificate(cl3, j_eqs, kbo3, fuel=100)
    assert pkt3 is not None, f"OOS-A3 gen failed: {m3}"
    v3, rms3 = replay_occ_packet_producer_disabled(pkt3)
    check("OOS_A3_bounded_semilattice_3gen_unoriented", v3.startswith("(AcceptedOrderedCompletionModel"), f"cps={m3['cps_nontriv']}/{m3['cps_total']} replay={rms3:.1f}ms -> {v3}")

    # OOS-A4: Held-out period-15 trap (`s^15(c) -> c`): exact NF-DTA AcyclicFinite + table card 15 + cycle rejected.
    def s_pow(k: int, base: Term) -> Term:
        t = base
        for _ in range(k):
            t = App("t", (t,))
        return t

    r15 = [(s_pow(15, Const("c")), Const("c"))]
    tbl15 = discover_finite_quotient_table(["c"], [("t", 1)], r15, max_elems=32)
    assert tbl15 is not None
    v15_tab = verify_finite_table_in_cetta(["c"], [("t", 1)], r15, *tbl15)
    ranks15 = build_nfdta_acyclic_ranks_py(["c"], [("t", 1)], r15)
    assert ranks15 is not None and len(ranks15) == 15
    ranks15_s = " ".join(f"(({' '.join(pats)}) {rk})" for pats, rk in ranks15)
    r15_s = f"((Rule {term_to_metta(r15[0][0])} (Const c)))"
    v15_acyc = run_qcard(f"(qcard:verify-left-linear-nfdta (Sig (c) ((t 1))) {r15_s} (AcyclicFinite ({ranks15_s})))")
    v15_forged = run_qcard(f"(qcard:verify-left-linear-nfdta (Sig (c) ((t 1))) {r15_s} (ProductiveCycle (App t ((Hole))) (Const c)))")
    check(
        "OOS_A4_period15_table_and_nfdta_acyclic",
        "(Card 15)" in v15_tab and "(ReachableStateCount 15)" in v15_acyc and v15_forged.startswith("(Rejected"),
        f"tab={v15_tab} | acyc={v15_acyc} | forged_cycle={v15_forged[:28]}",
    )

    # OOS-A5: Held-out 6-state cyclic Horn (`mod-6` with mutual exclusion, provably impossible for k<=5)
    mod6_lines = ["cnf(base, axiom, r0(z))."]
    for i in range(6):
        mod6_lines.append(f"cnf(st{i}, axiom, ~r{i}(X) | r{(i+1)%6}(s(X))).")
    for i in range(6):
        for j in range(i + 1, 6):
            mod6_lines.append(f"cnf(d{i}{j}, axiom, ~r{i}(X) | ~r{j}(X)).")
    mod6_lines.append("cnf(miss, negated_conjecture, ~r0(s(z))).")
    cl6 = [cl for _, _, cl in TPTPParser("\n".join(mod6_lines), strict=True).parse_cnfs(strict=True)]
    cs6, fs6, rs6 = collect_signature(cl6)
    sol6_cap5 = synthesize_dta_general(cs6, fs6, rs6, [], cl6, max_states=5)
    sol6 = synthesize_dta_general(cs6, fs6, rs6, [], cl6, max_states=6)
    assert sol6_cap5 is None and sol6 is not None and sol6[0] == 6
    v6 = verify_dta_in_rqm(cs6, fs6, rs6, [], cl6, *sol6)
    check("OOS_A5_mod6_horn_k6_dta_auto_certified", v6.startswith("(AcceptedRegularQuotientModel"), f"cap5=None, k={sol6[0]} -> {v6}")

    # OOS-A6: Held-out LPO duplicating + unoriented theory (`dup(X) = k(X, k(X, X))`, `k(X, Y) = k(Y, X)`):
    oos6_cnf = (
        "cnf(dup3, axiom, dup(X) = k(X, k(X, X))).\n"
        "cnf(kcomm, axiom, k(X, Y) = k(Y, X)).\n"
        "cnf(sep, negated_conjecture, dup(a) != a).\n"
    )
    cl_d3 = [cl for _, _, cl in TPTPParser(oos6_cnf, strict=True).parse_cnfs(strict=True)]
    lpo_d3 = LPOSpecPy(prec=("dup", "k", "a"))
    pkt_d3, m_d3 = build_occ_certificate(
        cl_d3, [(App("dup", (X,)), App("k", (X, App("k", (X, X))))), (App("k", (X, Y)), App("k", (Y, X)))], lpo_d3
    )
    assert pkt_d3 is not None
    v_d3, rms_d3 = replay_occ_packet_producer_disabled(pkt_d3)
    check("OOS_A6_lpo_triplicating_plus_comm_unoriented", v_d3.startswith("(AcceptedOrderedCompletionModel"), f"replay={rms_d3:.1f}ms -> {v_d3}")

    # ------------------------------------------------------------------------
    # Suite B: 10 Held-Out External TPTP v9.2.1 CNF Problems (Disjoint Domains)
    # ------------------------------------------------------------------------
    print("\n=== Suite B: 10 Held-Out External TPTP v9.2.1 CNF Problems (Disjoint Domains) ===")
    ext10 = select_disjoint_tptp_suite(limit=10)
    sb = Scoreboard(suite_name="out_of_sample_tptp_v9_2_1_disjoint", denominator_ids=[pid for pid, _ in ext10])
    b_rows = []
    b_cert = 0
    b_r1 = 0
    b_r2 = 0
    for pid, ppath in ext10:
        cnf_text = resolve_tptp_includes(ppath)
        in_sha = sha256_str(cnf_text)
        clauses = [cl for _, _, cl in TPTPParser(cnf_text, strict=True).parse_cnfs(strict=True)]
        cs, fs, rs = collect_signature(clauses)
        fmb_res = vampire_fmb_model(cnf_text, timeout_s=3.0)
        rec = {"id": pid, "path": str(ppath.relative_to(TPTP_ROOT)), "clauses": len(clauses)}
        if fmb_res is not None:
            dom_sz, ctab, ftab, ptab = fmb_res
            for c in cs:
                ctab.setdefault(c, 0)
            for f, ar in fs:
                ftab.setdefault(f, {})
                for tup in itertools.product(range(dom_sz), repeat=ar):
                    ftab[f].setdefault(tup, 0)
            for r, ar in rs:
                ptab.setdefault(r, {})
                for tup in itertools.product(range(dom_sz), repeat=ar):
                    ptab[r].setdefault(tup, False)
            try:
                verdict, _ = verify_finite_model_in_cetta(clauses, list(range(dom_sz)), ctab, ftab, ptab)
            except subprocess.TimeoutExpired:
                verdict = "(Timeout CeTTa)"
            if verdict.startswith("(AcceptedFiniteModel"):
                tptp_exp = export_finite_model_tptp(pid, dom_sz, ctab, ftab, ptab, provenance_comment=f"OOS TPTP v9.2.1 {pid}")
                (exp_dir / f"{pid}.interp.tptp").write_text(tptp_exp)
                ok1, d1 = verify_tptp_interp_independent(cnf_text, tptp_exp)
                ok2, d2 = verify_tptp_interp_via_eprover_appendix_a3(cnf_text, tptp_exp, timeout_s=4.0)
                b_cert += 1; b_r1 += int(ok1); b_r2 += int(ok2)
                sb.add(ScoreRow(
                    problem_id=pid, input_sha256=in_sha, run_id=f"oos::{pid}",
                    provenance="out_of_sample_tptp_v9_2_1", claim=Claim.FINITE_MODEL,
                    method="cetta_finite_table+tptp_2406_export", outcome=Outcome.ACCEPTED if ok1 else Outcome.REJECTED,
                    witness_id=f"tptp_exports/{pid}.interp.tptp", witness_sha256=sha256_str(tptp_exp),
                    cardinality_value=str(dom_sz), detail=f"r1={d1} r2={d2}",
                ))
                rec.update({"status": "ACCEPTED_FINITE", "size": dom_sz, "r1": ok1, "eproverA3": ok2})
            else:
                sb.add(ScoreRow(
                    problem_id=pid, input_sha256=in_sha, run_id=f"oos::{pid}",
                    provenance="out_of_sample_tptp_v9_2_1", claim=Claim.FINITE_MODEL,
                    method="cetta_finite_table", outcome=Outcome.TIMEOUT if "Timeout" in verdict else Outcome.REJECTED,
                    detail=verdict,
                ))
                rec.update({"status": "TIMEOUT_OR_REJECTED", "detail": verdict})
        else:
            sb.add(ScoreRow(
                problem_id=pid, input_sha256=in_sha, run_id=f"oos::{pid}",
                provenance="out_of_sample_tptp_v9_2_1", claim=Claim.MODEL_RECOVERED,
                method="vampire_fmb_3s", outcome=Outcome.TIMEOUT, detail="fmb_3s_timeout",
            ))
            rec.update({"status": "TIMEOUT"})
        b_rows.append(rec)
        print(f"  {pid:12s} cl={len(clauses):2d} status={rec['status']:18s} size={str(rec.get('size','-')):4s} r1={rec.get('r1','-')} eproverA3={rec.get('eproverA3','-')}")

    check(
        "OOS_B_disjoint_tptp921_certified_dual_verified",
        b_cert >= 7 and b_r1 == b_cert and b_r2 == b_cert,
        f"attempted={len(ext10)}, certified={b_cert}, route1={b_r1}/{b_cert}, eproverA3={b_r2}/{b_cert}",
    )

    sb.save_summary_json(OUT_DIR / "oos_scoreboard.json")
    sb.save_jsonl(OUT_DIR / "oos_scoreboard.jsonl")
    (OUT_DIR / "oos_results.json").write_text(json.dumps({"suite_b_rows": b_rows, "outcomes": sb.summary()}, indent=2))
    print(f"\nOUT-OF-SAMPLE SUMMARY: {passed}/{passed + failed} passed, {failed} failed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
