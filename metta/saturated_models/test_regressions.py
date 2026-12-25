#!/usr/bin/env python3
"""
Regression tests for the checkers and the result tables.

Every regression checks semantic verification verdicts (never brittle
string comparisons alone) and uses the result tables of outcomes.py. Re-run after
every significant change.
"""

from __future__ import annotations

import json
import pathlib
import sys
from typing import Dict, List, Tuple

HERE = pathlib.Path(__file__).resolve().parent
AIHUB = HERE.parents[2]
sys.path.insert(0, str(HERE))

from outcomes import Claim, NegativeControlRow, Outcome, ScoreRow, Scoreboard, sha256_str
from vampire_extract import (
    App,
    Clause,
    Const,
    EqLit,
    MalformedInputError,
    RelLit,
    TPTPParser,
    UnsupportedInputError,
    Var,
    build_trs_metta_packet,
    check_trs_from_saturation,
    collect_signature,
    discover_finite_cover,
    run_cetta_metta,
    run_eprover_sat,
    run_vampire_sat,
    safe_sym,
    synthesize_dta,
    synthesize_obstructions,
    term_to_metta,
    verify_finite_model_in_cetta,
    verify_obstruction_in_cetta,
    _classify_cetta_verdict,
)


def parse_strict(tptp: str) -> List[Clause]:
    return [cl for _, _, cl in TPTPParser(tptp, strict=True).parse_cnfs(strict=True)]


def reg1_comm_at_a(sb: Scoreboard) -> List[str]:
    """Regression 1: m(a,X)=m(X,a), m(a,a)!=a."""
    errs: List[str] = []
    tptp = """
cnf(comm_a, axiom, m(a, X) = m(X, a)).
cnf(goal, negated_conjecture, m(a, a) != a).
"""
    clauses = parse_strict(tptp)
    in_sha = sha256_str(tptp)

    v_status, v_sat = run_vampire_sat(tptp, use_avatar=False)
    e_status, e_sat = run_eprover_sat(tptp)
    if v_status not in ("Satisfiable", "CounterSatisfiable") or not v_sat:
        errs.append(f"R1: expected Vampire saturation, got {v_status} ({len(v_sat)} cl)")
    if e_status not in ("Satisfiable", "CounterSatisfiable") or not e_sat:
        errs.append(f"R1: expected E saturation, got {e_status} ({len(e_sat)} cl)")

    # Verify strict outcomes never counts HonestDecline as accepted.
    old_res = check_trs_from_saturation("reg1_comm_a", clauses, v_sat)
    old_outcome = _classify_cetta_verdict(old_res.get("cetta", ""), "(Accepted")
    probe_sb = Scoreboard("r1_decline_check", denominator_ids=["reg1_comm_a"])
    probe_sb.add(ScoreRow(
        problem_id="reg1_comm_a", input_sha256=in_sha, run_id="old_ordered_trs",
        provenance="fresh_vampire", claim=Claim.MODEL_RECOVERED,
        method="legacy_ordered_schema", outcome=old_outcome, detail=old_res.get("cetta", ""),
    ))
    if old_outcome == Outcome.DECLINED:
        misses = probe_sb.positive_failures([("reg1_comm_a", Claim.MODEL_RECOVERED)])
        if len(misses) != 1:
            errs.append("R1: Scoreboard failed to flag HonestDecline as non-acceptance!")
        sb.add_negative_control(NegativeControlRow(
            control_id="R1_decline_is_not_pass",
            category="scoreboard_semantics",
            method="outcomes",
            expected_outcomes=(Outcome.DECLINED,),
            actual_outcome=old_outcome,
            passed=(len(misses) == 1),
            detail=f"HonestDecline properly flagged as unaccepted ({old_res.get('cetta', '')})",
        ))

    # Separately validate the concrete 2-element model: a=0, m(x,y)=1, plus  query.
    dom = [0, 1]
    ctab = {"a": 0}
    ftab = {"m": {(0, 0): 1, (0, 1): 1, (1, 0): 1, (1, 1): 1}}
    rtab: Dict = {}
    q = "!(fmod:query-ground-eq (FiniteModelCert (0 1) ((a 0)) ((m (((0 0) 1) ((0 1) 1) ((1 0) 1) ((1 1) 1)))) ()) (App m ((Const a) (Const a))) (Const a))"
    verdict, cert_s = verify_finite_model_in_cetta(clauses, dom, ctab, ftab, rtab, extra_queries=[q])
    lines = [ln.strip() for ln in verdict.splitlines() if ln.strip()]
    ok_model = len(lines) >= 2 and lines[0] == "(AcceptedFiniteModel (Size 2))" and lines[1] == "(GroundEqFalse 1 0)"
    sb.add(ScoreRow(
        problem_id="R1_comm_at_a", input_sha256=in_sha, run_id="explicit_2elem",
        provenance="synthetic_control", claim=Claim.FINITE_MODEL,
        method="cetta_finite_table",
        outcome=Outcome.ACCEPTED if ok_model else Outcome.REJECTED,
        witness_id="R1:finite2" if ok_model else "",
        witness_sha256=sha256_str(cert_s) if ok_model else "",
        cardinality_value="2", cert_bytes=len(cert_s.encode()), detail=" | ".join(lines),
    ))
    if not ok_model:
        errs.append(f"R1: 2-element model check failed: {verdict}")
    return errs


def reg2_mod4_horn(sb: Scoreboard) -> List[str]:
    """Regression 2: p(a), ~p(s^i(a)) for i=1,2,3, p(X) => p(s^4(X))."""
    errs: List[str] = []
    tptp = """
cnf(base, axiom, p(a)).
cnf(n1, axiom, ~p(s(a))).
cnf(n2, axiom, ~p(s(s(a)))).
cnf(n3, axiom, ~p(s(s(s(a))))).
cnf(step4, axiom, ~p(X) | p(s(s(s(s(X)))))).
"""
    clauses = parse_strict(tptp)
    in_sha = sha256_str(tptp)
    consts, funcs, rels = collect_signature(clauses)

    # Confirm 3-state search fails (DECLINED, never Refuted)
    dta3 = synthesize_dta(consts, funcs, rels, [], clauses, max_states=3)
    if dta3 is not None:
        errs.append("R2: 3-state DTA unexpectedly succeeded on mod-4 theory!")
    sb.add_negative_control(NegativeControlRow(
        control_id="R2_3state_budget_not_unsat",
        category="search_budget_honesty",
        method="dta_search_k3",
        expected_outcomes=(Outcome.DECLINED,),
        actual_outcome=Outcome.DECLINED if dta3 is None else Outcome.CHECKER_ERROR,
        passed=(dta3 is None),
        detail="3-state search returns None (DECLINED), never REFUTED",
    ))

    # Exhibit and independently verify the 4-state mod-4 DTA model in regular_quotient_model.metta.
    trs_lib = (HERE / "trs_model.metta").read_text()
    rqm_lib = (HERE / "regular_quotient_model.metta").read_text()
    cert_s = (
        "(RegularQuotientCert () (LinearCert ((a 0)) ((s (1 (1))))) (s) (a) "
        "(DTA (0 1 2 3) ((a 0)) ((s (((0) 1) ((1) 2) ((2) 3) ((3) 0)))) "
        "((p (((0) True) ((1) False) ((2) False) ((3) False))))) "
        "(PumpingRay (App s ((Hole))) (Const a)) "
        "(ByDTA ByDTA ByDTA ByDTA ByDTA) 50)"
    )
    cls_s = " ".join(
        "(" + " ".join(
            f"({'Pos' if l.pos else 'Neg'} (Rel {safe_sym(l.pred)} ({' '.join(term_to_metta(a) for a in l.args)})))"
            for l in cl
        ) + ")"
        for cl in clauses
    )
    dta_s = (
        "(DTA (0 1 2 3) ((a 0)) ((s (((0) 1) ((1) 2) ((2) 3) ((3) 0)))) "
        "((p (((0) True) ((1) False) ((2) False) ((3) False)))))"
    )
    q_code = (
        f"{trs_lib}\n{rqm_lib}\n"
        f"!(rqm:verify-certificate (FOLProblem (FOLSig (a) ((s 1)) ((p 1))) ({cls_s})) {cert_s})\n"
        f"!(rqm:query-atom () {dta_s} 50 (Rel p ((App s ((App s ((App s ((App s ((Const a)))))))))) ))\n"
        f"!(rqm:query-atom () {dta_s} 50 (Rel p ((App s ((App s ((Const a))))))))\n"
    )
    verdict = run_cetta_metta(q_code)
    lines = [ln.strip() for ln in verdict.splitlines() if ln.strip()]
    ok_mod4 = (
        len(lines) >= 3
        and lines[0].startswith("(AcceptedRegularQuotientModel")
        and "CertifiedInfiniteQuotient" in lines[0]
        and lines[1].lower() == "true"
        and lines[2].lower() == "false"
    )
    sb.add(ScoreRow(
        problem_id="R2_mod4_horn", input_sha256=in_sha, run_id="mod4_dta_replay",
        provenance="synthetic_control", claim=Claim.MODEL_RECOVERED,
        method="cetta_rqm_dta_4state",
        outcome=Outcome.ACCEPTED if ok_mod4 else Outcome.REJECTED,
        witness_id="R2:dta4" if ok_mod4 else "",
        witness_sha256=sha256_str(cert_s) if ok_mod4 else "",
        cardinality_value="InfiniteQuotient(4-state-DTA)",
        cert_bytes=len(cert_s.encode()), detail=" | ".join(lines),
    ))
    if not ok_mod4:
        errs.append(f"R2: 4-state mod-4 DTA verification failed: {verdict}")
    return errs


def reg3_17_constants(sb: Scoreboard) -> List[str]:
    """Regression 3: c0..c16 with adjacent disequalities only.
    Free ground carrier has 17 elements; theory also admits a 2-element model.
    """
    errs: List[str] = []
    lines_cnf = [f"cnf(adj_{i}, negated_conjecture, c{i} != c{i+1})." for i in range(16)]
    tptp = "\n".join(lines_cnf) + "\n"
    clauses = parse_strict(tptp)
    in_sha = sha256_str(tptp)
    consts, funcs, _ = collect_signature(clauses)

    # (a) Exact 17-element finite quotient (proving 16-element cutoff is gone)
    cover = discover_finite_cover(consts, funcs, [], max_size=128)
    if cover is None or len(cover) != 17:
        errs.append(f"R3: expected 17-element cover, got {None if cover is None else len(cover)}")
    else:
        cw_s = " ".join(f"({c} 0)" for c in consts)
        card_s = f"(FiniteCover ({' '.join(term_to_metta(t) for t in cover)}))"
        neg_in = [(cl[0].lhs, cl[0].rhs) for cl in clauses]
        packet = build_trs_metta_packet(consts, funcs, [], neg_in, [], f"(LinearCert ({cw_s}) ())", card_s, fuel=20)
        verdict = run_cetta_metta(packet)
        ok_17 = "(CertifiedFinite 17 " in verdict
        sb.add(ScoreRow(
            problem_id="R3_17_constants", input_sha256=in_sha, run_id="quotient_17",
            provenance="synthetic_control", claim=Claim.QUOTIENT_CARDINALITY,
            method="cetta_trs_cover",
            outcome=Outcome.ACCEPTED if ok_17 else Outcome.REJECTED,
            witness_id="R3:quot17" if ok_17 else "",
            witness_sha256=sha256_str(card_s) if ok_17 else "",
            cardinality_value="FiniteQuotient(17)", cert_bytes=len(card_s.encode()), detail=verdict,
        ))
        if not ok_17:
            errs.append(f"R3: 17-element quotient failed in CeTTa: {verdict}")

        # Negative control: 16-element cover must be rejected.
        bad_card_s = f"(FiniteCover ({' '.join(term_to_metta(t) for t in cover[:16])}))"
        bad_pkt = build_trs_metta_packet(consts, funcs, [], neg_in, [], f"(LinearCert ({cw_s}) ())", bad_card_s, fuel=20)
        bad_v = run_cetta_metta(bad_pkt)
        sb.add_negative_control(NegativeControlRow(
            control_id="R3_16_cover_rejected",
            category="cardinality_soundness",
            method="cetta_trs_cover",
            expected_outcomes=(Outcome.REJECTED,),
            actual_outcome=Outcome.REJECTED if "Rejected" in bad_v else Outcome.ACCEPTED,
            passed=("Rejected" in bad_v),
            detail=bad_v,
        ))
        if "Rejected" not in bad_v:
            errs.append(f"R3: bogus 16-element cover was NOT rejected: {bad_v}")

    # (b) Explicit 2-element model (alternating 0, 1)
    ctab2 = {f"c{i}": i % 2 for i in range(17)}
    v2, cert2 = verify_finite_model_in_cetta(clauses, [0, 1], ctab2, {}, {})
    ok_2 = v2.strip() == "(AcceptedFiniteModel (Size 2))"
    sb.add(ScoreRow(
        problem_id="R3_17_constants", input_sha256=in_sha, run_id="finite_2",
        provenance="synthetic_control", claim=Claim.FINITE_MODEL,
        method="cetta_finite_table",
        outcome=Outcome.ACCEPTED if ok_2 else Outcome.REJECTED,
        witness_id="R3:finite2" if ok_2 else "",
        witness_sha256=sha256_str(cert2) if ok_2 else "",
        cardinality_value="2", cert_bytes=len(cert2.encode()), detail=v2,
    ))
    if not ok_2:
        errs.append(f"R3: 2-element model check failed: {v2}")
    return errs


def reg4_four_distinct_judgments(sb: Scoreboard) -> List[str]:
    """Regression 4: four semantically distinct cases must yield distinct evidence."""
    errs: List[str] = []

    # 4a: Infinite quotient admitting a finite model (associative semigroup, m(a,b)!=m(b,a))
    tptp_4a = """
cnf(assoc, axiom, m(m(X, Y), Z) = m(X, m(Y, Z))).
cnf(not_comm, negated_conjecture, m(a, b) != m(b, a)).
"""
    cl_4a = parse_strict(tptp_4a)
    sha_4a = sha256_str(tptp_4a)
    _, vsat_4a = run_vampire_sat(tptp_4a)
    res_4a = check_trs_from_saturation("R4a_semigroup", cl_4a, vsat_4a)
    ok_4a_inf = "CertifiedInfiniteQuotient" in res_4a.get("cetta", "")
    # Left-zero 2-element semigroup m(x,y)=x, a=0, b=1
    v_4a_fin, cert_4a_fin = verify_finite_model_in_cetta(
        cl_4a, [0, 1], {"a": 0, "b": 1},
        {"m": {(0, 0): 0, (0, 1): 0, (1, 0): 1, (1, 1): 1}}, {},
    )
    ok_4a_fin = v_4a_fin.strip() == "(AcceptedFiniteModel (Size 2))"
    sb.add(ScoreRow(
        problem_id="R4a_inf_quot_with_fin_model", input_sha256=sha_4a, run_id="inf_quot",
        provenance="fresh_vampire", claim=Claim.QUOTIENT_CARDINALITY, method="cetta_trs",
        outcome=Outcome.ACCEPTED if ok_4a_inf else Outcome.REJECTED,
        witness_id="R4a:inf" if ok_4a_inf else "", witness_sha256=sha256_str(res_4a.get("cetta", "")),
        cardinality_value="InfiniteQuotient", detail=res_4a.get("cetta", ""),
    ))
    sb.add(ScoreRow(
        problem_id="R4a_inf_quot_with_fin_model", input_sha256=sha_4a, run_id="fin_model",
        provenance="synthetic_control", claim=Claim.FINITE_MODEL, method="cetta_finite_table",
        outcome=Outcome.ACCEPTED if ok_4a_fin else Outcome.REJECTED,
        witness_id="R4a:fin2" if ok_4a_fin else "", witness_sha256=sha256_str(cert_4a_fin),
        cardinality_value="2", detail=v_4a_fin,
    ))
    if not (ok_4a_inf and ok_4a_fin):
        errs.append(f"R4a failed: inf={res_4a}, fin={v_4a_fin}")

    # 4b: Infinite-only (bicyclic monoid: verified model + verified NoFiniteModel => InfiniteOnly)
    tptp_4b = """
cnf(lid, axiom, m(e, X) = X).
cnf(rid, axiom, m(X, e) = X).
cnf(assoc, axiom, m(m(X, Y), Z) = m(X, m(Y, Z))).
cnf(pq, axiom, m(p, q) = e).
cnf(not_qp, negated_conjecture, m(q, p) != e).
"""
    cl_4b = parse_strict(tptp_4b)
    sha_4b = sha256_str(tptp_4b)
    _, vsat_4b = run_vampire_sat(tptp_4b)
    res_4b = check_trs_from_saturation("R4b_bicyclic", cl_4b, vsat_4b)
    ok_4b_mod = res_4b.get("cetta", "").startswith("(AcceptedModel")
    obs_4b = synthesize_obstructions(cl_4b)
    ok_4b_nofin = bool(obs_4b) and verify_obstruction_in_cetta(cl_4b, obs_4b[0]).startswith("(CertifiedNoFiniteModel")
    sb.add(ScoreRow(
        problem_id="R4b_infinite_only", input_sha256=sha_4b, run_id="paired",
        provenance="fresh_vampire", claim=Claim.INFINITE_ONLY, method="cetta_trs+gobs",
        outcome=Outcome.ACCEPTED if (ok_4b_mod and ok_4b_nofin) else Outcome.REJECTED,
        witness_id="R4b:infonly" if (ok_4b_mod and ok_4b_nofin) else "",
        witness_sha256=sha256_str(res_4b.get("cetta", "") + (obs_4b[0] if obs_4b else "")),
        detail=f"model={ok_4b_mod}, nofin={ok_4b_nofin}",
    ))
    if not (ok_4b_mod and ok_4b_nofin):
        errs.append(f"R4b failed: model={ok_4b_mod}, nofin={ok_4b_nofin}")

    # 4c: Inconsistent input (admits no finite model, and is REFUTED — must not be InfiniteOnly)
    tptp_4c = """
cnf(eq_ab, axiom, a = b).
cnf(neq_ab, negated_conjecture, a != b).
"""
    cl_4c = parse_strict(tptp_4c)
    sha_4c = sha256_str(tptp_4c)
    vst_4c, _ = run_vampire_sat(tptp_4c)
    ok_4c_refuted = vst_4c == "Unsatisfiable"
    v_4c_bad1, _ = verify_finite_model_in_cetta(cl_4c, [0], {"a": 0, "b": 0}, {}, {})
    ok_4c_rej1 = "Rejected" in v_4c_bad1
    sb.add(ScoreRow(
        problem_id="R4c_inconsistent", input_sha256=sha_4c, run_id="vampire_refute",
        provenance="fresh_vampire", claim=Claim.REFUTED, method="vampire_unsat",
        outcome=Outcome.ACCEPTED if ok_4c_refuted else Outcome.UNKNOWN,
        witness_id="R4c:unsat" if ok_4c_refuted else "",
        witness_sha256=sha256_str(vst_4c) if ok_4c_refuted else "",
        detail=f"vampire={vst_4c}, size1_rejected={ok_4c_rej1}",
    ))
    if not (ok_4c_refuted and ok_4c_rej1):
        errs.append(f"R4c failed: vampire={vst_4c}, size1={v_4c_bad1}")

    # 4d: Bare timeout yields Outcome.TIMEOUT (neither Accepted nor Refuted)
    to_row = ScoreRow(
        problem_id="R4d_timeout_control", input_sha256=sha256_str("timeout"),
        run_id="timeout_sim", provenance="synthetic_control",
        claim=Claim.MODEL_RECOVERED, method="timeout_control",
        outcome=Outcome.TIMEOUT, detail="Budget exhausted",
    )
    sb.add(to_row)
    if to_row.is_valid_acceptance():
        errs.append("R4d: TIMEOUT was wrongly marked as valid_acceptance!")
    return errs


def reg5_parser_and_74_premises(sb: Scoreboard) -> List[str]:
    """Regression 5: strict parser rejections + tracking the 74 distinct STAMP premises."""
    errs: List[str] = []

    # Strict parser must reject unsupported fof and malformed garbage
    for label, bad_text, exc_type in [
        ("R5_reject_fof", "fof(ax, axiom, ![X]: m(X,X) = X).", UnsupportedInputError),
        ("R5_reject_garbage", "cnf(ax, axiom, a = b). @@@INVALID@@@", MalformedInputError),
        ("R5_reject_missing_dot", "cnf(ax, axiom, a = b)", MalformedInputError),
    ]:
        caught = False
        try:
            parse_strict(bad_text)
        except exc_type:
            caught = True
        except Exception as e:
            errs.append(f"{label}: wrong exception {type(e).__name__}: {e}")
        sb.add_negative_control(NegativeControlRow(
            control_id=label, category="parser_strictness", method="TPTPParser",
            expected_outcomes=(Outcome.UNSUPPORTED if exc_type is UnsupportedInputError else Outcome.MALFORMED,),
            actual_outcome=(Outcome.UNSUPPORTED if exc_type is UnsupportedInputError else Outcome.MALFORMED) if caught else Outcome.ACCEPTED,
            passed=caught, detail="Rejected strictly" if caught else "Silently accepted!",
        ))
        if not caught:
            errs.append(f"{label}: strict parser silently accepted invalid input!")

    # Count distinct written premises in the 817-table manifest if available
    manifest_p = AIHUB / "scratch/saturated-models/stamp/manifest_817.json"
    if manifest_p.exists():
        data = json.loads(manifest_p.read_text())
        premises = set()
        for r in data["rows"]:
            cls = parse_strict(r["cnf_raw"])
            for cl in cls:
                if len(cl) == 1 and isinstance(cl[0], EqLit) and cl[0].pos:
                    premises.add((r["lhs_id"], cl[0]))
        distinct_lhs = len({lhs_id for lhs_id, _ in premises})
        print(f"  [R5] Strictly parsed all {len(data['rows'])}/817 STAMP CNFs -> {distinct_lhs} distinct written LHS premises.")
        if distinct_lhs != 74:
            errs.append(f"R5: expected 74 distinct LHS premises, found {distinct_lhs}")
    return errs


def reg6_corruptions_and_long_prefix(sb: Scoreboard) -> List[str]:
    """Regression 6: corruptions, mutations, long finite normal prefix, and legitimate survival."""
    errs: List[str] = []

    # 6a: Missing table row, duplicate conflicting row, empty domain, mutated input
    tptp = "cnf(comm_a, axiom, m(a, X) = m(X, a)).\ncnf(goal, negated_conjecture, m(a, a) != a).\n"
    clauses = parse_strict(tptp)
    trs_lib = (HERE / "trs_model.metta").read_text()
    fmod_lib = (HERE / "finite_model_checker.metta").read_text()
    prob_s = "(FOLProblem (FOLSig (a) ((m 2)) ()) (((Pos (Eq (App m ((Const a) (Var X))) (App m ((Var X) (Const a)))))) ((Neg (Eq (App m ((Const a) (Const a))) (Const a))))))"

    neg_cases = [
        ("R6_missing_table_row",
         f"!(fmod:verify-certificate {prob_s} (FiniteModelCert (0 1) ((a 0)) ((m (((0 0) 1) ((0 1) 1) ((1 0) 1)))) ()))",
         "InvalidFuncTable"),
        ("R6_dup_table_row",
         f"!(fmod:verify-certificate {prob_s} (FiniteModelCert (0 1) ((a 0)) ((m (((0 0) 1) ((0 0) 0) ((0 1) 1) ((1 0) 1) ((1 1) 1)))) ()))",
         "InvalidFuncTable"),
        ("R6_empty_domain",
         f"!(fmod:verify-certificate {prob_s} (FiniteModelCert () ((a 0)) ((m ())) ()))",
         "InvalidDomain"),
        ("R6_mutated_input_under_valid_witness",
         "!(fmod:verify-certificate (FOLProblem (FOLSig (a) ((m 2)) ()) (((Pos (Eq (App m ((Const a) (Var X))) (App m ((Var X) (Const a)))))) ((Pos (Eq (App m ((Const a) (Const a))) (Const a)))))) (FiniteModelCert (0 1) ((a 0)) ((m (((0 0) 1) ((0 1) 1) ((1 0) 1) ((1 1) 1)))) ()))",
         "ClauseFalsified"),
    ]
    for cid, expr, expected_sub in neg_cases:
        out = run_cetta_metta(f"{trs_lib}\n{fmod_lib}\n{expr}\n")
        ok = expected_sub in out
        sb.add_negative_control(NegativeControlRow(
            control_id=cid, category="corruption_control", method="finite_model_checker",
            expected_outcomes=(Outcome.REJECTED,),
            actual_outcome=Outcome.REJECTED if ok else Outcome.ACCEPTED,
            passed=ok, detail=out,
        ))
        if not ok:
            errs.append(f"{cid}: expected {expected_sub!r}, got {out!r}")

    # 6b: Long finite normal prefix that eventually reduces: s^11(c) -> c
    # c, s(c), ..., s^10(c) are all normal, yet s^11(c) reduces. Bogus PumpingRay must be rejected.
    def s_pow(k: int, base: str) -> str:
        cur = base
        for _ in range(k):
            cur = f"(App s ({cur}))"
        return cur
    rule_s11 = f"(Rule {s_pow(11, '(Const c)')} (Const c))"
    bad_ray_pkt = (
        f"{trs_lib}\n"
        f"!(trs:verify-certificate (Problem (Sig (c) ((s 1))) () ((Neq (Const c) (App s ((Const c)))))) "
        f"(TRSCert ({rule_s11}) (LinearCert ((c 0)) ((s (1 (1))))) (PumpingRay (App s ((Hole))) (Const c)) 50))\n"
    )
    out_ray = run_cetta_metta(bad_ray_pkt)
    ok_ray_rej = "Rejected" in out_ray
    sb.add_negative_control(NegativeControlRow(
        control_id="R6_long_normal_prefix_s11_rejected",
        category="pumping_soundness", method="trs_model",
        expected_outcomes=(Outcome.REJECTED,),
        actual_outcome=Outcome.REJECTED if ok_ray_rej else Outcome.ACCEPTED,
        passed=ok_ray_rej, detail=out_ray,
    ))
    if not ok_ray_rej:
        errs.append(f"R6_long_normal_prefix_s11_rejected: bogus pumping ray was NOT rejected: {out_ray}")

    # 6c: Legitimate survival: dropping a disequality preserves the valid 2-element model.
    weakened_cl = parse_strict("cnf(comm_a, axiom, m(a, X) = m(X, a)).\n")
    v_surv, cert_surv = verify_finite_model_in_cetta(
        weakened_cl, [0, 1], {"a": 0},
        {"m": {(0, 0): 1, (0, 1): 1, (1, 0): 1, (1, 1): 1}}, {},
    )
    ok_surv = v_surv.strip() == "(AcceptedFiniteModel (Size 2))"
    sb.add(ScoreRow(
        problem_id="R6_legitimate_survival", input_sha256=sha256_str("weakened"),
        run_id="survival", provenance="synthetic_control", claim=Claim.FINITE_MODEL,
        method="cetta_finite_table", outcome=Outcome.ACCEPTED if ok_surv else Outcome.REJECTED,
        witness_id="R6:surv" if ok_surv else "", witness_sha256=sha256_str(cert_surv),
        cardinality_value="2", detail=v_surv,
    ))
    if not ok_surv:
        errs.append(f"R6_legitimate_survival failed: {v_surv}")
    return errs


def main() -> int:
    sb = Scoreboard("mandatory_regressions_v1")
    all_errs: List[str] = []
    for name, fn in [
        ("R1_comm_at_a", reg1_comm_at_a),
        ("R2_mod4_horn", reg2_mod4_horn),
        ("R3_17_constants", reg3_17_constants),
        ("R4_four_distinct_judgments", reg4_four_distinct_judgments),
        ("R5_parser_and_74_premises", reg5_parser_and_74_premises),
        ("R6_corruptions_and_long_prefix", reg6_corruptions_and_long_prefix),
    ]:
        print(f"=== Running {name} ===")
        errs = fn(sb)
        if errs:
            for e in errs:
                print(f"  FAIL: {e}")
            all_errs.extend(errs)
        else:
            print(f"  PASS")

    summary = sb.summary()
    print("\nMANDATORY REGRESSIONS SUMMARY:")
    print(json.dumps(summary, indent=2))
    print(f"TOTAL ERRORS: {len(all_errs)}")
    return 1 if all_errs else 0


if __name__ == "__main__":
    sys.exit(main())
