#!/usr/bin/env python3
"""
Invalid certificates must be refused and valid ones accepted, by the six model checkers:
  - trs_model.metta
  - affine_fol_model.metta
  - infinity_obstruction.metta
  - ordered_trs_model.metta
  - regular_quotient_model.metta
  - general_obstruction.metta
"""

from __future__ import annotations

import pathlib
import sys
from typing import Sequence

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from vampire_extract import (
    run_cetta_metta,
    run_vampire_sat,
    TPTPParser,
    check_trs_from_saturation,
)


def run_case(lib_files: str | Sequence[str], expr: str) -> str:
    if isinstance(lib_files, str):
        lib_files = (lib_files,)
    parts = [(HERE / f).read_text() for f in lib_files]
    parts.append(f"!{expr}\n")
    return run_cetta_metta("\n".join(parts))


def main() -> int:
    tests = []

    # ------------------------------------------------------------------
    # Category A: Convergent TRS forgery attacks & controls (25 cases)
    # ------------------------------------------------------------------
    sig_fg = "(Sig (a b) ((f 1) (g 1)))"
    tests.append((
        "A1_loop_linear", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_fg} () ((Neq (Const a) (Const b)))) "
        f"(TRSCert ((Rule (App f ((Var X))) (App g ((Var X)))) (Rule (App g ((Var X))) (App f ((Var X))))) "
        f"(LinearCert ((a 0) (b 0)) ((f (1 (1))) (g (1 (1))))) CardinalityUnknown 50))",
        lambda out: "TerminationFailed" in out,
    ))
    tests.append((
        "A2_loop_lpo", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_fg} () ((Neq (Const a) (Const b)))) "
        f"(TRSCert ((Rule (App f ((Var X))) (App g ((Var X)))) (Rule (App g ((Var X))) (App f ((Var X))))) "
        f"(LPOCert (f g a b)) CardinalityUnknown 50))",
        lambda out: "TerminationFailed" in out,
    ))
    tests.append((
        "A3_zero_coeff_linear", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_fg} () ((Neq (Const a) (Const b)))) "
        f"(TRSCert ((Rule (App f ((Var X))) (Const a))) "
        f"(LinearCert ((a 0) (b 0)) ((f (1 (0))) (g (1 (1))))) CardinalityUnknown 50))",
        lambda out: "TerminationFailed" in out,
    ))
    tests.append((
        "A4_dup_lpo", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_fg} () ((Neq (Const a) (Const b)))) "
        f"(TRSCert ((Rule (App f ((Var X))) (Const a))) "
        f"(LPOCert (f f g a b)) CardinalityUnknown 50))",
        lambda out: "TerminationFailed" in out,
    ))
    tests.append((
        "A5_var_lhs", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_fg} () ()) "
        f"(TRSCert ((Rule (Var X) (Const a))) "
        f"(LPOCert (f g a b)) CardinalityUnknown 50))",
        lambda out: "MalformedRules" in out,
    ))
    tests.append((
        "A6_extra_rhs_var", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_fg} () ()) "
        f"(TRSCert ((Rule (App f ((Const a))) (Var Y))) "
        f"(LPOCert (f g a b)) CardinalityUnknown 50))",
        lambda out: "MalformedRules" in out,
    ))
    sig_bic = "(Sig (e p q) ((m 2)))"
    tests.append((
        "A7_missing_kb_rule_bicyclic", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_bic} "
        f"((Eq (App m ((Const e) (Var X))) (Var X)) "
        f" (Eq (App m ((Var X) (Const e))) (Var X)) "
        f" (Eq (App m ((App m ((Var X) (Var Y))) (Var Z))) (App m ((Var X) (App m ((Var Y) (Var Z)))))) "
        f" (Eq (App m ((Const p) (Const q))) (Const e))) "
        f"((Neq (App m ((Const q) (Const p))) (Const e)))) "
        f"(TRSCert ("
        f" (Rule (App m ((Const e) (Var X))) (Var X)) "
        f" (Rule (App m ((Var X) (Const e))) (Var X)) "
        f" (Rule (App m ((App m ((Var X) (Var Y))) (Var Z))) (App m ((Var X) (App m ((Var Y) (Var Z)))))) "
        f" (Rule (App m ((Const p) (Const q))) (Const e))) "
        f"(LinearCert ((e 0) (p 1) (q 1)) ((m (1 (2 1))))) CardinalityUnknown 80))",
        lambda out: "NotConfluent" in out,
    ))
    tests.append((
        "A8_self_overlap_nonconfluent", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_fg} () ()) "
        f"(TRSCert ((Rule (App f ((App f ((Var X))))) (App g ((Var X))))) "
        f"(LPOCert (f g a b)) CardinalityUnknown 50))",
        lambda out: "NotConfluent" in out,
    ))
    sig_mab = "(Sig (a b) ((m 2)))"
    tests.append((
        "A9_non_left_linear_nonconfluent", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_mab} () ()) "
        f"(TRSCert ((Rule (App m ((Var X) (Var X))) (Const a)) "
        f"          (Rule (App m ((Const b) (Var X))) (Var X))) "
        f"(LinearCert ((a 0) (b 0)) ((m (1 (1 1))))) CardinalityUnknown 50))",
        lambda out: "NotConfluent" in out,
    ))
    sig_occ = "(Sig (a b) ((f 2) (g 1)))"
    tests.append((
        "A10_occurs_check_positive_control", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_occ} () ((Neq (Const a) (Const b)))) "
        f"(TRSCert ((Rule (App f ((Var X) (App g ((Var X))))) (Const a)) "
        f"          (Rule (App f ((Var Y) (Var Y))) (Const b))) "
        f"(LinearCert ((a 0) (b 0)) ((f (1 (1 1))) (g (1 (1))))) "
        f"(PumpingRay (App g ((Hole))) (Const a)) 50))",
        lambda out: out.startswith("(AcceptedModel (CertifiedInfiniteQuotient"),
    ))
    tests.append((
        "A11_unsatisfied_axiom", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_mab} ((Eq (Const a) (Const b))) ()) "
        f"(TRSCert ((Rule (App m ((Var X) (Var Y))) (Var X))) "
        f"(LinearCert ((a 0) (b 0)) ((m (1 (1 1))))) (FiniteCover ((Const a) (Const b))) 50))",
        lambda out: "AxiomNotJoined" in out,
    ))
    tests.append((
        "A12_unseparated_goal", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_mab} ((Eq (App m ((Var X) (Var Y))) (Var X))) "
        f"((Neq (App m ((Const a) (Const b))) (Const a)))) "
        f"(TRSCert ((Rule (App m ((Var X) (Var Y))) (Var X))) "
        f"(LinearCert ((a 0) (b 0)) ((m (1 (1 1))))) (FiniteCover ((Const a) (Const b))) 50))",
        lambda out: "GoalNotSeparated" in out,
    ))
    tests.append((
        "A13_nonground_goal", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_mab} () ((Neq (Var X) (Const a)))) "
        f"(TRSCert () (LinearCert ((a 0) (b 0)) ((m (1 (1 1))))) CardinalityUnknown 50))",
        lambda out: "NonGroundGoal" in out,
    ))
    tests.append((
        "A14_empty_const_sig", "trs_model.metta",
        "(trs:verify-certificate (Problem (Sig () ((f 1))) () ()) "
        "(TRSCert () (LinearCert () ((f (1 (1))))) CardinalityUnknown 50))",
        lambda out: "InvalidSignature" in out,
    ))
    tests.append((
        "A15_incomplete_finite_cover", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_mab} ((Eq (App m ((Var X) (Var Y))) (Var X))) ()) "
        f"(TRSCert ((Rule (App m ((Var X) (Var Y))) (Var X))) "
        f"(LinearCert ((a 0) (b 0)) ((m (1 (1 1))))) (FiniteCover ((Const a))) 50))",
        lambda out: "InvalidFiniteCover" in out,
    ))
    tests.append((
        "A16_reducible_finite_cover", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_mab} ((Eq (App m ((Var X) (Var Y))) (Var X))) ()) "
        f"(TRSCert ((Rule (App m ((Var X) (Var Y))) (Var X))) "
        f"(LinearCert ((a 0) (b 0)) ((m (1 (1 1))))) "
        f"(FiniteCover ((Const a) (Const b) (App m ((Const a) (Const b))))) 50))",
        lambda out: "InvalidFiniteCover" in out,
    ))
    tests.append((
        "A17_trivial_hole_ray", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_mab} () ()) "
        f"(TRSCert () (LinearCert ((a 0) (b 0)) ((m (1 (1 1))))) (PumpingRay (Hole) (Const a)) 50))",
        lambda out: "InvalidPumpingRay" in out,
    ))
    tests.append((
        "A18_two_hole_ray", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_mab} () ()) "
        f"(TRSCert () (LinearCert ((a 0) (b 0)) ((m (1 (1 1))))) "
        f"(PumpingRay (App m ((Hole) (Hole))) (Const a)) 50))",
        lambda out: "InvalidPumpingRay" in out,
    ))
    sig_meab = "(Sig (e a b) ((m 2)))"
    tests.append((
        "A19_non_left_linear_fake_ray_k1", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_meab} () ()) "
        f"(TRSCert ((Rule (App m ((Var X) (Var X))) (Const e))) "
        f"(LinearCert ((e 0) (a 0) (b 0)) ((m (1 (1 1))))) "
        f"(PumpingRay (App m ((Const a) (Hole))) (Const a)) 50))",
        lambda out: "InvalidPumpingRay" in out,
    ))
    tests.append((
        "A20_delayed_depth3_fake_ray", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_fg} () ()) "
        f"(TRSCert ((Rule (App f ((App f ((App f ((Var X))))))) (Var X))) "
        f"(LinearCert ((a 0) (b 0)) ((f (1 (1))) (g (1 (1))))) "
        f"(PumpingRay (App f ((Hole))) (Const a)) 50))",
        lambda out: "RayReducibleAt 3" in out,
    ))
    tests.append((
        "A21_non_left_linear_sibling_collision", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_meab} () ()) "
        f"(TRSCert ((Rule (App m ((Var X) (Var X))) (Const e))) "
        f"(LinearCert ((e 0) (a 0) (b 0)) ((m (1 (1 1))))) "
        f"(PumpingRay (App m ((App m ((Const a) (Const b))) (Hole))) (App m ((Const a) (Const b)))) 50))",
        lambda out: "InvalidPumpingRay" in out,
    ))
    tests.append((
        "A22_involutive_fake_ray_k2", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_mab} () ()) "
        f"(TRSCert ((Rule (App m ((Var X) (App m ((Var X) (Var Y))))) (Var Y))) "
        f"(LinearCert ((a 0) (b 0)) ((m (1 (1 1))))) "
        f"(PumpingRay (App m ((Const a) (Hole))) (Const b)) 50))",
        lambda out: "InvalidPumpingRay" in out,
    ))
    tests.append((
        "A22b_involutive_alternating_ray_ok", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_mab} "
        f"((Eq (App m ((Var X) (App m ((Var X) (Var Y))))) (Var Y))) "
        f"((Neq (App m ((Const a) (Const b))) (App m ((Const b) (Const a)))))) "
        f"(TRSCert ((Rule (App m ((Var X) (App m ((Var X) (Var Y))))) (Var Y))) "
        f"(LinearCert ((a 0) (b 0)) ((m (1 (1 1))))) "
        f"(PumpingRay (App m ((Const a) (App m ((Const b) (Hole))))) (Const a)) 50))",
        lambda out: out.startswith("(AcceptedModel (CertifiedInfiniteQuotient"),
    ))
    tests.append((
        "A23_float_weight_linear", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_fg} () ((Neq (Const a) (Const b)))) "
        f"(TRSCert ((Rule (App f ((Var X))) (Const a))) "
        f"(LinearCert ((a 0) (b 0)) ((f (1.5 (1))) (g (1 (1))))) CardinalityUnknown 50))",
        lambda out: "TerminationFailed" in out,
    ))
    tests.append((
        "A24_string_weight_linear", "trs_model.metta",
        f"(trs:verify-certificate (Problem {sig_fg} () ((Neq (Const a) (Const b)))) "
        f"(TRSCert ((Rule (App f ((Var X))) (Const a))) "
        f"(LinearCert ((a 0) (b 0)) ((f (\"1\" (1))) (g (1 (1))))) CardinalityUnknown 50))",
        lambda out: "TerminationFailed" in out,
    ))

    # ------------------------------------------------------------------
    # Category B: Affine / Presburger FOL forgery attacks (10 cases)
    # ------------------------------------------------------------------
    sig_ord = "(FOLSig () ((s 1)) ((lt 2)))"
    cl_ord = "(((Neg (Rel lt ((Var X) (Var X))))))"
    tests.append((
        "B1_neg_func_bias", "affine_fol_model.metta",
        f"(aff:verify-certificate (FOLProblem {sig_ord} {cl_ord}) "
        f"(AffCert (AffModel () ((s (-1 (1)))) ((lt (1 (1 -1))))) ((Farkas ((0 0 1))))))",
        lambda out: "InvalidAffineModel" in out,
    ))
    tests.append((
        "B2_neg_farkas_weight", "affine_fol_model.metta",
        f"(aff:verify-certificate (FOLProblem {sig_ord} {cl_ord}) "
        f"(AffCert (AffModel () ((s (1 (1)))) ((lt (-1 (1 -1))))) ((Farkas ((0 0 -1))))))",
        lambda out: "NegativeWeight" in out,
    ))
    tests.append((
        "B3_farkas_zero_const", "affine_fol_model.metta",
        f"(aff:verify-certificate (FOLProblem {sig_ord} {cl_ord}) "
        f"(AffCert (AffModel () ((s (1 (1)))) ((lt (0 (1 -1))))) ((Farkas ((0 0 1))))))",
        lambda out: "FarkasNotContradictory" in out,
    ))
    cl_negvar = "(((Pos (Rel lt ((Var X) (Var X))))))"
    tests.append((
        "B4_farkas_neg_var_coeff", "affine_fol_model.metta",
        f"(aff:verify-certificate (FOLProblem {sig_ord} {cl_negvar}) "
        f"(AffCert (AffModel () ((s (1 (1)))) ((lt (-1 (1 0))))) ((Farkas ((0 0 1))))))",
        lambda out: "FarkasNotContradictory" in out,
    ))
    sig_s = "(FOLSig (zero) ((s 1)) ())"
    cl_fake_eq = "(((Neg (Eq (App s ((Var X))) (App s ((Var Y))))) (Pos (Eq (Var X) (Const zero)))))"
    tests.append((
        "B5_eq_entail_zero_k", "affine_fol_model.metta",
        f"(aff:verify-certificate (FOLProblem {sig_s} {cl_fake_eq}) "
        f"(AffCert (AffModel ((zero 0)) ((s (1 (2)))) ()) ((EqEntail 1 0 ()))))",
        lambda out: "ZeroOrBadFactor" in out,
    ))
    sig_fg2 = "(FOLSig () ((f 1) (g 1)) ())"
    cl_disj = "(((Neg (Eq (App f ((Var X))) (App g ((Var Y)))))))"
    tests.append((
        "B6_mod_contra_m1", "affine_fol_model.metta",
        f"(aff:verify-certificate (FOLProblem {sig_fg2} {cl_disj}) "
        f"(AffCert (AffModel () ((f (1 (2))) (g (0 (2)))) ()) ((ModContra 1 ((0 1))))))",
        lambda out: "BadModulus" in out,
    ))
    tests.append((
        "B7_mod_contra_indivisible_var", "affine_fol_model.metta",
        f"(aff:verify-certificate (FOLProblem {sig_fg2} {cl_disj}) "
        f"(AffCert (AffModel () ((f (1 (2))) (g (0 (3)))) ()) ((ModContra 2 ((0 1))))))",
        lambda out: "ModContraFailed" in out,
    ))
    cl_two = "(((Neg (Rel lt ((Var X) (Var X))))) ((Pos (Rel lt ((Var X) (Var X))))))"
    tests.append((
        "B8_missing_clause_cert", "affine_fol_model.metta",
        f"(aff:verify-certificate (FOLProblem {sig_ord} {cl_two}) "
        f"(AffCert (AffModel () ((s (1 (1)))) ((lt (1 (1 -1))))) ((Farkas ((0 0 1))))))",
        lambda out: "MissingCertificateAt" in out,
    ))
    tests.append((
        "B9_float_farkas_weight", "affine_fol_model.metta",
        f"(aff:verify-certificate (FOLProblem {sig_ord} {cl_ord}) "
        f"(AffCert (AffModel () ((s (1 (1)))) ((lt (1 (1 -1))))) ((Farkas ((0 0 0.5))))))",
        lambda out: "NegativeWeight" in out,
    ))
    tests.append((
        "B10_string_model_bias", "affine_fol_model.metta",
        f"(aff:verify-certificate (FOLProblem {sig_ord} {cl_ord}) "
        f"(AffCert (AffModel () ((s (\"1\" (1)))) ((lt (1 (1 -1))))) ((Farkas ((0 0 1))))))",
        lambda out: "InvalidAffineModel" in out,
    ))

    # ------------------------------------------------------------------
    # Category C: Structural infinity obstruction forgery attacks (5 cases)
    # ------------------------------------------------------------------
    tests.append((
        "C1_fake_bicyclic_on_semigroup", "infinity_obstruction.metta",
        "(obs:verify-obstruction "
        "(((Pos (Eq (App m ((App m ((Var X) (Var Y))) (Var Z))) (App m ((Var X) (App m ((Var Y) (Var Z)))))))) "
        " ((Neg (Eq (App m ((Const a) (Const b))) (App m ((Const b) (Const a))))))) "
        "(BicyclicObstruction m e a b))",
        lambda out: "Rejected" in out,
    ))
    tests.append((
        "C2_cantor_same_var", "infinity_obstruction.metta",
        "(obs:verify-obstruction "
        "(((Pos (Eq (App fst ((App pair ((Var X) (Var X))))) (Var X)))) "
        " ((Pos (Eq (App snd ((App pair ((Var X) (Var X))))) (Var X)))) "
        " ((Neg (Eq (Const a) (Const b))))) "
        "(CantorObstruction pair fst snd a b))",
        lambda out: "Rejected" in out,
    ))
    tests.append((
        "C3_strict_order_no_irrefl", "infinity_obstruction.metta",
        "(obs:verify-obstruction "
        "(((Neg (Rel lt ((Var X) (Var Y)))) (Neg (Rel lt ((Var Y) (Var Z)))) (Pos (Rel lt ((Var X) (Var Z))))) "
        " ((Pos (Rel lt ((Var X) (App s ((Var X)))))))) "
        "(StrictSerialObstruction lt s))",
        lambda out: "Rejected" in out,
    ))
    tests.append((
        "C4_inj_miss_no_inj", "infinity_obstruction.metta",
        "(obs:verify-obstruction "
        "(((Neg (Eq (App s ((Var X))) (Const zero))))) "
        "(InjMissDirectObstruction s zero))",
        lambda out: "Rejected" in out,
    ))
    tests.append((
        "C5_cantor_alpha_renamed_positive", "infinity_obstruction.metta",
        "(obs:verify-obstruction "
        "(((Pos (Eq (App fst ((App pair ((Var A) (Var B))))) (Var A)))) "
        " ((Pos (Eq (App snd ((App pair ((Var P) (Var Q))))) (Var Q)))) "
        " ((Neg (Eq (Const a) (Const b))))) "
        "(CantorObstruction pair fst snd a b))",
        lambda out: out == "(CertifiedNoFiniteModel CantorPairing)",
    ))

    # ------------------------------------------------------------------
    # Category E: Ground-Ordered & AC TRS Forgery Attacks (10 cases)
    # ------------------------------------------------------------------
    otrs_libs = ("trs_model.metta", "ordered_trs_model.metta")
    assoc_rule = "(OrdRule (App m ((App m ((Var X) (Var Y))) (Var Z))) (App m ((Var X) (App m ((Var Y) (Var Z))))))"
    comm_sym = "(SymEq (App m ((Var X) (Var Y))) (App m ((Var Y) (Var X))))"
    lcomm_sym = "(SymEq (App m ((Var X) (App m ((Var Y) (Var Z))))) (App m ((Var Y) (App m ((Var X) (Var Z))))))"
    idem_rule = "(OrdRule (App m ((Var X) (Var X))) (Var X))"
    idem_r_rule = "(OrdRule (App m ((Var X) (App m ((Var X) (Var Y))))) (App m ((Var X) (Var Y))))"
    lid_rule = "(OrdRule (App m ((Const e) (Var X))) (Var X))"
    rid_rule = "(OrdRule (App m ((Var X) (Const e))) (Var X))"

    tests.append((
        "E1_ac_missing_left_comm", otrs_libs,
        f"(otrs:verify-certificate (Problem {sig_meab} () ((Neq (Const a) (Const b)))) "
        f"(OrderedTRSCert (m b a e) ({assoc_rule} {comm_sym} {lid_rule} {rid_rule}) "
        f"(ACSchema m (Some e) False) (OrderedRightRay m a a) 80 ((Const a))))",
        lambda out: "MissingACLeftComm" in out,
    ))
    tests.append((
        "E2_ac_idem_missing_right_idem", otrs_libs,
        f"(otrs:verify-certificate (Problem {sig_mab} () ((Neq (Const a) (Const b)))) "
        f"(OrderedTRSCert (m b a) ({assoc_rule} {comm_sym} {lcomm_sym} {idem_rule}) "
        f"(ACSchema m None True) CardinalityUnknown 80 ((Const a))))",
        lambda out: "MissingACIdem" in out,
    ))
    tests.append((
        "E3_comm_schema_uncertified_extra_rule", otrs_libs,
        f"(otrs:verify-certificate (Problem {sig_mab} () ()) "
        f"(OrderedTRSCert (m b a) ({comm_sym} (OrdRule (App m ((Const a) (Const b))) (Const a))) "
        f"(CommSchema m) CardinalityUnknown 80 ((Const a))))",
        lambda out: "UncertifiedEqInCommSchema" in out,
    ))
    tests.append((
        "E4_ordered_ray_wrong_prec_order", otrs_libs,
        f"(otrs:verify-certificate (Problem {sig_mab} () ((Neq (Const a) (Const b)))) "
        f"(OrderedTRSCert (m b a) ({comm_sym}) "
        f"(CommSchema m) (OrderedRightRay m b a) 80 ((Const a))))",
        lambda out: "InvalidOrderedRayParams" in out,
    ))
    tests.append((
        "E5_ordered_ray_idem_same_const", otrs_libs,
        f"(otrs:verify-certificate (Problem {sig_mab} () ((Neq (Const a) (Const b)))) "
        f"(OrderedTRSCert (m b a) ({comm_sym} {idem_rule}) "
        f"(CommSchema m) (OrderedRightRay m a a) 80 ((Const a))))",
        lambda out: "OrderedRayReducibleAt 1" in out,
    ))
    tests.append((
        "E6_ordered_ray_under_ac_idem", otrs_libs,
        f"(otrs:verify-certificate (Problem {sig_mab} () ((Neq (Const a) (Const b)))) "
        f"(OrderedTRSCert (m b a) ({assoc_rule} {comm_sym} {lcomm_sym} {idem_rule} {idem_r_rule}) "
        f"(ACSchema m None True) (OrderedRightRay m a b) 80 ((Const a))))",
        lambda out: "OrderedRayReducibleAt 2" in out or "RayUnsafeUnderACIdem" in out,
    ))
    tests.append((
        "E7_ordered_ray_identity_const", otrs_libs,
        f"(otrs:verify-certificate (Problem {sig_meab} () ((Neq (Const a) (Const b)))) "
        f"(OrderedTRSCert (m b a e) ({assoc_rule} {comm_sym} {lcomm_sym} {lid_rule} {rid_rule}) "
        f"(ACSchema m (Some e) False) (OrderedRightRay m e a) 80 ((Const a))))",
        lambda out: "OrderedRayReducibleAt 1" in out,
    ))
    tests.append((
        "E8_ordered_unseparated_goal", otrs_libs,
        f"(otrs:verify-certificate (Problem {sig_mab} () ((Neq (App m ((Const a) (Const b))) (App m ((Const b) (Const a)))))) "
        f"(OrderedTRSCert (m b a) ({comm_sym}) (CommSchema m) CardinalityUnknown 80 ((Const a))))",
        lambda out: "GoalNotSeparated" in out,
    ))
    tests.append((
        "E9_ordered_incomplete_finite_cover", otrs_libs,
        f"(otrs:verify-certificate (Problem {sig_mab} () ((Neq (Const a) (Const b)))) "
        f"(OrderedTRSCert (m b a) ({assoc_rule} {comm_sym} {lcomm_sym} {idem_rule} {idem_r_rule}) "
        f"(ACSchema m None True) (OrderedFiniteCover ((Const a) (Const b))) 80 ((Const a))))",
        lambda out: "MissingAppNF" in out,
    ))
    tests.append((
        "E10_ordered_bad_fuel_float", otrs_libs,
        f"(otrs:verify-certificate (Problem {sig_mab} () ()) "
        f"(OrderedTRSCert (m b a) ({comm_sym}) (CommSchema m) CardinalityUnknown 10.5 ((Const a))))",
        lambda out: "InvalidFuel" in out,
    ))

    # ------------------------------------------------------------------
    # Category F: Regular Quotient / Constructor / DTA / AVATAR Attacks (10 cases)
    # ------------------------------------------------------------------
    rqm_libs = ("trs_model.metta", "regular_quotient_model.metta")
    sig_sz_rb = "(FOLSig (z) ((s 1)) ((red 1) (blue 1)))"
    lin_sz = "(LinearCert ((z 0)) ((s (1 (1)))))"
    good_2col_dta = "(DTA (0 1) ((z 0)) ((s (((0) 1) ((1) 0)))) ((red (((0) True) ((1) False))) (blue (((0) False) ((1) True)))))"
    bad_2col_dta = "(DTA (0 1) ((z 0)) ((s (((0) 1) ((1) 0)))) ((red (((0) True) ((1) True))) (blue (((0) False) ((1) True)))))"

    tests.append((
        "F1_forged_constructor_in_lhs_root", rqm_libs,
        "(rqm:verify-certificate "
        "(FOLProblem (FOLSig (nil a) ((app 2) (mk 2)) ()) ()) "
        "(RegularQuotientCert ((Rule (App app ((Const nil) (Var Y))) (Var Y))) "
        "(LinearCert ((nil 0) (a 0)) ((app (1 (1 1))) (mk (1 (1 1))))) "
        "(app mk) (nil a) "
        "(DTA (0) ((nil 0) (a 0)) ((app (((0 0) 0))) (mk (((0 0) 0)))) ()) "
        "CardinalityUnknown () 50))",
        lambda out: "InvalidConstructors" in out,
    ))
    tests.append((
        "F2_forged_cconst_in_lhs_root", rqm_libs,
        "(rqm:verify-certificate "
        "(FOLProblem (FOLSig (a b) ((s 1)) ()) ()) "
        "(RegularQuotientCert ((Rule (Const a) (Const b))) "
        "(LinearCert ((a 1) (b 0)) ((s (1 (1))))) "
        "(s) (a b) "
        "(DTA (0) ((a 0) (b 0)) ((s (((0) 0)))) ()) "
        "CardinalityUnknown () 50))",
        lambda out: "InvalidConstructors" in out,
    ))
    tests.append((
        "F3_dta_violates_trs_rule", rqm_libs,
        f"(rqm:verify-certificate (FOLProblem {sig_sz_rb} ()) "
        f"(RegularQuotientCert ((Rule (App s ((Const z))) (Const z))) {lin_sz} () () {good_2col_dta} CardinalityUnknown () 50))",
        lambda out: "DTADoesNotRespectTRS" in out,
    ))
    tests.append((
        "F4_dta_violates_disjunctive_clause", rqm_libs,
        f"(rqm:verify-certificate (FOLProblem {sig_sz_rb} "
        f"(((Neg (Rel red ((Var X)))) (Neg (Rel red ((App s ((Var X))))))))) "
        f"(RegularQuotientCert () {lin_sz} (s) (z) {bad_2col_dta} CardinalityUnknown (ByDTA) 50))",
        lambda out: "DTAClauseFailedAt" in out,
    ))
    tests.append((
        "F5_dta_missing_transition_tuple", rqm_libs,
        f"(rqm:verify-certificate (FOLProblem {sig_sz_rb} ()) "
        f"(RegularQuotientCert () {lin_sz} (s) (z) "
        f"(DTA (0 1) ((z 0)) ((s (((0) 1)))) ((red (((0) True) ((1) False))) (blue (((0) False) ((1) True))))) "
        f"CardinalityUnknown () 50))",
        lambda out: "InvalidDTA" in out,
    ))
    tests.append((
        "F6_cons_inj_wrong_arg_pair", rqm_libs,
        "(rqm:verify-certificate "
        "(FOLProblem (FOLSig (a) ((pair 2)) ()) (((Neg (Eq (App pair ((Var X) (Var Y))) (App pair ((Var U) (Var V))))) (Pos (Eq (Var X) (Var V)))))) "
        "(RegularQuotientCert () (LinearCert ((a 0)) ((pair (1 (1 1))))) (pair) (a) "
        "(DTA (0) ((a 0)) ((pair (((0 0) 0)))) ()) CardinalityUnknown (ByConsInj) 50))",
        lambda out: "ConsInjNotWitnessed" in out,
    ))
    tests.append((
        "F7_cons_disj_same_symbol", rqm_libs,
        f"(rqm:verify-certificate (FOLProblem {sig_sz_rb} (((Neg (Eq (App s ((Var X))) (App s ((Var Y)))))))) "
        f"(RegularQuotientCert () {lin_sz} (s) (z) {good_2col_dta} CardinalityUnknown (ByConsDisj) 50))",
        lambda out: "ConsDisjNotWitnessed" in out,
    ))
    tests.append((
        "F8_missing_clause_justification", rqm_libs,
        f"(rqm:verify-certificate (FOLProblem {sig_sz_rb} (((Pos (Rel red ((Const z))))) ((Pos (Rel blue ((App s ((Const z))))))))) "
        f"(RegularQuotientCert () {lin_sz} (s) (z) {good_2col_dta} CardinalityUnknown (ByDTA) 50))",
        lambda out: "MissingJustificationAt" in out,
    ))
    tests.append((
        "F9_forged_non_bool_rel_value", rqm_libs,
        f"(rqm:verify-certificate (FOLProblem {sig_sz_rb} ()) "
        f"(RegularQuotientCert () {lin_sz} (s) (z) "
        f"(DTA (0) ((z 0)) ((s (((0) 0)))) ((red (((0) 1))) (blue (((0) False))))) "
        f"CardinalityUnknown () 50))",
        lambda out: "InvalidDTA" in out,
    ))
    tests.append((
        "F10_dta_nonground_neq_separation_positive_control", rqm_libs,
        f"(rqm:verify-certificate (FOLProblem {sig_sz_rb} (((Neg (Eq (App s ((Var X))) (Var X)))))) "
        f"(RegularQuotientCert () {lin_sz} (s) (z) {good_2col_dta} (PumpingRay (App s ((Hole))) (Const z)) (ByDTA) 50))",
        lambda out: out.startswith("(AcceptedRegularQuotientModel (CertifiedInfiniteQuotient"),
    ))
    tests.append((
        "F11_malformed_packet_rejected", rqm_libs,
        "(rqm:verify-certificate (FOLProblem (FOLSig (a) ()) ()) (BogusCert))",
        lambda out: "MalformedCertificate" in out,
    ))

    # ------------------------------------------------------------------
    # Category G: General Equational Obstruction Attacks & Controls (10 cases)
    # ------------------------------------------------------------------
    gobs_libs = ("trs_model.metta", "infinity_obstruction.metta", "general_obstruction.metta")
    hilb_cls = (
        "(((Pos (Eq (App p ((App s ((Var X))))) (Var X)))) "
        " ((Pos (Eq (App p ((Const a))) (App p ((Const b)))))) "
        " ((Neg (Eq (Const a) (Const b)))))"
    )
    bic_cls = (
        "(((Pos (Eq (App m ((Const e) (Var X))) (Var X)))) "
        " ((Pos (Eq (App m ((Var X) (Const e))) (Var X)))) "
        " ((Pos (Eq (App m ((App m ((Var X) (Var Y))) (Var Z))) (App m ((Var X) (App m ((Var Y) (Var Z)))))))) "
        " ((Pos (Eq (App m ((Const p) (Const q))) (Const e)))) "
        " ((Neg (Eq (App m ((Const q) (Const p))) (Const e)))))"
    )
    tests.append((
        "G1_free_var_in_fTerm_surj", gobs_libs,
        f"(gobs:verify {hilb_cls} "
        f"(GeneralSurjNonInj X (App m ((Var Y) (Var X))) (App s ((Var X))) (Const a) (Const b) () () 2))",
        lambda out: "FNotUnaryIn" in out,
    ))
    tests.append((
        "G2_free_var_in_gTerm_inj_miss", gobs_libs,
        f"(gobs:verify {bic_cls} "
        f"(GeneralInjMiss X (App m ((Const q) (Var X))) (App m ((Var Y) (Var X))) (Const e) (Const p) () () 4))",
        lambda out: "TermNotUnaryIn" in out,
    ))
    tests.append((
        "G3_bad_step_path", gobs_libs,
        f"(gobs:verify {hilb_cls} "
        f"(GeneralSurjNonInj X (App p ((Var X))) (App s ((Var X))) (Const a) (Const b) ((EqStep 0 Fwd (5))) ((EqStep 1 Fwd ())) 2))",
        lambda out: "BadPath" in out,
    ))
    tests.append((
        "G4_bad_step_direction", gobs_libs,
        f"(gobs:verify {hilb_cls} "
        f"(GeneralSurjNonInj X (App p ((Var X))) (App s ((Var X))) (Const a) (Const b) ((EqStep 0 Sideways ())) ((EqStep 1 Fwd ())) 2))",
        lambda out: "BadDir" in out,
    ))
    tests.append((
        "G5_wrong_proof_target", gobs_libs,
        f"(gobs:verify {hilb_cls} "
        f"(GeneralSurjNonInj X (App p ((Var X))) (App s ((Var X))) (Const a) (Const b) () ((EqStep 1 Fwd ())) 2))",
        lambda out: "ProofTargetMismatch" in out,
    ))
    tests.append((
        "G6_step_uses_neg_clause", gobs_libs,
        f"(gobs:verify {hilb_cls} "
        f"(GeneralSurjNonInj X (App p ((Var X))) (App s ((Var X))) (Const a) (Const b) ((EqStep 2 Fwd ())) ((EqStep 1 Fwd ())) 2))",
        lambda out: "NotPosUnitEq" in out,
    ))
    tests.append((
        "G7_wrong_neq_clause_idx", gobs_libs,
        f"(gobs:verify {hilb_cls} "
        f"(GeneralSurjNonInj X (App p ((Var X))) (App s ((Var X))) (Const a) (Const b) ((EqStep 0 Fwd ())) ((EqStep 1 Fwd ())) 1))",
        lambda out: "NotNegUnitEq" in out,
    ))
    tests.append((
        "G8_negative_clause_idx", gobs_libs,
        f"(gobs:verify {hilb_cls} "
        f"(GeneralSurjNonInj X (App p ((Var X))) (App s ((Var X))) (Const a) (Const b) ((EqStep -1 Fwd ())) ((EqStep 1 Fwd ())) 2))",
        lambda out: "BadStepIndexOrPath" in out,
    ))
    tests.append((
        "G9_non_unit_clause_in_step", gobs_libs,
        "(gobs:verify "
        "(((Pos (Eq (App p ((App s ((Var X))))) (Var X))) (Pos (Eq (Const a) (Const b)))) "
        " ((Pos (Eq (App p ((Const a))) (App p ((Const b)))))) "
        " ((Neg (Eq (Const a) (Const b))))) "
        "(GeneralSurjNonInj X (App p ((Var X))) (App s ((Var X))) (Const a) (Const b) ((EqStep 0 Fwd ())) ((EqStep 1 Fwd ())) 2))",
        lambda out: "NotPosUnitEq" in out,
    ))
    tests.append((
        "G10_bicyclic_general_inj_miss_positive", gobs_libs,
        f"(gobs:verify {bic_cls} "
        f"(GeneralInjMiss X (App m ((Const q) (Var X))) (App m ((Const p) (Var X))) (Const e) (Const p) "
        f"((EqStep 2 Bwd ()) (EqStep 3 Fwd (0)) (EqStep 0 Fwd ())) ((EqStep 1 Fwd ())) 4))",
        lambda out: out.startswith("(CertifiedNoFiniteModel (GeneralInjMiss"),
    ))

    # ------------------------------------------------------------------
    # Run all 70 forgery & control tests (Categories A, B, C, E, F, G)
    # ------------------------------------------------------------------
    passed = 0
    failed = 0
    for name, lib, expr, check in tests:
        out = run_case(lib, expr)
        ok = check(out)
        status = "PASS" if ok else "FAIL"
        if ok:
            passed += 1
        else:
            failed += 1
        print(f"[{status}] {name}: {out}")

    # ------------------------------------------------------------------
    # Categories D & H: Live Query Controls on Recovered Models (7 cases)
    # ------------------------------------------------------------------
    print("=" * 84)
    print("Live Query Controls on Vampire/E/Ordered/DTA/Affine Recovered Models:")

    # D1: Bicyclic monoid  queries from Vampire saturation
    bic_tptp = """
cnf(lid, axiom, m(e, X) = X).
cnf(rid, axiom, m(X, e) = X).
cnf(assoc, axiom, m(m(X, Y), Z) = m(X, m(Y, Z))).
cnf(pq, axiom, m(p, q) = e).
cnf(not_qp, negated_conjecture, m(q, p) != e).
"""
    _, v_bic = run_vampire_sat(bic_tptp)
    in_bic = [cl for _, _, cl in TPTPParser(bic_tptp).parse_cnfs()]
    q_bic = check_trs_from_saturation(
        "bicyclic_live_query", in_bic, v_bic,
        extra_queries=[
            "!(trs:eval ((Rule (App m ((Const e) (Var X))) (Var X)) "
            "(Rule (App m ((Var X) (Const e))) (Var X)) "
            "(Rule (App m ((Const p) (Const q))) (Const e)) "
            "(Rule (App m ((App m ((Var X) (Var Y))) (Var Z))) (App m ((Var X) (App m ((Var Y) (Var Z)))))) "
            "(Rule (App m ((Const p) (App m ((Const q) (Var X))))) (Var X))) "
            "100 (App m ((Const p) (App m ((Const p) (App m ((Const q) (Const q))))))))",
            "!(trs:query-eq ((Rule (App m ((Const e) (Var X))) (Var X)) "
            "(Rule (App m ((Var X) (Const e))) (Var X)) "
            "(Rule (App m ((Const p) (Const q))) (Const e)) "
            "(Rule (App m ((App m ((Var X) (Var Y))) (Var Z))) (App m ((Var X) (App m ((Var Y) (Var Z)))))) "
            "(Rule (App m ((Const p) (App m ((Const q) (Var X))))) (Var X))) "
            "100 (App m ((Const q) (Const p))) (Const e))",
        ],
    )
    out_lines = q_bic["cetta"].splitlines()
    ok_d1 = (
        len(out_lines) >= 3
        and out_lines[0].startswith("(AcceptedModel (CertifiedInfiniteQuotient")
        and out_lines[1] == "(NF (Const e))"
        and out_lines[2] == "(Distinct (App m ((Const q) (Const p))) (Const e))"
    )
    print(f"[{'PASS' if ok_d1 else 'FAIL'}] D1_bicyclic_live_queries: {out_lines}")
    passed += int(ok_d1); failed += int(not ok_d1)

    # D2: Affine strict_order  query
    d2_out = run_case(
        "affine_fol_model.metta",
        "(let $m (AffModel () ((s (1 (1)))) ((lt (1 (1 -1))))) "
        "((aff:eval-atom $m ((X 0)) (Rel lt ((App s ((Var X))) (App s ((App s ((Var X)))))))) "
        " (aff:eval-atom $m ((X 0)) (Rel lt ((App s ((Var X))) (Var X))))))",
    )
    ok_d2 = d2_out in ("(true false)", "(True False)")
    print(f"[{'PASS' if ok_d2 else 'FAIL'}] D2_affine_live_queries: {d2_out}")
    passed += int(ok_d2); failed += int(not ok_d2)

    # H1: AC monoid  queries under ground LPO
    ac_eqs = f"({assoc_rule} {comm_sym} {lcomm_sym} {lid_rule} {rid_rule})"
    h1_out = run_case(
        otrs_libs,
        f"((otrs:eval (m b a e) {ac_eqs} 100 (App m ((Const b) (App m ((Const a) (Const e)))))) "
        f" (otrs:query-eq (m b a e) {ac_eqs} 100 (App m ((App m ((Const b) (Const e))) (Const a))) (App m ((Const a) (Const b)))) "
        f" (otrs:query-eq (m b a e) {ac_eqs} 100 (App m ((Const a) (Const a))) (Const a)))",
    )
    ok_h1 = (
        "(NF (App m ((Const a) (Const b))))" in h1_out
        and "(Equal (App m ((Const a) (Const b))))" in h1_out
        and "(Distinct (App m ((Const a) (Const a))) (Const a))" in h1_out
    )
    print(f"[{'PASS' if ok_h1 else 'FAIL'}] H1_ac_monoid_live_queries: {h1_out}")
    passed += int(ok_h1); failed += int(not ok_h1)

    # H2: Free 2-generator semilattice (size 3)  query
    semi_eqs = f"({assoc_rule} {comm_sym} {lcomm_sym} {idem_rule} {idem_r_rule})"
    h2_out = run_case(
        otrs_libs,
        f"(otrs:eval (m b a) {semi_eqs} 100 "
        f"(App m ((Const b) (App m ((Const a) (App m ((Const b) (Const a))))))))",
    )
    ok_h2 = h2_out == "(NF (App m ((Const a) (Const b))))"
    print(f"[{'PASS' if ok_h2 else 'FAIL'}] H2_semilattice_live_queries: {h2_out}")
    passed += int(ok_h2); failed += int(not ok_h2)

    # H3: Lists ADT (TRS + Constructors + DTA) live term & predicate query
    list_rules = (
        "((Rule (App app ((Const nil) (Var Y))) (Var Y)) "
        " (Rule (App app ((App sym_cons ((Var X) (Var XS))) (Var Y))) (App sym_cons ((Var X) (App app ((Var XS) (Var Y)))))))"
    )
    list_dta = "(DTA (0) ((a 0) (b 0) (nil 0)) ((app (((0 0) 0))) (sym_cons (((0 0) 0)))) ((is_list (((0) True)))))"
    h3_out = run_case(
        rqm_libs,
        f"((rqm:query-term {list_rules} 100 "
        f"(App app ((App sym_cons ((Const a) (Const nil))) (App sym_cons ((Const b) (Const nil)))))) "
        f" (rqm:query-atom {list_rules} {list_dta} 100 "
        f"(Rel is_list ((App app ((App sym_cons ((Const a) (Const nil))) (Const nil)))))))",
    )
    ok_h3 = (
        "(NF (App sym_cons ((Const a) (App sym_cons ((Const b) (Const nil))))))" in h3_out
        and (" true)" in h3_out or " True)" in h3_out)
    )
    print(f"[{'PASS' if ok_h3 else 'FAIL'}] H3_lists_adt_live_queries: {h3_out}")
    passed += int(ok_h3); failed += int(not ok_h3)

    # H4: Disjunctive 2-coloring (AVATAR-projected) DTA  queries
    h4_out = run_case(
        rqm_libs,
        f"((rqm:query-atom () {good_2col_dta} 50 (Rel red ((Const z)))) "
        f" (rqm:query-atom () {good_2col_dta} 50 (Rel red ((App s ((Const z)))))) "
        f" (rqm:query-atom () {good_2col_dta} 50 (Rel blue ((App s ((Const z)))))) "
        f" (rqm:query-atom () {good_2col_dta} 50 (Rel red ((App s ((App s ((Const z)))))))))",
    )
    ok_h4 = h4_out in ("(true false true true)", "(True False True True)")
    print(f"[{'PASS' if ok_h4 else 'FAIL'}] H4_disjunctive_2color_live_queries: {h4_out}")
    passed += int(ok_h4); failed += int(not ok_h4)

    # H5: Parity Horn infinite DTA  queries
    parity_dta = "(DTA (0 1) ((z 0)) ((s (((0) 1) ((1) 0)))) ((even (((0) True) ((1) False))) (odd (((0) False) ((1) True)))))"
    h5_out = run_case(
        rqm_libs,
        f"((rqm:query-atom () {parity_dta} 50 (Rel even ((App s ((App s ((Const z)))))))) "
        f" (rqm:query-atom () {parity_dta} 50 (Rel odd ((App s ((App s ((Const z)))))))) "
        f" (rqm:query-atom () {parity_dta} 50 (Rel odd ((App s ((App s ((App s ((Const z)))))))))))",
    )
    ok_h5 = h5_out in ("(true false true)", "(True False True)")
    print(f"[{'PASS' if ok_h5 else 'FAIL'}] H5_parity_horn_live_queries: {h5_out}")
    passed += int(ok_h5); failed += int(not ok_h5)

    # ========================================================================
    # SECTION I: Ordered-Completion Certifier (ordered_completion_cert.metta)
    # ========================================================================
    occ_libs = ["trs_model.metta", "ordered_completion_cert.metta"]
    sig_ma = "(Sig (a) ((m 2)))"
    sig_mab = "(Sig (a b) ((m 2)))"
    sig_ext_bad_arity = "(Sig (a) ((m 3)))"
    sig_unary = "(Sig (a) ((u 1) (m 2)))"
    kbo_ma = "(KBOSpec 1 ((a 1) (m 1)) (m a))"
    kbo_bad_w0 = "(KBOSpec 0 ((a 1) (m 1)) (m a))"
    kbo_bad_const = "(KBOSpec 2 ((a 1) (m 2)) (m a))"
    kbo_bad_unary = "(KBOSpec 1 ((a 1) (u 0) (m 1)) (m u a))"  # unary weight 0 not max precedence.
    lpo_dup_prec = "(LPOSpec (m a a))"  # duplicate symbol in precedence.
    eq_comm_a = "((Eq (App m ((Const a) (Var X))) (App m ((Var X) (Const a)))))"
    eq_extravar = "((Eq (App m ((Var X0) (Var X0))) (App m ((Var X1) (Var X1)))))"

    occ_cases = [
        (
            "I1_occ_invalid_kbo_w0_zero",
            f"(occ:verify-certificate (Problem {sig_ma} {eq_comm_a} ((Neq (App m ((Const a) (Const a))) (Const a)))) "
            f"  (OrderedCompletionCert {sig_ma} {kbo_bad_w0} {eq_comm_a} () ((GJRefl)) 50))",
            "Rejected",
        ),
        (
            "I2_occ_invalid_kbo_const_lt_w0",
            f"(occ:verify-certificate (Problem {sig_ma} {eq_comm_a} ((Neq (App m ((Const a) (Const a))) (Const a)))) "
            f"  (OrderedCompletionCert {sig_ma} {kbo_bad_const} {eq_comm_a} () ((GJRefl)) 50))",
            "Rejected",
        ),
        (
            "I3_occ_invalid_kbo_unary_zero_not_max_prec",
            f"(occ:verify-certificate (Problem {sig_unary} () ((Neq (App u ((Const a))) (Const a)))) "
            f"  (OrderedCompletionCert {sig_unary} {kbo_bad_unary} () () () 50))",
            "Rejected",
        ),
        (
            "I4_occ_invalid_lpo_duplicate_prec",
            f"(occ:verify-certificate (Problem {sig_ma} () ((Neq (App m ((Const a) (Const a))) (Const a)))) "
            f"  (OrderedCompletionCert {sig_ma} {lpo_dup_prec} () () () 50))",
            "Rejected",
        ),
        (
            "I5_occ_sig_extension_arity_mismatch",
            f"(occ:verify-certificate (Problem {sig_ma} () ((Neq (App m ((Const a) (Const a))) (Const a)))) "
            f"  (OrderedCompletionCert {sig_ext_bad_arity} {kbo_ma} () () () 50))",
            "Rejected",
        ),
        (
            "I6_occ_missing_extravar_self_overlap_cp",
            f"(occ:verify-certificate (Problem {sig_ma} () ((Neq (App m ((Const a) (Const a))) (Const a)))) "
            f"  (OrderedCompletionCert {sig_ma} {kbo_ma} {eq_extravar} () () 50))",
            "Rejected",
        ),
        (
            "I7_occ_forged_split_branch_rejected",
            f"(occ:verify-certificate (Problem {sig_ma} {eq_comm_a} ((Neq (App m ((Const a) (Const a))) (Const a)))) "
            f"  (OrderedCompletionCert {sig_ma} {kbo_ma} {eq_comm_a} () "
            f"    ((GJSplit (Const a) (Var X) (GJRefl) (GJRefl) (GJRefl))) 50))",
            "Rejected",
        ),
        (
            "I8_occ_unjoined_open_axiom_rejected",
            f"(occ:verify-certificate (Problem {sig_mab} ((Eq (App m ((Var X) (Var Y))) (App m ((Var Y) (Var X))))) ((Neq (Const a) (Const b)))) "
            f"  (OrderedCompletionCert {sig_mab} (KBOSpec 1 ((a 1) (b 1) (m 1)) (m b a)) () () ((GJDirectJoin 50)) 50))",
            "Rejected",
        ),
        (
            "I9_occ_non_ground_goal_rejected",
            f"(occ:verify-certificate (Problem {sig_ma} () ((Neq (Var X) (Const a)))) "
            f"  (OrderedCompletionCert {sig_ma} {kbo_ma} () () () 50))",
            "Rejected",
        ),
        (
            "I10_occ_mutated_goal_not_separated_rejected",
            f"(occ:verify-certificate (Problem {sig_ma} () ((Neq (App m ((Const a) (Const a))) (App m ((Const a) (Const a)))))) "
            f"  (OrderedCompletionCert {sig_ma} {kbo_ma} () () () 50))",
            "Rejected",
        ),
    ]
    for name, expr, must_contain in occ_cases:
        out = run_case(occ_libs, expr)
        ok = must_contain in out
        print(f"[{'PASS' if ok else 'FAIL'}] {name}: {out}")
        passed += int(ok); failed += int(not ok)

    # I11: Positive  query check on certified extra-variable rule m(X0, X0) = m(X1, X1)
    i11_out = run_case(
        occ_libs,
        f"((occ:query-nf {sig_mab} (KBOSpec 1 ((a 1) (b 1) (m 1)) (m b a)) {eq_extravar} 50 (App m ((Const b) (Const b)))) "
        f" (occ:query-eq {sig_mab} (KBOSpec 1 ((a 1) (b 1) (m 1)) (m b a)) {eq_extravar} 50 (App m ((Const b) (Const b))) (App m ((Const a) (Const a)))) "
        f" (occ:query-eq {sig_mab} (KBOSpec 1 ((a 1) (b 1) (m 1)) (m b a)) {eq_extravar} 50 (App m ((Const a) (Const b))) (App m ((Const a) (Const a)))))",
    )
    ok_i11 = (
        "(NF (App m ((Const a) (Const a))))" in i11_out
        and "(Equal (App m ((Const a) (Const a))))" in i11_out
        and "(Distinct (App m ((Const a) (Const b))) (App m ((Const a) (Const a))))" in i11_out
    )
    print(f"[{'PASS' if ok_i11 else 'FAIL'}] I11_occ_extravar_minconst_live_queries: {i11_out}")
    passed += int(ok_i11); failed += int(not ok_i11)

    # ========================================================================
    # SECTION J: Quotient Cardinality & Exact Left-Linear NF-DTA Neg Controls
    # ========================================================================
    qc_libs = ["trs_model.metta", "quotient_cardinality.metta"]
    qc_cases = [
        (
            "J1_qcard_duplicate_rep_rejected",
            "(qcard:verify-finite-table (Sig (a) ((s 1))) ((Rule (App s ((Const a))) (Const a))) "
            "  ((Const a) (Const a)) ((a 0)) ((s (((0) 0)))) 50)",
            "Rejected",
        ),
        (
            "J2_qcard_reducible_rep_rejected",
            "(qcard:verify-finite-table (Sig (a) ((s 1))) ((Rule (App s ((Const a))) (Const a))) "
            "  ((Const a) (App s ((Const a)))) ((a 0)) ((s (((0) 1) ((1) 0)))) 50)",
            "Rejected",
        ),
        (
            "J3_qcard_missing_table_row_rejected",
            "(qcard:verify-finite-table (Sig (a) ((s 1))) ((Rule (App s ((App s ((Const a))))) (Const a))) "
            "  ((Const a) (App s ((Const a)))) ((a 0)) ((s (((0) 1)))) 50)",
            "Rejected",
        ),
        (
            "J4_qcard_nonlinear_rule_nfdta_rejected",
            "(qcard:verify-left-linear-nfdta (Sig (a b) ((m 2))) "
            "  ((Rule (App m ((Var X) (Var X))) (Const a))) "
            "  (ProductiveCycle (App m ((Const a) (Hole))) (Const b)))",
            "NonLinearRule",
        ),
        (
            "J5_qcard_forged_cycle_on_finite_period_rejected",
            "(qcard:verify-left-linear-nfdta (Sig (c) ((s 1))) "
            "  ((Rule (App s ((App s ((App s ((Const c))))))) (Const c))) "
            "  (ProductiveCycle (App s ((Hole))) (Const c)))",
            "Rejected",
        ),
        (
            "J6_qcard_invalid_acyclic_rank_on_infinite_trs_rejected",
            "(qcard:verify-left-linear-nfdta (Sig (c) ((s 1))) () "
            "  (AcyclicFinite ((() 0))))",
            "Rejected",
        ),
    ]
    for name, expr, must_contain in qc_cases:
        out = run_case(qc_libs, expr)
        ok = must_contain in out
        print(f"[{'PASS' if ok else 'FAIL'}] {name}: {out}")
        passed += int(ok); failed += int(not ok)

    # ========================================================================
    # SECTION K: General Finite-Carrier Bijectivity Calculus Neg Controls
    # ========================================================================
    fb_libs = ["trs_model.metta", "finite_bijectivity_cert.metta"]
    p477 = (
        "(FOLProblem (FOLSig (a) ((m 2)) ()) "
        "  (((Pos (Eq (Var X) (App m ((Var Y) (App m ((Var X) (App m ((Var Y) (App m ((Var Y) (Var Y)))))))))))) "
        "   ((Neg (Eq (Const a) (App m ((App m ((Const a) (Const a))) (App m ((Const a) (App m ((Const a) (Const a))))))))))))"
    )
    fb_cases = [
        (
            "K1_fbij_bad_axiom_index_rejected",
            f"(fbij:verify-no-finite-model {p477} (FiniteEqRefutation 1 (FEqAxiom 9)))",
            "Rejected",
        ),
        (
            "K2_fbij_rotate_premise_mismatch_rejected",
            f"(fbij:verify-no-finite-model {p477} (FiniteEqRefutation 1 "
            f"  (FEqRotate X (App m ((Var X) (Var Y))) (App m ((Var Y) (Var X))) (FEqAxiom 0))))",
            "Rejected",
        ),
        (
            "K3_fbij_rotate_image_not_in_image_rejected",
            "(fbij:verify-no-finite-model "
            "  (FOLProblem (FOLSig (a b) ((m 2)) ()) "
            "    (((Pos (Eq (App m ((Var X) (Var Y))) (App m ((Var Z) (App m ((App m ((Var X) (Var Y))) (Var Z)))))))) "
            "     ((Neg (Eq (Const a) (Const b)))))) "
            "  (FiniteEqRefutation 1 "
            "    (FEqRotateImage X (Var X) (App m ((Var X) (Var Z))) (App m ((Var U) (Var V))) "
            "      ((U (Var X)) (V (Var Y))) ((U (Var X)) (V (Var Z))) (FEqAxiom 0))))",
            "Rejected",
        ),
        (
            "K4_fbij_rotate_image_var_capture_rejected",
            "(fbij:verify-no-finite-model "
            "  (FOLProblem (FOLSig (a) ((m 2)) ()) "
            "    (((Pos (Eq (App m ((Var X) (Var Y))) (App m ((Var X) (App m ((App m ((Var X) (Var Y))) (Var X)))))))) "
            "     ((Neg (Eq (Const a) (App m ((Const a) (Const a)))))))) "
            "  (FiniteEqRefutation 1 "
            "    (FEqRotateImage X (App m ((Var X) (Var X))) (App m ((Var X) (Var Y))) (App m ((Var X) (Var Y))) "
            "      ((X (Var X)) (Y (Var X))) ((X (Var X)) (Y (Var Y))) (FEqSymm (FEqAxiom 0)))))",
            "Rejected",
        ),
        (
            "K5_fbij_valid_derivation_wrong_neg_goal_rejected",
            "(fbij:verify-no-finite-model "
            "  (FOLProblem (FOLSig (a) ((m 2)) ()) "
            "    (((Pos (Eq (Var X) (App m ((Var Y) (App m ((Var X) (App m ((Var Y) (App m ((Var Y) (Var Y)))))))))))) "
            "     ((Neg (Eq (Const a) (App m ((Const a) (Const a)))))))) "
            "  (FiniteEqRefutation 1 "
            "    (FEqSubst ((X (Const a)) (Y (Const a))) "
            "      (FEqRotate X (App m ((Var Y) (Var X))) (App m ((Var X) (App m ((Var Y) (App m ((Var Y) (Var Y))))))) "
            "        (FEqSymm (FEqAxiom 0))))))",
            "Rejected",
        ),
    ]
    for name, expr, must_contain in fb_cases:
        out = run_case(fb_libs, expr)
        ok = must_contain in out
        print(f"[{'PASS' if ok else 'FAIL'}] {name}: {out}")
        passed += int(ok); failed += int(not ok)

    print("=" * 84)
    print(f"SUMMARY: {passed}/{passed + failed} passed, {failed} failed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
