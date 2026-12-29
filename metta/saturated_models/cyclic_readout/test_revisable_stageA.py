#!/usr/bin/env python3
"""Comprehensive Stage A receiver trust-boundary and cross-feature adversarial suite.

Verifies all four repairs from the dynamic receiver audit, with positive controls,
adverse probes, unanticipated cross-feature attacks, uncompressed concrete-source
cross-checks, and Python `-O` safety-gate mutation controls (NEVER uses `assert`).

Run with both:
  python3 -I -B test_revisable_stageA.py --cetta PATH_TO_CETTA [--receipt OUT.txt]
  python3 -O -I -B test_revisable_stageA.py --cetta PATH_TO_CETTA [--receipt OUT.txt]
"""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[3]
FAILS: list[tuple[str, str]] = []
LOG: list[str] = []


def expect(name: str, ok: bool, detail: str = "") -> None:
    line = ("ok   " if ok else "FAIL ") + name + ("" if ok else f" :: {detail[:350]}")
    print(line)
    LOG.append(line)
    if not ok:
        FAILS.append((name, detail))


def run_relay(cetta: Path, body: str, timeout: int = 120) -> str:
    with tempfile.NamedTemporaryFile("w", suffix=".metta", dir=HERE, delete=False) as tf:
        tf.write(body)
        tmp = Path(tf.name)
    try:
        p = subprocess.run(
            [str(cetta), "--quiet", "--lang", "relay", str(tmp)],
            cwd=HERE,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        if p.returncode != 0 or "[(Error " in p.stdout:
            raise RuntimeError(f"rc={p.returncode} stderr={p.stderr[-400:]} stdout={p.stdout[-400:]}")
        return p.stdout
    finally:
        tmp.unlink(missing_ok=True)


def test_repair1_stale_positive_and_cross_features(cetta: Path) -> None:
    body = """
!(import! &self dynamic-behaviour)
!(import! &self cyclic-consumer)

(= (t1) (Pair Leaf Leaf))
(= (t2) (Pair (Pair Leaf Leaf) Leaf))
(= (old-rules) ((BRule (PPair PLeaf PLeaf) PLeaf)
                (BRule (PPair (PPair PLeaf PLeaf) PLeaf) PLeaf)))
(= (del-t2-rules) ((BRule (PPair PLeaf PLeaf) PLeaf)))
(= (swap-rules) ((BRule (PPair (PPair PLeaf PLeaf) PLeaf) PLeaf)))
(= (noop-rules) ((BRule (PPair PLeaf PLeaf) PLeaf)
                 (BRule (PPair (PPair PLeaf PLeaf) PLeaf) PLeaf)
                 (BRule (PPair (PPair PLeaf (PPair PLeaf PLeaf)) PLeaf) PLeaf)))
(= (phi) (quote (dia go tt)))
(= (path-2)
   (ProofGraph MaxEven (Pos (() ()) 0 True)
     ((Pos (() ()) 0 True) (Pos (()) 1 True))
     (((Pos (() ()) 0 True) (Pos (()) 1 True)) ((Pos (()) 1 True) (Pos (()) 1 True))) () ()))
(= (bad-path)
   (ProofGraph MaxEven (Pos (()) 0 True)
     ((Pos (()) 0 True)) () () ()))
(= (pol) (fn v (cyclic-consumer:default-policy v)))

!(case (dynamic-behaviour:make-rules-handle (old-rules) ((t1) Leaf (t2)) 3 () ())
   (((OkHandle $h $n)
      (let* (
        ; Certify BOTH t1 (k1) and t2 (k2), plus cyclic deps cA <-> cB with cA on t2 and cB on t1!
        ((QueryResult $v1 $h1) (dynamic-behaviour:certify-query $h k1 (phi) (t1) (path-2) ()))
        ((QueryResult $v2 $h2) (dynamic-behaviour:certify-query $h1 k2 (phi) (t2) (path-2) ()))
        ((QueryResult $va $h3) (dynamic-behaviour:certify-query $h2 cA (phi) (t2) (path-2) (cB)))
        ((QueryResult $vb $h4) (dynamic-behaviour:certify-query $h3 cB (phi) (t1) (path-2) (cA)))
        ; 1a. Delete rule for t2: k2, cA, cB invalidated; k1 (positive control!) REUSED!
        ((HandleUpdated $kd $szd $reud $invd $_1 $hd) (dynamic-behaviour:change-rules $h4 (del-t2-rules)))
        ($act-k2 (dynamic-behaviour:decide-action $hd k2 (pol)))
        ($act-k1 (dynamic-behaviour:decide-action $hd k1 (pol)))
        ($act-cB (dynamic-behaviour:decide-action $hd cB (pol)))
        ($diff-t2 (dynamic-behaviour:differential-check $hd (phi) (t2)))
        ($diff-t1 (dynamic-behaviour:differential-check $hd (phi) (t1)))
        ; 1b. Delete then reinsert (restore old-rules): k2 MUST NOT resurrect as cached!
        ((HandleUpdated $kr $szr $reur $invr $_2 $hr) (dynamic-behaviour:change-rules $hd (old-rules)))
        ($act-k2-restored (dynamic-behaviour:decide-action $hr k2 (pol)))
        ((QueryResult $v-recert $hrec) (dynamic-behaviour:certify-query $hr k2 (phi) (t2) (path-2) ()))
        ($act-k2-recert (dynamic-behaviour:decide-action $hrec k2 (pol)))
        ; 1c. No-op rule edit (dead rule added): BOTH k1 and k2 reused!
        ((HandleUpdated $kn $szn $reun $invn $_3 $hn) (dynamic-behaviour:change-rules $h2 (noop-rules)))
        ; 1d. Same-size swap (delete t1's rule, keep t2's rule -> t1 moves, t2 stays!): k1 invalidated, k2 reused!
        ((HandleUpdated $ks $szs $reus $invs $_4 $hs) (dynamic-behaviour:change-rules $h2 (swap-rules)))
        ($act-swap-k1 (dynamic-behaviour:decide-action $hs k1 (pol)))
        ($act-swap-k2 (dynamic-behaviour:decide-action $hs k2 (pol)))
        ; 1e. Shadowed query ID: recertify k1 with failing proof -> old k1 MUST be evicted!
        ((QueryResult $vbad $hshad) (dynamic-behaviour:certify-query $h1 k1 (phi) (t1) (bad-path) ()))
        ($act-shad (dynamic-behaviour:decide-action $hshad k1 (pol)))
      )
        (R1 (Del $kd $szd $reud $invd $act-k2 $act-k1 $act-cB $diff-t2 $diff-t1)
            (Reinsert $kr $reur $act-k2-restored $v-recert $act-k2-recert)
            (Noop $kn $reun $invn)
            (Swap $ks $reus $invs $act-swap-k1 $act-swap-k2)
            (Shadow $vbad $act-shad))))))

; 1f. Cross-feature LTS state drop during change-lts-actions: dropped state must leave domain & invalidate cache!
(= (lts3) (LTS (s0 s1 s2) (go) ((Edge s0 go s1) (Edge s0 go s2) (Edge s1 go s0) (Edge s2 go s0))))
(= (lts2) (LTS (s0 s1) (go) ((Edge s0 go s1) (Edge s1 go s0))))
(= (env0) ((ok (fn s (== s s0)))))
!(case (dynamic-behaviour:make-lts-handle (lts3) (env0) (ok))
   (((OkHandle $hl $nl)
      (let* (($q0 (dynamic-behaviour:project $hl s0))
             ($q1 (dynamic-behaviour:project $hl s1))
             ($pg (ProofGraph MaxEven (Pos $q1 0 True)
                    ((Pos $q1 0 True) (Pos $q0 1 True))
                    (((Pos $q1 0 True) (Pos $q0 1 True)) ((Pos $q0 1 True) (Pos $q0 1 True))) () ()))
             ((QueryResult $_ $hl1) (dynamic-behaviour:certify-query $hl qs1 (phi) s1 $pg ()))
             ((QueryResult $_ $hl2) (dynamic-behaviour:certify-query $hl1 qs2 (phi) s2 $pg ()))
             ((HandleUpdated $kl $szl $reul $invl $_ $hl3) (dynamic-behaviour:change-lts-actions $hl2 (lts2)))
             ($s2-after (dynamic-behaviour:eval-on-handle $hl3 (phi) s2))
             ($s1-after (dynamic-behaviour:differential-check $hl3 (phi) s1)))
        (R1LTS $kl $reul $invl $s2-after $s1-after)))))
"""
    out = run_relay(cetta, body)
    expect("R1_del_invalidates_t2_and_cyclic_deps_reuses_t1",
           "(Del RuleEditInvalidatedQuotient (2 -> 2) (Reused (k1))" in out
           and "k2" in out and "cA" in out and "cB" in out
           and "(DiffMatch False (())) (DiffMatch True (() ()))" in out, out)
    expect("R1_decide_refuses_k2_and_cB_acts_on_k1",
           "(ConsumerAction RefusedNoCertifiedProof (AskMoreSearch RepairRefusedCertificate (Refused ProofAbsentOrInvalidated k2)))" in out
           and "(ConsumerAction (VerifiedSuccess StrategyChecked (Pos (() ()) 0 True) 2) (Act Certified " in out
           and "(Refused ProofAbsentOrInvalidated cB)" in out, out)
    expect("R1_delete_then_reinsert_no_phantom_resurrection_then_recert_ok",
           "(Reinsert RuleEditPreservesQuotient (Reused (k1)) (ConsumerAction RefusedNoCertifiedProof" in out
           and "(VerifiedSuccess StrategyChecked (Pos (() ()) 0 True) 2) (ConsumerAction (VerifiedSuccess StrategyChecked" in out, out)
    expect("R1_noop_edit_reuses_both",
           "(Noop RuleEditPreservesQuotient" in out and "(Invalidated ())" in out, out)
    expect("R1_same_size_swap_invalidates_k1_reuses_k2",
           "(Swap RuleEditInvalidatedQuotient (Reused (k2)) (Invalidated (k1))" in out
           and "(Refused ProofAbsentOrInvalidated k1)" in out, out)
    expect("R1_shadowed_qid_evicts_old_proof",
           "(Shadow (Refused MismatchedQuestion" in out
           and "(ConsumerAction RefusedNoCertifiedProof (AskMoreSearch RepairRefusedCertificate (Refused ProofAbsentOrInvalidated k1)))" in out, out)
    expect("R1_lts_state_drop_removes_from_domain_and_invalidates",
           "(R1LTS ActionEditInvalidatedQuotient (Reused (qs1)) (Invalidated (qs2)) (Refused OutsideRepresentedDomain s2 ExactFiniteLTSDomain) (DiffMatch True " in out, out)


def test_repair2_represented_domain_and_extension(cetta: Path) -> None:
    body = """
!(import! &self dynamic-behaviour)
(= (is-leaf) (fn s (== s Leaf)))
(= (phi-leaf) (cons-atom pred (cons-atom (is-leaf) ())))
(= (one-step) ((BRule (PPair PLeaf PLeaf) PLeaf)))
(= (phi-tt) (quote tt))

; 2a. Exact audit reproducer: seed Leaf, query Pair Leaf Leaf -> MUST refuse OutsideRepresentedDomain!
!(case (dynamic-behaviour:make-rules-handle () (Leaf) 3 () ())
   (((OkHandle $h $n)
      (let* (($p-in (dynamic-behaviour:project $h Leaf))
             ($p-out (dynamic-behaviour:project $h (Pair Leaf Leaf)))
             ($pg-in (ProofGraph MaxEven (Pos (()) 0 True) ((Pos (()) 0 True)) (((Pos (()) 0 True) (Pos (()) 0 True))) () ()))
             ($ev-in (dynamic-behaviour:eval-on-handle $h (phi-leaf) Leaf))
             ($df-in (dynamic-behaviour:differential-check $h (phi-leaf) Leaf))
             ((QueryResult $vc-in $hc) (dynamic-behaviour:certify-query $h k-leaf (phi-leaf) Leaf $pg-in ()))
             ($ev-out (dynamic-behaviour:eval-on-handle $hc (phi-leaf) (Pair Leaf Leaf)))
             ($df-out (dynamic-behaviour:differential-check $hc (phi-leaf) (Pair Leaf Leaf)))
             ($ct-out (dynamic-behaviour:certify-query $hc k-out (phi-leaf) (Pair Leaf Leaf) $pg-in ()))
             ; Extend handle with (Pair Leaf Leaf): previously cached HO-pred proof k-leaf MUST be invalidated!
             ((HandleExtended $esz $ereu $einv $he) (dynamic-behaviour:extend-handle $hc ((Pair Leaf Leaf))))
             ($ev-after-ext (dynamic-behaviour:eval-on-handle $he (phi-leaf) (Pair Leaf Leaf)))
             ; Lossy handle cannot extend!
             ($lossy-ext (dynamic-behaviour:extend-handle (dynamic-behaviour:drop-source $hc) ((Pair Leaf Leaf)))))
        (R2 $p-in $p-out $ev-in $df-in $vc-in $ev-out $df-out $ct-out
            (Ext $esz $ereu $einv $ev-after-ext $lossy-ext))))))

; 2b. Covered intermediate successor state IS allowed (positive control), alien LTS state refused!
!(case (dynamic-behaviour:make-rules-handle (one-step) ((Pair Leaf Leaf)) 3 () ())
   (((OkHandle $hr $nr)
      (R2Reach (dynamic-behaviour:differential-check $hr (phi-tt) Leaf)
               (dynamic-behaviour:eval-on-handle $hr (phi-tt) (Pair (Pair Leaf Leaf) Leaf))))))

!(case (dynamic-behaviour:make-lts-handle (LTS (s0) (go) ()) () ())
   (((OkHandle $hl $nl)
      (R2AlienLTS (dynamic-behaviour:eval-on-handle $hl (phi-tt) alien)
                  (dynamic-behaviour:project-checked $hl s0)))))
"""
    out = run_relay(cetta, body)
    expect("R2_covered_seed_passes_unseen_refused_everywhere",
           "(R2 (()) (Refused OutsideRepresentedDomain (Pair Leaf Leaf) SeedBoundedRuleDomain)" in out
           and "(EvalAnswer True (())) (DiffMatch True (())) (VerifiedSuccess StrategyChecked (Pos (()) 0 True) 1)" in out
           and "(Refused OutsideRepresentedDomain (Pair Leaf Leaf) SeedBoundedRuleDomain) (Refused OutsideRepresentedDomain (Pair Leaf Leaf) SeedBoundedRuleDomain) (Refused OutsideRepresentedDomain (Pair Leaf Leaf) SeedBoundedRuleDomain)" in out, out)
    expect("R2_extend_invalidates_stale_ho_proof_and_exposes_split_witness",
           "(Ext (1 -> 1) (Reused ()) (Invalidated (k-leaf)) (Refused HigherOrderPredicateSplitsClass (())" in out
           and "(Refused LossyQuotientCannotExtendSourceAbsent)" in out, out)
    expect("R2_intermediate_reachable_state_covered_and_alien_refused",
           "(R2Reach (DiffMatch True (())) (Refused OutsideRepresentedDomain (Pair (Pair Leaf Leaf) Leaf) SeedBoundedRuleDomain))" in out
           and "(R2AlienLTS (Refused OutsideRepresentedDomain alien ExactFiniteLTSDomain) (OkProj " in out, out)


def test_repair3_branch_cover_and_repair4_signature_totality(cetta: Path) -> None:
    body = """
!(import! &self cyclic-transfer)
!(import! &self cyclic-horn)

(= (program) ((Clause (Atom q ()) ((Atom s ())))))
(= (dta-sf) (DTA (0) ((z 0)) () (((s ()) False) ((q ()) False))))
(= (dta-st) (DTA (0) ((z 0)) () (((s ()) True) ((q ()) False))))
(= (holds-t) (ActiveHoldsBranch ((s True)) (Deriv (Clause (Atom q ()) ((Atom s ()))) () ((Deriv (Clause (Atom s ()) ()) () ())))))
(= (fails-f) (ActiveFailsBranch ((s False)) (dta-sf)))
(= (fails-wrong-pol) (ActiveFailsBranch ((s False)) (dta-st)))
(= (require-s) ((SplitClause need ((Pos s)))))
(= (contra-s) ((SplitClause need ((Pos s))) (SplitClause forbid ((Neg s)))))

; Repair 3 exact reproducers + adverse/cross-feature probes
!(R3_free (cyclic-transfer:verify-program-cover (program) (s) () ((fails-f) (holds-t)) (Atom q ())))
!(R3_must (cyclic-transfer:verify-program-cover (program) (s) (require-s) ((fails-f) (holds-t)) (Atom q ())))
!(R3_correct (cyclic-transfer:verify-program-cover (program) (s) (require-s) ((RefutedBranch ((s False)) need ((Pos s))) (holds-t)) (Atom q ())))
!(R3_missing (cyclic-transfer:verify-program-cover (program) (s) (require-s) ((holds-t)) (Atom q ())))
!(R3_active_holds_violates (cyclic-transfer:verify-program-cover ((Clause (Atom q ()) ())) (s) ((SplitClause no-s ((Neg s))))
                             ((ActiveHoldsBranch ((s False)) (Deriv (Clause (Atom q ()) ()) () ()))
                              (ActiveHoldsBranch ((s True)) (Deriv (Clause (Atom q ()) ()) () ())))
                             (Atom q ())))
!(R3_neg_pol_mismatch (cyclic-transfer:verify-program-cover ((Clause (Atom q ()) ((Atom s ())))) (s) ()
                        ((ActiveFailsBranch ((s False)) (DTA (0) ((z 0)) () (((s ()) True) ((q ()) True))))
                         (holds-t)) (Atom q ())))
!(R3_neg_pol_mismatch2 (cyclic-transfer:verify-program-cover () (s) ()
                         ((fails-wrong-pol)
                          (ActiveFailsBranch ((s True)) (dta-st))) (Atom q ())))
!(R3_contra_inconsistent (cyclic-transfer:verify-program-cover (program) (s) (contra-s)
                           ((RefutedBranch ((s False)) need ((Pos s)))
                            (RefutedBranch ((s True)) forbid ((Neg s)))) (Atom q ())))
!(R3_dup_branch (cyclic-transfer:verify-program-cover (program) (s) () ((fails-f) (fails-f) (holds-t)) (Atom q ())))
!(R3_alien_lit (cyclic-transfer:verify-program-cover (program) (s) ((SplitClause bad ((Pos ghost)))) ((fails-f) (holds-t)) (Atom q ())))
!(R3_dup_split_atom (cyclic-transfer:verify-program-cover (program) (s s) () () (Atom q ())))

; Repair 4 exact reproducers + missing const, missing fun, missing rel, nullary, arity conflict, nonlinear, constant-free FOL!
(= (d-missing-s) (DTA (0) ((z 0)) () (((p (0)) True))))
(= (d-complete)  (DTA (0) ((z 0)) (((s (0)) 0)) (((p (0)) True))))
(= (all-p) ((Clause (Atom p ((Var x))) ())))
(= (q-sz)  (Atom p ((App s ((Const z))))))
!(R4_proof (cyclic-horn:verify-deriv (all-p) (q-sz) (Deriv (Clause (Atom p ((Var x))) ()) ((x (App s ((Const z))))) ())))
!(R4_missing_fun (cyclic-transfer:verify-single-model-branch (all-p) (q-sz) Fails (d-missing-s)))
!(R4_complete_refused (cyclic-transfer:verify-single-model-branch (all-p) (q-sz) Fails (d-complete)))
!(R4_missing_const (cyclic-transfer:verify-single-model-branch (all-p) (Atom p ((Const c))) Fails (d-complete)))
!(R4_missing_rel (cyclic-transfer:verify-single-model-branch (all-p) (Atom r ((Const z))) Fails (d-complete)))
!(R4_missing_nullary (cyclic-transfer:verify-single-model-branch ((Clause (Atom a ()) ())) (Atom b ()) Fails (DTA (0) () () (((a ()) True)))))
!(R4_arity_conflict (cyclic-transfer:verify-single-model-branch (all-p) (Atom p ((Const z) (Const z))) Fails (d-complete)))
!(R4_nonlinear_missing_fun (cyclic-transfer:verify-single-model-branch
                             ((Clause (Atom eq ((Var x) (Var x))) ()))
                             (Atom eq ((App s ((Const z))) (App s ((Const z)))))
                             Fails (DTA (0) ((z 0)) () (((eq (0 0)) True)))))
!(R4_const_free_nonempty_dom (cyclic-transfer:verify-single-model-branch
                               ((Clause (Atom p ((Var x))) ())
                                (Clause (Atom q ()) ((Atom p ((Var x))))))
                               (Atom q ())
                               Fails (DTA (0) () () (((p (0)) False) ((q ()) False)))))
!(R4_valid_countermodel_ok (cyclic-transfer:verify-single-model-branch
                             ((Clause (Atom p ((Const z))) ()))
                             (Atom p ((App s ((Const z)))))
                             Fails (DTA (0 1) ((z 0)) (((s (0)) 1) ((s (1)) 1)) (((p (0)) True) ((p (1)) False)))))
"""
    out = run_relay(cetta, body)
    lines = {}
    for ln in out.splitlines():
        s = ln.strip()
        if s.startswith("[(") and s.endswith(")]"):
            inner = s[2:-2]
            tag, val = inner.split(" ", 1)
            lines[tag] = val

    checks = [
        ("R3_free splits", "R3_free", "(Split IndependentOfTheory (Atom q ()) (ActiveHolds 1) (ActiveFails 1) (Refuted 0))"),
        ("R3_must rejects impossible ActiveFailsBranch", "R3_must", "(Refused ActiveBranchViolatesSplitClause ((s False)) need ((Pos s)))"),
        ("R3_correct entails q", "R3_correct", "(VerifiedSuccess AllModelEntailedByCover (Atom q ()) (ActiveHolds 1) (Refuted 1))"),
        ("R3_missing branch refused", "R3_missing", "(Refused IncompleteBranchCover MissingAssignment ((s False)))"),
        ("R3_active holds violating split clause refused", "R3_active_holds_violates", "(Refused ActiveBranchViolatesSplitClause ((s True)) no-s ((Neg s)))"),
        ("R3_neg polarity mismatch refused (s=True on s=False branch)", "R3_neg_pol_mismatch2", "(Refused CountermodelViolatesAssignment s False True)"),
        ("R3_contradictory split clauses yield InconsistentAssumptions", "R3_contra_inconsistent", "(InconsistentAssumptions AllBranchesRefuted (Atom q ()) 2)"),
        ("R3_duplicate branch refused", "R3_dup_branch", "(Refused DuplicateBranchEntry ((s False)))"),
        ("R3_alien split literal refused", "R3_alien_lit", "(Refused AlienSplitLiteral (Pos ghost))"),
        ("R3_duplicate split atoms refused", "R3_dup_split_atom", "(Refused DuplicateSplitAtoms (s s))"),
        ("R4_proof derives p(s(z))", "R4_proof", "(VerifiedSuccess DerivChecked (Atom p ((App s ((Const z))))) 1 1)"),
        ("R4_missing fun s refused", "R4_missing_fun", "(Refused SingleModelEvidenceFailed (Refused IncompleteDTASignature MissingFun s 1))"),
        ("R4_complete model refused as countermodel", "R4_complete_refused", "(Refused CountermodelAcceptsQuery (Atom p ((App s ((Const z))))))"),
        ("R4_missing const c refused", "R4_missing_const", "(Refused SingleModelEvidenceFailed (Refused IncompleteDTASignature MissingConst c))"),
        ("R4_missing rel r refused", "R4_missing_rel", "(Refused SingleModelEvidenceFailed (Refused IncompleteDTASignature MissingRel r 1))"),
        ("R4_missing nullary b() refused", "R4_missing_nullary", "(Refused SingleModelEvidenceFailed (Refused IncompleteDTASignature MissingRel b 0))"),
        ("R4_arity conflict refused", "R4_arity_conflict", "(Refused SingleModelEvidenceFailed (Refused MalformedSignature ArityConflict p 1 2))"),
        ("R4_nonlinear missing fun refused", "R4_nonlinear_missing_fun", "(Refused SingleModelEvidenceFailed (Refused IncompleteDTASignature MissingFun s 1))"),
        ("R4_const-free nonempty domain closure violation caught", "R4_const_free_nonempty_dom", "(Refused SingleModelEvidenceFailed (Refused ClosureViolation "),
        ("R4_valid complete countermodel accepted as Split", "R4_valid_countermodel_ok", "(Split NonExhaustiveSingleModel (Atom p ((App s ((Const z))))) (SomeModelFails True))"),
    ]
    for name, key, prefix in checks:
        got = lines.get(key, "<missing>")
        expect(name, got.startswith(prefix), f"got={got} expected_prefix={prefix}")


def test_repair3_branches_need_models(cetta: Path) -> None:
    """A branch with a derivation of the query shows a model of the query only if some model
    gives the split atoms the values of the branch. Checks named `control ...` have to pass on
    every version of the modules."""
    body = """
!(import! &self cyclic-transfer)
!(import! &self revisable-memory)
(= (a) (Atom a ()))
(= (values $va $vb) (DTA (0) ((z 0)) () (((a ()) $va) ((b ()) $vb))))
(= (fact-a) (Deriv (Clause (a) ()) () ()))
(= (b-from-a) ((Clause (Atom b ()) ((a)))))
(= (not-both) ((SplitClause not-both ((Neg a) (Neg b)))))
(= (both-out) (RefutedBranch ((a True) (b True)) not-both ((Neg a) (Neg b))))
(= (a-out) (ActiveFailsBranch ((a False) (b True)) (values False True)))
(= (none) (ActiveFailsBranch ((a False) (b False)) (values False False)))
(= (cover $program $holds) (cyclic-transfer:verify-program-cover $program (a b) (not-both) ((both-out) $holds (a-out) (none)) (a)))
(= (only-a) (ActiveHoldsBranch ((a True) (b False)) (fact-a)))
!(independent (cover () (only-a)))
!(false-in-every-model (cover (b-from-a) (only-a)))
; without a model: b follows from a, a is required and b is excluded
(= (a-not-b) ((SplitClause need-a ((Pos a))) (SplitClause no-b ((Neg b)))))
(= (rest) ((RefutedBranch ((a True) (b True)) no-b ((Neg b))) (RefutedBranch ((a False) (b True)) no-b ((Neg b)))
           (RefutedBranch ((a False) (b False)) need-a ((Pos a)))))
!(entailed (cyclic-transfer:verify-program-cover () (a b) (a-not-b) (cons-atom (only-a) (rest)) (a)))
!(no-model (cyclic-transfer:verify-program-cover (b-from-a) (a b) (a-not-b) (cons-atom (only-a) (rest)) (a)))
; b would need p(s(z)), and only p(z) is derivable: a model shows it, forgetting the arguments does not
(= (deep) ((Clause (Atom p ((Const z))) ()) (Clause (Atom b ()) ((Atom p ((App s ((Const z)))))))))
(= (deep-model $va $vb) (DTA (0 1) ((z 0)) (((s (0)) 1) ((s (1)) 1)) (((p (0)) True) ((p (1)) False) ((a ()) $va) ((b ()) $vb))))
(= (deep-cover $holds) (cyclic-transfer:verify-program-cover (deep) (a b) (not-both)
   ((both-out) $holds (ActiveFailsBranch ((a False) (b True)) (deep-model False True))
    (ActiveFailsBranch ((a False) (b False)) (deep-model False False))) (a)))
!(unseen (deep-cover (only-a)))
!(shown (deep-cover (ActiveHoldsBranch ((a True) (b False)) (fact-a) (deep-model True False))))
!(wrong-model (deep-cover (ActiveHoldsBranch ((a True) (b False)) (fact-a) (deep-model True True))))
; the words of the classifier
(= (some-refuse) (cyclic-transfer:verify-program-cover () (b) () ((ActiveFailsBranch ((b False)) (values False False)) (ActiveFailsBranch ((b True)) (values False True))) (a)))
!(some-refuse-kind (car-atom (some-refuse)))
!(some-refuse-class (car-atom (revisable-memory:classify-verdict (some-refuse))))
!(evaluated-class (revisable-memory:classify-verdict (EvalAnswer False here)))
"""
    out = run_relay(cetta, body)
    got = dict(m.groups() for m in (re.fullmatch(r"\[\((\S+) (.*)\)\]", ln.strip()) for ln in out.splitlines()) if m)
    a = "(Atom a ())"
    for tag, title, want in [
        ("independent", "control: a query that some models accept and some refuse is independent",
         f"(Split IndependentOfTheory {a} (ActiveHolds 1) (ActiveFails 2) (Refuted 1))"),
        ("false-in-every-model", "a query that is false in every model is not called independent",
         f"(CheckedCountermodel QueryNotEntailed {a} (ActiveFails 2) (Refuted 1))"),
        ("entailed", "control: a query that holds in every model, and there is one",
         f"(VerifiedSuccess AllModelEntailedByCover {a} (ActiveHolds 1) (Refuted 3))"),
        ("no-model", "a theory without any model entails nothing worth having",
         f"(VacuousAssumptions NoBranchShownRealized {a})"),
        ("unseen", "if no model of the branch is known, independence is not claimed",
         f"(CheckedCountermodel QueryNotEntailed {a} (ActiveFails 2) (Refuted 1))"),
        ("shown", "with a model of the branch it is", f"(Split IndependentOfTheory {a} (ActiveHolds 1) (ActiveFails 2) (Refuted 1))"),
        ("wrong-model", "a model with other values for the split atoms is refused",
         "(Refused CountermodelViolatesAssignment b False True)"),
        ("some-refuse-kind", "control: a query without a derivation has countermodels", "CheckedCountermodel"),
        ("some-refuse-class", "countermodels show that a query is not entailed, not that it is false", "EpistemicNotEntailed"),
        ("evaluated-class", "control: false in the one system that was evaluated is false there", "(EpistemicFalse here)"),
    ]:
        expect(f"R3_models: {title}", got.get(tag) == want, f"wanted {want} got {got.get(tag)}")


def climb(k: int, t: str) -> str:
    return t if k == 0 else f"(App s ({climb(k - 1, t)}))"


def no_fact_certificate(scale: str, a: str, b: str, c: str) -> str:
    """A certificate that all atoms of the program without facts
        a(x) :- b(s^5 x).   b(x) :- c(s x).   c(s^6 x) :- a(x).
    are derivable. Every atom needs itself. The steps weigh 5, 1 and -6, which is 0 in all."""
    pots = [f"(a{i} {a})" for i in range(7)] + [f"(b{i} {b})" for i in (5, 6)] + [f"(c{j} {c})" for j in range(7)]
    clause = NO_FACT_CLAUSES
    obligations = ([f"(Oblig a{i} a ({i}) {clause[0]} ((x {i})))" for i in range(7)]
                   + [f"(Oblig b{i} b ({i}) {clause[1]} ((x {i})))" for i in (5, 6)]
                   + [f"(Oblig c{j} c (6) {clause[2]} ((x {j})))" for j in range(7)])
    edges = ([f"(CEdge a{i} 0 b{min(i + 5, 6)} 5)" for i in range(7)]
             + [f"(CEdge b{i} 0 c{j} 1)" for i in (5, 6) for j in range(7)]
             + [f"(CEdge c{j} 0 a{j} -6)" for j in range(7)])
    return f"(CyclicCert ((a 0) (b 0) (c 0)) {scale} ({' '.join(pots)}) ({' '.join(obligations)}) ({' '.join(edges)}))"


NO_FACT_CLAUSES = [
    f"(Clause (Atom a ((Var x))) ((Atom b ({climb(5, '(Var x)')}))))",
    f"(Clause (Atom b ((Var x))) ((Atom c ({climb(1, '(Var x)')}))))",
    f"(Clause (Atom c ({climb(6, '(Var x)')})) ((Atom a ((Var x)))))",
]


def test_repair3_certificates_have_whole_numbers(cetta: Path) -> None:
    """The potentials of a cyclic certificate show that a cycle has a negative weight. That is an
    argument about exact numbers. With rounding each inequality can hold on a cycle of weight zero."""
    scale, a, b, c = 1.6257203041080541, 9.754321824648326, 1.6257203041080543, 1e-19
    expect("R3_numbers: control: the three inequalities do hold in floating point",
           b + scale * 5 < a and c + scale * 1 < b and a + scale * -6 < c)
    states = range(7)
    automaton = (f"(DTA ({' '.join(map(str, states))}) ((z 0)) ({' '.join(f'((s ({i})) {min(i + 1, 6)})' for i in states)}) ("
                 + " ".join([f"((a ({i})) True)" for i in states] + [f"((b ({i})) {i >= 5})" for i in states]
                            + [f"((c ({i})) {i == 6})" for i in states]) + "))")
    body = f"""
!(import! &self cyclic-horn)
(= (dta) {automaton})
(= (program) ({' '.join(NO_FACT_CLAUSES)}))
(= (nat) (DTA (0) ((z 0)) (((s (0)) 0)) (((p (0)) True))))
(= (nats) ((Clause (Atom p ((Const z))) ()) (Clause (Atom p ((App s ((Var x))))) ((Atom p ((Var x)))))))
(= (nat-cert $scale $p) (CyclicCert ((p 0)) $scale ((v0 $p) (vs $p))
   ((Oblig v0 p (0) (Clause (Atom p ((Const z))) ()) ())
    (Oblig vs p (0) (Clause (Atom p ((App s ((Var x))))) ((Atom p ((Var x))))) ((x 0))))
   ((CEdge vs 0 v0 -1) (CEdge vs 0 vs -1))))
!(closed (cyclic-horn:verify-closed (dta) (program)))
!(floats (cyclic-horn:verify-cyclic-cert (dta) (program) {no_fact_certificate(repr(scale), repr(a), repr(b), f"{c:.19f}")}))
!(exact (cyclic-horn:verify-cyclic-cert (dta) (program) {no_fact_certificate("16", "98", "17", "1")}))
!(whole (cyclic-horn:verify-cyclic-cert (nat) (nats) (nat-cert 1 0)))
!(float-scale (cyclic-horn:verify-cyclic-cert (nat) (nats) (nat-cert 1.5 0)))
!(float-potential (cyclic-horn:verify-cyclic-cert (nat) (nats) (nat-cert 1 0.5)))
!(word-scale (cyclic-horn:verify-cyclic-cert (nat) (nats) (nat-cert any 0)))
!(float-weights (cyclic-horn:check-pot-edges 1 ((u 1) (v 0)) ((WEdge u v 0.5))))
!(whole-weights (cyclic-horn:check-pot-edges 1 ((u 1) (v 0)) ((WEdge u v 0))))
"""
    out = run_relay(cetta, body)
    got = dict(m.groups() for m in (re.fullmatch(r"\[\((\S+) (.*)\)\]", ln.strip()) for ln in out.splitlines()) if m)
    for tag, title, want in [
        ("closed", "control: the automaton is closed under the program without facts", "(VerifiedSuccess ClosedUnder 7 3)"),
        ("floats", "rounded potentials do not derive anything from a program without facts", f"(Refused ScaleNotWhole {scale!r})"),
        ("exact", "control: with whole numbers the inequalities fail on the same cycle", "(Refused PotentialNotDecreasing b5 c0 1 17 1 16)"),
        ("whole", "control: the numbers from zero upwards are derived", "(VerifiedSuccess CyclicCertChecked 2 2 1)"),
        ("float-scale", "a scale of one and a half is refused", "(Refused ScaleNotWhole 1.5)"),
        ("float-potential", "a potential of one half is refused", "(Refused PotentialNotWhole v0 0.5)"),
        ("word-scale", "a word is no scale", "(Refused ScaleNotWhole any)"),
        ("float-weights", "the check of a weighted graph asks for whole weights", "(Refused NumbersNotWhole u v 0.5 1 0 1)"),
        ("whole-weights", "control: it accepts whole ones", "Ok"),
    ]:
        expect(f"R3_numbers: {title}", got.get(tag) == want, f"wanted {want} got {got.get(tag)}")


def test_budgets_are_numbers(cetta: Path) -> None:
    """A comparison with a word has no answer, so a run that waits for one never ends. Each call
    gets its own process, because on a version without the check it uses up the memory."""
    def alone(call: str) -> str:
        with tempfile.NamedTemporaryFile("w", suffix=".metta", dir=HERE, delete=False) as tf:
            tf.write(f"""
!(import! &self cyclic-transfer)
!(import! &self cyclic-consumer)
(= (swap) ((BRule (PPair (PVar x) (PVar y)) (PPair (PVar y) (PVar x)))))
(= (grow) ((BRule (PVar x) (PPair PLeaf (PVar x)))))
(= (t) (Pair Leaf (Pair Leaf Leaf)))
!{call}
""")
            tmp = Path(tf.name)
        try:
            p = subprocess.run([str(cetta), "--quiet", "--lang", "relay", str(tmp)], cwd=HERE, capture_output=True, text=True,
                               timeout=20, preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_AS, (1_500_000_000,) * 2))
            return p.stdout.strip() or f"no answer, rc={p.returncode}"
        except subprocess.TimeoutExpired:
            return "no answer in time"
        finally:
            tmp.unlink(missing_ok=True)

    tree = "(Pair Leaf (Pair Leaf Leaf))"
    for title, call, want in [
        ("control: ten steps are spent", "(cyclic-transfer:steps-to-stuck (swap) (t) 10)", "[(Exhausted 0)]"),
        ("a word buys no steps", "(cyclic-transfer:steps-to-stuck (swap) (t) lots)", "[(Exhausted lots)]"),
        ("control: a search of ten steps ends", "(cyclic-transfer:structural-reach (swap) a b (t) 10)",
         f"[(ExhaustedBudget StructuralReach {tree})]"),
        ("a word buys no search", "(cyclic-transfer:structural-reach (swap) a b (t) lots)", f"[(ExhaustedBudget StructuralReach {tree})]"),
        ("control: a growing run stops after two steps", "(car-atom (cdr-atom (cyclic-consumer:run-gate-loop (grow) a b Leaf 2 0 ())))",
         "[ExhaustedBudget]"),
        ("a word does not let it grow", "(car-atom (cdr-atom (cyclic-consumer:run-gate-loop (grow) a b Leaf lots 0 ())))", "[ExhaustedBudget]"),
    ]:
        got = alone(call)
        expect(f"R3_budgets: {title}", got == want, f"wanted {want} got {got[:200]}")


def read_term(text: str):
    """A term as nested lists of words."""
    stack: list[list] = [[]]
    for tok in re.findall(r"\(|\)|[^\s()]+", text):
        if tok == "(":
            stack.append([])
        elif tok == ")":
            stack[-2].append(stack.pop())
        else:
            stack[-1].append(tok)
    return stack[0][0]


def show_term(t) -> str:
    return t if isinstance(t, str) else "(" + " ".join(map(show_term, t)) + ")"


def spoiled(t, junk: tuple[str, ...]):
    """Every way to put a piece of junk at one position of a term, or to leave the position out: (position, how, text)."""
    def inside(t, path):
        for j in junk:
            yield path, j, j
        if not isinstance(t, str):
            for i, x in enumerate(t):
                before, after = [show_term(y) for y in t[:i]], [show_term(y) for y in t[i + 1:]]
                yield path + (i,), "left out", "(" + " ".join(before + after) + ")"
                for where, how, text in inside(x, path + (i,)):
                    yield where, how, "(" + " ".join(before + [text] + after) + ")"
    whole, seen = show_term(t), set()
    for where, how, text in inside(t, ()):
        if text != whole and (where, how) not in seen:
            seen.add((where, how))
            yield where, how, text


def test_spoiled_evidence_gets_one_refusal(cetta: Path) -> None:
    """Evidence of six kinds, with junk at every position. Each time there has to be one answer. The positions
    at which junk does no harm are listed: they are not used by the check."""
    header = """
!(import! &self cyclic-horn)
!(import! &self cyclic-transfer)
!(import! &self revisable-memory)
(= (nat) (DTA (0) ((z 0)) (((s (0)) 0)) (((p (0)) True))))
(= (nats) ((Clause (Atom p ((Const z))) ()) (Clause (Atom p ((App s ((Var x))))) ((Atom p ((Var x)))))))
(= (one) (Atom p ((App s ((Const z))))))
(= (t1) (Pair Leaf Leaf))
(= (service) (case (revisable-memory:make-service PolicyAlwaysRetain ((BRule (PPair PLeaf PLeaf) PLeaf)) ((t1)) 3 () ())
   (((OkService $s $n) $s))))
(= (certified $g) (case (revisable-memory:certify-on-service (service) k (quote (dia go tt)) (t1) $g ())
   (((ServiceQueryResult $v $s) $v) ($bad $bad))))
(= (cover $branches) (cyclic-transfer:verify-program-cover () (a b) ((SplitClause not-both ((Neg a) (Neg b)))) $branches (Atom a ())))
"""
    base = "(Clause (Atom p ((Const z))) ())"
    step = "(Clause (Atom p ((App s ((Var x))))) ((Atom p ((Var x)))))"
    path = """(ProofGraph MaxEven (Pos (() ()) 0 True) ((Pos (() ()) 0 True) (Pos (()) 1 True))
       (((Pos (() ()) 0 True) (Pos (()) 1 True)) ((Pos (()) 1 True) (Pos (()) 1 True))) () ())"""
    kinds = [
        ("a certificate", "(cyclic-horn:verify-cyclic-cert (nat) (nats) {})", f"""(CyclicCert ((p 0)) 1 ((v0 0) (vs 0))
            ((Oblig v0 p (0) {base} ()) (Oblig vs p (0) {step} ((x 0)))) ((CEdge vs 0 v0 -1) (CEdge vs 0 vs -1)))""",
         "VerifiedSuccess", {(1, 0, 1), (4, 0, 5)}),                  # the rank of the only relation; a substitution without variables
        ("a derivation", "(cyclic-horn:verify-deriv (nats) (one) {})", f"(Deriv {step} ((x (Const z))) ((Deriv {base} () ())))",
         "VerifiedSuccess", {(3, 0, 2)}),                             # a substitution without variables
        ("an automaton", "(cyclic-horn:verify-closed {} (nats))", "(DTA (0) ((z 0)) (((s (0)) 0)) (((p (0)) True)))",
         "VerifiedSuccess", set()),
        ("a proof graph", "(certified {})", path, "VerifiedSuccess", set()),
        ("a packet", "(revisable-memory:verify-evidence-packet {})", f"""(EvidencePacket
            (LTS ((() ()) (())) (go) ((Edge (() ()) go (())))) () (dia go tt) (() ()) {path})""", "VerifiedSuccess",
         {(2,)}),                                                     # the table of answers; this formula has no labels
        ("a branch cover", "(cover {})", """((RefutedBranch ((a True) (b True)) not-both ((Neg a) (Neg b)))
            (ActiveHoldsBranch ((a True) (b False)) (Deriv (Clause (Atom a ()) ()) () ()))
            (ActiveFailsBranch ((a False) (b True)) (DTA (0) ((z 0)) () (((a ()) False) ((b ()) True))))
            (ActiveFailsBranch ((a False) (b False)) (DTA (0) ((z 0)) () (((a ()) False) ((b ()) False)))))""", "Split",
         {(1, 2, 2), (2, 2, 2, 0, 0), (3, 2, 2, 0, 0),                # a substitution without variables; the name of a constant that
          ((2, 2, 2, 0), "left out"), ((3, 2, 2, 0), "left out")}),   # no clause uses, or no such constant at all
    ]
    for title, call, evidence, success, unused in kinds:
        term = read_term(evidence)
        todo = sorted(spoiled(term, ("junk", "0.5", "$v")), key=lambda x: x[1] == "$v")
        calls = [(None, "unchanged", show_term(term))] + todo
        plain = 1 + sum(how != "$v" for _, how, _ in todo)
        cuts = [0] + list(range(1, plain, 60)) + list(range(plain, len(calls), 60)) + [len(calls)]
        lines = []
        for k, end in zip(cuts, cuts[1:]):                              # the control alone, and the variables apart
            part = calls[k:end]
            body = "\n".join(f"!(answer {k + i} {call.format('(quote ' + text + ')')})" for i, (_, _, text) in enumerate(part))
            try:
                lines += run_relay(cetta, header + body + "\n").splitlines()
            except RuntimeError:                                        # suspended, or out of memory: no answers for this part
                pass
        got: dict[int, list[str]] = {}
        for ln in lines:
            m = re.fullmatch(r"\[\(answer (\d+) \(?(\S+).*\)\]", ln.strip())
            if m and ")), (answer" not in ln:
                got.setdefault(int(m.group(1)), []).append(m.group(2))
        silent = [calls[i][:2] for i in range(len(calls)) if len(got.get(i, [])) != 1]
        accepted = {calls[i][:2] for i in range(1, len(calls)) if got.get(i) == [success]}
        wrong = sorted((w, h) for w, h in accepted if h == "$v" or (w not in unused and (w, h) not in unused))
        expect(f"R3_spoiled: control: {title} passes as it is", got.get(0) == [success], str(got.get(0)))
        expect(f"R3_spoiled: junk in {title} is refused each time ({len(todo)} ways)", not silent and not wrong,
               f"no single answer for {len(silent)}, e.g. {silent[:4]}; accepted {wrong[:6]}")


def test_python_O_safety_mutations() -> None:
    """Deliberately introduce (a) a forbidden producer import and (b) a wrong symmetry count
    into isolated temp copies and verify BOTH fail loudly under BOTH `python3` and `python3 -O`!"""
    demo_src = (REPO_ROOT / "research/janota/dynamic-behaviour/demo.sh").read_text()
    # Extract the inline producer check snippet from demo.sh and test on a mutated copy of cyclic_readout
    with tempfile.TemporaryDirectory(prefix="stageA_mut_") as td:
        tmp = Path(td)
        fake_rdir = tmp / "rdir"
        fake_rdir.mkdir()
        for mod in ("cyclic_mu.metta", "cyclic_horn.metta", "cyclic_transfer.metta",
                    "cyclic_consumer.metta", "dynamic_behaviour.metta"):
            shutil.copy2(HERE / mod, fake_rdir / mod)
        # Mutate dynamic_behaviour.metta with a forbidden producer import!
        (fake_rdir / "dynamic_behaviour.metta").write_text(
            "!(import! &self cyclic-producer)\n" + (fake_rdir / "dynamic_behaviour.metta").read_text()
        )
        # Extract python snippet from demo.sh
        py_block = demo_src.split("<< 'EOF'\n", 1)[1].split("\nEOF", 1)[0]
        for flags in (["-I", "-B"], ["-O", "-I", "-B"]):
            r = subprocess.run(
                [sys.executable, *flags, "-c", py_block, str(fake_rdir), str(fake_rdir / "cyclic_mu.metta"), str(fake_rdir / "cyclic_mu.metta")],
                capture_output=True, text=True,
            )
            expect(f"mut_producer_import_caught_{''.join(flags)}",
                   r.returncode != 0 and "forbidden producer import" in (r.stderr + r.stdout),
                   f"rc={r.returncode} out={r.stdout} err={r.stderr}")

        # Mutate a copy of two_visits_symmetry_client.py to have a wrong expected_states count (+1)
        tv_src = (REPO_ROOT / "research/janota/dynamic-behaviour/ind_client/two_visits_symmetry_client.py").read_text()
        tv_mut = tmp / "tv_mut.py"
        tv_mut.write_text(tv_src.replace(
            "expected_states = (phases ** named) * comb(n - named + phases - 1, phases - 1)",
            "expected_states = (phases ** named) * comb(n - named + phases - 1, phases - 1) + 1",
        ))
        for flags in (["-I", "-B"], ["-O", "-I", "-B"]):
            r = subprocess.run(
                [sys.executable, *flags, "-c",
                 f"import sys; sys.path.insert(0, {str(tmp)!r}); import tv_mut; tv_mut.symmetry_quotient_verify(4, 3, 0)"],
                capture_output=True, text=True,
            )
            expect(f"mut_wrong_symmetry_count_caught_{''.join(flags)}",
                   r.returncode != 0 and "quotient state count mismatch" in (r.stderr + r.stdout),
                   f"rc={r.returncode} out={r.stdout} err={r.stderr}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cetta", type=Path, required=True)
    ap.add_argument("--receipt", type=Path, default=None)
    args = ap.parse_args()
    cetta = args.cetta.resolve(strict=True)

    test_repair1_stale_positive_and_cross_features(cetta)
    test_repair2_represented_domain_and_extension(cetta)
    test_repair3_branch_cover_and_repair4_signature_totality(cetta)
    test_repair3_branches_need_models(cetta)
    test_repair3_certificates_have_whole_numbers(cetta)
    test_budgets_are_numbers(cetta)
    test_spoiled_evidence_gets_one_refusal(cetta)
    test_python_O_safety_mutations()

    total = len(LOG)
    passed = total - len(FAILS)
    summary = f"revisable-stageA: {passed}/{total} passed, {len(FAILS)} failed"
    print(summary)
    LOG.append(summary)
    if args.receipt:
        args.receipt.write_text("\n".join(LOG) + "\n")
    sys.exit(0 if not FAILS else 1)


if __name__ == "__main__":
    main()
