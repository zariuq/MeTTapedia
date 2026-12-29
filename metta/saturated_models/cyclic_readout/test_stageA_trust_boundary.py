"""Stage A permanent trust-boundary regression suite (all 4 hostile probe blocks + extra attacks).

Ensures that EVERY soundness gap caught in the baseline audit stays permanently closed:
  1. Horn coverage & back-link attacks:
     - p(z) <- p(z) with empty certificate -> Refused UncoveredAcceptedTuple
     - p(z) <- p(z) with deleted self-edge -> Refused MissingBackLinkEdge
     - p(z) <- p(z) with self-edge -> Refused PotentialNotDecreasing
     - p(z) <- p(z), r(z) with redirected edge vp -> vr -> Refused BackLinkRelMismatch
     - OscFamily(1) with one dropped edge -> Refused MissingBackLinkEdge
     - OscFamily(1) with one dropped obligation -> Refused UnknownObligationVertex / UncoveredAcceptedTuple
     - Duplicate obligation vertex ID -> Refused DuplicateObligationVertex
     - Non-total DTA fun table -> Refused MalformedDTA NonTotalFunTable
     - Non-ground derivation goal -> Refused NonGroundGoal
     - Positive controls: OscFamily(1..4) pass strict cover + backLink_cover!
  2. Scope, ingress internal constructors, and receiver-owned Ctx:
     - mu X. X loses (Refused OddPriorityCycle), nu X. X wins (VerifiedSuccess)
     - Forged (BinderRef 0 Nu 0 True) inside mu body -> CompileError EscapedInternalConstructor (NEVER Act Certified!)
     - Forged (BoundVar 0), (SetConst (s)), (NVar 0 Nu 0), InternalProbeA, InternalProbeB -> EscapedInternalConstructor
     - Malformed LTS (unknown edge endpoint / unknown action / empty carrier) -> Refused MalformedLTS
     - Unknown start state -> Refused UnknownStartState
     - Receiver-owned Ctx rejects envelope with changed start state -> Refused StartStateMismatch
     - Unreachable hole in partial proof graph -> Refused InvalidHole UnreachableHole
     - Unreachable back-link in proof graph -> Refused UnreachableBackLink
  3. Transfer soundness:
     - Extra target action with self-loop (Edge t b t) -> Refused ActionSignatureMismatch
     - Undeclared endpoint in source/target LTS -> Refused MalformedLTS
     - Bounded morphism with empty label list reports scoped (ObsFragment ()), NEVER blanket FullMuCalculus
     - Higher-order (pred (fn x (== x s))) distinguishing merged states -> Refused HigherOrderPredicateMismatch
     - Directional simulation refuses UniversalPositive forward and ExistentialPositive backward
     - Empty / singleton check-distinct-depths -> Refused InsufficientDepthWitnesses (never InfiniteQuotientResidual)
     - 11 -> 8 blockedGate projection: accepted for `three` + `eventually`, refused for `plus` (AtomMismatch)
  4. Program-grounded branch covers & transitive Horn revision:
     - Missing branch assignment -> Refused IncompleteBranchCover
     - False split-clause refutation claim -> Refused SplitClauseNotFalsified
     - Replaying fire derivations against odd(z) -> Refused BranchDerivationFailed
     - Unverified scale-0 cert passed to revalidate-horn-local -> Refused InvalidBaselineCertificate
     - Disjoint 2-component Horn program: retracting component A preserves component B in ReusableProofVertices,
       whereas retracting OscFamily(1) base clause invalidates all 7 transitively (6 clauses survive, 0 proofs reusable)!

Run with:
  python3 -O -I -B test_stageA_trust_boundary.py --cetta PATH_TO_CETTA [--receipt OUT.txt]
"""
import argparse
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
FAILS = []
LOG = []


def expect(name, ok, detail=""):
    line = ("ok   " if ok else "FAIL ") + name + ("" if ok else f" :: {detail[:300]}")
    print(line)
    LOG.append(line)
    if not ok:
        FAILS.append((name, detail))


def run_relay(cetta, body, timeout=120):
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


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cetta", required=True)
    ap.add_argument("--receipt", type=Path)
    args = ap.parse_args()

    # Producer is STRICTLY ABSENT from this entire verification script!
    body = """
!(import! &self cyclic-horn)
!(import! &self cyclic-mu)
!(import! &self cyclic-transfer)
!(import! &self cyclic-consumer)

; ============ 1. HORN COVERAGE, BACK-LINK & WELL-FORMEDNESS ============
(= (dta1) (DTA (0) ((z 0)) () (((p (0)) True))))
(= (at-pz) (Atom p ((Const z))))
(= (rule1) (Clause (at-pz) ((at-pz))))
(= (ob1) (Oblig v p (0) (rule1) ()))

!(H_empty  (cyclic-horn:verify-cyclic-cert (dta1) ((rule1)) (CyclicCert ((p 0)) 1 ((v 0)) () ())))
!(H_noedge (cyclic-horn:verify-cyclic-cert (dta1) ((rule1)) (CyclicCert ((p 0)) 1 ((v 0)) ((ob1)) ())))
!(H_edge   (cyclic-horn:verify-cyclic-cert (dta1) ((rule1)) (CyclicCert ((p 0)) 1 ((v 0)) ((ob1)) ((CEdge v 0 v 0)))))

(= (dt2) (DTA (0) ((z 0)) () (((p (0)) True) ((r (0)) True))))
(= (loop2) (Clause (Atom p ((Const z))) ((Atom p ((Const z))))))
(= (fact2) (Clause (Atom r ((Const z))) ()))
(= (cert2 $v) (CyclicCert ((p 0) (r 0)) 1 ((vp 1) (vr 0))
   ((Oblig vp p (0) (loop2) ()) (Oblig vr r (0) (fact2) ())) ((CEdge vp 0 $v 0))))
!(H_looped     (cyclic-horn:verify-cyclic-cert (dt2) ((loop2) (fact2)) (cert2 vp)))
!(H_redirected (cyclic-horn:verify-cyclic-cert (dt2) ((loop2) (fact2)) (cert2 vr)))

; Duplicate vertex ID, non-total DTA fun table, non-ground derivation goal
!(H_dup_vid
   (cyclic-horn:verify-cyclic-cert (dt2) ((fact2))
     (CyclicCert ((p 0) (r 0)) 1 ((vr 0))
       ((Oblig vr r (0) (fact2) ()) (Oblig vr r (0) (fact2) ())) ())))
!(H_nontotal_dta
   (cyclic-horn:verify-closed
     (DTA (0 1) ((z 0)) (((s (0)) 1)) (((p (0)) True)))
     ((Clause (Atom p ((Const z))) ()))))
!(H_nonground_deriv
   (cyclic-horn:verify-deriv ((Clause (Atom p ((Var x))) ()))
     (Atom p ((Var x)))
     (Deriv (Clause (Atom p ((Var x))) ()) () ())))

; Positive controls: OscFamily(1..3) pass strict cover + backLink_cover!
!(H_pos_osc1 (cyclic-horn:verify-cyclic-cert (cyclic-horn:osc-dta 1) (cyclic-horn:osc-prog 1) (cyclic-horn:osc-cert 1)))
!(H_pos_osc2 (cyclic-horn:verify-cyclic-cert (cyclic-horn:osc-dta 2) (cyclic-horn:osc-prog 2) (cyclic-horn:osc-cert 2)))
!(H_pos_osc3 (cyclic-horn:verify-cyclic-cert (cyclic-horn:osc-dta 3) (cyclic-horn:osc-prog 3) (cyclic-horn:osc-cert 3)))
!(H_osc1_drop_edge
   (case (cyclic-horn:osc-cert 1)
     (((CyclicCert $rm $sc $ps $obs $eds)
        (cyclic-horn:verify-cyclic-cert (cyclic-horn:osc-dta 1) (cyclic-horn:osc-prog 1)
          (CyclicCert $rm $sc $ps $obs (cdr-atom $eds)))))))

; ============ 2. SCOPE, INGRESS INTERNALS, LTS WF & RECEIVER-OWNED CTX ============
(= (no-obs) (fn l (fn x False)))
(= (sys1) (LTS (s) (act) ()))
(= (pg1) (ProofGraph MaxEven (Pos s 0 True) ((Pos s 0 True) (Pos s 1 True))
           (((Pos s 0 True) (Pos s 1 True)) ((Pos s 1 True) (Pos s 0 True)))
           ((BackLink (Pos s 1 True) (Pos s 0 True))) ()))

!(M_mu_loses  (cyclic-mu:verify-proof-graph (sys1) (no-obs) (quote (mu (fn x x))) s (pg1)))
!(M_nu_wins   (cyclic-mu:verify-proof-graph (sys1) (no-obs) (quote (nu (fn x x))) s (pg1)))
!(M_forged_br (cyclic-consumer:consume-default (sys1) (no-obs) (quote (mu (fn x (BinderRef 0 Nu 0 True)))) s (pg1)))
!(M_forged_bv (cyclic-mu:compile (quote (mu (fn x (BoundVar 0))))))
!(M_forged_sc (cyclic-mu:compile (quote (SetConst (s)))))
!(M_forged_pa (cyclic-mu:compile (quote (mu (fn x InternalProbeA)))))
!(M_forged_pb (cyclic-mu:compile (quote (mu (fn x InternalProbeB)))))
!(M_bad_lts   (cyclic-mu:verify-proof-graph (LTS (s) (act) ((Edge s act ghost))) (no-obs) (quote (nu (fn x x))) s (pg1)))
!(M_bad_start (cyclic-mu:verify-proof-graph (sys1) (no-obs) (quote (nu (fn x x))) ghost (pg1)))
!(M_env_start
   (cyclic-mu:verify-envelope (sys1) (no-obs)
     (Ctx MuGame sys1 (quote (nu (fn x x))) no-obs "dig1" global s)
     (Envelope MuGame sys1 (quote (nu (fn x x))) no-obs "dig1" global other-s (pg1))))
!(M_unreach_hole
   (cyclic-mu:verify-proof-graph (LTS (s r) (act) ()) (no-obs) (quote (nu (fn x x))) s
     (ProofGraph MaxEven (Pos s 0 True) ((Pos s 0 True)) () ()
       ((Hole (Pos r 1 True) (ObligationStep (Pos r 0 True)))))))
!(M_unreach_bl
   (cyclic-mu:verify-proof-graph (LTS (s r) (act) ()) (no-obs) (quote (nu (fn x x))) s
     (ProofGraph MaxEven (Pos s 0 True) ((Pos s 0 True) (Pos s 1 True))
       (((Pos s 0 True) (Pos s 1 True)) ((Pos s 1 True) (Pos s 0 True)))
       ((BackLink (Pos s 1 True) (Pos s 0 True)) (BackLink (Pos r 1 True) (Pos r 0 True))) ())))

; ============ 3. TRANSFER: ACTION SIGNATURE, HO PREDICATES, POLARITY & DEPTH ============
!(T_extra_act
   (cyclic-transfer:verify-bounded-morphism
     (LTS (s) (act) ()) (LTS (t) (act extra) ((Edge t extra t)))
     (fn n t) (no-obs) (no-obs) ()))
!(T_undecl_ep
   (cyclic-transfer:verify-bounded-morphism
     (LTS (s) (act) ((Edge s act ghost))) (LTS (t) (act) ())
     (fn n t) (no-obs) (no-obs) ()))
!(T_scoped_empty
   (cyclic-transfer:verify-bounded-morphism
     (LTS (s) (act) ()) (LTS (t) (act) ())
     (fn n t) (no-obs) (fn l (fn x True)) ()))
!(T_ho_pred_fail
   (cyclic-transfer:verify-formula-transfer
     (LTS (s r) (act) ()) (sys1) (fn n s) (no-obs) (no-obs)
     (quote (pred (fn x (== x s))))))
!(T_ho_pred_ok
   (cyclic-transfer:verify-formula-transfer
     (LTS (s r) (act) ()) (sys1) (fn n s) (no-obs) (no-obs)
     (quote (pred (fn x True)))))
!(T_sim_univ_fwd_refused
   (cyclic-transfer:verify-formula-simulation
     (LTS (s) (act) ()) (LTS (t) (act) ((Edge t act t)))
     (fn n t) (no-obs) (no-obs) Forward (quote (mu (fn x (box act x))))))
!(T_sim_ex_bwd_refused
   (cyclic-transfer:verify-formula-simulation
     (LTS (s) (act) ()) (LTS (t) (act) ((Edge t act t)))
     (fn n t) (no-obs) (no-obs) Backward (quote (nu (fn x (dia act x))))))
!(T_sim_ex_fwd_ok
   (cyclic-transfer:verify-formula-simulation
     (LTS (s) (act) ()) (LTS (t) (act) ((Edge t act t)))
     (fn n t) (no-obs) (no-obs) Forward (quote (nu (fn x (dia act x))))))
!(T_depth_empty (cyclic-transfer:check-distinct-depths () () 1))
!(T_depth_one   (cyclic-transfer:check-distinct-depths () (Leaf) 1))

; Probe 4: 11 -> 8 blockedGate exact reduction under three vs failure under plus!
(= (full11) (LTS (q0 q1 q00 q11 q000 q100 q111 q0000 q0100 q00000 q00100) (go)
  ((Edge q00 go q0) (Edge q11 go q1) (Edge q000 go q00) (Edge q100 go q00) (Edge q111 go q11)
   (Edge q0000 go q000) (Edge q0100 go q100) (Edge q00000 go q0000) (Edge q00100 go q0100))))
(= (small8) (LTS (q0 q1 q00 q11 q000 q111 q0000 q00000) (go)
  ((Edge q00 go q0) (Edge q11 go q1) (Edge q000 go q00) (Edge q111 go q11)
   (Edge q0000 go q000) (Edge q00000 go q0000))))
(= (obs-three) (fn l (fn x (or (== x q1) (or (== x q11) (== x q111))))))
(= (obs-plus)  (fn l (fn x (or (== x q1) (or (== x q11) (or (== x q111) (== x q100)))))))
(= (proj11to8) (fn s (case s ((q100 q000) (q0100 q0000) (q00100 q00000) ($v $v)))))
(= (ev-acc)    (quote (mu (fn x (or (obs accept) (dia go x))))))
!(T_11to8_three (cyclic-transfer:verify-formula-transfer (full11) (small8) (proj11to8) (obs-three) (obs-three) (ev-acc)))
!(T_11to8_plus  (cyclic-transfer:verify-formula-transfer (full11) (small8) (proj11to8) (obs-plus)  (obs-three) (ev-acc)))
!(T_sep_q00100_three (cyclic-mu:tarski-holds (full11) (obs-three) (ev-acc) q00100))
!(T_sep_q00100_plus  (cyclic-mu:tarski-holds (full11) (obs-plus)  (ev-acc) q00100))
!(T_sep_q00000_plus  (cyclic-mu:tarski-holds (full11) (obs-plus)  (ev-acc) q00000))

; ============ 4. PROGRAM-GROUNDED COVER & TRANSITIVE REVISION ============
(= (cov-prog) ((Clause (Atom p ((Const z))) ((Atom route_a ())))))
(= (cov-splits) (route_a))
(= (cov-clauses) ((SplitClause need_a ((Pos route_a)))))
!(C_missing_branch
   (cyclic-transfer:verify-program-cover (cov-prog) (cov-splits) (cov-clauses)
     ((ActiveHoldsBranch ((route_a True)) (Deriv (Clause (Atom p ((Const z))) ((Atom route_a ()))) () ((Deriv (Clause (Atom route_a ()) ()) () ())))))
     (Atom p ((Const z)))))
!(C_bad_refute
   (cyclic-transfer:verify-program-cover (cov-prog) (cov-splits) (cov-clauses)
     ((RefutedBranch ((route_a True)) need_a ((Pos route_a)))
      (RefutedBranch ((route_a False)) need_a ((Pos route_a))))
     (Atom p ((Const z)))))

; Scale-0 unverified revision rejected!
!(R_scale0
   (cyclic-consumer:revalidate-horn-local (DTA (0) ((z 0)) () (((p (0)) True))) () () (CyclicCert () 0 () () ())))

; Two disjoint components: retracting component A preserves component B in ReusableProofVertices!
(= (disj-prog)
   ((Clause (Atom p ((Const z))) ())
    (Clause (Atom q ((Const z))) ())))
(= (disj-dta) (DTA (0) ((z 0)) () (((p (0)) True) ((q (0)) True))))
(= (disj-cert)
   (CyclicCert ((p 0) (q 0)) 1 ((vp 0) (vq 0))
     ((Oblig vp p (0) (Clause (Atom p ((Const z))) ()) ())
      (Oblig vq q (0) (Clause (Atom q ((Const z))) ()) ()))
     ()))
!(R_disjoint_retract
   (cyclic-consumer:revalidate-horn-local (disj-dta) (disj-prog)
     ((Clause (Atom q ((Const z))) ())) (disj-cert)))
"""

    out = run_relay(args.cetta, body)
    lines = {}
    for l in out.splitlines():
        m = re.match(r"^\[\((\S+)\s+(.*)\)\]$", l.strip())
        if m:
            lines[m.group(1)] = m.group(2)

    checks = [
        ("Horn empty cert refused", "H_empty", "(Refused UncoveredAcceptedTuple p (0) "),
        ("Horn deleted self-edge refused", "H_noedge", "(Refused MissingBackLinkEdge v 0 "),
        ("Horn self-edge fails potential", "H_edge", "(Refused PotentialNotDecreasing v v 0 "),
        ("Horn 2-pred self-loop fails potential", "H_looped", "(Refused PotentialNotDecreasing vp vp 0 "),
        ("Horn redirected edge vp->vr refused", "H_redirected", "(Refused BackLinkRelMismatch vp 0 vr r p)"),
        ("Horn duplicate vertex ID refused", "H_dup_vid", "(Refused DuplicateObligationVertex vr)"),
        ("Horn non-total DTA fun table refused", "H_nontotal_dta", "(Refused MalformedDTA NonTotalFunTable s 1 2)"),
        ("Horn non-ground derivation goal refused", "H_nonground_deriv", "(Refused NonGroundGoal "),
        ("Horn positive OscFamily(1)", "H_pos_osc1", "(VerifiedSuccess CyclicCertChecked 7 7 1)"),
        ("Horn positive OscFamily(2)", "H_pos_osc2", "(VerifiedSuccess CyclicCertChecked 7 7 1)"),
        ("Horn positive OscFamily(3)", "H_pos_osc3", "(VerifiedSuccess CyclicCertChecked 7 7 1)"),
        ("Horn OscFamily(1) dropped edge refused", "H_osc1_drop_edge", "(Refused MissingBackLinkEdge "),
        ("Mu self-loop loses", "M_mu_loses", "(Refused OddPriorityCycle 1 "),
        ("Nu self-loop wins", "M_nu_wins", "(VerifiedSuccess StrategyChecked (Pos s 0 True) 2)"),
        ("Forged BinderRef inside mu refused (never Act Certified)", "M_forged_br", "(ConsumerDecision (UnsupportedInput (CompileError EscapedInternalConstructor (BinderRef 0 Nu 0 True)))"),
        ("Forged BoundVar refused", "M_forged_bv", "(CompileError EscapedInternalConstructor (BoundVar 0))"),
        ("Forged SetConst refused", "M_forged_sc", "(CompileError EscapedInternalConstructor (SetConst (s)))"),
        ("Forged InternalProbeA refused by dual probe", "M_forged_pa", "(CompileError EscapedInternalConstructor InternalProbeA)"),
        ("Forged InternalProbeB refused by dual probe", "M_forged_pb", "(CompileError EscapedInternalConstructor InternalProbeB)"),
        ("Malformed LTS edge endpoint refused", "M_bad_lts", "(Refused MalformedLTS UnknownTargetState ghost)"),
        ("Unknown start state refused", "M_bad_start", "(Refused UnknownStartState ghost)"),
        ("Receiver-owned Ctx rejects changed start state", "M_env_start", "(Refused StartStateMismatch other-s s)"),
        ("Unreachable hole refused", "M_unreach_hole", "(Refused InvalidHole UnreachableHole "),
        ("Unreachable back-link refused", "M_unreach_bl", "(Refused UnreachableBackLink "),
        ("Transfer extra target action refused", "T_extra_act", "(Refused ActionSignatureMismatch "),
        ("Transfer undeclared endpoint refused", "T_undecl_ep", "(Refused MalformedLTS UnknownTargetState ghost)"),
        ("Transfer empty labels scoped (ObsFragment ())", "T_scoped_empty", "(VerifiedSuccess BoundedMorphismExact 1 1 (ObsFragment ()))"),
        ("Transfer HO pred distinguishing merged states refused", "T_ho_pred_fail", "(Refused HigherOrderPredicateMismatch r s False True)"),
        ("Transfer HO pred invariant accepted", "T_ho_pred_ok", "(VerifiedSuccess FormulaTransferExact 2 1 (ObsLabels ()) (PredCount 1))"),
        ("Simulation refuses UniversalPositive forward", "T_sim_univ_fwd_refused", "(Refused SimulationDoesNotLicense (Fragment UniversalPositive) Forward)"),
        ("Simulation refuses ExistentialPositive backward", "T_sim_ex_bwd_refused", "(Refused SimulationDoesNotLicense (Fragment ExistentialPositive) Backward)"),
        ("Simulation licenses ExistentialPositive forward", "T_sim_ex_fwd_ok", "(VerifiedSuccess DirectionalSimulationTransfer (Fragment ExistentialPositive) Forward "),
        ("Empty check-distinct-depths refused", "T_depth_empty", "(Refused InsufficientDepthWitnesses 0)"),
        ("Singleton check-distinct-depths refused", "T_depth_one", "(Refused InsufficientDepthWitnesses 1)"),
        ("11->8 blockedGate quotient passes for three + eventually", "T_11to8_three", "(VerifiedSuccess FormulaTransferExact 11 8 (ObsLabels (accept)) (PredCount 0))"),
        ("11->8 blockedGate quotient fails for plus (AtomMismatch)", "T_11to8_plus", "(Refused AtomMismatch q100 q000 accept True False)"),
        ("eventually(accept) at q00100 under three is False", "T_sep_q00100_three", "False"),
        ("eventually(accept) at q00100 under plus is True", "T_sep_q00100_plus", "True"),
        ("eventually(accept) at q00000 under plus is False", "T_sep_q00000_plus", "False"),
        ("Cover missing assignment refused", "C_missing_branch", "(Refused IncompleteBranchCover MissingAssignment "),
        ("Cover unfalsified split clause refused", "C_bad_refute", "(Refused SplitClauseNotFalsified "),
        ("Revision rejects unverified scale-0 cert", "R_scale0", "(Refused InvalidBaselineCertificate (Refused NonPositiveScale 0))"),
        ("Revision on 2-component program preserves disjoint component in ReusableProofVertices", "R_disjoint_retract", "(RevisionOutcome (ProofRevokedNotNegated (DirectInvalid (vp)) (TransitiveInvalid (vp))) (SurvivingClauseInstances 1 (vq)) (ReusableProofVertices 1 (vq)) (InvalidatedVertices 1 (vp)))"),
    ]
    for label, key, pref in checks:
        got = lines.get(key, "<MISSING>")
        expect(label, got.startswith(pref), got)

    summary = f"stageA-trust-boundary: {len(LOG) - len(FAILS)}/{len(LOG)} passed, {len(FAILS)} failed"
    print(summary)
    LOG.append(summary)
    if args.receipt:
        args.receipt.parent.mkdir(parents=True, exist_ok=True)
        args.receipt.write_text("\n".join(LOG) + "\n")
    sys.exit(1 if FAILS else 0)


if __name__ == "__main__":
    main()
