#!/usr/bin/env python3
"""Comprehensive test suite for the opt-in `revisable-memory` Relay service.

Exercises (with `cyclic-producer` strictly absent; zero `assert` statements):
  1. Hygiene: private imports only, zero `cyclic-producer` import, `&self` untouched,
     `import-as!` nominal alias identity.
  2. Full 6-way epistemic taxonomy (`Certified`, `False`, `Independent`, `MissingSupport`,
     `Incomplete`, `OutsideScope`, `Inconsistent`) + strict provisional-never-certifies guard.
  3. Incremental add / remove / restore / replace rule lifecycle cross-checked against fresh
     cold evaluation after EVERY edit prefix, plus consumer choosing `Keep`, `Reread`,
     `Resume`, `Rederive`, and `Decline` under first-class policy values (`AlwaysRetain`,
     `ColdRecompute`, `OnlineRentBuy`, `ErasureRequired`).
  4. Actual policy-mandated erasure (`PolicyErasureRequired` / `erase-private-source`):
     physically clears private source (no closure capture!), refuses restoration and edits
     even if rereading would be cheaper!
  5. Cascading deletions: mutually supporting cyclic Horn component (`OscFamily(1)`) losing
     its only base clause invalidates ALL 7 cycle vertices transitively while preserving a
     disjoint 2-component base!
  6. B1 packed base-3 side-tag coder (`13` bits for `8` depth-2 starts: `3^8 - 1 = 6560 < 2^13`,
     round-trip unpack + O(1) single-position update vs full repack).
  7. B2 `(b, r)` withdrawal-frontier engine across all splits `(n, 0)`, `(b, n-b)`, `(0, n)`,
     honest refusal when `b + r < n`, and `n = 3` majority provisional approximation.
  8. Cross-process / post-restart independent verification: Process 1 exports a pure
     `EvidencePacket` S-expression to disk (no closures, no private source); Process 2 starts
     fresh and verifies the packet independently (plus rejects a tampered packet!).
  9. An identifier is not an answer: other start, other formula, other captured value, support
     that was rebound, left unfinished or lost further down, support in a circle.
 10. Acts: a verdict given as a term starts nothing; only the receiver's own service, asked
     about its own question, lets an act run. All 64 combinations of substituted system,
     formula, graph, observers, rules and access.
 11. What is left after erasure is printed and read here, outside of Relay; sources that show
     the same to the declared labels leave equal residuals.
 12. Exact recovery and packed codes refuse wrong lengths, letters, bounds, editions, and
     replies that were not asked or not paid for.
 13. Random histories of certifications, rule edits and edited observers, compared step by
     step with a cache model and a solver written in Python, and with a cold service.
 14. Words of different lengths: codes for random weights against the least cost over all trees
     and all divisions among tags; other people's trees, right, dear or with one mistake; archives
     that are whole, cut off, too long, altered or arbitrary, against a reader in Python that goes
     bit by bit; every bit is counted in the log of the meter; values that look like syntax.
 15. Numbers within bounds: a memory of the least size that follows a number through edits, against the
     number itself; sums of bounds and thresholds against all numbers in question; tags of neighbours as bounds,
     which decide alone if they can, and else the archive is read and every bit counted.
Checks named `control ...` have to pass on every version of the modules, the others are about
defects that were repaired.

Run with BOTH:
  python3 -I -B test_revisable_memory_service.py --cetta PATH_TO_CETTA [--receipt OUT.txt]
  python3 -O -I -B test_revisable_memory_service.py --cetta PATH_TO_CETTA [--receipt OUT.txt]
"""
from __future__ import annotations

import argparse
import heapq
from itertools import product
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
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


def test_hygiene_and_epistemic_taxonomy(cetta: Path) -> None:
    src = (HERE / "revisable_memory.metta").read_text()
    code_only = "\n".join(ln.split(";")[0] for ln in src.splitlines())
    expect("rm_hygiene_no_producer_import", "cyclic-producer" not in code_only, "found cyclic-producer")
    bad_defs = [
        m.group(1)
        for m in re.finditer(r"^\(=\s*\(([^\s\)]+)", src, re.M)
        if not m.group(1).startswith("revisable-memory:")
    ]
    expect("rm_hygiene_prefix_all_defs", len(bad_defs) == 0, f"bad defs: {bad_defs}")

    body = """
!(import-as! &self revisable-memory rm)
!(AliasOk (rm:pack-trits (2 2 2 2 2 2 2 2)))
!(EpCert (rm:classify-verdict (VerifiedSuccess StrategyChecked root 2)))
!(EpFalse (rm:classify-verdict (EvalAnswer False q0)))
!(EpIndep (rm:classify-verdict (Split IndependentOfTheory q (ActiveHolds 1) (ActiveFails 1) (Refuted 0))))
!(EpMissing (rm:classify-verdict (Refused ProofAbsentOrInvalidated k1)))
!(EpIncomp (rm:classify-verdict (PartialGraph (h1) root 2)))
!(EpOut (rm:classify-verdict (Refused OutsideRepresentedDomain x SeedBoundedRuleDomain)))
!(EpIncon (rm:classify-verdict (InconsistentAssumptions AllBranchesRefuted q 2)))
!(EpProv (rm:classify-verdict (ProvisionalEstimate (True True True) 1)))
!(SafetyProvRefused (rm:certify-safety-action (ProvisionalEstimate (True True True) 1)))
!(SafetyCertOk (rm:certify-safety-action (VerifiedSuccess StrategyChecked root 2)))
"""
    out = run_relay(cetta, body)
    expect("rm_alias_and_max_8trit_6560", "[(AliasOk 6560)]" in out, out)
    expect("rm_6way_epistemic_taxonomy_distinct",
           "[(EpCert (EpistemicCertified StrategyChecked root 2))]" in out
           and "[(EpFalse (EpistemicFalse q0))]" in out
           and "[(EpIndep (EpistemicIndependent IndependentOfTheory q))]" in out
           and "[(EpMissing (EpistemicMissingSupport ProofInvalidated k1))]" in out
           and "[(EpIncomp (EpistemicIncomplete (h1) root 2))]" in out
           and "[(EpOut (EpistemicOutsideScope OutsideRepresentedDomain x SeedBoundedRuleDomain))]" in out
           and "[(EpIncon (EpistemicInconsistent AllBranchesRefuted q 2))]" in out, out)
    expect("rm_provisional_never_certifies_safety_action",
           "[(SafetyProvRefused (Decline RefusedProvisionalCannotCertify (True True True) 1))]" in out, out)
    # A tag that anybody can write used to be answered with (ActCertified StrategyChecked root 2).
    expect("rm_tag_alone_certifies_no_safety_action",
           "[(SafetyCertOk (Decline ClaimIsNotEvidence StrategyChecked root 2))]" in out, out)


def test_incremental_lifecycle_policies_and_erasure(cetta: Path) -> None:
    body = """
!(import! &self revisable-memory)
!(import! &self dynamic-behaviour)
!(import! &self cyclic-horn)

(= (t1) (Pair Leaf Leaf))
(= (t2) (Pair (Pair Leaf Leaf) Leaf))
(= (r1) (BRule (PPair PLeaf PLeaf) PLeaf))
(= (r2) (BRule (PPair (PPair PLeaf PLeaf) PLeaf) PLeaf))
(= (r3) (BRule (PPair (PPair PLeaf PLeaf) PLeaf) (PPair PLeaf PLeaf)))
(= (phi) (quote (dia go tt)))
(= (pg2)
   (ProofGraph MaxEven (Pos (() ()) 0 True)
     ((Pos (() ()) 0 True) (Pos (()) 1 True))
     (((Pos (() ()) 0 True) (Pos (()) 1 True)) ((Pos (()) 1 True) (Pos (()) 1 True))) () ()))
(= (pg-part)
   (ProofGraph MaxEven (Pos (() ()) 0 True)
     ((Pos (() ()) 0 True)) () () ((Hole (Pos (()) 1 True) Unchecked))))

; 1. Full incremental prefix lifecycle with cold cross-check at EVERY prefix!
!(case (revisable-memory:make-service (PolicyOnlineRentBuy 2) ((r1) (r2)) ((t1) Leaf (t2)) 3 () ())
   (((OkService $s0 $n0)
      (let* (
        ; Certify k1 on t1, k2 on t2, and partial kp on t1
        ((ServiceQueryResult $v1 $s1) (revisable-memory:certify-on-service $s0 k1 (phi) (t1) (pg2) ()))
        ((ServiceQueryResult $v2 $s2) (revisable-memory:certify-on-service $s1 k2 (phi) (t2) (pg2) ()))
        ((ServiceQueryResult $vp $s3) (revisable-memory:certify-on-service $s2 kp (phi) (t1) (pg-part) ()))
        ; Consumer actions on live service: Keep (k1), Resume (kp), Reread (unseen t-alien)
        ($act-keep (revisable-memory:choose-consumer-action $s3 k1 (phi) (t1)))
        ($act-resume (revisable-memory:choose-consumer-action $s3 kp (phi) (t1)))
        ($act-reread-unseen (revisable-memory:choose-consumer-action $s3 k-new (phi) (Pair Leaf (Pair Leaf Leaf))))
        ; Prefix 1: remove r2 -> k2 invalidated, k1 reused, cold diff agrees False on t2 and True on t1!
        ((ServiceUpdated $krem $szrem $reurem $invrem $s4) (revisable-memory:remove-rule $s3 (r2)))
        ($diff-p1-t2 (dynamic-behaviour:differential-check (revisable-memory:service-handle $s4) (phi) (t2)))
        ($diff-p1-t1 (dynamic-behaviour:differential-check (revisable-memory:service-handle $s4) (phi) (t1)))
        ; Online rent-or-buy (B = 2): after 1 withdrawal ($w = 1 < 2), chooses Reread (OnlineRentStep 1 2)!
        ($act-rent (revisable-memory:choose-consumer-action $s4 k2 (phi) (t2)))
        ; Prefix 2: restore r2 -> diff agrees True on t2!
        ((ServiceUpdated $kres $szres $reures $invres $s5) (revisable-memory:restore-rule $s4 (r2)))
        ($diff-p2-t2 (dynamic-behaviour:differential-check (revisable-memory:service-handle $s5) (phi) (t2)))
        ; Prefix 3: replace r2 with r3 (t2 -> t1 -> Leaf, depth 2 -> 3 states!) -> $w = 2 >= B=2 -> Rederive (OnlineBuyStep 2 2)!
        ((ServiceUpdated $krep $szrep $reurep $invrep $s6) (revisable-memory:replace-rule $s5 (r2) (r3)))
        ($diff-p3-t2 (dynamic-behaviour:differential-check (revisable-memory:service-handle $s6) (phi) (t2)))
        ($act-buy (revisable-memory:choose-consumer-action $s6 k2 (phi) (t2)))
        ; Revoke source -> Decline on cache miss; Restore source -> works again!
        ($s-rev (revisable-memory:revoke-source $s4))
        ($act-decl (revisable-memory:choose-consumer-action $s-rev k2 (phi) (t2)))
        ((OkService $s-back $nback) (revisable-memory:restore-source $s-rev ((t1) Leaf (t2)) 3 () ()))
        ; Policy-mandated ERASURE: physically wipes private source; restore & edit MUST REFUSE!
        ($s-erased (revisable-memory:erase-private-source $s3))
        ($erase-restore (revisable-memory:restore-source $s-erased ((t1) Leaf (t2)) 3 () ()))
        ($erase-edit (revisable-memory:remove-rule $s-erased (r2)))
        ($erase-act-k1 (revisable-memory:choose-consumer-action $s-erased k1 (phi) (t1)))
        ($erase-act-miss (revisable-memory:choose-consumer-action $s-erased k-missing (phi) (t1)))
      )
        (Lifecycle
          (Acts $act-keep $act-resume $act-reread-unseen $act-rent $act-buy $act-decl)
          (P1 $reurem $invrem $diff-p1-t2 $diff-p1-t1)
          (P2 $diff-p2-t2)
          (P3 $szrep $diff-p3-t2)
          (RestoreBack $nback)
          (Erasure $erase-restore $erase-edit $erase-act-k1 $erase-act-miss))))))

; 2. Cascading deletion on mutually supporting Horn cycle (OscFamily 1 loses its only base clause -> 0 reusable!)
!(HornCascadeOsc1
   (revisable-memory:horn-cascade-retract
     (cyclic-horn:osc-dta 1)
     (cyclic-horn:osc-prog 1)
     (Clause (Atom p0 ((Const z))) ())
     (cyclic-horn:osc-cert 1)))
"""
    out = run_relay(cetta, body)
    expect("rm_consumer_choices_keep_resume_reread_rent_buy_decline",
           "(Choose Keep k1 (VerifiedSuccess StrategyChecked" in out
           and "(Choose Resume kp (PartialGraph " in out
           and "(Choose Reread (Pair Leaf (Pair Leaf Leaf)) OutsideRepresentedDomain)" in out
           and "(Choose Reread k2 (OnlineRentStep 1 2))" in out
           and "(Choose Rederive k2 (OnlineBuyStep 2 2))" in out
           and "(Choose Decline (EpistemicMissingSupport ProofInvalidated k2))" in out, out)
    expect("rm_incremental_prefixes_match_cold_evaluation",
           "(P1 (Reused (k1 kp)) (Invalidated (k2)) (DiffMatch False (())) (DiffMatch True (() ())))" in out
           and "(P2 (DiffMatch True (() ())))" in out
           and "(P3 (2 -> 3) (DiffMatch True (() () ())))" in out
           and "(RestoreBack 2)" in out, out)
    expect("rm_erasure_policy_physically_prevents_restore_and_edit",
           "(Erasure (Refused CannotRestoreErasedPrivateSource) (Refused CannotEditWithoutSourceAccess SourceErasedByPolicy)" in out
           and "(Choose Keep k1 (VerifiedSuccess StrategyChecked" in out
           and "(Choose Decline (EpistemicMissingSupport ProofInvalidated k-missing))" in out, out)
    expect("rm_horn_mutually_supporting_cycle_cascade_0_reusable",
           "(HornCascadeOsc1 (RevisionOutcome (ProofRevokedNotNegated " in out
           and "(SurvivingClauseInstances 6 " in out
           and "(ReusableProofVertices 0 ())" in out
           and "(InvalidatedVertices 7 " in out, out)


def test_b1_b2_executable_coders_and_cross_process_packet(cetta: Path) -> None:
    body = """
!(import! &self revisable-memory)
; B1: 8-start packed base-3 round-trip and O(1) update vs full repack
(= (v8) (0 2 1 2 0 1 2 1))
(= (c8) (revisable-memory:pack-trits (v8)))
(= (u8) (revisable-memory:unpack-trits 8 (c8)))
(= (c8-upd) (revisable-memory:update-packed-trit (c8) 3 2 0))
(= (u8-upd) (revisable-memory:unpack-trits 8 (c8-upd)))
!(B1RoundTrip (c8) (== (u8) (v8)) (u8-upd))

; B2: withdrawal frontier (n = 4) across (4,0), (2,2), (0,4) and refusal at (1,2)
(= (x4) (True False True True))
!(B2_4_0 (revisable-memory:withdrawal-recover-exact 4 4 0 (revisable-memory:take-bits 4 (x4)) ()))
!(B2_2_2 (revisable-memory:withdrawal-recover-exact 4 2 2 (revisable-memory:take-bits 2 (x4)) (x4)))
!(B2_0_4 (revisable-memory:withdrawal-recover-exact 4 0 4 () (x4)))
!(B2_1_2_fail (revisable-memory:withdrawal-recover-exact 4 1 2 (revisable-memory:take-bits 1 (x4)) (x4)))
!(B2_approx3 (revisable-memory:withdrawal-approx-n3-maj True False True))
"""
    out = run_relay(cetta, body)
    expect("rm_b1_8trit_packed_roundtrip_and_single_pos_update",
           "[(B1RoundTrip 3957 True (0 2 1 0 0 1 2 1))]" in out, out)
    expect("rm_b2_exact_splits_and_underbudget_refusal",
           "[(B2_4_0 (ExactRecovered (True False True True) (BitsUsed 4 0)))]" in out
           and "[(B2_2_2 (ExactRecovered (True False True True) (BitsUsed 2 2)))]" in out
           and "[(B2_0_4 (ExactRecovered (True False True True) (BitsUsed 0 4)))]" in out
           and "[(B2_1_2_fail (Refused InsufficientBitsForExactRecovery 4 1 2))]" in out
           and "[(B2_approx3 (ProvisionalEstimate (True True True) 1))]" in out, out)

    # Cross-process / post-restart pure EvidencePacket exchange (Process 1 -> file -> fresh Process 2!)
    out1 = run_relay(cetta, """
!(import! &self revisable-memory)
!(revisable-memory:export-evidence-packet
   (LTS (q0 q1) (go) ((Edge q0 go q1)))
   ((ok ((q0 False) (q1 True))))
   (quote (dia go (obs ok)))
   q0
   (ProofGraph MaxEven (Pos q0 0 True)
     ((Pos q0 0 True) (Pos q1 1 True))
     (((Pos q0 0 True) (Pos q1 1 True)) ((Pos q1 1 True) (Pos q1 1 True))) () ()))
""")
    # Extract the serialized `(EvidencePacket ...)` emitted by Process 1
    m = re.search(r"\(EvidencePacket .*\)(?=\])", out1)
    if not m:
        expect("rm_cross_process_packet_export", False, out1)
        return
    packet_sexpr = m.group(0)
    expect("rm_cross_process_packet_export_pure_no_source",
           "ModelHandle" not in packet_sexpr and "BRule" not in packet_sexpr, packet_sexpr)

    # Process 2 (fresh restart, zero originating search or producer!) verifies valid & tampered packets!
    tampered_sexpr = packet_sexpr.replace("(q1 True)", "(q1 False)", 1)
    out2 = run_relay(cetta, f"""
!(import! &self revisable-memory)
!(GoodPacket (revisable-memory:verify-evidence-packet {packet_sexpr}))
!(TamperedPacket (revisable-memory:verify-evidence-packet {tampered_sexpr}))
""")
    expect("rm_cross_process_restart_verify_and_tamper_reject",
           "[(GoodPacket (VerifiedSuccess StrategyChecked (Pos q0 0 True) 2))]" in out2
           and "[(TamperedPacket (Refused " in out2, out2)


# ---------------------------------------------------------------------------
# Tables of checks: each answer of Relay is compared as a whole
# ---------------------------------------------------------------------------

def answers(cetta: Path, body: str, timeout: int = 60, memory_mb: int = 4000) -> tuple[dict[str, str], str]:
    """Run a program whose queries have the form !(TAG ...); give the answer of each tag. A
    program that fails gives what it printed before, and the reason: this never raises."""
    import resource

    with tempfile.NamedTemporaryFile("w", suffix=".metta", dir=HERE, delete=False) as tf:
        tf.write(body)
        tmp = Path(tf.name)
    try:
        p = subprocess.run(
            [str(cetta), "--quiet", "--lang", "relay", str(tmp)], cwd=HERE, capture_output=True,
            text=True, timeout=timeout,
            preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_AS, (memory_mb << 20, memory_mb << 20)))
        out, note = p.stdout, "" if p.returncode == 0 else f"rc={p.returncode} {p.stderr[-300:]}"
    except subprocess.TimeoutExpired:
        out, note = "", f"no answer within {timeout} s"
    finally:
        tmp.unlink(missing_ok=True)
    found = {}
    for line in out.splitlines():
        m = re.fullmatch(r"\[\((\S+) (.*)\)\]", line.strip())
        if m:
            found[m.group(1)] = m.group(2)
    return found, note


def check_table(cetta: Path, group: str, body: str, table: list[tuple[str, str, str]], **limits) -> None:
    got, note = answers(cetta, body, **limits)
    for tag, title, want in table:
        value = got.get(tag, "no answer")
        expect(f"{group}: {title}", value == want, f"wanted {want} got {value} {note}")


COMMON = """
!(import! &self revisable-memory)
!(import! &self dynamic-behaviour)
!(import! &self cyclic-consumer)
(= (t1) (Pair Leaf Leaf))
(= (t2) (Pair (Pair Leaf Leaf) Leaf))
(= (r1) (BRule (PPair PLeaf PLeaf) PLeaf))
(= (r2) (BRule (PPair (PPair PLeaf PLeaf) PLeaf) PLeaf))
(= (phi) (quote (dia go tt)))
(= (path)
   (ProofGraph MaxEven (Pos (() ()) 0 True)
     ((Pos (() ()) 0 True) (Pos (()) 1 True))
     (((Pos (() ()) 0 True) (Pos (()) 1 True)) ((Pos (()) 1 True) (Pos (()) 1 True))) () ()))
(= (part)
   (ProofGraph MaxEven (Pos (() ()) 0 True)
     ((Pos (() ()) 0 True)) () () ((Hole (Pos (()) 1 True) Unchecked))))
(= (lost) (ProofGraph MaxEven (Pos (()) 0 True) ((Pos (()) 0 True)) () () ()))
(= (here $q) (ProofGraph MaxEven (Pos $q 0 True) ((Pos $q 0 True)) (((Pos $q 0 True) (Pos $q 0 True))) () ()))
(= (is $k) (fn s (== s $k)))
(= (isq $k) (cons-atom pred (cons-atom (is $k) ())))
; the kind of answer and nothing else, so that the same line can be read on every version
(= (kind $choice) (case $choice (((Choose $kind $a $b) $kind) ((Choose $kind $a $b $c) $kind) ($other $other))))
(= (ask $s $k $f $t) (kind (revisable-memory:choose-consumer-action $s $k $f $t)))
(= (put $s $k $f $t $g $needs)
   (case (revisable-memory:certify-on-service $s $k $f $t $g $needs)
     (((ServiceQueryResult $v $s1) $s1))))
(= (service $rules $seeds)
   (case (revisable-memory:make-service PolicyAlwaysRetain $rules $seeds 3 () ())
     (((OkService $s $n) $s))))
"""


def test_identifier_is_no_answer(cetta: Path) -> None:
    check_table(cetta, "question", COMMON + """
!(bind! &s (put (put (service ((r1) (r2)) ((t1) Leaf (t2))) k1 (phi) (t1) (path) ()) kp (phi) (t1) (part) ()))
!(same (ask &s k1 (phi) (t1)))
!(copy (ask &s k1 (quote (dia go tt)) (Pair Leaf Leaf)))
!(start (ask &s k1 (phi) Leaf))
!(formula (ask &s k1 (quote ff) (t1)))
!(resume (ask &s kp (phi) (t1)))
!(resume-start (ask &s kp (phi) Leaf))
!(resume-formula (ask &s kp (quote ff) (t1)))
!(bind! &q (put (service ((r1)) ((t1) Leaf)) kq (isq (t1)) (t1) (here (() ())) ()))
!(value (ask &q kq (isq (t1)) (t1)))
!(other-value (ask &q kq (isq (t2)) (t1)))
""", [
        ("same", "control: the question that was answered is kept", "Keep"),
        ("copy", "control: a separate copy of the same question is kept", "Keep"),
        ("start", "another start state under the same identifier is not kept", "Rederive"),
        ("formula", "another formula under the same identifier is not kept", "Rederive"),
        ("resume", "control: a suspended graph for the question is resumed", "Resume"),
        ("resume-start", "a suspended graph is not resumed for another start", "Rederive"),
        ("resume-formula", "a suspended graph is not resumed for another formula", "Rederive"),
        ("value", "control: a predicate with its captured value is kept", "Keep"),
        ("other-value", "the same text with another captured value is not kept", "Rederive"),
    ])
    check_table(cetta, "support", COMMON + """
!(bind! &s (put (put (put (service ((r1) (r2)) ((t1) Leaf (t2)))
   k1 (phi) (t1) (path) ()) k2 (phi) (t2) (path) (k1)) k3 (phi) (t2) (path) (k2)))
!(whole (ask &s k3 (phi) (t2)))
!(again (ask (put &s k1 (phi) (t1) (path) ()) k3 (phi) (t2)))
!(bind! &rebound (put &s k1 (quote tt) Leaf (here (())) ()))
!(rebound (ask &rebound k2 (phi) (t2)))
!(rebound-below (ask &rebound k3 (phi) (t2)))
!(unfinished (ask (put &s k1 (phi) (t1) (part) ()) k2 (phi) (t2)))
!(gone-below (ask (put &s k1 (phi) (t1) (lost) ()) k3 (phi) (t2)))
!(bind! &circle (put (put (put (service ((r1) (r2)) ((t1) Leaf (t2)))
   ca (phi) (t1) (path) (cb)) cb (phi) (t2) (path) (ca)) ca (phi) (t1) (path) (cb)))
!(circle (ask &circle ca (phi) (t1)))
!(circle-too (ask &circle cb (phi) (t2)))
!(self (ask (put (service ((r1)) ((t1) Leaf)) k (phi) (t1) (path) (k)) k (phi) (t1)))
""", [
        ("whole", "control: an answer whose support is whole is kept", "Keep"),
        ("again", "control: support that was proved again still counts", "Keep"),
        ("rebound", "support that now answers another question does not count", "Rederive"),
        ("rebound-below", "nor does it count one step further down", "Rederive"),
        ("unfinished", "support that is unfinished does not count", "Rederive"),
        ("gone-below", "support that was lost further down does not count", "Rederive"),
        ("circle", "two answers that support only each other are not kept", "Rederive"),
        ("circle-too", "neither of the two", "Rederive"),
        ("self", "an answer does not support itself", "Rederive"),
    ])


def test_acts_need_the_receiver(cetta: Path) -> None:
    check_table(cetta, "act", COMMON + """
(= (shout $q) (Shouted $q))
(= (run $s $k $f $t) (revisable-memory:act-on-question $s $k $f $t (fn q (shout q))))
!(bind! &s (put (service ((r1) (r2)) ((t1) Leaf (t2))) k1 (phi) (t1) (path) ()))
!(checked (run &s k1 (phi) (t1)))
!(other-start (run &s k1 (phi) Leaf))
!(other-formula (run &s k1 (quote ff) (t1)))
!(unknown (run &s k9 (phi) (t1)))
!(after-edit (case (revisable-memory:remove-rule &s (r1))
   (((ServiceUpdated $k $n $r $i $s1) (run $s1 k1 (phi) (t1))))))
!(revoked (run (revisable-memory:revoke-source &s) k1 (phi) (t1)))
!(revoked-still-says (ask (revisable-memory:revoke-source &s) k1 (phi) (t1)))
!(forged (revisable-memory:certify-safety-action (VerifiedSuccess Forged bogus 0)))
!(copied (revisable-memory:certify-safety-action (VerifiedSuccess StrategyChecked (Pos (() ()) 0 True) 2)))
!(four (revisable-memory:certify-safety-action (VerifiedSuccess ProgressMeasureChecked root 2 1)))
!(open (revisable-memory:certify-safety-action $anything))
!(estimate (revisable-memory:certify-safety-action (ProvisionalEstimate (True) 1)))
""", [
        ("checked", "an act runs for the question that was checked",
         "(Acted (Question (dia go tt) (Pair Leaf Leaf)) (Shouted (Question (dia go tt) (Pair Leaf Leaf))))"),
        ("other-start", "it does not run for another start",
         "(Decline NotCertified (EpistemicMissingSupport OtherQuestion k1))"),
        ("other-formula", "nor for another formula",
         "(Decline NotCertified (EpistemicMissingSupport OtherQuestion k1))"),
        ("unknown", "nor without an entry", "(Decline NotCertified (EpistemicMissingSupport NoEntry k9))"),
        ("after-edit", "nor after the rule was withdrawn",
         "(Decline NotCertified (EpistemicMissingSupport NoEntry k1))"),
        ("revoked", "a proved premise is no permission: it does not run while access is withdrawn",
         "(Decline SourceCannotBeRead SourceRevoked (VerifiedSuccess StrategyChecked (Pos (() ()) 0 True) 2))"),
        ("revoked-still-says", "control: what was proved is still reported then", "Keep"),
        ("forged", "a tag written by anybody starts nothing", "(Decline ClaimIsNotEvidence Forged bogus 0)"),
        ("copied", "nor does the copy of a real verdict",
         "(Decline ClaimIsNotEvidence StrategyChecked (Pos (() ()) 0 True) 2)"),
        ("four", "nor a verdict of the longer form", "(Decline ClaimIsNotEvidence ProgressMeasureChecked root 2 1)"),
        ("open", "nor a variable", "(Decline NotCertified (EpistemicRefused VerdictIsAVariable))"),
        ("estimate", "control: nor a provisional estimate",
         "(Decline RefusedProvisionalCannotCertify (True) 1)"),
    ])

    # A packet from elsewhere, and what may be wrong with it or with us, in all combinations.
    parts = ("system", "formula", "graph", "observers", "rules", "access")
    good = """(ProofGraph MaxEven (Pos ((False) (True)) 0 True)
      ((Pos ((False) (True)) 0 True) (Pos ((True)) 1 True))
      (((Pos ((False) (True)) 0 True) (Pos ((True)) 1 True)) ((Pos ((True)) 1 True) (Pos ((True)) 1 True))) () ())"""
    lines = []
    for wrong in product((False, True), repeat=len(parts)):
        w = dict(zip(parts, wrong))
        edges = "(Edge ((False) (True)) go ((True)))" + (" (Edge ((True)) go ((True)))" if w["system"] else "")
        formula = "(quote (dia go tt))" if w["formula"] else "(quote (dia go (obs end)))"
        graph = good.replace("((True)) 1 True)", "((False) (True)) 1 True)") if w["graph"] else good
        packet = (f"(EvidencePacket (LTS (((False) (True)) ((True))) (go) ({edges})) "
                  f"((end ((((False) (True)) False) (((True)) True)))) {formula} ((False) (True)) {graph})")
        env = "((end (fn t False)))" if w["observers"] else "((end (fn t (== t Leaf))))"
        rules = "()" if w["rules"] else "((r1))"
        access = "(revisable-memory:revoke-source $s)" if w["access"] else "$s"
        tag = "".join("x" if b else "." for b in wrong)
        lines.append(f"""
!({tag} (case (revisable-memory:make-service PolicyAlwaysRetain {rules} ((t1) Leaf) 3 {env} (end))
   (((OkService $s0 $n)
      (case (revisable-memory:adopt-packet $s0 k (quote (dia go (obs end))) (t1) {packet} ())
        (((ServiceQueryResult $v $s)
           (car-atom (revisable-memory:act-on-question {access} k (quote (dia go (obs end))) (t1) (fn q Done))))
         ($bad Decline)))))))""")
    got, note = answers(cetta, COMMON + "".join(lines))
    acted = sorted(tag for tag, value in got.items() if value == "Acted")
    declined = sum(value == "Decline" for value in got.values())
    expect("packet: of 64 combinations only the right one acts, with or without a wrong account of its own system",
           acted == ["......", "x....."] and declined == 62, f"acted={acted} declined={declined} {note}")

    lts = "(LTS (q0 q1) (go) ((Edge q0 go q1)))"
    ends = "(ProofGraph MaxEven (Pos q0 0 True) ((Pos q0 0 True) (Pos q1 1 True)) (((Pos q0 0 True) (Pos q1 1 True)) ((Pos q1 1 True) (Pos q1 1 True))) () ())"
    never = "(ProofGraph MaxEven (Pos q0 0 True) ((Pos q0 0 True) (Pos q0 1 False)) (((Pos q0 0 True) (Pos q0 1 False)) ((Pos q0 1 False) (Pos q0 1 False))) () ())"
    check_table(cetta, "packet", COMMON + f"""
(= (look $p) (revisable-memory:verify-evidence-packet $p))
!(coherent (look (EvidencePacket {lts} ((ok ((q0 False) (q1 True)))) (quote (dia go (obs ok))) q0 {ends})))
!(coherent-act (revisable-memory:certify-safety-action
   (look (EvidencePacket {lts} ((ok ((q0 False) (q1 True)))) (quote (dia go (obs ok))) q0 {ends}))))
!(absence (look (EvidencePacket {lts} ((bad ((q0 False) (q1 False)))) (quote (neg (obs bad))) q0 {never})))
!(no-table (look (EvidencePacket {lts} () (quote (neg (obs bad))) q0 {never})))
!(gap (look (EvidencePacket {lts} ((bad ((q1 False)))) (quote (neg (obs bad))) q0 {never})))
!(no-boolean (look (EvidencePacket {lts} ((bad ((q0 maybe) (q1 False)))) (quote (neg (obs bad))) q0 {never})))
!(misspelt (look (EvidencePacket {lts} () (quote (box og ff)) q0
   (ProofGraph MaxEven (Pos q0 0 True) ((Pos q0 0 True)) () () ()))))
!(plain (car-atom (revisable-memory:export-evidence-packet {lts} () (phi) q0 {ends})))
!(captured (let $secret ((r1) (r2))
   (car-atom (revisable-memory:export-evidence-packet {lts} () (isq $secret) q0 (here q0)))))
""", [
        ("coherent", "control: a coherent packet is found coherent", "(VerifiedSuccess StrategyChecked (Pos q0 0 True) 2)"),
        ("coherent-act", "being coherent by itself starts nothing",
         "(Decline ClaimIsNotEvidence StrategyChecked (Pos q0 0 True) 2)"),
        ("absence", "control: absence is shown by a full table", "(VerifiedSuccess StrategyChecked (Pos q0 0 True) 2)"),
        ("no-table", "absence is not shown by a missing table", "(Refused IncompleteObservationTable bad q0)"),
        ("gap", "nor by a table with a gap", "(Refused IncompleteObservationTable bad q0)"),
        ("no-boolean", "nor by an answer that is no Boolean", "(Refused IncompleteObservationTable bad q0)"),
        ("misspelt", "a misspelt action is not an action without successors", "(Refused UnknownAction og)"),
        ("plain", "control: a packet without captured values is exported", "EvidencePacket"),
        ("captured", "a predicate that captured the rules is not exported", "Refused"),
    ])
    check_table(cetta, "packet", COMMON + f"""
!(open (revisable-memory:verify-evidence-packet
   (EvidencePacket {lts} () (quote (dia go tt)) q0 (ProofGraph MaxEven (Pos q0 0 True) $any $any () ()))))
""", [("open", "a graph with variables is refused, and nothing waits for them", "(Refused PacketNotClosed)")])


def residual(cetta: Path, name: str, rules: str, seeds: str, history: str = "$s") -> str:
    got, note = answers(cetta, COMMON + f"""
(= (via-left) (BRule (PPair (PPair PLeaf PLeaf) PLeaf) (PPair PLeaf PLeaf)))
(= (via-right) (BRule (PPair (PPair PLeaf PLeaf) PLeaf) (PPair PLeaf (PPair PLeaf PLeaf))))
(= (right-end) (BRule (PPair PLeaf (PPair PLeaf PLeaf)) PLeaf))
(= (hidden $c) (BRule (PPair PLeaf (PPair PLeaf (PPair PLeaf PLeaf))) (PConst $c)))
(= (not-rules $r) (fn t (if (== t $r) False True)))
(= (junk $r)
   (ProofGraph MaxEven (Pos (() ()) 0 True)
     ((Pos (() ()) 0 True) (Pos (()) 1 True))
     (((Pos (() ()) 0 True) (Pos (()) 1 True)) ((Pos (()) 1 True) (Pos (()) 1 True)) (rest $r)) () ()))
(= (start $rules) (case (revisable-memory:make-service {'PolicyErasureRequired' if history == '$s' else 'PolicyAlwaysRetain'}
      $rules {seeds} 4 ((seen (not-rules $rules))) ()) (((OkService $s $n) $s))))
!({name} (let* (($rules {rules}) ($s (start $rules))) {history}))
""")
    return got.get(name, f"no answer {note}")


def test_what_erasure_leaves(cetta: Path) -> None:
    traces = re.compile(r"BRule|PPair|PLeaf|PVar|PConst|Closure|Lam|Secret|idx")
    erase = "(revisable-memory:erase-private-source $s1)"
    history = ("(let* (($s1 (put (put (put $s k1 (phi) (t1) (junk $rules) ())"
               " k2 (cons-atom pred (cons-atom (not-rules $rules) ())) (t1) (here (() ())) ())"
               " (named $rules) (phi) (t1) (path) ()))) " + erase + ")")
    kept = residual(cetta, "kept", "((r1) (hidden SecretA))", "((t1))", "(let $s1 $s $s1)")
    expect("erasure: control: a service that keeps its source shows it", bool(traces.search(kept)) and "no answer" not in kept, kept)
    first = residual(cetta, "a", "((r1) (hidden SecretA))", "((t1))")
    expect("erasure: nothing of the rules, and no function, is reachable in the residual",
           "RevService" in first and not traces.search(first), first)
    expect("erasure: a rule that no declared run uses leaves no trace",
           first == residual(cetta, "a", "((r1) (hidden SecretB))", "((t1))") and "RevService" in first, first)
    way = residual(cetta, "a", "((r1) (via-left))", "((t2))")
    expect("erasure: which way a run took leaves no trace if it looked the same",
           way == residual(cetta, "a", "((right-end) (via-right))", "((t2))") and "RevService" in way, way)
    expect("erasure: control: a difference that a declared run shows is still there",
           first != residual(cetta, "a", "()", "((t1))"), first)
    used = residual(cetta, "a", "((r1) (hidden SecretA))", "((t1))", history)
    expect("erasure: what clients left behind (observer, predicate, spare moves, name) is gone after an explicit erasure",
           "RevService" in used and "CachedProof k1" in used and not traces.search(used), used)
    expect("erasure: that residual, too, is the same for sources that look the same",
           used == residual(cetta, "a", "((r1) (hidden SecretB))", "((t1))", history), used)
    loaded = residual(cetta, "a", "((r1) (hidden SecretA))", "((t1) (Pair Leaf (not-rules $rules)))")
    expect("erasure: a declared start goes if there is a function in it that has captured something, the others stay",
           "SourceErased ((Pair Leaf Leaf))" in loaded and not traces.search(loaded), loaded)
    revoked = residual(cetta, "a", "((r1) (hidden SecretA))", "((t1))",
                       "(let* (($s0 (put $s k1 (phi) (t1) (path) ())) ($s1 (revisable-memory:revoke-source $s0))) " + erase + ")")
    expect("erasure: nothing is left of a source whose access was withdrawn before",
           "RevService" in revoked and "CachedProof k1" in revoked and not traces.search(revoked), revoked)
    check_table(cetta, "erasure", COMMON + """
(= (kept) (revisable-memory:erase-private-source (put (service ((r1) (r2)) ((t1) Leaf (t2))) k1 (phi) (t1) (path) ())))
!(answer (ask (kept) k1 (phi) (t1)))
!(answer-of (case (revisable-memory:choose-consumer-action (kept) k1 (phi) (t1)) (((Choose Keep $k $v $basis) $basis) ($other $other))))
!(evaluate (dynamic-behaviour:eval-on-handle (revisable-memory:service-handle (kept)) (phi) (t2)))
!(predicate (dynamic-behaviour:eval-on-handle (revisable-memory:service-handle (kept)) (isq (t1)) (t1)))
(= (good $t) (== $t Leaf))
!(bind! &g (case (revisable-memory:make-service PolicyAlwaysRetain ((r1)) (Leaf) 3 ((ok (fn t (good t)))) (ok)) (((OkService $s $n) $s))))
!(remove-atom &self (= (good $t) (== $t Leaf)))
!(add-atom &self (= (good $t) False))
!(last-look (dynamic-behaviour:eval-on-handle (revisable-memory:service-handle (revisable-memory:erase-private-source &g)) (quote (obs ok)) Leaf))
!(remove-atom &self (= (good $t) False))
!(blind (dynamic-behaviour:eval-on-handle (revisable-memory:service-handle (revisable-memory:erase-private-source &g)) (quote (obs ok)) Leaf))
!(observe-anew (dynamic-behaviour:change-observer (revisable-memory:service-handle (kept)) ((ok (fn t False))) (ok)))
(= (access $policy) (case (revisable-memory:make-service $policy ((r1)) ((t1)) 3 () ())
   (((OkService $s $n) (revisable-memory:service-access $s)) ((Refused $why $what) $why))))
!(by-name (access PolicyErasureRequired))
!(by-name-in-parentheses (access (PolicyErasureRequired)))
!(retain (access (PolicyAlwaysRetain)))
!(misspelt (access PolicyErazureRequired))
!(not-implemented (access (PolicyPartialSplit 2)))
!(rent-variable (access (PolicyOnlineRentBuy $any)))
(= (labelled $l) (case (revisable-memory:make-service PolicyErasureRequired ((r1)) ((t1)) 3
     (cons-atom (cons-atom $l (cons-atom (fn t True) ())) ()) (cons-atom $l ()))
   (((OkService $s $n) (revisable-memory:service-handle $s)) ($bad $bad))))
!(label (dynamic-behaviour:quotient-size (labelled seen)))
!(label-function (labelled (is ((r1)))))
""", [
        ("answer", "control: a finished answer about a declared start is still given", "Keep"),
        ("answer-of", "it is marked as resting on the summary", "RetainedSummary"),
        ("evaluate", "control: other questions about declared starts can still be evaluated", "(EvalAnswer True (() ()))"),
        ("predicate", "a predicate on states that are gone is refused, not taken for false",
         "(Refused PredicateNeedsConcreteStates SourceErased)"),
        ("last-look", "the summary is not older than the erasure", "(EvalAnswer False ((False)))"),
        ("blind", "if the observers cannot answer any more, no summary is kept",
         "(Refused OutsideRepresentedDomain Leaf SeedBoundedRuleDomain)"),
        ("observe-anew", "nothing can be observed anew", "(Refused ObserversErasedWithSource)"),
        ("by-name", "control: the erasure policy erases", "SourceErasedByPolicy"),
        ("by-name-in-parentheses", "also if its name is written in parentheses", "SourceErasedByPolicy"),
        ("retain", "control: the other policies keep the source", "SourceAvailable"),
        ("misspelt", "a misspelt erasure policy does not become a service that keeps everything", "UnknownPolicy"),
        ("not-implemented", "a policy without any behaviour is refused", "UnknownPolicy"),
        ("rent-variable", "so is a policy with an open bound", "UnknownPolicy"),
        ("label", "control: with a word as label the summary has the two classes of the run", "2"),
        ("label-function", "nothing is kept if a function that has captured something serves as a label",
         "(ModelHandle RuleSys (SourceErased ()) () () (LTS () (go) ()) () () ())"),
    ])


def test_random_erasures(cetta: Path) -> None:
    """Pairs of rule systems that show the same to the declared labels on the declared seeds,
    and differ elsewhere. The same client works with both, and then both are erased."""
    same = clean = answered = asked = 0
    odd: list[str] = []
    for seed in range(10):
        rng = random.Random(4100 + seed)
        while True:
            labels = {l: [t for t in TREES if rng.random() < 0.5] for l in "pq"}
            seeds = rng.sample(TREES, 3)
            def draw():
                return World([(a, rng.choice([b for b in TREES if leaves(b) < leaves(a)]))
                              for a in TREES[1:] if rng.random() < 0.75], labels)
            def word(world, t):
                return [tuple(x in world.labels[l] for l in "pq") for x in world.run(t)]
            first = draw()
            twin = next((w for w in (draw() for _ in range(400))
                         if w.rules != first.rules and all(word(w, t) == word(first, t) for t in seeds)
                         and any(w.run(t) != first.run(t) for t in seeds)), None)
            if twin:
                break
        words = {t: [f"({' '.join(map(str, bits))})" for bits in word(first, t)] for t in seeds}
        names = {t: [f"({' '.join(words[t][i:])})" for i in range(len(words[t]))] for t in seeds}
        handed, k = [], 0
        while k < 4:
            q = (random_formula(rng, 3), rng.choice(seeds))
            holds = lambda l, x: x in first.labels[l]
            truth, graph = solve(nodes_of(q[0]), first.run(q[1]), holds, names[q[1]])
            if truth:
                needs = f"(k{rng.randrange(k)})" if k and rng.random() < 0.5 else "()"
                handed.append((f"k{k}", q, graph, needs))
                k += 1
        more = [(random_formula(rng, 3), rng.choice(seeds)) for _ in range(4)]
        shown = lambda l: " ".join(f"(if (== t {tree(x)}) True" for x in labels[l]) + " False" + ")" * len(labels[l])
        results = []
        for world in (first, twin):
            rules = " ".join(f"(BRule {pattern(a)} {pattern(b)})" for a, b in world.rules)
            steps = "".join(f"\n  ($s{i + 1} (put $s{i} {k} (quote {formula_text(q[0])}) {tree(q[1])} {graph} {needs}))"
                            for i, (k, q, graph, needs) in enumerate(handed))
            questions = "\n".join(
                f"!(q{i} (dynamic-behaviour:eval-on-handle (revisable-memory:service-handle &e) (quote {formula_text(q[0])}) {tree(q[1])}))"
                for i, q in enumerate(more)) + "\n" + "\n".join(
                f"!({k} (ask &e {k} (quote {formula_text(q[0])}) {tree(q[1])}))" for k, q, _, _ in handed)
            got, note = answers(cetta, COMMON + f"""
!(bind! &e (case (revisable-memory:make-service PolicyAlwaysRetain ({rules}) ({' '.join(map(tree, seeds))}) 6
     ((p (fn t {shown('p')})) (q (fn t {shown('q')}))) (p q))
   (((OkService $s0 $n) (let* ({steps}) (revisable-memory:erase-private-source $s4))))))
!(residual &e)
{questions}
""")
            results.append(got)
            residual = got.get("residual", f"no answer {note}")
            rest = residual
            for t in sorted(seeds, key=leaves, reverse=True):
                rest = rest.replace(tree(t), "#")
            # the binders of mu and nu in a kept formula print as functions; they capture nothing
            rest = re.sub(r"\((mu|nu) \(Lam ", r"(\1 (", rest)
            left = re.search(r"BRule|PPair|PLeaf|Lam|Closure|Pair|Leaf", rest)
            if "RevService" in residual and not left:
                clean += 1
            else:
                odd.append(f"pair {seed}: {rest[max(0, left.start() - 60):left.end() + 60] if left else rest[:200]}")
            for i, q in enumerate(more):
                asked += 1
                truth = solve(nodes_of(q[0]), world.run(q[1]), lambda l, x: x in world.labels[l], names[q[1]])[0]
                answered += got.get(f"q{i}", "").startswith(f"(EvalAnswer {truth} ")
            for k, *_ in handed:
                asked += 1
                answered += got.get(k) == "Keep"
        same += results[0] == results[1] and "residual" in results[0]
    expect("erasure: ten random pairs of sources that look the same leave the same residual", same == 10, f"{same} of 10")
    expect("erasure: in none of the twenty is a rule, a function or a state of a run that was not declared",
           clean == 20, f"{clean} of 20; {odd[:1]}")
    expect("erasure: and the residuals answer every question about the declared starts as the solver does",
           answered == asked == 160, f"{answered} of {asked}")


def test_exact_recovery_and_codes(cetta: Path) -> None:
    run = "revisable-memory:withdrawal-recover-exact"
    whole = "(ExactRecovered (True False True True) (BitsUsed {} {}))"
    check_table(cetta, "recovery", f"""
!(import! &self revisable-memory)
(= (x) (True False True True))
(= (y) (False True True True))
!(c40 ({run} 4 4 0 (x) ()))
!(c22 ({run} 4 2 2 (True False) (x)))
!(c04 ({run} 4 0 4 () (x)))
!(c23 ({run} 4 2 3 (True False) (x)))
!(c12 ({run} 4 1 2 (True) (x)))
!(empty ({run} 4 2 2 () ()))
!(long-prefix ({run} 4 2 2 (False False True True) (True True True True)))
!(short-prefix ({run} 4 2 2 (True) (x)))
!(short-archive ({run} 4 2 2 (True False) (True False True)))
!(long-archive ({run} 4 2 2 (True False) (True False True True False)))
!(letter-kept ({run} 4 2 2 (True maybe) (x)))
!(letter-read ({run} 4 2 2 (True False) (True False True 7)))
!(open-reply ({run} 4 2 2 (True False) (True False $u True)))
!(other ({run} 4 2 2 (True False) (y)))
!(minus-n ({run} -1 0 0 () ()))
!(minus-b ({run} 4 -2 6 () (x)))
!(minus-r ({run} 4 5 -1 (x) (x)))
!(half ({run} 4 1.5 2.5 (True False) (x)))
!(float ({run} 4 2.0 2 (True False) (x)))
""", [
        ("c40", "control: all kept, nothing asked", whole.format(4, 0)),
        ("c22", "control: half kept, half asked", whole.format(2, 2)),
        ("c04", "control: nothing kept, all asked", whole.format(0, 4)),
        ("c23", "control: only what is needed is asked", whole.format(2, 2)),
        ("c12", "control: too few bits", "(Refused InsufficientBitsForExactRecovery 4 1 2)"),
        ("empty", "two empty inputs give no vector of length four", "(Refused WrongLength Retained (Expected 2) (Found 0))"),
        ("long-prefix", "four kept entries are not two", "(Refused WrongLength Retained (Expected 2) (Found 4))"),
        ("short-prefix", "one kept entry is not two", "(Refused WrongLength Retained (Expected 2) (Found 1))"),
        ("short-archive", "an archive with an entry missing", "(Refused WrongLength Archive (Expected 4))"),
        ("long-archive", "an archive with an entry too many", "(Refused WrongLength Archive (Expected 4))"),
        ("letter-kept", "a kept entry that is no bit", "(Refused NotABit Retained 1)"),
        ("letter-read", "a reply that is no bit", "(Refused NotABit Archive 3)"),
        ("open-reply", "a reply that is a variable", "(Refused NotABit Archive 2)"),
        ("other", "a kept part of another vector", "(Refused RetainedPartDiffersFromArchive)"),
        ("minus-n", "a negative length", "(Refused MalformedRecovery (Sizes -1 0 0))"),
        ("minus-b", "a negative number of kept bits", "(Refused MalformedRecovery (Sizes 4 -2 6))"),
        ("minus-r", "a negative number of replies", "(Refused MalformedRecovery (Sizes 4 5 -1))"),
        ("half", "half a bit", "(Refused MalformedRecovery (Sizes 4 1.5 2.5))"),
        ("float", "a float for a number of bits", "(Refused MalformedRecovery (Sizes 4 2.0 2))"),
    ])
    check_table(cetta, "archive", """
!(import! &self revisable-memory)
(= (now) (Archive log 7 (True False True True)))
(= (edited) (Archive log 8 (True False False True)))
(= (kept) (revisable-memory:retain-from (now) 2))
(= (get $r) (revisable-memory:run-reader (now) 2 $r ()))
!(kept (kept))
!(same (revisable-memory:recover-exact (kept) (now) 2))
!(edited (revisable-memory:recover-exact (kept) (edited) 2))
!(renamed (revisable-memory:recover-exact (kept) (Archive book 7 (True False True True)) 2))
!(altered (revisable-memory:recover-exact (Retained log 7 4 (False False)) (now) 2))
!(all-kept (revisable-memory:recover-exact (Retained log 7 4 (True False True True)) NoArchive 0))
!(all-kept-altered (revisable-memory:recover-exact (Retained log 7 4 (True True True True)) (now) 0))
!(poor (revisable-memory:recover-exact (kept) (now) 1))
!(adaptive (get (Ask 3 (fn a (if a (Ask 0 (fn b (Give (a b)))) (Give none))))))
!(greedy (get (Ask 0 (fn a (Ask 1 (fn b (Ask 2 (fn c (Give (a b c))))))))))
!(twice (get (Ask 1 (fn a (Ask 1 (fn b (Give (a b))))))))
!(outside (get (Ask 4 (fn a (Give a)))))
!(below (get (Ask -1 (fn a (Give a)))))
!(nonsense (get (Steal everything)))
(= (all-four) (Ask 0 (fn a (Ask 1 (fn b (Ask 2 (fn c (Ask 3 (fn d (Give (a b c d)))))))))))
!(four (revisable-memory:run-reader (now) 4 (all-four) ()))
!(word (revisable-memory:run-reader (now) forever (all-four) ()))
!(fraction (revisable-memory:run-reader (now) 3.5 (all-four) ()))
!(in-brackets (revisable-memory:run-reader (now) (4) (all-four) ()))
""", [
        ("kept", "what is kept carries name, edition and length", "(Retained log 7 4 (True False))"),
        ("same", "it is completed from the same edition", "(ExactRecovered (True False True True) (BitsUsed 2 2))"),
        ("edited", "not from a later edition", "(Refused OtherArchive (Retained log 7) (Archive log 8))"),
        ("renamed", "not from another archive", "(Refused OtherArchive (Retained log 7) (Archive book 7))"),
        ("altered", "not if the kept bits were altered, though name and edition are right",
         "(Refused RetainedPartDiffersFromArchive)"),
        ("all-kept", "if all was kept no archive is needed", "(ExactRecovered (True False True True) (BitsUsed 4 0))"),
        ("all-kept-altered", "but if there is one it is heard", "(Refused RetainedPartDiffersFromArchive)"),
        ("poor", "not with too few replies", "(Refused InsufficientBitsForExactRecovery 4 2 1)"),
        ("adaptive", "a reader may ask according to the replies, and what it asked is written down",
         "(ReadDone (True True) (Asked (3 0)))"),
        ("greedy", "the budget stops a reader that asks for more", "(Refused ReadBudgetSpent (Asked (0 1)))"),
        ("twice", "asking again is paid again", "(ReadDone (False False) (Asked (1 1)))"),
        ("outside", "there is no entry behind the last", "(Refused NoSuchEntry 4)"),
        ("below", "nor before the first", "(Refused NoSuchEntry -1)"),
        ("nonsense", "a reader can only ask or finish", "(Refused MalformedReader (Steal everything))"),
        ("four", "four replies are enough for four entries", "(ReadDone (True False True True) (Asked (0 1 2 3)))"),
        ("word", "a word is not a budget without end", "(Refused BudgetIsNoNatural forever)"),
        ("fraction", "three and a half replies are not four", "(Refused BudgetIsNoNatural 3.5)"),
        ("in-brackets", "a list is no budget", "(Refused BudgetIsNoNatural (4))"),
    ])
    long = [(i * i + i // 7) % 3 for i in range(60)]
    code = sum(t * 3 ** i for i, t in enumerate(long))
    row = " ".join(map(str, long))
    check_table(cetta, "code", f"""
!(import! &self revisable-memory)
!(pack (revisable-memory:pack-trits (0 2 1 2 0 1 2 1)))
!(unpack (revisable-memory:unpack-trits 8 3957))
!(update (revisable-memory:update-packed-trit 3957 3 2 0))
!(majority (revisable-memory:withdrawal-approx-n3-maj True False True))
!(top (revisable-memory:unpack-trits 2 8))
!(over (revisable-memory:unpack-trits 2 9))
!(under (revisable-memory:unpack-trits 2 -1))
!(fraction (revisable-memory:unpack-trits 2 2.5))
!(alias (revisable-memory:pack-trits (3 1)))
!(minus (revisable-memory:pack-trits (0 -1)))
!(old-value (revisable-memory:update-packed-trit 3957 3 0 1))
!(new-value (revisable-memory:update-packed-trit 3957 3 2 5))
!(index (revisable-memory:update-packed-trit 3957 -1 0 1))
!(letters (revisable-memory:withdrawal-approx-n3-maj True maybe True))
!(long-pack (revisable-memory:pack-trits ({row})))
!(long-update (revisable-memory:update-packed-trit {code} 59 {long[59]} {(long[59] + 1) % 3}))
""", [
        ("pack", "control: eight trits", "3957"),
        ("unpack", "control: and back", "(0 2 1 2 0 1 2 1)"),
        ("update", "control: one trit changed in place", "3903"),
        ("majority", "control: majority of three bits", "(ProvisionalEstimate (True True True) 1)"),
        ("top", "control: the largest code of two trits", "(2 2)"),
        ("over", "nine is no code of two trits", "(Refused CodeTooLarge 2 9)"),
        ("under", "nor is minus one", "(Refused NotAPackedCode 2 -1)"),
        ("fraction", "nor two and a half", "(Refused NotAPackedCode 2 2.5)"),
        ("alias", "three is no trit, and (3 1) does not share the code of (0 2)", "(Refused NotATrit 3)"),
        ("minus", "minus one is no trit", "(Refused NotATrit -1)"),
        ("old-value", "a wrong old value is noticed", "(Refused OldTritDiffers 3 (Claimed 0) (Stored 2))"),
        ("new-value", "five is no new value", "(Refused NotATrit 5)"),
        ("index", "a negative position is no position", "(Refused NotAPackedCode -1 3957)"),
        ("letters", "majority of something that is no bit", "(Refused NotABit Majority)"),
        ("long-pack", "control: sixty trits", str(code)),
        ("long-update", "control: the last of sixty changed in place",
         str(code + ((long[59] + 1) % 3 - long[59]) * 3 ** 59)),
    ])
    check_table(cetta, "code", f"""
!(import! &self revisable-memory)
!(long-unpack (revisable-memory:unpack-trits 60 {code}))
""", [("long-unpack", "sixty trits are unpacked with sixty divisions, not one step for each 729 of the code",
       f"({row})")], timeout=20, memory_mb=1500)


# ---------------------------------------------------------------------------
# Random histories against a cache model and a solver in Python
# ---------------------------------------------------------------------------

L = "l"
TREES = [L, (L, L), (L, (L, L)), ((L, L), L), ((L, L), (L, L)), (L, (L, (L, L))), ((L, (L, L)), L)]


def tree(t) -> str:
    return "Leaf" if t == L else f"(Pair {tree(t[0])} {tree(t[1])})"


def pattern(t) -> str:
    return "PLeaf" if t == L else f"(PPair {pattern(t[0])} {pattern(t[1])})"


def leaves(t) -> int:
    return 1 if t == L else leaves(t[0]) + leaves(t[1])


class World:
    """Ground rules, first one first, and labels that are given by sets of trees."""

    def __init__(self, rules, labels):
        self.rules, self.labels = list(rules), {k: set(v) for k, v in labels.items()}

    def run(self, t):
        path = [t]
        while True:
            nxt = next((b for a, b in self.rules if a == path[-1]), None)
            if nxt is None:
                return path
            path.append(nxt)


def random_formula(rng, depth, bound=()):
    """bound lists for each binder around: does a step lie between, and is the sign even?"""
    usable = [k for k, (step, even) in enumerate(bound) if step and even]
    if depth == 0:
        return rng.choice([("tt",), ("ff",), ("obs", "p"), ("obs", "q")] + [("var", k) for k in usable] * 2)
    op = rng.choice(["and", "or", "dia", "dia", "box", "neg", "mu", "nu"])
    if op in ("and", "or"):
        return (op, random_formula(rng, depth - 1, bound), random_formula(rng, depth - 1, bound))
    if op in ("dia", "box"):
        return (op, random_formula(rng, depth - 1, tuple((True, even) for _, even in bound)))
    if op == "neg":
        return (op, random_formula(rng, depth - 1, tuple((step, not even) for step, even in bound)))
    return (op, random_formula(rng, depth - 1, ((False, True),) + bound))


def formula_text(f, names=()) -> str:
    op = f[0]
    if op in ("tt", "ff"):
        return op
    if op == "obs":
        return f"(obs {f[1]})"
    if op == "var":
        return names[f[1]]
    if op == "neg":
        return f"(neg {formula_text(f[1], names)})"
    if op in ("and", "or"):
        return f"({op} {formula_text(f[1], names)} {formula_text(f[2], names)})"
    if op in ("dia", "box"):
        return f"({op} go {formula_text(f[1], names)})"
    x = f"x{len(names)}"
    return f"({op} (fn {x} {formula_text(f[1], (x,) + names)}))"


def nodes_of(f):
    """The table of subformulas in the numbering of the checker: preorder, 0 is the formula."""
    table = []

    def go(f, binders):
        here = len(table)
        table.append(None)
        op = f[0]
        if op in ("and", "or"):
            left = go(f[1], binders)
            table[here] = (op, left, go(f[2], binders))
        elif op in ("dia", "box", "neg"):
            table[here] = (op, go(f[1], binders))
        elif op in ("mu", "nu"):
            table[here] = ("fix", go(f[1], (here,) + binders))
        elif op == "var":
            table[here] = ("var", binders[f[1]])
        else:
            table[here] = f
        return here

    go(f, ())
    return table


def labels_in(f):
    return {f[1]} if f[0] == "obs" else set().union(*(labels_in(g) for g in f[1:] if isinstance(g, tuple)), set())


def solve(table, path, holds, names):
    """Truth at the start of a run, and if true a proof graph over the class names of the run."""
    last = len(path) - 1

    def true(i, a):
        op, *arg = table[a]
        if op in ("tt", "ff"):
            return op == "tt"
        if op == "obs":
            return holds(arg[0], path[i])
        if op == "neg":
            return not true(i, arg[0])
        if op == "and":
            return true(i, arg[0]) and true(i, arg[1])
        if op == "or":
            return true(i, arg[0]) or true(i, arg[1])
        if op == "dia":
            return i < last and true(i + 1, arg[0])
        if op == "box":
            return i == last or true(i + 1, arg[0])
        return true(i, arg[0])

    if not true(0, 0):
        return False, None
    seen, todo, moves = [], [(0, 0, True)], []
    while todo:
        pos = todo.pop()
        if pos in seen:
            continue
        seen.append(pos)
        i, a, sign = pos
        op, *arg = table[a]
        mine = True
        if op in ("tt", "ff", "obs"):
            nxt = [pos]
        elif op == "neg":
            nxt = [(i, arg[0], not sign)]
        elif op in ("fix", "var"):
            nxt = [(i, arg[0], sign)]
        elif op in ("and", "or"):
            nxt = [(i, b, sign) for b in arg]
            mine = (op == "or") == sign
            if mine:
                nxt = [n for n in nxt if true(i, n[1]) == sign][:1]
        else:
            nxt = [pos] if i == last else [(i + 1, arg[0], sign)]
            mine = (op == "dia") == sign
        if mine:
            moves.append((pos, nxt[0]))
        todo.extend(nxt)

    def show(pos):
        return f"(Pos {names[pos[0]]} {pos[1]} {pos[2]})"

    return True, (f"(ProofGraph MaxEven {show((0, 0, True))} ({' '.join(map(show, seen))}) "
                  f"({' '.join(f'({show(u)} {show(v)})' for u, v in moves)}) () ())")


def random_history(seed: int, steps: int):
    """A program for Relay, and for each of its questions what has to come out."""
    rng = random.Random(seed)
    rules = [(a, rng.choice([b for b in TREES if leaves(b) < leaves(a)])) for a in TREES[1:] if rng.random() < 0.8]
    world = World(rules, {l: [t for t in TREES if rng.random() < 0.5] for l in "pq"})
    questions = []                              # four that are true at the outset, and two that are not
    while len(questions) < 6:
        q = (random_formula(rng, 3), rng.choice(TREES))
        truth = solve(nodes_of(q[0]), world.run(q[1]), lambda l, t: t in world.labels[l], TREES)[0]
        if truth == (len(questions) < 4) and labels_in(q[0]):
            questions.append(q)
    ids = ["k0", "k1", "k2", "k3"]
    cache = {}                                  # id -> dict(question, needs, path, seen)
    named = {}                                  # labels as they were when the classes were named

    def holds(label, t):
        return t in world.labels[label]

    def names(path):
        words = [f"({' '.join(str(t in named[l]) for l in 'pq')})" for t in path]
        return [f"({' '.join(words[i:])})" for i in range(len(path))]

    def seen(q, path):
        return [(l, t, holds(l, t)) for l in sorted(labels_in(q[0])) for t in path]

    def valid(entry):
        q = entry["question"]
        return world.run(q[1]) == entry["path"] and seen(q, entry["path"]) == entry["seen"]

    def settled(k, q, path):
        entry = cache.get(k)
        return (k not in path and entry is not None and entry["question"] == q and valid(entry)
                and all(need is not None and settled(i, need, path + (k,)) for i, need in entry["needs"]))

    def rule(r):
        return f"(BRule {pattern(r[0])} {pattern(r[1])})"

    def rename():
        named.clear()
        named.update({l: set(v) for l, v in world.labels.items()})

    def set_label(l):
        body = "False"
        for t in sorted(world.labels[l], key=repr):
            body = f"(if (== $t {tree(t)}) True {body})"
        return f"(= (shows-{l} $t) {body})"

    rename()
    lines = [COMMON, set_label("p"), set_label("q"), "(= (env) ((p (fn t (shows-p t))) (q (fn t (shows-q t)))))",
             "(= (next $r $old) (case $r (((ServiceQueryResult $v $s) $s) ((ServiceUpdated $k $n $a $b $s) $s) ($bad $old))))",
             f"!(bind! &s0 (case (revisable-memory:make-service PolicyAlwaysRetain ({' '.join(map(rule, world.rules))})"
             f" ({' '.join(map(tree, TREES))}) 6 (env) (p q)) (((OkService $s $n) $s))))"]
    want, now = {}, 0
    for step in range(steps):
        act = rng.random()
        if act < 0.5:                           # hand in a graph, sometimes one for another question
            k, q = rng.choice(ids), rng.choice(questions)
            needs = rng.sample(ids, rng.choice([0, 0, 1, 2]))
            path = world.run(q[1])
            other = q if rng.random() < 0.8 else rng.choice(questions)
            other_path = world.run(other[1])
            truth, graph = solve(nodes_of(other[0]), other_path, lambda l, t: t in named[l], names(other_path))
            graph = graph or "(ProofGraph MaxEven (Pos x 0 True) () () () ())"
            fresh = all((t in named[l]) == holds(l, t) for l in labels_in(q[0]) for t in path)
            if fresh:                           # otherwise it is refused before the entry is touched
                mine = solve(nodes_of(q[0]), path, holds, names(path))
                fits = mine[0] and graph == mine[1]
                if truth and other != q and not fits:
                    continue                    # it might happen to prove this question too
                cache.pop(k, None)
                if fits:
                    cache[k] = dict(question=q, path=path, seen=seen(q, path),
                                    needs=[(i, cache[i]["question"] if i in cache else None) for i in needs])
            lines.append(f"!(bind! &s{now + 1} (next (revisable-memory:certify-on-service &s{now} {k} "
                         f"(quote {formula_text(q[0])}) {tree(q[1])} {graph} ({' '.join(needs)})) &s{now}))")
            now += 1
        elif act < 0.72:                        # edit the rules
            if world.rules and rng.random() < 0.5:
                r = rng.choice(world.rules)
                world.rules.remove(r)
                call = f"(revisable-memory:remove-rule &s{now} {rule(r)})"
            else:
                a = rng.choice(TREES[1:])
                r = (a, rng.choice([b for b in TREES if leaves(b) < leaves(a)]))
                if r in world.rules:
                    continue
                world.rules.insert(0, r)
                call = f"(revisable-memory:add-rule &s{now} {rule(r)})"
            rename()
            bad = {k for k, e in cache.items() if not valid(e)}
            while True:
                more = {k for k, e in cache.items() if k not in bad and any(i in bad for i, _ in e["needs"])}
                if not more:
                    break
                bad |= more
            for k in bad:
                del cache[k]
            lines.append(f"!(bind! &s{now + 1} (next {call} &s{now}))")
            now += 1
        elif act < 0.82:                        # edit a function that an observer calls
            l, t = rng.choice("pq"), rng.choice(TREES)
            lines.append(f"!(remove-atom &self {set_label(l)})")
            world.labels[l] ^= {t}
            lines.append(f"!(add-atom &self {set_label(l)})")
        for n in range(3):                      # and ask
            k, q = rng.choice(ids), rng.choice(questions)
            if n < 2 and cache:
                k = rng.choice(sorted(cache))
                q = cache[k]["question"]
            tag = f"q{step}-{n}"
            keep = settled(k, q, ())
            truth = solve(nodes_of(q[0]), world.run(q[1]), holds, names(world.run(q[1])))[0]
            want[tag] = (keep, truth)
            text = f"(quote {formula_text(q[0])}) {tree(q[1])}"
            lines.append(f"!({tag} (ask &s{now} {k} {text}) (case (dynamic-behaviour:make-rules-handle "
                         f"({' '.join(map(rule, world.rules))}) ({tree(q[1])}) 6 (env) (p q)) "
                         f"(((OkHandle $h $n) (dynamic-behaviour:differential-check $h {text})))))")
    return "\n".join(lines), want


def test_random_histories(cetta: Path) -> None:
    asked = kept = cold = 0
    wrong: list[str] = []
    for seed in range(12):
        program, want = random_history(20261225 + seed, 24)
        got, note = answers(cetta, program, timeout=120)
        for tag, (keep, truth) in want.items():
            asked += 1
            value = got.get(tag, f"no answer {note}")
            if f"(DiffMatch {truth} " in value:
                cold += 1
            kept += value.startswith("Keep ")
            if value.startswith("Keep ") != keep or (keep and not truth) or value.startswith("no answer"):
                wrong.append(f"history {seed} {tag}: keep={keep} truth={truth} got {value[:160]}")
    expect("histories: control: a cold service and the solver in Python agree on every question",
           cold == asked and asked > 600, f"{cold} of {asked}")
    expect("histories: an answer is kept exactly if it was proved for this question and everything it rests on still stands",
           not wrong and 150 < kept < asked - 150, f"{len(wrong)} of {asked} wrong, {kept} kept; {wrong[:2]}")


# ---------------------------------------------------------------------------
# Words of different lengths, against a model that shares nothing with the module
# ---------------------------------------------------------------------------

# Values are data: names and calls of functions, words that this language or the module uses
# itself, and pieces of codes, readers, archives and answers.
ODD = ["a", "b", "c", "True", "False", "None", "()", "0", "1", "1.0", "-1", '"a"', "Empty", "reply", "value", "found",
       "launch", "(launch)", "(launch a)", "(+ 1 2)", "(quote a)", "(Error a b)", "(Leaf a)", "(Leaf (Leaf a))",
       "(Fork (Leaf a) (Leaf b))", "(Some a)", "(Found ())", "(Refused NotClosed Code)", "(Give a)", "(Ask 0 a)",
       "(Weighs 1 (Leaf a))", "(Word a () ())", "(Bits (True))", "NoArchive", "Confirmed", "(a 1)", "(True False)"]
CODED = """
!(import! &self revisable-memory)
(= (launch) Launched)
(= (launch $x) (Launched $x))
"""


def parse(text: str):
    """What Relay prints, as nested tuples of words."""
    stack: list[list] = [[]]
    for token in re.findall(r'"[^"]*"|[()]|[^\s()"]+', text):
        if token == "(":
            stack.append([])
        elif token == ")":
            part = tuple(stack.pop())
            stack[-1].append(part)
        else:
            stack[-1].append(token)
    return stack[0][0] if len(stack) == 1 and len(stack[0]) == 1 else ("NotOneTerm", text)


def show(term) -> str:
    return term if isinstance(term, str) else f"({' '.join(map(show, term))})"


def bits_text(bits) -> str:
    return f"({' '.join('True' if b else 'False' for b in bits)})"


def least_cost(weights: list[int], tags: int = 1) -> int:
    """The least sum of weight times length over all ways to give one of so many tags to every
    value and all trees for every tag. Every set of values is divided in every way."""
    total = [sum(w for i, w in enumerate(weights) if s >> i & 1) for s in range(1 << len(weights))]
    tree: dict[int, int] = {}
    for s in range(1, len(total)):              # every part of a set comes before the set
        first, parts = s & -s, []
        rest = other = s ^ first
        while other:
            parts.append(tree[s ^ other] + tree[other])
            other = (other - 1) & rest
        tree[s] = total[s] + min(parts) if parts else 0

    def divided(s: int, k: int) -> int:
        if s == 0 or k == 1:
            return tree.get(s, 0)
        first = s & -s
        rest = other = s ^ first
        best = tree[s]
        while other:
            best = min(best, tree[s ^ other] + divided(other, k - 1))
            other = (other - 1) & rest
        return best

    return divided(len(total) - 1, tags)


def ways(tree, way=()):
    """All leaves of a tree with the bits that lead there."""
    if len(tree) == 2 and tree[0] == "Leaf":
        return [(tree[1], way)]
    if len(tree) == 3 and tree[0] == "Fork":
        return ways(tree[1], way + (False,)) + ways(tree[2], way + (True,))
    raise ValueError(f"no tree: {show(tree)}")


def random_tree(rng, leaves):
    """Any tree with these leaves, balanced or not."""
    if len(leaves) == 1:
        return ("Leaf", leaves[0])
    cut = rng.randrange(1, len(leaves))
    return ("Fork", random_tree(rng, leaves[:cut]), random_tree(rng, leaves[cut:]))


def random_weights(rng, most: int):
    values = [parse(v) for v in rng.sample(ODD, rng.randrange(1, most + 1))]
    kind = rng.randrange(5)
    weigh = [lambda i: 1, lambda i: rng.randrange(1, 4), lambda i: 2 ** i, lambda i: rng.randrange(1, 100),
             lambda i: 10 ** 25 + rng.randrange(3)][kind]
    return [(v, weigh(i)) for i, v in enumerate(values)]


def weights_text(weights) -> str:
    return f"({' '.join(f'({show(v)} {w})' for v, w in weights)})"


class NoMore(Exception):
    pass


def recovery(tags, n: int, kept, entries, budget: int) -> str:
    """What recover-coded has to say, found by going bit by bit through the trees."""
    kept, entries = list(kept), list(entries)
    if entries[:len(kept)] != kept:
        return "(Refused RetainedPartDiffersFromArchive)"
    at, asked = 0, []

    def one(tree):
        nonlocal at
        while tree[0] == "Fork":
            if at < len(kept):
                bit = kept[at]
            elif len(asked) == budget:
                raise NoMore(f"(Refused ReadBudgetSpent (Asked ({' '.join(map(str, asked))})))")
            elif at >= len(entries):
                raise NoMore(f"(Refused NoSuchEntry {at})")
            else:
                asked.append(at)
                bit = entries[at]
            at += 1
            tree = tree[2 if bit else 1]
        return tree[1]

    try:
        trees = [one(tags) for _ in range(n)]
        values = [one(tree) for tree in trees]
    except NoMore as stop:
        return str(stop)
    if at < len(kept):
        return f"(Refused BitsLeftOver Retained {len(kept) - at})"
    if at < len(entries):
        return f"(Refused BitsLeftOver Archive {len(entries) - at})"
    return f"(ExactRecovered {show(tuple(values))} (BitsUsed {len(kept)} {len(asked)}))"


def compare_all(cetta: Path, title: str, programs, at_least: int) -> None:
    """Each program is a text and the exact answer that every tag has to have."""
    right, wrong, total = 0, [], 0
    for body, want in programs:
        got, note = answers(cetta, CODED + body, timeout=60)
        for tag, value in want.items():
            total += 1
            here = got.get(tag, "no answer")
            ok = value(here) if callable(value) else here == value
            right += ok
            if not ok:
                wrong.append(f"{tag}: wanted {'(a property)' if callable(value) else value} got {here} {note}")
    wrong.sort(key=lambda line: "got no answer" in line)
    expect(f"{title}: {at_least} and more", right == total and total >= at_least, f"{right} of {total}; {wrong[:2]}")


def test_codes_for_weights(cetta: Path) -> None:
    def is_best(weights, tags: int):
        """Is this a tree of trees with every value in one place, with the least left to read, and
        with a best code for the tags?"""
        def check(text: str) -> bool:
            try:
                parts = [(way, ways(tree)) for tree, way in ways(parse(text))]
            except (ValueError, TypeError):
                return False
            weight = {show(v): w for v, w in weights}
            places = [show(v) for _, part in parts for v, _ in part]
            if sorted(places) != sorted(weight) or len(parts) != min(tags, len(weights)):
                return False
            heavy = [sum(weight[show(v)] for v, _ in part) for _, part in parts]
            rest = sum(weight[show(v)] * len(way) for _, part in parts for v, way in part)
            tag_bits = sum(w * len(way) for w, (way, _) in zip(heavy, parts))
            return rest == least_cost(list(weight.values()), tags) and tag_bits == least_cost(heavy)
        return check

    def best_codes():
        for seed in range(8):
            rng = random.Random(5100 + seed)
            lines, want = [], {}
            for k in range(12):
                weights = random_weights(rng, 7)
                s = rng.randrange(1, 9)
                lines.append(f"!(bind! &w{k} (quote {weights_text(weights)}))\n!(bind! &t{k} (revisable-memory:code &w{k}))\n"
                             f"!(one{k} (Leaf &t{k}))\n!(tags{k} (revisable-memory:tagged-code {s} &w{k}))\n"
                             f"!(own{k} (revisable-memory:check-code &w{k} &t{k}))")
                want |= {f"one{k}": is_best(weights, 1), f"tags{k}": is_best(weights, s),
                         f"own{k}": f"(BestCode {least_cost([w for _, w in weights])})"}
            yield "\n".join(lines), want

    def judged_codes():
        """Somebody else's trees: right ones, good or bad, and such with one mistake."""
        for seed in range(8):
            rng = random.Random(5200 + seed)
            lines, want = [], {}
            for k in range(16):
                weights = random_weights(rng, 7)
                values = [v for v, _ in weights]
                rng.shuffle(values)
                weight = {show(v): w for v, w in weights}
                parts, left = [], values
                while left:                     # any division, any trees, and any code for the tags
                    size = rng.randrange(1, len(left) + 1)
                    parts.append(random_tree(rng, left[:size]))
                    left = left[size:]
                tags = random_tree(rng, parts) if k % 2 else ("Leaf", random_tree(rng, values))
                cost = sum(weight[show(v)] * len(way) for tree, _ in ways(tags) for v, way in ways(tree))
                least = least_cost(list(weight.values()), len(ways(tags)))
                answer = f"(BestCode {least})" if cost == least else f"(Code {cost} {least})"
                if k % 4 >= 2:                  # one mistake: a value missing, there twice, or a foreign one
                    foreign = next(parse(v) for v in ODD if v not in weight)
                    victim, places = rng.choice(values), [v for tree, _ in ways(tags) for v, _ in ways(tree)]
                    new = rng.choice([foreign] + [v for v in values if v != victim])
                    tags = replaced(tags, victim, new)
                    answer = f"(Refused ValueMissing {show(victim)})" if new == foreign else f"(Refused ValueTwice Code {show(new)})"
                call = f"check-code &w{k} (quote {show(tags[1])})" if tags[0] == "Leaf" else f"check-tagged-code &w{k} (quote {show(tags)})"
                lines.append(f"!(bind! &w{k} (quote {weights_text(weights)}))\n!(judge{k} (revisable-memory:{call}))")
                want[f"judge{k}"] = answer
            yield "\n".join(lines), want

    def replaced(tags, old, new):
        """The same trees with another value at the place of $old."""
        def inside(tree):
            return ("Leaf", new if tree[1] == old else tree[1]) if tree[0] == "Leaf" else ("Fork", *map(inside, tree[1:]))
        def outside(tree):
            return ("Leaf", inside(tree[1])) if tree[0] == "Leaf" else ("Fork", *map(outside, tree[1:]))
        return outside(tags)

    compare_all(cetta, "variable length: codes for random weights are best among all trees, and so are those with a kept tag",
                best_codes(), 280)
    compare_all(cetta, "variable length: somebody else's code gets its cost and the least one, or the mistake is named",
                judged_codes(), 120)


def random_code(rng):
    """A code with tags over odd values, any shape, and a list of values to write."""
    values = [parse(v) for v in rng.sample(ODD, rng.randrange(1, 9))]
    parts, left = [], values
    while left:
        size = rng.randrange(1, len(left) + 1)
        parts.append(random_tree(rng, left[:size]))
        left = left[size:]
    tags = random_tree(rng, parts)
    listed = [rng.choice(values) for _ in range(rng.choice([0, 1, 2, 5, 9]))]
    word = {show(v): (tag, rest) for tree, tag in ways(tags) for v, rest in ways(tree)}
    tag_bits = [b for v in listed for b in word[show(v)][0]]
    rest_bits = [word[show(v)][1] for v in listed]
    return tags, listed, tag_bits, rest_bits


def archive_text(tags, n: int, entries) -> str:
    return f"(Archive (Coded log {show(tags)} {n}) 7 {bits_text(entries)})"


def retained_text(tags, n: int, kept) -> str:
    return f"(RetainedCoded (Coded log {show(tags)} {n}) 7 {bits_text(kept)})"


def test_coded_archives(cetta: Path) -> None:
    def written():
        """Writing, keeping, and reading with nothing but the meter, from any entry on."""
        for seed in range(8):
            rng = random.Random(5300 + seed)
            lines, want = [], {}
            for k in range(8):
                tags, listed, tag_bits, rest_bits = random_code(rng)
                n, m = len(listed), rng.randrange(len(listed) + 1)
                flat = [b for w in rest_bits for b in w]
                kept = tag_bits + [b for w in rest_bits[:m] for b in w]
                lines.append(f"!(bind! &a{k} (revisable-memory:coded-archive log 7 (quote {show(tags)}) (quote {show(tuple(listed))})))\n"
                             f"!(all{k} (Same &a{k}))\n!(keep{k} (Same (revisable-memory:retain-coded &a{k} {m})))")
                want[f"all{k}"] = f"(Same {archive_text(tags, n, tag_bits + flat)})"
                want[f"keep{k}"] = f"(Same {retained_text(tags, n, kept)})"
                tree = random_tree(rng, [v for part, _ in ways(tags) for v, _ in ways(part)])
                word = {show(v): way for v, way in ways(tree)}
                bits = [b for v in listed for b in word[show(v)]]
                before, behind = ([rng.random() < 0.5 for _ in range(rng.randrange(4))] for _ in range(2))
                at = len(before)
                lines.append(f"!(encode{k} (revisable-memory:encode (quote {show(tree)}) (quote {show(tuple(listed))})))\n"
                             f"!(meter{k} (revisable-memory:run-reader (Archive any 1 {bits_text(before + bits + behind)}) {len(bits)}"
                             f" (revisable-memory:coded-reader (quote {show(tree)}) {n} {at}) ()))")
                want[f"encode{k}"] = f"(Bits {bits_text(bits)})"
                want[f"meter{k}"] = (f"(ReadDone {show(tuple(listed))} "
                                     f"(Asked ({' '.join(str(at + i) for i in range(len(bits)))})))")
            yield "\n".join(lines), want

    def recovered(kinds):
        """Kept bits and entries are made here. Then something may be wrong with one of them."""
        for seed in range(10):
            rng = random.Random(5400 + seed)
            lines, want = [], {}
            for k in range(20):
                tags, listed, tag_bits, rest_bits = random_code(rng)
                n, entries = len(listed), tag_bits + [b for w in rest_bits for b in w]
                b = rng.choice([0, len(tag_bits), rng.randrange(len(entries) + 1), len(entries)])
                kept, budget = entries[:b], len(entries) - b + rng.choice([0, 0, 1, 5])
                kind = kinds[k % len(kinds)]
                if kind == "poor":
                    budget = max(0, len(entries) - b - rng.randrange(1, 3))
                elif kind == "short":
                    entries = entries[:rng.randrange(len(entries) + 1)]
                elif kind == "long":
                    entries = entries + [rng.random() < 0.5 for _ in range(rng.randrange(1, 4))]
                    budget += rng.randrange(4)
                elif kind == "altered" and entries:
                    i = rng.randrange(len(entries))
                    entries = [bit != (i == j) for j, bit in enumerate(entries)]
                elif kind == "any":
                    entries = [rng.random() < 0.5 for _ in range(rng.randrange(12))]
                    kept, budget = entries[:rng.randrange(len(entries) + 1)], rng.randrange(14)
                elif kind == "kept too much":
                    entries = kept = entries + [rng.random() < 0.5 for _ in range(rng.randrange(1, 3))]
                lines.append(f"!(r{k} (revisable-memory:recover-coded (quote {retained_text(tags, n, kept)}) "
                             f"(quote {archive_text(tags, n, entries)}) {budget}))")
                want[f"r{k}"] = recovery(tags, n, kept, entries, budget)
            yield "\n".join(lines), want

    compare_all(cetta, "variable length: archives, kept parts and the log of the meter are as in the model", written(), 250)
    compare_all(cetta, "variable length: all values come back, and what was kept and what was read is counted",
                recovered(["right"]), 200)
    compare_all(cetta, "variable length: truncated, extended, altered and arbitrary archives never give a wrong value",
                recovered(["poor", "short", "long", "altered", "any", "kept too much"]), 200)


def test_coded_refusals_and_forms(cetta: Path) -> None:
    check_table(cetta, "code", CODED + """
(= (w) ((a 5) (b 2) (c 1) (d 1)))
(= (check $t) (revisable-memory:check-code (w) $t))
(= (weigh $w) (revisable-memory:code $w))
!(best (check (Fork (Leaf a) (Fork (Leaf b) (Fork (Leaf c) (Leaf d))))))
!(turned (check (Fork (Fork (Fork (Leaf d) (Leaf c)) (Leaf b)) (Leaf a))))
!(even (check (Fork (Fork (Leaf a) (Leaf b)) (Fork (Leaf c) (Leaf d)))))
!(wrong-way (check (Fork (Leaf c) (Fork (Leaf d) (Fork (Leaf b) (Leaf a))))))
!(single (weigh ((a 3))))
!(single-cost (revisable-memory:check-code ((a 3)) (Leaf a)))
!(missing (check (Fork (Leaf a) (Fork (Leaf b) (Leaf c)))))
!(twice (check (Fork (Leaf a) (Fork (Leaf b) (Fork (Leaf c) (Fork (Leaf d) (Leaf a)))))))
!(foreign (check (Fork (Leaf a) (Fork (Leaf b) (Fork (Leaf c) (Fork (Leaf d) (Leaf e)))))))
!(claim (check (BestCode 15)))
!(three (check (Fork (Leaf a) (Leaf b) (Fork (Leaf c) (Leaf d)))))
!(half (check (Fork (Leaf a) (Fork (Leaf b)))))
!(bare (check (Fork a (Fork (Leaf b) (Fork (Leaf c) (Leaf d))))))
!(two-in-one (check (Fork (Leaf a) (Fork (Leaf b) (Leaf c d)))))
!(number (check 15))
!(nothing (check ()))
!(open-value (check (Fork (Leaf a) (Fork (Leaf b) (Fork (Leaf c) (Leaf $any))))))
!(none (weigh ()))
!(zero (weigh ((a 1) (b 0))))
!(minus (weigh ((a 1) (b -1))))
!(fraction (weigh ((a 1) (b 0.5))))
!(float (weigh ((a 1) (b 2.0))))
!(word (weigh ((a 1) (b much))))
!(no-weight (weigh ((a 1) (b))))
!(two-weights (weigh ((a 1) (b 1 1))))
!(no-pair (weigh ((a 1) b)))
!(weighed-twice (weigh ((a 1) (b 2) (a 3))))
!(no-list (weigh 7))
!(open-weights (weigh $any))
!(open-weight (weigh ((a 1) (b $w))))
!(no-tags (revisable-memory:tagged-code 0 (w)))
!(half-a-tag (revisable-memory:tagged-code 1.5 (w)))
!(two-tags (revisable-memory:tagged-code 2 (w)))
!(two-tags-cost (revisable-memory:check-tagged-code (w) (revisable-memory:tagged-code 2 (w))))
!(all-tags-cost (revisable-memory:check-tagged-code (w) (revisable-memory:tagged-code 9 (w))))
!(tag-mixed-up (revisable-memory:check-tagged-code (w) (Fork (Leaf a) (Leaf (Fork (Leaf b) (Fork (Leaf c) (Leaf d)))))))
!(in-two-trees (revisable-memory:check-tagged-code (w) (Fork (Leaf (Fork (Leaf a) (Leaf b))) (Leaf (Fork (Leaf b) (Fork (Leaf c) (Leaf d)))))))
!(function (revisable-memory:check-code (quote (((fn x x) 2) ((fn x 1) 1))) (Fork (Leaf (fn y y)) (Leaf (fn y 1)))))
""", [
        ("best", "control: a best code", "(BestCode 15)"),
        ("turned", "control: left and right do not matter for the cost", "(BestCode 15)"),
        ("even", "a right code that is not best, and what would do", "(Code 18 15)"),
        ("wrong-way", "the longest word for the commonest value", "(Code 24 15)"),
        ("single", "one value needs no bit", "(Leaf a)"),
        ("single-cost", "and costs nothing", "(BestCode 0)"),
        ("missing", "a value without a word", "(Refused ValueMissing d)"),
        ("twice", "a value with two words", "(Refused ValueTwice Code a)"),
        ("foreign", "a word for a value that is not asked for", "(Refused ForeignValue e)"),
        ("claim", "a claim is no tree", "(Refused MalformedCode (BestCode 15))"),
        ("three", "a fork with three branches", "(Refused MalformedCode (Fork (Leaf a) (Leaf b) (Fork (Leaf c) (Leaf d))))"),
        ("half", "a fork with one branch", "(Refused MalformedCode (Fork (Leaf b)))"),
        ("bare", "a value without its leaf", "(Refused MalformedCode a)"),
        ("two-in-one", "a leaf with two values", "(Refused MalformedCode (Leaf c d))"),
        ("number", "a number is no tree", "(Refused MalformedCode 15)"),
        ("nothing", "nor is the empty list", "(Refused MalformedCode ())"),
        ("open-value", "a tree with a value left open", "(Refused NotClosed Code)"),
        ("none", "without values there is no code", "(Refused NoValues Weights)"),
        ("zero", "a weight of zero", "(Refused WeightIsNotPositive b 0)"),
        ("minus", "a negative weight", "(Refused WeightIsNotPositive b -1)"),
        ("fraction", "a fraction as a weight", "(Refused WeightIsNotPositive b 0.5)"),
        ("float", "a float as a weight", "(Refused WeightIsNotPositive b 2.0)"),
        ("word", "a word as a weight", "(Refused WeightIsNotPositive b much)"),
        ("no-weight", "a value without a weight", "(Refused MalformedWeight (b))"),
        ("two-weights", "a value with two weights", "(Refused MalformedWeight (b 1 1))"),
        ("no-pair", "a value by itself", "(Refused MalformedWeight b)"),
        ("weighed-twice", "a value that is weighed twice", "(Refused ValueTwice Weights a)"),
        ("no-list", "a number for all weights", "(Refused NotAList Weights)"),
        ("open-weights", "a variable for all weights", "(Refused NotClosed Weights)"),
        ("open-weight", "a variable for one weight", "(Refused NotClosed Weights)"),
        ("no-tags", "no tag at all", "(Refused NoTags 0)"),
        ("half-a-tag", "one tag and a half", "(Refused NoTags 1.5)"),
        ("two-tags", "with two tags the commonest value has one of its own",
         "(Fork (Leaf (Fork (Fork (Leaf d) (Leaf c)) (Leaf b))) (Leaf (Leaf a)))"),
        ("two-tags-cost", "then six are left to read of fifteen", "(BestCode 6)"),
        ("all-tags-cost", "and nothing if there are tags for all", "(BestCode 0)"),
        ("tag-mixed-up", "a value where a tree belongs", "(Refused MalformedCode a)"),
        ("in-two-trees", "a value with two tags", "(Refused ValueTwice Code b)"),
        ("function", "control: functions as values, up to the names of their variables", "(BestCode 3)"),
    ])
    check_table(cetta, "coded", CODED + """
(= (t) (Fork (Leaf a) (Fork (Leaf b) (Leaf c))))
(= (g) (Fork (Leaf (Leaf a)) (Leaf (Fork (Leaf b) (Leaf c)))))
(= (bits) (True False False True True))
(= (a) (revisable-memory:coded-archive log 7 (Leaf (t)) (b a c)))
(= (get $n $budget) (revisable-memory:run-reader (Archive log 7 (bits)) $budget (revisable-memory:coded-reader (t) $n) ()))
(= (kept $name $edition $n $bits) (RetainedCoded (Coded $name (Leaf (t)) $n) $edition $bits))
(= (rec $kept $r) (revisable-memory:recover-coded $kept (a) $r))
(= (why $refusal) (index-atom $refusal 1))
(= (from $entries) (revisable-memory:recover-coded (kept log 7 3 (True False)) (Archive (Coded log (Leaf (t)) 3) 7 $entries) 9))
!(bits (revisable-memory:encode (t) (b a c)))
!(archive (== (a) (Archive (Coded log (Leaf (t)) 3) 7 (bits))))
!(three (get 3 5))
!(two (get 2 5))
!(no-value (get 0 5))
!(poor (get 3 4))
!(four (get 4 9))
!(endless (get 1000000000 4))
!(minus (get -1 5))
!(open-count (why (get $n 5)))
!(malformed (revisable-memory:run-reader (Archive log 7 (bits)) 5 (revisable-memory:coded-reader (Fork (Leaf a) b) 3) ()))
!(foreign (revisable-memory:encode (t) (a d a)))
!(no-list (revisable-memory:encode (t) a))
!(open-values (revisable-memory:encode (t) (a $x)))
!(bad-tree (revisable-memory:encode (Fork (Leaf a) (Leaf a)) (a)))
!(right (rec (kept log 7 3 (True False)) 3))
!(half-a-word (rec (kept log 7 3 (True)) 4))
!(cut-off (from (True False False True)))
!(one-more (from (True False False True True False)))
!(emptied (from ()))
!(renamed (rec (kept book 7 3 (True False)) 3))
!(edited (rec (kept log 8 3 (True False)) 3))
!(recounted (rec (kept log 7 2 (True False)) 3))
!(other-code (why (rec (RetainedCoded (Coded log (Leaf (Fork (Fork (Leaf b) (Leaf c)) (Leaf a))) 3) 7 (True)) 9)))
!(altered (rec (kept log 7 3 (False False)) 3))
!(one-too-few (rec (kept log 7 3 (True False)) 2))
!(half-a-reply (rec (kept log 7 3 (True False)) 2.5))
!(any-budget (rec (kept log 7 3 (True False)) forever))
!(letter (rec (kept log 7 3 (True maybe)) 3))
!(open-bits (rec (kept log 7 3 $bits) 3))
!(plain-part (rec (Retained log 7 5 (True False)) 3))
!(whole-word (revisable-memory:recover-exact (kept log 7 3 (True False)) (a) 3))
!(all-kept (revisable-memory:recover-coded (kept log 7 3 (bits)) NoArchive 0))
!(some-kept (revisable-memory:recover-coded (kept log 7 3 (True False)) NoArchive 9))
!(kept-too-much (revisable-memory:recover-coded (kept log 7 2 (bits)) NoArchive 0))
!(no-archive (why (revisable-memory:recover-coded (kept log 7 3 (True False)) $archive 9)))
!(open-entry (revisable-memory:recover-coded (kept log 7 3 (True)) (Archive (Coded log (Leaf (t)) 3) 7 (True False $x True True)) 9))
!(no-bit (revisable-memory:recover-coded (kept log 7 3 (True)) (Archive (Coded log (Leaf (t)) 3) 7 (True False False 1 True)) 9))
!(no-entries (revisable-memory:recover-coded (kept log 7 3 ()) (Archive (Coded log (Leaf (t)) 3) 7 many) 9))
!(single (revisable-memory:recover-coded (RetainedCoded (Coded log (Leaf (Leaf a)) 4) 7 ()) (Archive (Coded log (Leaf (Leaf a)) 4) 7 ()) 0))
!(tags (revisable-memory:retain-coded (revisable-memory:coded-archive log 7 (g) (b a c)) 0))
!(tags-back (revisable-memory:recover-coded (RetainedCoded (Coded log (g) 3) 7 (True False True))
   (revisable-memory:coded-archive log 7 (g) (b a c)) 2))
!(more-than-all (revisable-memory:retain-coded (a) 4))
!(open-name (revisable-memory:coded-archive $x 7 (g) (b a c)))
!(plain-archive (revisable-memory:retain-coded (Archive log 7 (bits)) 1))
(= (both) (Leaf (Fork (Leaf (fn x (+ x 1))) (Leaf (fn x (* x 2))))))
!(functions (let (ExactRecovered $fs $used)
     (revisable-memory:recover-coded (RetainedCoded (Coded log (both) 2) 7 ())
       (revisable-memory:coded-archive log 7 (both) (quote ((fn y (* y 2)) (fn y (+ y 1))))) 2)
   (Applied (App (index-atom $fs 0) 21) (App (index-atom $fs 1) 21) $used)))
""", [
        ("bits", "control: the words stand one after the other", "(Bits (True False False True True))"),
        ("archive", "control: an archive says in which code how many values are written", "True"),
        ("three", "three values cost their five bits, and the meter counts them", "(ReadDone (b a c) (Asked (0 1 2 3 4)))"),
        ("two", "two of them cost three, whatever follows", "(ReadDone (b a) (Asked (0 1 2)))"),
        ("no-value", "no value costs nothing", "(ReadDone () (Asked ()))"),
        ("poor", "a budget that is one too small", "(Refused ReadBudgetSpent (Asked (0 1 2 3)))"),
        ("four", "there is no fourth value", "(Refused NoSuchEntry 5)"),
        ("endless", "the budget stops a reader that wants a thousand million values", "(Refused ReadBudgetSpent (Asked (0 1 2 3)))"),
        ("minus", "minus one value", "(Refused MalformedReader (Refused MalformedReading (Sizes -1 0)))"),
        ("open-count", "a variable for the number of values", "MalformedReader"),
        ("malformed", "a malformed tree is no reader", "(Refused MalformedReader (Refused MalformedCode b))"),
        ("foreign", "a value that the code does not have", "(Refused ForeignValue d)"),
        ("no-list", "values that are no list", "(Refused NotAList Values)"),
        ("open-values", "a value left open", "(Refused NotClosed Values)"),
        ("bad-tree", "a tree with the same value twice", "(Refused ValueTwice Code a)"),
        ("right", "control: one word kept, two read", "(ExactRecovered (b a c) (BitsUsed 2 3))"),
        ("half-a-word", "control: also half a word saves its bits", "(ExactRecovered (b a c) (BitsUsed 1 4))"),
        ("cut-off", "an archive whose last bit is gone", "(Refused NoSuchEntry 4)"),
        ("one-more", "an archive with a bit after the last value", "(Refused BitsLeftOver Archive 1)"),
        ("emptied", "an archive with nothing in it", "(Refused RetainedPartDiffersFromArchive)"),
        ("renamed", "another archive",
         "(Refused OtherArchive (Retained (Coded book (Leaf (Fork (Leaf a) (Fork (Leaf b) (Leaf c)))) 3) 7) (Archive (Coded log (Leaf (Fork (Leaf a) (Fork (Leaf b) (Leaf c)))) 3) 7))"),
        ("edited", "another edition",
         "(Refused OtherArchive (Retained (Coded log (Leaf (Fork (Leaf a) (Fork (Leaf b) (Leaf c)))) 3) 8) (Archive (Coded log (Leaf (Fork (Leaf a) (Fork (Leaf b) (Leaf c)))) 3) 7))"),
        ("recounted", "another number of values",
         "(Refused OtherArchive (Retained (Coded log (Leaf (Fork (Leaf a) (Fork (Leaf b) (Leaf c)))) 2) 7) (Archive (Coded log (Leaf (Fork (Leaf a) (Fork (Leaf b) (Leaf c)))) 3) 7))"),
        ("other-code", "another code, in which the same bits would mean other values", "OtherArchive"),
        ("altered", "bits that were altered", "(Refused RetainedPartDiffersFromArchive)"),
        ("one-too-few", "one reply too few", "(Refused ReadBudgetSpent (Asked (2 3)))"),
        ("half-a-reply", "half a reply", "(Refused MalformedRecovery (Sizes 3 2.5))"),
        ("any-budget", "a word for a budget", "(Refused MalformedRecovery (Sizes 3 forever))"),
        ("letter", "a kept entry that is no bit", "(Refused NotABit Retained 1)"),
        ("open-bits", "a variable for what was kept", "(Refused NotClosed Retained)"),
        ("plain-part", "a kept part of an ordinary archive", "(Refused MalformedRetainedPart (Retained log 7 5 (True False)))"),
        ("whole-word", "and the other way round",
         "(Refused MalformedRetainedPart (RetainedCoded (Coded log (Leaf (Fork (Leaf a) (Fork (Leaf b) (Leaf c)))) 3) 7 (True False)))"),
        ("all-kept", "if all was kept no archive is needed", "(ExactRecovered (b a c) (BitsUsed 5 0))"),
        ("some-kept", "otherwise it is", "(Refused MalformedArchive NoArchive)"),
        ("kept-too-much", "bits that belong to no value", "(Refused BitsLeftOver Retained 2)"),
        ("no-archive", "a variable is no archive", "OtherArchive"),
        ("open-entry", "an entry left open", "(Refused NotABit Archive 2)"),
        ("no-bit", "an entry that is a number", "(Refused NotABit Archive 3)"),
        ("no-entries", "entries that are no list", "(Refused MalformedArchive many)"),
        ("single", "a single possible value needs no bit at all", "(ExactRecovered (a a a a) (BitsUsed 0 0))"),
        ("tags", "the tags of all values are kept",
         "(RetainedCoded (Coded log (Fork (Leaf (Leaf a)) (Leaf (Fork (Leaf b) (Leaf c)))) 3) 7 (True False True))"),
        ("tags-back", "and only the rests are read", "(ExactRecovered (b a c) (BitsUsed 3 2))"),
        ("more-than-all", "four values of three cannot be kept", "(Refused WrongLength Retained (Expected 3) (Found 4))"),
        ("open-name", "a variable is no name", "(Refused NotClosed Name)"),
        ("plain-archive", "an ordinary archive does not say what its bits mean", "(Refused MalformedArchive (Archive log 7 (True False False True True)))"),
        ("functions", "control: functions come back and still work", "(Applied 42 22 (BitsUsed 0 2))"),
    ])

    # A walk through a variable would never end, so these stand by themselves.
    check_table(cetta, "code", CODED + """
!(tree (revisable-memory:check-code ((a 1) (b 1)) $any))
!(branch (revisable-memory:check-code ((a 1) (b 1)) (Fork (Leaf a) $any)))
!(reader (revisable-memory:run-reader (Archive log 7 (True False)) 2 (revisable-memory:coded-reader $any 2) ()))
!(kept (revisable-memory:recover-coded (RetainedCoded (Coded log $any 2) 7 ())
   (revisable-memory:coded-archive log 7 (Leaf (Fork (Leaf a) (Leaf b))) (a b)) 2))
""", [
        ("tree", "a variable is no tree, and nothing waits for it", "(Refused NotClosed Code)"),
        ("branch", "nor is it a branch", "(Refused NotClosed Code)"),
        ("reader", "nor a reader", "(Refused MalformedReader (Refused NotClosed Code))"),
        ("kept", "nor the code of what was kept", "(Refused NotClosed Retained)"),
    ], timeout=20)

    # A long archive, and a code with many values: a heap gives the least cost here.
    rng = random.Random(5500)
    weights = [("v%d" % i, rng.randrange(1, 1000)) for i in range(150)]
    heap, least = [w for _, w in weights], 0
    heapq.heapify(heap)
    while len(heap) > 1:
        pair = heapq.heappop(heap) + heapq.heappop(heap)
        least += pair
        heapq.heappush(heap, pair)
    tree = random_tree(rng, ["a", "b", "c", "d", "e"])
    word = dict(ways(tree))
    listed = rng.choices("abcde", k=1500)
    entries = [bit for v in listed for bit in word[v]]
    tags = ("Leaf", tree)
    check_table(cetta, "coded", CODED + f"""
!(long (revisable-memory:recover-coded {retained_text(tags, 1500, entries[:100])} {archive_text(tags, 1500, entries)} {len(entries)}))
!(many (revisable-memory:check-code {weights_text(weights)} (revisable-memory:code {weights_text(weights)})))
""", [
        ("long", f"an archive of {len(entries)} bits is read entry by entry, and no reply goes through the whole log",
         f"(ExactRecovered {show(tuple(listed))} (BitsUsed 100 {len(entries) - 100}))"),
        ("many", "a code for a hundred and fifty values costs what a heap says", f"(BestCode {least})"),
    ], timeout=20)


def test_numbers_within_bounds(cetta: Path) -> None:
    def followed():
        """Following a number: every start, random edits that stay below n, against the least memory and against the number itself."""
        for n in range(1, 10):
            for e in range(4):
                rng = random.Random(6100 + 10 * n + e)
                states, top = set(), max(0, n - 1 - 2 * e)
                lines, want = [f"!(bind! &f (revisable-memory:follower {n} {e}))"], {}
                for start in range(n):
                    number, state = start, max(0, min(top, start - e))
                    text = f"(revisable-memory:follow-start &f {start})"
                    for k in range(6):
                        tag = f"at{start}-{k}"
                        lines.append(f"!({tag} (let $s {text} (Is $s (revisable-memory:follow-answer &f $s))))")
                        want[tag] = f"(Is {state} (Between {state} {min(n - 1, state + 2 * e)}))"
                        if not state <= number <= min(n - 1, state + 2 * e):
                            want[tag] = "the model of the test is wrong"
                        states.add(state)
                        d = rng.randrange(-number, n - number)
                        number, state = number + d, max(0, min(top, state + d))
                        text = f"(revisable-memory:follow-edit &f {want[tag].split()[1]} {d})"
                if len(states) > max(1, n - 2 * e):
                    want["at0-0"] = "more states than it needs"
                yield "\n".join(lines), want

    def decided():
        """Bounds that are added, and a threshold, against all numbers and all sums."""
        rng = random.Random(6200)
        for _ in range(4):
            lines, want = [], {}
            for k in range(40):
                lo, a, t = (rng.randrange(-9, 10) for _ in range(3))
                hi, b = lo + rng.randrange(6), a + rng.choice([0, 0, rng.randrange(5)])
                sums = {x + d for x in range(lo, hi + 1) for d in range(a, b + 1)}
                edit = str(a) if a == b and rng.random() < 0.5 else f"(Between {a} {b})"
                lines.append(f"!(s{k} (revisable-memory:shift-bounds (Between {lo} {hi}) {edit}))\n"
                             f"!(d{k} (revisable-memory:decide {t} (Between {min(sums)} {max(sums)})))")
                want[f"s{k}"] = f"(Between {min(sums)} {max(sums)})"
                says = {x >= t for x in sums}
                want[f"d{k}"] = f"(Unsure (Between {min(sums)} {max(sums)}))" if len(says) == 2 else "AtLeast" if says == {True} else "Less"
            yield "\n".join(lines), want

    def kept():
        """Numbers in an archive whose tags are neighbours. The bounds that a tag gives decide alone if they can."""
        for seed in range(8):
            rng = random.Random(6300 + seed)
            lines, want, at = [], {}, rng.randrange(-5, 5)
            for k in range(12):
                blocks, at = [], rng.randrange(-5, 5)
                for _ in range(rng.randrange(1, 5)):
                    size = rng.randrange(1, 5)
                    blocks.append(list(range(at, at + size)))
                    at += size
                    if rng.random() < 0.3:
                        rng.shuffle(blocks[-1])
                tags = random_tree(rng, [random_tree(rng, [str(v) for v in block]) for block in blocks])
                word = {v: (list(tag), list(rest), show(part)) for part, tag in ways(tags) for v, rest in ways(part)}
                block_of = {str(v): block for block in blocks for v in block}
                listed = [str(rng.choice(rng.choice(blocks))) for _ in range(rng.randrange(1, 5))]
                tag_bits = [b for v in listed for b in word[v][0]]
                rests = [b for v in listed for b in word[v][1]]
                i, d = rng.randrange(len(listed)), rng.randrange(-4, 5)
                own = block_of[listed[i]]
                t, budget = rng.randrange(min(own) + d - 2, max(own) + d + 4), rng.choice([99, 99, len(rests), max(0, len(rests) - 1)])
                lines.append(f"!(b{k} (revisable-memory:kept-bounds (quote {retained_text(tags, len(listed), tag_bits)}) {i}))\n"
                             f"!(q{k} (revisable-memory:decide-kept {t} {i} {d} (quote {retained_text(tags, len(listed), tag_bits)}) "
                             f"(quote {archive_text(tags, len(listed), tag_bits + rests)}) {budget}))")
                want[f"b{k}"] = f"(Between {min(own)} {max(own)})"
                says = {v + d >= t for v in own}
                truth = "AtLeast" if int(listed[i]) + d >= t else "Less"
                if len(says) == 1:
                    want[f"q{k}"] = f"(Decided {truth} (BitsUsed {len(tag_bits)} 0))"
                elif budget >= len(rests):
                    want[f"q{k}"] = f"(Decided {truth} (BitsUsed {len(tag_bits)} {len(rests)}))"
                else:
                    want[f"q{k}"] = f"(Refused ReadBudgetSpent (Asked ({' '.join(str(len(tag_bits) + j) for j in range(budget))})))"
            yield "\n".join(lines), want

    compare_all(cetta, "within bounds: a memory of the least size follows a number through edits", followed(), 1000)
    compare_all(cetta, "within bounds: sums and thresholds are those of all numbers in question", decided(), 300)
    compare_all(cetta, "within bounds: a kept tag decides alone if it can, and else the archive is read and paid for", kept(), 180)
    check_table(cetta, "within bounds", CODED + """
!(bind! &tags (Fork (Leaf (Fork (Leaf 0) (Leaf 1))) (Leaf (Leaf x))))
!(bind! &arch (revisable-memory:coded-archive log 1 &tags (1 x)))
!(bind! &kept (revisable-memory:retain-coded &arch 0))
!(b1 (revisable-memory:decide 3 (Between 5 2)))
!(b2 (revisable-memory:decide 3 (Between 2)))
!(b3 (revisable-memory:decide x (Between 2 5)))
!(b4 (revisable-memory:decide 2.5 (Between 2 5)))
!(b5 (revisable-memory:decide 3 (Between $a 5)))
!(b6 (revisable-memory:shift-bounds (Between 1 2) (Between 1 x)))
!(b7 (revisable-memory:shift-bounds (Unsure (Between 1 2)) 1))
!(b8 (revisable-memory:follower 0 1))
!(b9 (let $f (revisable-memory:follower 5 1) (revisable-memory:follow-start $f 5)))
!(c1 (revisable-memory:kept-bounds &kept 0))
!(c2 (revisable-memory:kept-bounds &kept 1))
!(c3 (revisable-memory:decide-kept 0 1 0 &kept &arch 9))
!(c4 (revisable-memory:kept-bounds &kept 2))
!(c5 (revisable-memory:decide-kept 1 0 0 &kept NoArchive 9))
!(c6 (revisable-memory:decide-kept 1 0 0 &kept (Archive (Coded log &tags 2) 2 (False True True)) 9))
!(bind! &ten (revisable-memory:follower 10 1))
!(d1 (revisable-memory:follow-edit &ten 4 10))
!(d2 (revisable-memory:follow-edit &ten 4 -7))
!(d3 (revisable-memory:follow-edit &ten 4 (Between 1 2)))
!(d4 (revisable-memory:follow-edit &ten 4 two))
!(d5 (revisable-memory:follow-edit &ten (revisable-memory:follow-start &ten 10) 1))
!(d6 (revisable-memory:follow-answer &ten 8))
!(d7 (revisable-memory:follow-edit &ten 4 5))
!(bind! &pair (revisable-memory:coded-archive log 1 (Fork (Leaf (Fork (Leaf 0) (Leaf 1))) (Leaf (Leaf 5))) (1 5)))
!(bind! &half (revisable-memory:retain-coded &pair 0))
!(d8 (revisable-memory:decide-kept 3 0 (Between 0 5) &half &pair 9))
!(d9 (let (RetainedCoded $code $edition $bits) &half (revisable-memory:kept-bounds (RetainedCoded $code $edition (maybe True)) 0)))
""", [
      ("d1", "an edit that leads above all numbers", "(Refused OutOfRange 10)"), ("d2", "an edit that leads below all numbers", "(Refused OutOfRange -7)"),
      ("d3", "an edit that is only known within bounds", "(Refused MalformedEdit (Between 1 2))"), ("d4", "an edit that is a word", "(Refused MalformedEdit two)"),
      ("d5", "a start that was refused is no state", "(Refused OutOfRange 10)"), ("d6", "a state that the follower never has", "(Refused MalformedState 8)"),
      ("d7", "an edit that is possible for one of the numbers", "7"),
      ("d8", "the edits leave the question open, and the bits that were read are told", "(Unsure (Between 1 6) (BitsUsed 2 1))"), ("d9", "a kept bit that is none", "(Refused NotABit Retained)"),
      ("b1", "bounds that cross", "(Refused BoundsCross 5 2)"), ("b2", "one bound only", "(Refused MalformedBounds (Between 2))"),
      ("b3", "a threshold that is a word", "(Refused MalformedThreshold x)"), ("b4", "a threshold that is a fraction", "(Refused MalformedThreshold 2.5)"),
      ("b5", "an open bound", "(Refused NotClosed Bounds)"), ("b6", "an edit that is no number", "(Refused MalformedBounds (Between 1 x))"),
      ("b7", "something else than bounds", "(Refused MalformedBounds (Unsure (Between 1 2)))"), ("b8", "no numbers at all", "(Refused NoFollower 0 1)"),
      ("b9", "a start that is no number of these", "(Refused OutOfRange 5)"), ("c1", "a tag of numbers", "(Between 0 1)"),
      ("c2", "a tag of something else", "(Refused NotANumber x)"), ("c3", "a threshold for something else", "(Refused NotANumber x)"),
      ("c4", "a value that is not there", "(Refused NoSuchValue 2)"), ("c5", "no archive when it is needed", "(Refused MalformedArchive NoArchive)"),
      ("c6", "an archive of another edition", "(Refused OtherArchive (Retained (Coded log (Fork (Leaf (Fork (Leaf 0) (Leaf 1))) (Leaf (Leaf x))) 2) 1) (Archive (Coded log (Fork (Leaf (Fork (Leaf 0) (Leaf 1))) (Leaf (Leaf x))) 2) 2))")])


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cetta", type=Path, required=True)
    ap.add_argument("--receipt", type=Path, default=None)
    args = ap.parse_args()
    cetta = args.cetta.resolve(strict=True)

    test_hygiene_and_epistemic_taxonomy(cetta)
    test_incremental_lifecycle_policies_and_erasure(cetta)
    test_b1_b2_executable_coders_and_cross_process_packet(cetta)
    test_identifier_is_no_answer(cetta)
    test_acts_need_the_receiver(cetta)
    test_what_erasure_leaves(cetta)
    test_random_erasures(cetta)
    test_exact_recovery_and_codes(cetta)
    test_random_histories(cetta)
    test_codes_for_weights(cetta)
    test_coded_archives(cetta)
    test_coded_refusals_and_forms(cetta)
    test_numbers_within_bounds(cetta)

    total = len(LOG)
    passed = total - len(FAILS)
    summary = f"revisable-memory-service: {passed}/{total} passed, {len(FAILS)} failed"
    print(summary)
    LOG.append(summary)
    if args.receipt:
        args.receipt.write_text("\n".join(LOG) + "\n")
    sys.exit(0 if not FAILS else 1)


if __name__ == "__main__":
    main()
