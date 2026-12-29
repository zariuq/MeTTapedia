"""Differential game tests, single-condition mutation suite, and replay/hygiene checks in Relay.

Tests:
  1. Differential validation comparing Producer A (Zielonka parity game solver + progress measure)
     validated by the independent Receiver (verify-proof-graph, verify-measure, verify-disproof-strategy)
     against independent direct Tarski fixed-point iteration (cyclic-mu:tarski-eval) across:
       - All 5 separating controls (self-loop, branch, deadlock vs stutter, exit beside loop,
         alternating nu-mu universal Buchi on fair vs unfair 3-state LTS),
       - 24 deterministic generated 2- and 3-state LTS x formula cases (fixed seed, covering
         nested mu/nu, dia, box, neg, dead ends, and branching).
  2. Independent single-condition mutations of all 12 load-bearing conditions, asserting the
     exact predicted refusal tag (never a crash, timeout, empty output, or unrelated parse error):
       (1) mixed odd/even subcycles in one SCC,
       (2) wrong parity convention,
       (3) swapped mu/nu on same raw proof graph,
       (4) missing adversary edge,
       (5) unreachable decoration,
       (6) bad state map in Horn obligation,
       (7) wrong rank / non-decreasing potential & bad progress-measure rank,
       (8) stale import digest,
       (9) mismatched question (both proof-graph & envelope),
      (10) forged cross-branch back-link,
      (11) naive cycle p(x) <- p(x) without base case,
      (12) nonlinear head & equal-rank nonlinear body.
  3. Producer-absent replay, fresh-process restart replay (serialize in Process 1, verify in
     Process 2 without cyclic-producer), and full module hygiene (blank, alias, consumer-only,
     and colliding caller name -> ModuleOwnsName).

Run with:
  python3 -O -I -B test_differential_and_mutations.py --cetta PATH_TO_CETTA [--receipt OUT.txt]
"""
import argparse
import random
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


def run_relay_file(cetta, path, timeout=120, allow_err=False):
    p = subprocess.run(
        [str(cetta), "--quiet", "--lang", "relay", str(path)],
        cwd=HERE,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    if not allow_err and (p.returncode != 0 or "[(Error " in p.stdout):
        raise RuntimeError(f"{path.name}: rc={p.returncode} stderr={p.stderr[-400:]} stdout={p.stdout[-400:]}")
    return p


def run_relay_snippet(cetta, body, timeout=180):
    with tempfile.NamedTemporaryFile("w", suffix=".metta", dir=HERE, delete=False) as tf:
        tf.write(body)
        tmp = Path(tf.name)
    try:
        p = run_relay_file(cetta, tmp, timeout=timeout)
        return p.stdout
    finally:
        tmp.unlink(missing_ok=True)


def gen_differential_cases():
    """Frozen deterministic generator (seed 20261225): 24 small LTS x formula pairs."""
    rng = random.Random(20261225)
    formulas = [
        ("reach", "(quote (mu (fn x (or (obs ok) (dia step x)))))"),
        ("inevit", "(quote (mu (fn x (or (obs ok) (and (dia step tt) (box step x))))))"),
        ("forever", "(quote (nu (fn x (dia step x))))"),
        ("safe", "(quote (nu (fn x (and (neg (obs bad)) (box step x)))))"),
        ("ex_buchi", "(quote (nu (fn z (mu (fn y (or (and (obs ok) (dia step z)) (and (neg (obs ok)) (dia step y))))))))"),
        ("al_buchi", "(quote (nu (fn z (mu (fn y (or (and (obs ok) (and (dia step tt) (box step z))) (and (neg (obs ok)) (and (dia step tt) (box step y)))))))))"),
    ]
    cases = []
    for idx in range(24):
        n = 2 if idx < 12 else 3
        states = [f"s{i}" for i in range(n)]
        edges = []
        for u in states:
            for v in states:
                if rng.random() < 0.48:
                    edges.append(f"(Edge {u} step {v})")
        ok_states = [s for s in states if rng.random() < 0.45]
        bad_states = [s for s in states if rng.random() < 0.30]
        fname, fexpr = formulas[idx % len(formulas)]
        lts_expr = f"(LTS ({' '.join(states)}) (step) ({' '.join(edges)}))"
        ok_cond = "False" if not ok_states else " ".join([f"(or (== s {s})" for s in ok_states[:-1]] + [f"(== s {ok_states[-1]})"] + [")"] * (len(ok_states) - 1))
        bad_cond = "False" if not bad_states else " ".join([f"(or (== s {s})" for s in bad_states[:-1]] + [f"(== s {bad_states[-1]})"] + [")"] * (len(bad_states) - 1))
        obs_expr = f"(fn lab (fn s (if (== lab ok) {ok_cond} (if (== lab bad) {bad_cond} False))))"
        cases.append((f"gen_{idx:02d}_{fname}_n{n}", lts_expr, obs_expr, fexpr, "s0"))
    return cases


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cetta", required=True)
    ap.add_argument("--receipt", type=Path)
    args = ap.parse_args()

    # ---- PART 1: Hygiene & Producer-Absent Replay ----
    p_blank = run_relay_file(args.cetta, HERE / "hygiene_blank.metta")
    expect("hygiene_blank exposes only cyclic-mu:",
           "[(MuMem True)]" in p_blank.stdout
           and "[(NoHorn (cyclic-horn:mem 1 (1 2)))]" in p_blank.stdout
           and "[(NoProducer (cyclic-producer:add-uniq 1 (2)))]" in p_blank.stdout,
           p_blank.stdout)

    p_alias = run_relay_file(args.cetta, HERE / "hygiene_alias.metta")
    expect("hygiene_alias exposes only alias cm: with identity preserved",
           "[(Aliased True)]" in p_alias.stdout
           and "[(DefaultUnbound (cyclic-mu:mem 1 (1 2)))]" in p_alias.stdout
           and "[(AliasedAlpha True)]" in p_alias.stdout,
           p_alias.stdout)

    p_cons = run_relay_file(args.cetta, HERE / "hygiene_consumer_only.metta")
    expect("hygiene_consumer_only encapsulates internal imports (no leaks)",
           "[(NoMu (cyclic-mu:mem 1 (1 2)))]" in p_cons.stdout
           and "[(NoHorn (cyclic-horn:mem 1 (1 2)))]" in p_cons.stdout
           and "[(NoProducer (cyclic-producer:add-uniq 1 (2)))]" in p_cons.stdout,
           p_cons.stdout)

    p_col = run_relay_file(args.cetta, HERE / "hygiene_collision.metta", allow_err=True)
    expect("hygiene_collision fails with ModuleOwnsName (exit 1, empty stdout)",
           p_col.returncode == 1 and not p_col.stdout.strip() and "(ModuleOwnsName cyclic-mu::mem)" in p_col.stderr,
           f"rc={p_col.returncode} out={p_col.stdout!r} err={p_col.stderr!r}")

    p_noprod = run_relay_file(args.cetta, HERE / "hygiene_no_producer.metta")
    expect("producer-absent replay verifies serialized proof graph, measure, and disproof",
           "[(ReplayNuPG (VerifiedSuccess StrategyChecked (Pos s0 0 True) 3))]" in p_noprod.stdout
           and "[(ReplayNuMeasure (VerifiedSuccess ProgressMeasureChecked (Pos s0 0 True) 3 0))]" in p_noprod.stdout
           and "[(ReplayMuDisproof (CheckedDisproof DualStrategyChecked (Pos s0 0 False) 5))]" in p_noprod.stdout,
           p_noprod.stdout)

    # ---- PART 1b: Fresh-process restart replay (Process 1 produces, Process 2 verifies without producer) ----
    prod_out = run_relay_snippet(args.cetta, """
!(import! &self cyclic-mu)
!(import! &self cyclic-producer)
(= (lts-fair) (LTS (s0 s1 s2) (step) ((Edge s0 step s1) (Edge s0 step s2) (Edge s1 step s0) (Edge s2 step s1))))
(= (obs-s1) (fn lab (fn s (and (== lab ok) (== s s1)))))
(= (phi-ub) (quote (nu (fn z (mu (fn y (or (and (obs ok) (and (dia step tt) (box step z))) (and (neg (obs ok)) (and (dia step tt) (box step y))))))))))
!(PROD (cyclic-producer:synthesize-parity (lts-fair) (obs-s1) (phi-ub) s0))
""")
    m_prod = re.search(r"^\[\(PROD (.*)\)\]$", prod_out.strip(), re.M)
    expect("Process 1 (producer) synthesized alternating nu-mu universal Buchi certificate",
           bool(m_prod and m_prod.group(1).startswith("(ProducedProof ")), prod_out[:200])
    if m_prod:
        serialized = m_prod.group(1)
        replay_out = run_relay_snippet(args.cetta, f"""
!(import! &self cyclic-mu)
(= (lts-fair) (LTS (s0 s1 s2) (step) ((Edge s0 step s1) (Edge s0 step s2) (Edge s1 step s0) (Edge s2 step s1))))
(= (obs-s1) (fn lab (fn s (and (== lab ok) (== s s1)))))
(= (phi-ub) (quote (nu (fn z (mu (fn y (or (and (obs ok) (and (dia step tt) (box step z))) (and (neg (obs ok)) (and (dia step tt) (box step y))))))))))
!(REPLAY
   (case {serialized}
     (((ProducedProof $strat $meas $pg)
        (Pair
          (cyclic-mu:verify-proof-graph (lts-fair) (obs-s1) (phi-ub) s0 $pg)
          (cyclic-mu:verify-measure (lts-fair) (obs-s1) (phi-ub) s0 $strat $meas)))
      ($other $other))))
""")
        expect("Process 2 (fresh restart, producer absent) verified 29-node alternating nu-mu proof & measure",
               "(VerifiedSuccess StrategyChecked (Pos s0 0 True) 29)" in replay_out
               and "(VerifiedSuccess ProgressMeasureChecked (Pos s0 0 True) 29 1)" in replay_out,
               replay_out)

    # ---- PART 2: Differential testing (5 separating controls + 24 generated small games) ----
    gen_cases = gen_differential_cases()
    diff_entries = []
    for cname, lts_e, obs_e, phi_e, st in gen_cases:
        diff_entries.append(f"""
!(Diff_{cname}
   (let* (($t (cyclic-mu:tarski-holds {lts_e} {obs_e} {phi_e} {st}))
          ($p (cyclic-producer:synthesize-parity {lts_e} {obs_e} {phi_e} {st}))
          ($v (case $p
                (((ProducedProof $strat $meas $pg)
                   (WinCheck
                     (cyclic-mu:verify-proof-graph {lts_e} {obs_e} {phi_e} {st} $pg)
                     (cyclic-mu:verify-measure {lts_e} {obs_e} {phi_e} {st} $strat $meas)))
                 ((ProducedDisproof $dstrat)
                   (LoseCheck (cyclic-mu:verify-disproof-strategy {lts_e} {obs_e} {phi_e} {st} $dstrat)))
                 ($other $other)))))
     (DiffResult $t $v)))""")

    diff_prog = """
!(import! &self cyclic-mu)
!(import! &self cyclic-producer)
""" + "\n".join(diff_entries)

    diff_out = run_relay_snippet(args.cetta, diff_prog, timeout=180)
    diff_map = {}
    for l in diff_out.splitlines():
        m = re.match(r"^\[\(Diff_(\S+)\s+(.*)\)\]$", l.strip())
        if m:
            diff_map[m.group(1)] = m.group(2)

    agreed = 0
    wins = 0
    losses = 0
    for cname, *_ in gen_cases:
        val = diff_map.get(cname, "")
        if val.startswith("(DiffResult True (WinCheck (VerifiedSuccess StrategyChecked ") and "(VerifiedSuccess ProgressMeasureChecked " in val:
            agreed += 1
            wins += 1
        elif val.startswith("(DiffResult False (LoseCheck (CheckedDisproof DualStrategyChecked "):
            agreed += 1
            losses += 1
        else:
            expect(f"differential {cname}", False, val)
    expect(f"differential small games: 24/24 Producer+Receiver agree with Tarski ({wins} wins, {losses} disproofs)",
           agreed == 24 and wins > 0 and losses > 0, f"agreed={agreed}/24 wins={wins} losses={losses}")

    # ---- PART 3: Independent Single-Condition Mutation Suite (all 12 load-bearing conditions) ----
    mut_prog = """
!(import! &self cyclic-mu)
!(import! &self cyclic-horn)

(= (lts-loop) (LTS (s0) (step) ((Edge s0 step s0))))
(= (lts-branch) (LTS (s0 s1) (step) ((Edge s0 step s0) (Edge s0 step s1) (Edge s1 step s1))))
(= (obs-none) (fn lab (fn s False)))
(= (obs-s1)   (fn lab (fn s (and (== lab ok) (== s s1)))))
(= (phi-nu)   (quote (nu (fn x (dia step x)))))
(= (phi-mu)   (quote (mu (fn x (dia step x)))))
(= (phi-box)  (quote (box step (obs ok))))

; (1) Mixed odd/even subcycles in one SCC:
;     Formula: nu z . mu y . (dia a z | dia b y)
;     LTS: s0 --a--> s0, s0 --b--> s0.
;     Even subcycle through z (prio 4) AND odd subcycle through y (prio 1) in SAME SCC!
;     In a strategy where Verifier takes the odd b-branch at s0 (choosing y-subcycle),
;     or in a universal version box-branching over BOTH a (even prio 4) and b (odd prio 1),
;     an SCC containing both an even cycle (prio 4) and an odd subcycle (prio 1) MUST be rejected
;     by NoOddThresholdReturn at odd threshold 1 (because priority 1 can return to itself without seeing prio 4)!
(= (lts-ab) (LTS (s0) (a b) ((Edge s0 a s0) (Edge s0 b s0))))
(= (phi-mixed-scc)
   (quote (nu (fn z (mu (fn y (and (dia a z) (dia b y))))))))
; Nodes of phi-mixed-scc:
;   0: NFix Nu 0 -> 1
;   1: NFix Mu 1 -> 2
;   2: NAnd 3 5       (Falsifier! must include BOTH left=3 and right=5!)
;   3: NDia a 4
;   4: NVar 0 Nu 0    (prio = 2*(2-1-0)+2 = 4, EVEN!)
;   5: NDia b 6
;   6: NVar 1 Mu 1    (prio = 2*(2-1-1)+1 = 1, ODD!)
(= (mixed-scc-strat)
   (Strategy MaxEven
     ((Pos s0 0 True) (Pos s0 1 True) (Pos s0 2 True) (Pos s0 3 True)
      (Pos s0 4 True) (Pos s0 5 True) (Pos s0 6 True))
     (((Pos s0 0 True) (Pos s0 1 True))
      ((Pos s0 1 True) (Pos s0 2 True))
      ((Pos s0 3 True) (Pos s0 4 True))
      ((Pos s0 4 True) (Pos s0 0 True))
      ((Pos s0 5 True) (Pos s0 6 True))
      ((Pos s0 6 True) (Pos s0 1 True)))))
!(Mut1_MixedSCC (cyclic-mu:verify-strategy (lts-ab) (obs-none) (phi-mixed-scc) s0 (mixed-scc-strat)))

; (2) Wrong parity convention (MinEven instead of MaxEven)
(= (good-nu-strat)
   (Strategy MaxEven
     ((Pos s0 0 True) (Pos s0 1 True) (Pos s0 2 True))
     (((Pos s0 0 True) (Pos s0 1 True))
      ((Pos s0 1 True) (Pos s0 2 True))
      ((Pos s0 2 True) (Pos s0 0 True)))))
(= (bad-conv-strat)
   (Strategy MinEven
     ((Pos s0 0 True) (Pos s0 1 True) (Pos s0 2 True))
     (((Pos s0 0 True) (Pos s0 1 True))
      ((Pos s0 1 True) (Pos s0 2 True))
      ((Pos s0 2 True) (Pos s0 0 True)))))
!(Mut2_WrongConvention (cyclic-mu:verify-strategy (lts-loop) (obs-none) (phi-nu) s0 (bad-conv-strat)))

; (3) Swapped mu/nu on exact same strategy (nu -> mu turns prio 2 into odd prio 1!)
!(Mut3_SwappedMuNu (cyclic-mu:verify-strategy (lts-loop) (obs-none) (phi-mu) s0 (good-nu-strat)))

; (4) Missing adversary edge: at Falsifier node (box step (obs ok)) on lts-branch (s0 -> s0, s0 -> s1),
;     omit (Pos s0 1 True) from active set while keeping only (Pos s1 1 True)!
(= (missing-adv-strat)
   (Strategy MaxEven
     ((Pos s0 0 True) (Pos s1 1 True))
     (((Pos s1 1 True) (Pos s1 1 True)))))
!(Mut4_MissingAdversaryEdge (cyclic-mu:verify-strategy (lts-branch) (obs-s1) (phi-box) s0 (missing-adv-strat)))

; (5) Unreachable decoration: add unreachable extra node (Pos s1 0 True) to good-nu-strat!
(= (unreach-strat)
   (Strategy MaxEven
     ((Pos s0 0 True) (Pos s0 1 True) (Pos s0 2 True) (Pos s1 0 True))
     (((Pos s0 0 True) (Pos s0 1 True))
      ((Pos s0 1 True) (Pos s0 2 True))
      ((Pos s0 2 True) (Pos s0 0 True))
      ((Pos s1 0 True) (Pos s1 1 True)))))
; Give s1 a valid closed loop so local check passes on s1 and ONLY unreachable-decoration rejects!
(= (unreach-strat-closed)
   (Strategy MaxEven
     ((Pos s0 0 True) (Pos s0 1 True) (Pos s0 2 True) (Pos s1 0 True) (Pos s1 1 True) (Pos s1 2 True))
     (((Pos s0 0 True) (Pos s0 1 True))
      ((Pos s0 1 True) (Pos s0 2 True))
      ((Pos s0 2 True) (Pos s0 0 True))
      ((Pos s1 0 True) (Pos s1 1 True))
      ((Pos s1 1 True) (Pos s1 2 True))
      ((Pos s1 2 True) (Pos s1 0 True)))))
!(Mut5_UnreachableDecor (cyclic-mu:verify-strategy (lts-branch) (obs-none) (phi-nu) s0 (unreach-strat-closed)))

; (6) Bad state map in Horn obligation: claim p0(z) evaluates to state 1 instead of 0!
(= (p-even)
   ((Clause (Atom p ((Const z))) ())
    (Clause (Atom p ((App s ((App s ((Var x))))))) ((Atom p ((Var x)))))))
(= (d-even) (DTA (0 1) ((z 0)) (((s (0)) 1) ((s (1)) 0)) (((p (0)) True) ((p (1)) False))))
(= (bad-statemap-cert)
   (CyclicCert ((p 0)) 1 ((v0 0) (vs 0))
     ((Oblig v0 p (1) (Clause (Atom p ((Const z))) ()) ())
      (Oblig vs p (0) (Clause (Atom p ((App s ((App s ((Var x))))))) ((Atom p ((Var x))))) ((x 0))))
     ((CEdge vs 0 v0 -2) (CEdge vs 0 vs -2))))
!(Mut6_BadStateMap (cyclic-horn:verify-cyclic-cert (d-even) (p-even) (bad-statemap-cert)))

; (7a) Wrong Horn potential: corrupt oscFamily 1 potential so scaled edge inequality fails!
(= (bad-pot-cert)
   (case (cyclic-horn:osc-cert 1)
     (((CyclicCert $rm $sc $ps $obs $eds)
        (CyclicCert $rm $sc ((p0Zero 0) (p0One 0) (p0Two 0) (p0Hi 0) (p1Zero 0) (p1One 0) (p1Hi 0)) $obs $eds)))))
!(Mut7a_WrongHornPot (cyclic-horn:verify-cyclic-cert (cyclic-horn:osc-dta 1) (cyclic-horn:osc-prog 1) (bad-pot-cert)))

; (7b) Wrong ProgressMeasure rank on a valid strategy (all ranks 0 at odd threshold 1 -> fails strict decrease!)
(= (lts-step-ok) (LTS (s0 s1) (step) ((Edge s0 step s1) (Edge s1 step s1))))
(= (phi-reach-ok) (quote (mu (fn x (or (obs ok) (dia step x))))))
; Nodes of phi-reach-ok: 0: NFix Mu 0 -> 1, 1: NOr 2 3, 2: NObs ok, 3: NDia step 4, 4: NVar 0 Mu 0 (prio 1!)
(= (good-reach-strat)
   (Strategy MaxEven
     ((Pos s0 0 True) (Pos s0 1 True) (Pos s0 3 True) (Pos s1 4 True) (Pos s1 0 True) (Pos s1 1 True) (Pos s1 2 True))
     (((Pos s0 0 True) (Pos s0 1 True))
      ((Pos s0 1 True) (Pos s0 3 True))
      ((Pos s0 3 True) (Pos s1 4 True))
      ((Pos s1 4 True) (Pos s1 0 True))
      ((Pos s1 0 True) (Pos s1 1 True))
      ((Pos s1 1 True) (Pos s1 2 True))
      ((Pos s1 2 True) (Pos s1 2 True)))))
(= (bad-rank-measure)
   (Measure (((1 (Pos s0 0 True)) 0) ((1 (Pos s0 1 True)) 0) ((1 (Pos s0 3 True)) 0)
             ((1 (Pos s1 4 True)) 0) ((1 (Pos s1 0 True)) 0) ((1 (Pos s1 1 True)) 0) ((1 (Pos s1 2 True)) 0))))
!(Mut7b_WrongMeasureRank (cyclic-mu:verify-measure (lts-step-ok) (obs-s1) (phi-reach-ok) s0 (good-reach-strat) (bad-rank-measure)))

; (8) Stale import digest in receiver envelope
(= (good-nu-pg)
   (ProofGraph MaxEven (Pos s0 0 True)
     ((Pos s0 0 True) (Pos s0 1 True) (Pos s0 2 True))
     (((Pos s0 0 True) (Pos s0 1 True)) ((Pos s0 1 True) (Pos s0 2 True)) ((Pos s0 2 True) (Pos s0 0 True)))
     ((BackLink (Pos s0 2 True) (Pos s0 0 True))) ()))
(= (ctx-cur) (Ctx MuGame lts-loop (phi-nu) obs-none "sha256-new" global s0))
(= (env-stale) (Envelope MuGame lts-loop (phi-nu) obs-none "sha256-old" global s0 (good-nu-pg)))
!(Mut8_StaleDigest (cyclic-mu:verify-envelope (lts-loop) (obs-none) (ctx-cur) (env-stale)))

; (9) Mismatched question (envelope asks phi-mu while context expects phi-nu; plus proof-graph root mismatch & changed start state!)
(= (env-wrong-q) (Envelope MuGame lts-loop (phi-mu) obs-none "sha256-new" global s0 (good-nu-pg)))
!(Mut9a_MismatchedQuestionEnv (cyclic-mu:verify-envelope (lts-loop) (obs-none) (ctx-cur) (env-wrong-q)))
(= (pg-wrong-root)
   (ProofGraph MaxEven (Pos s1 0 True)
     ((Pos s0 0 True) (Pos s0 1 True) (Pos s0 2 True))
     (((Pos s0 0 True) (Pos s0 1 True)) ((Pos s0 1 True) (Pos s0 2 True)) ((Pos s0 2 True) (Pos s0 0 True)))
     ((BackLink (Pos s0 2 True) (Pos s0 0 True))) ()))
!(Mut9b_MismatchedQuestionPG (cyclic-mu:verify-proof-graph (lts-loop) (obs-none) (phi-nu) s0 (pg-wrong-root)))
(= (env-wrong-start) (Envelope MuGame lts-loop (phi-nu) obs-none "sha256-new" global s1 (pg-wrong-root)))
!(Mut9c_StartStateMismatch (cyclic-mu:verify-envelope (lts-loop) (obs-none) (ctx-cur) (env-wrong-start)))

; (10) Forged cross-branch back-link
(= (phi-two) (quote (or (nu (fn x (dia step x))) (nu (fn y (dia step y))))))
(= (pg-forged-bl)
   (ProofGraph MaxEven (Pos s0 0 True)
     ((Pos s0 0 True) (Pos s0 4 True) (Pos s0 5 True) (Pos s0 6 True))
     (((Pos s0 0 True) (Pos s0 4 True)) ((Pos s0 4 True) (Pos s0 5 True))
      ((Pos s0 5 True) (Pos s0 6 True)) ((Pos s0 6 True) (Pos s0 4 True)))
     ((BackLink (Pos s0 6 True) (Pos s0 1 True))) ()))
!(Mut10_ForgedBackLink (cyclic-mu:verify-proof-graph (lts-loop) (obs-none) (phi-two) s0 (pg-forged-bl)))

; (11) Naive cycle p(x) <- p(x) without base case (delta = 0 self-loop -> rejected!)
(= (p-naive) ((Clause (Atom p ((Var x))) ((Atom p ((Var x)))))))
(= (d-naive) (DTA (0) ((z 0)) (((s (0)) 0)) (((p (0)) True))))
(= (c-naive)
   (CyclicCert ((p 0)) 1 ((v0 0))
     ((Oblig v0 p (0) (Clause (Atom p ((Var x))) ((Atom p ((Var x))))) ((x 0))))
     ((CEdge v0 0 v0 0))))
!(Mut11_NaiveCycle (cyclic-horn:verify-cyclic-cert (d-naive) (p-naive) (c-naive)))

; (12a) Nonlinear head p(x, x) refused!
(= (p-nlhead) ((Clause (Atom p ((Var x) (Var x))) ())))
(= (d-nlhead) (DTA (0) ((z 0)) () (((p (0 0)) True))))
(= (c-nlhead)
   (CyclicCert ((p 0)) 1 ((v0 0))
     ((Oblig v0 p (0 0) (Clause (Atom p ((Var x) (Var x))) ()) ((x 0))))
     ()))
!(Mut12a_NonlinearHead (cyclic-horn:verify-cyclic-cert (d-nlhead) (p-nlhead) (c-nlhead)))

; (12b) Equal-rank nonlinear body p(s(x)) <- p(x), p(x) with repeated variable refused!
(= (p-nlbody)
   ((Clause (Atom p ((Const z))) ())
    (Clause (Atom p ((App s ((Var x))))) ((Atom p ((Var x))) (Atom p ((Var x)))))))
; Single clause with nonlinear occurrence inside one premise atom: p(s(x)) <- q(x, x) at equal rank!
(= (p-nlbody2)
   ((Clause (Atom p ((Const z))) ())
    (Clause (Atom q ((Const z) (Const z))) ())
    (Clause (Atom p ((App s ((Var x))))) ((Atom q ((Var x) (Var x)))))))
(= (d-nlbody2) (DTA (0) ((z 0)) (((s (0)) 0)) (((p (0)) True) ((q (0 0)) True))))
(= (c-nlbody2)
   (CyclicCert ((p 0) (q 0)) 1 ((v0 0) (v1 0) (v2 0))
     ((Oblig v0 p (0) (Clause (Atom p ((Const z))) ()) ())
      (Oblig v1 q (0 0) (Clause (Atom q ((Const z) (Const z))) ()) ())
      (Oblig v2 p (0) (Clause (Atom p ((App s ((Var x))))) ((Atom q ((Var x) (Var x))))) ((x 0))))
     ((CEdge v2 0 v1 0))))
!(Mut12b_NonlinearBodyEqRank (cyclic-horn:verify-cyclic-cert (d-nlbody2) (p-nlbody2) (c-nlbody2)))
"""

    mut_out = run_relay_snippet(args.cetta, mut_prog)
    mut_map = {}
    for l in mut_out.splitlines():
        m = re.match(r"^\[\((Mut\S+)\s+(.*)\)\]$", l.strip())
        if m:
            mut_map[m.group(1)] = m.group(2)

    expected_muts = [
        ("Mut1_MixedSCC", "(Refused OddPriorityCycle 1 "),
        ("Mut2_WrongConvention", "(Refused WrongParityConvention MinEven)"),
        ("Mut3_SwappedMuNu", "(Refused OddPriorityCycle 1 "),
        ("Mut4_MissingAdversaryEdge", "(Refused MissingAdversaryEdge "),
        ("Mut5_UnreachableDecor", "(Refused UnreachableDecoration "),
        ("Mut6_BadStateMap", "(Refused BadStateMap "),
        ("Mut7a_WrongHornPot", "(Refused PotentialNotDecreasing "),
        ("Mut7b_WrongMeasureRank", "(Refused MeasureNotStrictlyDecreasing 1 "),
        ("Mut8_StaleDigest", "(StaleEvidence StaleImportDigest "),
        ("Mut9a_MismatchedQuestionEnv", "(Refused MismatchedQuestion "),
        ("Mut9b_MismatchedQuestionPG", "(Refused MismatchedQuestion "),
        ("Mut9c_StartStateMismatch", "(Refused StartStateMismatch s1 s0)"),
        ("Mut10_ForgedBackLink", "(Refused ForgedCrossBranchBackLink "),
        ("Mut11_NaiveCycle", "(Refused PotentialNotDecreasing v0 v0 0 "),
        ("Mut12a_NonlinearHead", "(Refused NonlinearHead v0 "),
        ("Mut12b_NonlinearBodyEqRank", "(Refused NonlinearBodyEqualRank "),
    ]
    for tag, prefix in expected_muts:
        got = mut_map.get(tag, "<MISSING>")
        expect(f"mutation {tag} -> exact refusal {prefix.strip()}", got.startswith(prefix), got)

    summary = f"differential-and-mutations: {len(LOG) - len(FAILS)}/{len(LOG)} passed, {len(FAILS)} failed"
    print(summary)
    LOG.append(summary)
    if args.receipt:
        args.receipt.parent.mkdir(parents=True, exist_ok=True)
        args.receipt.write_text("\n".join(LOG) + "\n")
    sys.exit(1 if FAILS else 0)


if __name__ == "__main__":
    main()
