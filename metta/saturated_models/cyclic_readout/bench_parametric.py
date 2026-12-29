"""Frozen parametric benchmark suite for cyclic_readout in Relay.

Measures:
  1. OscFamily(k) for k in {1, 2, 3, 4} and ground queries n in {1, 2, 4, 8, 16}:
       - Constant 7-vertex finite cyclic proof-graph size vs growing expanded derivation
         height (2n + 1) and ground term size ((k+1)*n + 1),
       - Cold vs warm verification times,
       - Receiver replay time vs full Producer C potential regeneration time,
       - Peak child RSS (KB).
  2. ModFamily(k) for k in {2, 3, 5, 7}: DTA size, cert size, replay vs regeneration.
  3. WideUniqueTree(W) for W in {4, 8, 16, 32} (explicit workload where graph sharing LOSES:
     zero reuse, cyclic certificate check adds overhead over direct 1-step fact check).
  4. Refusal workloads (mixed odd/even SCC, naive cycle, corrupted potential): retaining all
     denominators and measuring both useful successes and refusals.

Run with:
  python3 -O -I -B bench_parametric.py --cetta PATH_TO_CETTA [--json OUT.json]
"""
import argparse
import json
import resource
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent


def timed_relay(cetta, body, timeout=120):
    with tempfile.NamedTemporaryFile("w", suffix=".metta", dir=HERE, delete=False) as tf:
        tf.write(body)
        tmp = Path(tf.name)
    try:
        t0 = time.perf_counter()
        p = subprocess.run(
            [str(cetta), "--quiet", "--lang", "relay", str(tmp)],
            cwd=HERE,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        dt_ms = (time.perf_counter() - t0) * 1000.0
        if p.returncode != 0 or "[(Error " in p.stdout:
            raise RuntimeError(f"rc={p.returncode} stderr={p.stderr[-300:]} stdout={p.stdout[-300:]}")
        rss_kb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        return dt_ms, p.stdout.strip(), rss_kb
    finally:
        tmp.unlink(missing_ok=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cetta", required=True)
    ap.add_argument("--json", type=Path)
    args = ap.parse_args()

    results = {
        "schema": "cyclic-readout-bench/1",
        "osc_family": [],
        "osc_extraction_scaling": [],
        "mod_family": [],
        "wide_sharing_loses": [],
        "refusals": [],
        "denominators": {},
    }

    # 1. OscFamily(k) k in {1, 2, 3, 4}: cold, warm, replay vs producer regeneration
    for k in [1, 2, 3, 4]:
        replay_body = f"""
!(import! &self cyclic-horn)
!(R (cyclic-horn:verify-cyclic-cert (cyclic-horn:osc-dta {k}) (cyclic-horn:osc-prog {k}) (cyclic-horn:osc-cert {k})))
"""
        regen_body = f"""
!(import! &self cyclic-horn)
!(import! &self cyclic-producer)
!(G (case (cyclic-horn:osc-cert {k})
      (((CyclicCert $rm $sc $ps $obs $eds)
         (case (cyclic-producer:synthesize-cyclic-horn $rm $obs $eds)
           (((ProducedCyclicCert $c2)
              (cyclic-horn:verify-cyclic-cert (cyclic-horn:osc-dta {k}) (cyclic-horn:osc-prog {k}) $c2))
            ($other $other)))))))
"""
        cold_ms, out_cold, rss = timed_relay(args.cetta, replay_body)
        warm_ms, out_warm, rss = timed_relay(args.cetta, replay_body)
        regen_ms, out_regen, rss = timed_relay(args.cetta, regen_body)
        ok = ("(VerifiedSuccess CyclicCertChecked 7 7 1)" in out_cold
              and "(VerifiedSuccess CyclicCertChecked 7 7 1)" in out_warm
              and "(VerifiedSuccess CyclicCertChecked 7 7 8)" in out_regen)
        results["osc_family"].append({
            "k": k,
            "dta_states": 3 * k + 2,
            "proof_graph_nodes": 7,
            "proof_graph_edges": 7,
            "one_step_justified": False,
            "cold_replay_ms": round(cold_ms, 2),
            "warm_replay_ms": round(warm_ms, 2),
            "producer_regen_ms": round(regen_ms, 2),
            "peak_rss_kb": rss,
            "ok": ok,
        })

    # 1b. OscFamily(1) ground extraction scaling over n in {1, 2, 4, 8, 16}
    for n in [1, 2, 4, 8, 16]:
        ext_body = f"""
!(import! &self cyclic-horn)
!(E (case (cyclic-horn:extract-and-verify (cyclic-horn:osc-dta 1) (cyclic-horn:osc-prog 1) (cyclic-horn:osc-cert 1) (cyclic-horn:osc-query 1 {n}) 80)
      (((VerifiedSuccess ExtractedAndChecked $g $h $sz $d) (Ok $h $sz))
       ($other $other))))
"""
        dt_ms, out_e, rss = timed_relay(args.cetta, ext_body)
        expected_h = 2 * n + 1
        ok = f"(Ok {expected_h} {expected_h})" in out_e
        results["osc_extraction_scaling"].append({
            "k": 1,
            "n": n,
            "ground_term_depth": 2 * n,
            "proof_graph_nodes": 7,
            "expanded_deriv_height": expected_h,
            "expanded_deriv_size": expected_h,
            "extract_and_verify_ms": round(dt_ms, 2),
            "peak_rss_kb": rss,
            "ok": ok,
        })

    # 2. ModFamily(k) k in {2, 3, 5, 7}
    for k in [2, 3, 5, 7]:
        mod_hdr = f"""
(= (mod-prog) ((Clause (Atom p ((Const z))) ()) (Clause (Atom p ((cyclic-horn:iter-s {k} (Var x)))) ((Atom p ((Var x)))))))
(= (mod-fun $i) (if (>= $i {k}) () (cons-atom ((s ($i)) (cyclic-horn:mod (+ $i 1) {k})) (mod-fun (+ $i 1)))))
(= (mod-rel $i) (if (>= $i {k}) () (cons-atom ((p ($i)) (== $i 0)) (mod-rel (+ $i 1)))))
(= (mod-dta) (DTA (cyclic-horn:range 0 {k}) ((z 0)) (mod-fun 0) (mod-rel 0)))
(= (mod-cert) (CyclicCert ((p 0)) 1 ((v0 0) (vs 0)) ((Oblig v0 p (0) (Clause (Atom p ((Const z))) ()) ()) (Oblig vs p (0) (Clause (Atom p ((cyclic-horn:iter-s {k} (Var x)))) ((Atom p ((Var x))))) ((x 0)))) ((CEdge vs 0 v0 -{k}) (CEdge vs 0 vs -{k}))))
"""
        cold_ms, out_c, rss = timed_relay(args.cetta, "!(import! &self cyclic-horn)\n" + mod_hdr + "!(R (cyclic-horn:verify-cyclic-cert (mod-dta) (mod-prog) (mod-cert)))\n")
        warm_ms, out_w, rss = timed_relay(args.cetta, "!(import! &self cyclic-horn)\n" + mod_hdr + "!(R (cyclic-horn:verify-cyclic-cert (mod-dta) (mod-prog) (mod-cert)))\n")
        regen_ms, out_g, rss = timed_relay(
            args.cetta,
            "!(import! &self cyclic-horn)\n!(import! &self cyclic-producer)\n" + mod_hdr
            + "!(G (case (mod-cert) (((CyclicCert $rm $sc $ps $obs $eds) (case (cyclic-producer:synthesize-cyclic-horn $rm $obs $eds) (((ProducedCyclicCert $c2) (cyclic-horn:verify-cyclic-cert (mod-dta) (mod-prog) $c2)) ($o $o)))))))\n",
        )
        ok = "(VerifiedSuccess CyclicCertChecked 2 2 1)" in out_c and "(VerifiedSuccess CyclicCertChecked 2 2 3)" in out_g
        results["mod_family"].append({
            "k": k,
            "dta_states": k,
            "proof_graph_nodes": 2,
            "cold_replay_ms": round(cold_ms, 2),
            "warm_replay_ms": round(warm_ms, 2),
            "producer_regen_ms": round(regen_ms, 2),
            "peak_rss_kb": rss,
            "ok": ok,
        })

    # 3. Workload where sharing LOSES: WideUniqueTree(W) for W in {4, 8, 16, 32}
    #    Every predicate P_i has its own unique fact (zero sharing), so verifying the full
    #    cyclic certificate checks O(W^2) membership/closure overhead whereas verifying a single
    #    direct 1-step derivation takes O(W) scan.
    for w in [4, 8, 16, 32]:
        cyclic_body = f"""
!(import! &self cyclic-horn)
!(W (cyclic-horn:verify-cyclic-cert (cyclic-horn:wide-dta {w}) (cyclic-horn:wide-prog 0 {w}) (cyclic-horn:wide-cert {w})))
"""
        direct_body = f"""
!(import! &self cyclic-horn)
!(D (cyclic-horn:verify-deriv (cyclic-horn:wide-prog 0 {w}) (Atom (P 0) ((Const z))) (Deriv (Clause (Atom (P 0) ((Const z))) ()) () ())))
"""
        cyc_ms, out_cyc, rss = timed_relay(args.cetta, cyclic_body)
        dir_ms, out_dir, rss = timed_relay(args.cetta, direct_body)
        ok = f"(VerifiedSuccess CyclicCertChecked {w} 0 1)" in out_cyc and "(VerifiedSuccess DerivChecked " in out_dir
        results["wide_sharing_loses"].append({
            "width": w,
            "proof_graph_nodes": w,
            "direct_deriv_nodes": 1,
            "cyclic_cert_ms": round(cyc_ms, 2),
            "direct_deriv_ms": round(dir_ms, 2),
            "sharing_ratio_ms": round(cyc_ms / max(dir_ms, 0.01), 2),
            "peak_rss_kb": rss,
            "ok": ok,
        })

    # 4. Refusal benchmarks (retaining all denominators)
    refusal_specs = [
        ("naive_cycle_horn", "(Refused PotentialNotDecreasing ", """
!(import! &self cyclic-horn)
(= (p) ((Clause (Atom p ((Var x))) ((Atom p ((Var x)))))))
(= (d) (DTA (0) ((z 0)) (((s (0)) 0)) (((p (0)) True))))
(= (c) (CyclicCert ((p 0)) 1 ((v0 0)) ((Oblig v0 p (0) (Clause (Atom p ((Var x))) ((Atom p ((Var x))))) ((x 0)))) ((CEdge v0 0 v0 0))))
!(R (cyclic-horn:verify-cyclic-cert (d) (p) (c)))
"""),
        ("corrupted_osc1_pot", "(Refused PotentialNotDecreasing ", """
!(import! &self cyclic-horn)
!(R (case (cyclic-horn:osc-cert 1)
      (((CyclicCert $rm $sc $ps $obs $eds)
         (cyclic-horn:verify-cyclic-cert (cyclic-horn:osc-dta 1) (cyclic-horn:osc-prog 1)
           (CyclicCert $rm $sc ((p0Zero 0) (p0One 0) (p0Two 0) (p0Hi 0) (p1Zero 0) (p1One 0) (p1Hi 0)) $obs $eds))))))
"""),
        ("mixed_scc_parity", "(Refused OddPriorityCycle 1 ", """
!(import! &self cyclic-mu)
(= (lts-ab) (LTS (s0) (a b) ((Edge s0 a s0) (Edge s0 b s0))))
(= (obs-none) (fn lab (fn s False)))
(= (phi) (quote (nu (fn z (mu (fn y (and (dia a z) (dia b y))))))))
(= (st) (Strategy MaxEven
          ((Pos s0 0 True) (Pos s0 1 True) (Pos s0 2 True) (Pos s0 3 True) (Pos s0 4 True) (Pos s0 5 True) (Pos s0 6 True))
          (((Pos s0 0 True) (Pos s0 1 True)) ((Pos s0 1 True) (Pos s0 2 True))
           ((Pos s0 3 True) (Pos s0 4 True)) ((Pos s0 4 True) (Pos s0 0 True))
           ((Pos s0 5 True) (Pos s0 6 True)) ((Pos s0 6 True) (Pos s0 1 True)))))
!(R (cyclic-mu:verify-strategy (lts-ab) (obs-none) (phi) s0 (st)))
"""),
    ]
    for rname, prefix, rbody in refusal_specs:
        dt_ms, out_r, rss = timed_relay(args.cetta, rbody)
        ok = prefix in out_r
        results["refusals"].append({
            "name": rname,
            "expected_prefix": prefix.strip(),
            "refusal_ms": round(dt_ms, 2),
            "peak_rss_kb": rss,
            "ok": ok,
        })

    # Summary denominators
    all_groups = [
        ("osc_family", results["osc_family"]),
        ("osc_extraction_scaling", results["osc_extraction_scaling"]),
        ("mod_family", results["mod_family"]),
        ("wide_sharing_loses", results["wide_sharing_loses"]),
        ("refusals", results["refusals"]),
    ]
    tot_ok = 0
    tot_n = 0
    for gname, rows in all_groups:
        g_ok = sum(1 for r in rows if r["ok"])
        results["denominators"][gname] = {"passed": g_ok, "total": len(rows)}
        tot_ok += g_ok
        tot_n += len(rows)
    results["denominators"]["overall"] = {"passed": tot_ok, "total": tot_n}

    txt = json.dumps(results, indent=2)
    print(txt)
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(txt + "\n")
    sys.exit(0 if tot_ok == tot_n else 1)


if __name__ == "__main__":
    main()
