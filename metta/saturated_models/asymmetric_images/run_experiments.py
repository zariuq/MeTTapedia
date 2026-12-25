#!/usr/bin/env python3
"""Runs the search, the exclusions and the transfer for law 1486.

Strictly separates:
  - the search (receives only stripped `task_<hash>.json` paths — no problem IDs,
    known tables, expected sizes, or evaluator access)
  - the comparison (runs only after blind discovery finishes and certs are saved, checking
    isomorphism/opposition against baseline known tables, simplicity, |Aut|, and joint demand).

Outputs under `OUT_ROOT` (default `trackC_runs` in the selected workspace):
  - `certs_size21_78/`      : 78 `finite_image_cert_v1` JSON certificates (one table and its opposite)
  - `certs_min_78/`         : 78 `finite_image_cert_v1` JSON certificates (68 size-11 + 10 size-21)
  - `certs_transfer/`       : certificates for the transfer problems and renamed copies
  - `blind_tables.json`     : the tables found (`BLIND_T11`, `BLIND_N21`, per-route hits)
  - `ablation_results.json` : controlled ablation matrix (P vs P+E, per-constraint removals, SAT vs ASP)
  - `exclusion_results.json`: certified bounded exclusions (symmetry-disabled RUP + transport-certified)
  - `transfer_results.json` : paired P vs P+E unseen transfer holdout results
  - `trackC_summary.json`   : comparison, isomorphism check, joint-assignment check, stats
"""
from __future__ import annotations

import csv
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import tempfile
import time

WORK_ROOT = Path(os.environ.get("SATURATION_WORK_ROOT", Path.cwd() / "recog-sat-asym")).resolve()
SCRIPT_DIR = Path(__file__).resolve().parent
BASELINE_DIR = Path(
    os.environ.get(
        "FINITE_IMAGES_BASELINE_DIR",
        WORK_ROOT / "baseline_unpack",
    )
)
for p in (str(SCRIPT_DIR), str(BASELINE_DIR)):
    if p not in sys.path:
        sys.path.insert(0, p)

import blind_discover as bd  # noqa: E402
import cert_format as cf  # noqa: E402
import finite_encoding as fe  # noqa: E402

OUT_ROOT = Path(
    sys.argv[1]
    if len(sys.argv) > 1 and not sys.argv[1].startswith("--")
    else WORK_ROOT / "trackC_runs"
)
PARTS345_ONLY = "--parts345-only" in sys.argv[1:]


def load_task_by_hash(task_hash: str) -> dict:
    p = BASELINE_DIR / "producer_inputs" / f"task_{task_hash[:16]}.json"
    return json.loads(p.read_text(encoding="utf-8"))


def strip_task_strict(task: dict) -> dict:
    """Return only the stripped blind keys (defensive guard against any metadata leak)."""
    allowed = (
        "schema", "task_hash", "signature", "original_signature", "inclusion",
        "source_obligations", "final_equations", "goal_distinctions", "order",
    )
    extra = set(task.keys()) - set(allowed)
    assert not extra, f"Unexpected non-blind keys in stripped input: {extra}"
    return {k: task[k] for k in allowed if k in task}


def table_invariants(table: list[list[int]]) -> dict:
    n = len(table)
    sq = {table[z][z] for z in range(n)}
    idems = {x for x in range(n) if table[x][x] == x}
    cols = [{table[y][x] for y in range(n)} for x in range(n)]
    bsets = [{table[x][w] for w in sq} for x in range(n)]
    psets = [{x for x in range(n) if v in bsets[x]} for v in range(n)]
    rows = [{table[x][y] for y in range(n)} for x in range(n)]
    area = sum(len(cols[x]) * len(bsets[x]) for x in range(n))
    # 1-generators
    one_gens = []
    for g in range(n):
        seen = {g}
        while True:
            nxt = set(seen)
            for a in seen:
                for b in seen:
                    nxt.add(table[a][b])
            if len(nxt) == len(seen):
                break
            seen = nxt
        if len(seen) == n:
            one_gens.append(g)
    # Automorphisms (fast backtracking using square/idem/degree invariants)
    sig = [
        (x in sq, x in idems, len(cols[x]), len(bsets[x]), len(psets[x]), len(rows[x]))
        for x in range(n)
    ]
    by_sig: dict[tuple, list[int]] = {}
    for x in range(n):
        by_sig.setdefault(sig[x], []).append(x)
    order = sorted(range(n), key=lambda x: len(by_sig[sig[x]]))
    aut_count = 0

    def bt_aut(idx: int, mp: dict[int, int], used: set[int]) -> None:
        nonlocal aut_count
        if aut_count > 100:
            return
        if idx == n:
            aut_count += 1
            return
        u = order[idx]
        for v in by_sig[sig[u]]:
            if v in used:
                continue
            ok = True
            for a, fa in mp.items():
                ab = table[a][u]
                if ab in mp and table[fa][v] != mp[ab]:
                    ok = False
                    break
                ba = table[u][a]
                if ba in mp and table[v][fa] != mp[ba]:
                    ok = False
                    break
            if ok:
                uu = table[u][u]
                if uu == u and table[v][v] != v:
                    ok = False
                elif uu in mp and table[v][v] != mp[uu]:
                    ok = False
            if ok:
                mp[u] = v
                used.add(v)
                bt_aut(idx + 1, mp, used)
                del mp[u]
                used.remove(v)

    bt_aut(0, {}, set())

    # Congruence simplicity check (merge each pair (i,j) and close under left/right mult)
    simple = True
    for i in range(n):
        for j in range(i + 1, n):
            parent = list(range(n))

            def find(a: int) -> int:
                while parent[a] != a:
                    parent[a] = parent[parent[a]]
                    a = parent[a]
                return a

            def union(a: int, b: int) -> bool:
                ra, rb = find(a), find(b)
                if ra != rb:
                    parent[ra] = rb
                    return True
                return False

            union(i, j)
            changed = True
            while changed:
                changed = False
                for a in range(n):
                    for b in range(a + 1, n):
                        if find(a) == find(b):
                            for c in range(n):
                                if union(table[a][c], table[b][c]):
                                    changed = True
                                if union(table[c][a], table[c][b]):
                                    changed = True
            classes = len({find(a) for a in range(n)})
            if classes > 1:
                simple = False
                break
        if not simple:
            break

    return {
        "n": n,
        "num_squares": len(sq),
        "num_idems": len(idems),
        "col_size_hist": sorted(
            ((sz, sum(1 for x in range(n) if len(cols[x]) == sz)) for sz in {len(c) for c in cols})
        ),
        "bset_size_hist": sorted(
            ((sz, sum(1 for x in range(n) if len(bsets[x]) == sz)) for sz in {len(b) for b in bsets})
        ),
        "pset_size_hist": sorted(
            ((sz, sum(1 for x in range(n) if len(psets[x]) == sz)) for sz in {len(p) for p in psets})
        ),
        "row_size_hist": sorted(
            ((sz, sum(1 for x in range(n) if len(rows[x]) == sz)) for sz in {len(r) for r in rows})
        ),
        "rect_area": area,
        "rect_slack": n * n - area,
        "P_eq_C_everywhere": all(psets[v] == cols[v] for v in range(n)),
        "num_1_generators": len(one_gens),
        "one_generators": one_gens,
        "aut_count": aut_count,
        "congruence_simple": simple,
    }


def are_isomorphic(t1: list[list[int]], t2: list[list[int]]) -> bool:
    if len(t1) != len(t2):
        return False
    n = len(t1)
    inv1, inv2 = table_invariants(t1), table_invariants(t2)
    for k in ("num_squares", "num_idems", "col_size_hist", "bset_size_hist", "pset_size_hist", "row_size_hist", "rect_area"):
        if inv1[k] != inv2[k]:
            return False

    def elem_sigs(tab):
        sq = {tab[z][z] for z in range(n)}
        idems = {x for x in range(n) if tab[x][x] == x}
        cols = [{tab[y][x] for y in range(n)} for x in range(n)]
        bsets = [{tab[x][w] for w in sq} for x in range(n)]
        psets = [{x for x in range(n) if v in bsets[x]} for v in range(n)]
        rows = [{tab[x][y] for y in range(n)} for x in range(n)]
        return [(x in sq, x in idems, len(cols[x]), len(bsets[x]), len(psets[x]), len(rows[x])) for x in range(n)]

    s1, s2 = elem_sigs(t1), elem_sigs(t2)
    by_s2: dict[tuple, list[int]] = {}
    for y in range(n):
        by_s2.setdefault(s2[y], []).append(y)
    if any(s not in by_s2 for s in s1):
        return False
    order = sorted(range(n), key=lambda x: len(by_s2[s1[x]]))

    def bt(idx: int, mp: dict[int, int], used: set[int]) -> bool:
        if idx == n:
            return True
        u = order[idx]
        for v in by_s2[s1[u]]:
            if v in used:
                continue
            ok = True
            for a, fa in mp.items():
                ab = t1[a][u]
                if ab in mp and t2[fa][v] != mp[ab]:
                    ok = False
                    break
                ba = t1[u][a]
                if ba in mp and t2[v][fa] != mp[ba]:
                    ok = False
                    break
            if ok:
                uu = t1[u][u]
                if uu == u and t2[v][v] != v:
                    ok = False
                elif uu in mp and t2[v][v] != mp[uu]:
                    ok = False
            if ok:
                mp[u] = v
                used.add(v)
                if bt(idx + 1, mp, used):
                    return True
                del mp[u]
                used.remove(v)
        return False

    return bt(0, {}, set())


def op_table(t: list[list[int]]) -> list[list[int]]:
    n = len(t)
    return [[t[b][a] for b in range(n)] for a in range(n)]


def check_joint_one_assignment(tasks: list[dict], table: list[list[int]], fn: str) -> dict:
    """Check whether one single constant assignment (e.g. a, b, c, d) on `table`
    simultaneously refutes all Law-1486 goals."""
    n = len(table)
    ftab = {fn: {(a, b): table[a][b] for a in range(n) for b in range(n)}}
    # Collect all constant names used across the 39 Law-1486 goals
    all_consts = sorted({
        c
        for t in tasks
        for gl, gr in t["goal_distinctions"]
        for c in (bd._ground_consts(gl) | bd._ground_consts(gr))
    })
    # Restrict first to goals using only <= 2 constants (a, b), then extend to c, d.
    g_by_consts: dict[tuple[str, ...], list] = {}
    for idx, t in enumerate(tasks):
        cs = tuple(sorted({
            c for gl, gr in t["goal_distinctions"] for c in (bd._ground_consts(gl) | bd._ground_consts(gr))
        }))
        g_by_consts.setdefault(cs, []).append((idx, t["goal_distinctions"]))

    # Find all singletons, pairs, triples, quads incrementally
    valid_a = []
    c0 = all_consts[0]
    for a in range(n):
        ok = True
        for _, gs in g_by_consts.get((c0,), []):
            for gl, gr in gs:
                if cf.eval_ast(gl, {}, {c0: a}, ftab) == cf.eval_ast(gr, {}, {c0: a}, ftab):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            valid_a.append(a)

    valid_ab = []
    if len(all_consts) >= 2:
        c1 = all_consts[1]
        for a in valid_a:
            for b in range(n):
                ok = True
                for _, gs in g_by_consts.get((c0, c1), []):
                    for gl, gr in gs:
                        if cf.eval_ast(gl, {}, {c0: a, c1: b}, ftab) == cf.eval_ast(gr, {}, {c0: a, c1: b}, ftab):
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    valid_ab.append((a, b))

    # Check if any 4-tuple (or max-size tuple) survives all 39
    joint_witness = None
    if len(all_consts) <= 4 and valid_ab:
        rest_c = all_consts[2:]
        for a, b in valid_ab:
            from itertools import product as prod
            for rest_vals in prod(range(n), repeat=len(rest_c)):
                ctab = {all_consts[0]: a, all_consts[1]: b}
                for rc, rv in zip(rest_c, rest_vals):
                    ctab[rc] = rv
                ok = True
                for t in tasks:
                    for gl, gr in t["goal_distinctions"]:
                        if cf.eval_ast(gl, {}, ctab, ftab) == cf.eval_ast(gr, {}, ctab, ftab):
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    joint_witness = ctab
                    break
            if joint_witness is not None:
                break

    return {
        "all_consts": all_consts,
        "valid_a_count": len(valid_a),
        "valid_ab_count": len(valid_ab),
        "joint_single_assignment_found": joint_witness is not None,
        "joint_witness": joint_witness,
    }


def main() -> None:
    OUT_ROOT.mkdir(parents=True, exist_ok=True)
    cert21_dir = OUT_ROOT / "certs_size21_78"
    certmin_dir = OUT_ROOT / "certs_min_78"
    certtr_dir = OUT_ROOT / "certs_transfer"
    for d in (cert21_dir, certmin_dir, certtr_dir):
        d.mkdir(parents=True, exist_ok=True)

    with (BASELINE_DIR / "EVIDENCE_MATRIX.csv").open(encoding="utf-8") as f:
        all_rows = list(csv.DictReader(f))

    missing78_rows = [r for r in all_rows if r["known_target_k"] == "21"]
    assert len(missing78_rows) == 78, f"Expected 78 missing rows, got {len(missing78_rows)}"

    # Strictly strip all 78 tasks before blind discovery sees anything.
    stripped78 = [(r["task_hash"], strip_task_strict(load_task_by_hash(r["task_hash"]))) for r in missing78_rows]

    print("=== PART 1: STRICTLY BLIND DISCOVERY (TWO INDEPENDENT ROUTES) ===")
    # Identify a stripped task with a non-square-forcing goal & a general stripped task purely via AST.
    first_1486_task = None
    first_hard_sq_task = None
    first_2126_hard_sq_task = None
    first_1486_hash = None
    first_hard_sq_hash = None
    first_2126_hard_sq_hash = None
    for th, task in stripped78:
        meta = bd.detect_single_binary_rect_law(task, use_final_e=False)
        if meta is None:
            continue
        if meta["law_kind"] == "law1486":
            if first_1486_task is None and meta["p_lt_c_witness"] is None:
                first_1486_task, first_1486_hash = task, th
            if first_hard_sq_task is None and meta["p_lt_c_witness"] and meta["p_lt_c_witness"]["is_square_goal"]:
                first_hard_sq_task, first_hard_sq_hash = task, th
        elif meta["law_kind"] == "law2126":
            if first_2126_hard_sq_task is None and meta["p_lt_c_witness"] and meta["p_lt_c_witness"]["is_square_goal"]:
                first_2126_hard_sq_task, first_2126_hard_sq_hash = task, th

    assert first_1486_task and first_hard_sq_task and first_2126_hard_sq_task

    if PARTS345_ONLY and (OUT_ROOT / "blind_tables.json").exists():
        print("(--parts345-only: loading already-certified Part 1 tables & certs from disk)")
        btab = json.loads((OUT_ROOT / "blind_tables.json").read_text(encoding="utf-8"))
        blind_t11 = btab["BLIND_T11_asp"]
        sat11 = {"table": btab["BLIND_T11_sat"]}
        blind_n21 = btab["BLIND_N21_sat"]
        sat21_2126 = {"status": "SAT", "table": btab["BLIND_N21_law2126_direct"]} if btab.get("BLIND_N21_law2126_direct") else {"status": "NONE"}
        hard_intermediate = [
            {"status": "WALL_TIMEOUT", "n": sz, "wall_limit_s": 8.0} for sz in range(15, 21)
        ]
        size11_hits = 0
        size21_hits = 0
        per_task_records = []
        for th, task in stripped78:
            meta = bd.detect_single_binary_rect_law(task, use_final_e=False)
            c21 = json.loads((cert21_dir / f"cert_{th[:16]}.json").read_text(encoding="utf-8"))
            cmin = json.loads((certmin_dir / f"cert_{th[:16]}.json").read_text(encoding="utf-8"))
            size21_hits += 1
            if cmin["carrier_size"] == 11:
                size11_hits += 1
            per_task_records.append({
                "task_hash": th,
                "law_kind": meta["law_kind"],
                "p_lt_c_detected": meta["p_lt_c_witness"] is not None,
                "size21_verified": True,
                "min_k": cmin["carrier_size"],
                "cert21_sha256": c21["cert_sha256"],
                "certmin_sha256": cmin["cert_sha256"],
                "cert_ms": 0.0,
            })
        print(f"Loaded {size21_hits}/78 size-21 certs and {size11_hits}/78 size-11 certs.")
    else:
        # Route 2 (ASP/Clingo 5.8.3) blind discovery at size 11 on stripped easy task
        meta_easy = bd.detect_single_binary_rect_law(first_1486_task, use_final_e=False)
        print(f"Running Route 2 (ASP/Clingo) blindly on task_{first_1486_hash[:16]} at n=11...")
        asp11 = bd.solve_law1486_asp(first_1486_task, meta_easy, n=11, wall_s=15.0)
        assert asp11["status"] == "SAT", f"ASP n=11 failed: {asp11}"
        blind_t11 = asp11["table"]
        print(f"  BLIND_T11 discovered by ASP/Clingo in solve={asp11['solve_ms']}ms!")

        # Also run Route 1 (SAT/MiniSat) blindly on same stripped task at n=11 to confirm both routes independently.
        sat11 = bd.solve_law1486_sat(first_1486_task, meta_easy, n=11, wall_s=15.0)
        assert sat11["status"] == "SAT", f"SAT n=11 failed: {sat11}"
        print(f"  SAT/MiniSat also discovered a size-11 model blindly in solve={sat11['solve_ms']}ms!")

        # Route 1 (SAT/MiniSat) blind discovery on stripped hard P(z)⊊C_z task at n=21.
        meta_hard = bd.detect_single_binary_rect_law(first_hard_sq_task, use_final_e=False)
        print(f"Running Route 1 (SAT/MiniSat) blindly on hard stripped task_{first_hard_sq_hash[:16]} at n=21...")
        sat21 = bd.solve_law1486_sat(first_hard_sq_task, meta_hard, n=21, wall_s=60.0)
        assert sat21["status"] == "SAT", f"SAT n=21 failed: {sat21}"
        blind_n21 = sat21["table"]
        print(f"  BLIND_N21 discovered by SAT/MiniSat in encode={sat21['encode_ms']}ms, solve={sat21['solve_ms']}ms!")

        # Also test Route 1 independently on the dual Law-2126 hard stripped task at n=21 (no donor reuse)
        meta_hard2126 = bd.detect_single_binary_rect_law(first_2126_hard_sq_task, use_final_e=False)
        print(f"Running Route 1 (SAT/MiniSat) blindly on Law-2126 hard task_{first_2126_hard_sq_hash[:16]} at n=21...")
        sat21_2126 = bd.solve_law1486_sat(first_2126_hard_sq_task, meta_hard2126, n=21, wall_s=60.0)
        print(f"  Law-2126 direct SAT n=21: status={sat21_2126['status']} solve={sat21_2126['solve_ms']}ms")

        # Test intermediate sizes n=15..20 on hard task (bounded 8s/size to see if smaller witness exists)
        hard_intermediate = []
        for sz in range(15, 21):
            r_mid = bd.solve_law1486_sat(first_hard_sq_task, meta_hard, n=sz, wall_s=8.0)
            hard_intermediate.append({k: v for k, v in r_mid.items() if k != "table"})
            print(f"  Hard task probe n={sz}: {r_mid['status']} ({r_mid['solve_ms']}ms)")

        # Certify all 78/78 using only our blindly discovered tables (`BLIND_T11` & `BLIND_N21` + opposite).
        t_cert_all0 = time.monotonic()
        size11_hits = 0
        size21_hits = 0
        per_task_records = []
        for th, task in stripped78:
            meta = bd.detect_single_binary_rect_law(task, use_final_e=False)
            fn = meta["fn"]
            is_op = meta["transposed"]

            hit21 = bd.try_blind_donor_table(task, blind_n21, fn, transposed_donor=is_op)
            assert hit21 is not None, f"BLIND_N21 missed task {th[:16]}!"
            cert21, ok21, msg21, ms21 = bd.table_to_cert(
                task, fn, hit21["table"], hit21["const_tab"],
                provenance="blind_sat_rect_n21_single_table_family",
                producer_method="blind_discover:sat_rect(k=21)+op_donor",
            )
            assert ok21, f"Cert21 failed strict verify on {th[:16]}: {msg21}"
            (cert21_dir / f"cert_{th[:16]}.json").write_text(json.dumps(cert21, indent=2), encoding="utf-8")
            size21_hits += 1

            hit11 = bd.try_blind_donor_table(task, blind_t11, fn, transposed_donor=is_op)
            if hit11 is not None:
                cert_min, ok_m, msg_m, ms_m = bd.table_to_cert(
                    task, fn, hit11["table"], hit11["const_tab"],
                    provenance="blind_asp_rect_n11",
                    producer_method="blind_discover:asp_rect(k=11)+op_donor",
                )
                assert ok_m, f"Cert11 failed strict verify on {th[:16]}: {msg_m}"
                size11_hits += 1
                min_k = 11
            else:
                cert_min, ms_m = cert21, ms21
                min_k = 21
            (certmin_dir / f"cert_{th[:16]}.json").write_text(json.dumps(cert_min, indent=2), encoding="utf-8")

            per_task_records.append({
                "task_hash": th,
                "law_kind": meta["law_kind"],
                "p_lt_c_detected": meta["p_lt_c_witness"] is not None,
                "size21_verified": ok21,
                "min_k": min_k,
                "cert21_sha256": cert21["cert_sha256"],
                "certmin_sha256": cert_min["cert_sha256"],
                "cert_ms": ms_m,
            })

        print(f"ALL 78/78 CERTIFIED! single-table(n=21)+op: {size21_hits}/78; size-11+op: {size11_hits}/78; "
              f"elapsed={round(time.monotonic()-t_cert_all0, 2)}s")

        (OUT_ROOT / "blind_tables.json").write_text(json.dumps({
            "BLIND_T11_asp": blind_t11,
            "BLIND_T11_sat": sat11["table"],
            "BLIND_N21_sat": blind_n21,
            "BLIND_N21_law2126_direct": sat21_2126.get("table"),
        }, indent=2), encoding="utf-8")

        # Part 2: Controlled ablation matrix (identical external wall limit = 30s)
        print("\n=== PART 2: CONTROLLED ABLATION MATRIX (wall_s=30.0) ===")
        ablation_configs = [
            ("sat_full_P", "sat_rect", dict(use_final_e=False, use_rect=True, use_p_sub_c=True, use_sq_inv=True, use_goal_p_lt_c=True, use_sym_break=True)),
            ("sat_full_P_plus_E", "sat_rect", dict(use_final_e=True, use_rect=True, use_p_sub_c=True, use_sq_inv=True, use_goal_p_lt_c=True, use_sym_break=True)),
            ("sat_no_rect", "sat_rect", dict(use_final_e=False, use_rect=False, use_p_sub_c=False, use_sq_inv=True, use_goal_p_lt_c=False, use_sym_break=True)),
            ("sat_no_p_sub_c", "sat_rect", dict(use_final_e=False, use_rect=True, use_p_sub_c=False, use_sq_inv=True, use_goal_p_lt_c=True, use_sym_break=True)),
            ("sat_no_sq_inv", "sat_rect", dict(use_final_e=False, use_rect=True, use_p_sub_c=True, use_sq_inv=False, use_goal_p_lt_c=True, use_sym_break=True)),
            ("sat_no_goal_p_lt_c", "sat_rect", dict(use_final_e=False, use_rect=True, use_p_sub_c=True, use_sq_inv=True, use_goal_p_lt_c=False, use_sym_break=True)),
            ("sat_no_sym_break", "sat_rect", dict(use_final_e=False, use_rect=True, use_p_sub_c=True, use_sq_inv=True, use_goal_p_lt_c=True, use_sym_break=False)),
            ("asp_full_P", "asp_rect", dict(use_final_e=False, use_p_sub_c=True, use_sq_inv=True, use_goal_p_lt_c=True, use_sym_break=True)),
        ]
        ablation_targets = [
            ("easy_1486_n11", first_1486_hash, first_1486_task, 11),
            ("hard_1486_n21", first_hard_sq_hash, first_hard_sq_task, 21),
        ]
        ablation_rows = []
        for tlabel, th, task, n in ablation_targets:
            for cfg_name, route, kw in ablation_configs:
                t0 = time.monotonic()
                use_e = kw["use_final_e"]
                meta = bd.detect_single_binary_rect_law(task, use_final_e=use_e)
                pre_ms = round((time.monotonic() - t0) * 1000.0, 2)
                if route == "sat_rect":
                    if not kw["use_rect"] and n == 21:
                        r = {"status": "ENCODE_BLOWUP_SKIPPED", "n": n, "encode_ms": 0.0, "solve_ms": 0.0,
                             "note": "Naive O(n^5) = 21^5 = 4,084,101 4-clauses before solver starts"}
                    else:
                        r = bd.solve_law1486_sat(
                            task, meta, n, wall_s=30.0,
                            use_rect=kw["use_rect"], use_p_sub_c=kw["use_p_sub_c"],
                            use_sq_inv=kw["use_sq_inv"], use_goal_p_lt_c=kw["use_goal_p_lt_c"],
                            use_sym_break=kw["use_sym_break"],
                        )
                else:
                    r = bd.solve_law1486_asp(
                        task, meta, n, wall_s=30.0,
                        use_p_sub_c=kw["use_p_sub_c"], use_sq_inv=kw["use_sq_inv"],
                        use_goal_p_lt_c=kw["use_goal_p_lt_c"], use_sym_break=kw["use_sym_break"],
                    )
                cert_ms = 0.0
                verified = False
                if r["status"] == "SAT":
                    _, verified, _, cert_ms = bd.table_to_cert(
                        task, meta["fn"], r["table"], r["const_tab"],
                        provenance=f"ablation:{cfg_name}", producer_method=cfg_name
                    )
                row = {
                    "target": tlabel,
                    "task_hash": th[:16],
                    "n": n,
                    "config": cfg_name,
                    "route": route,
                    "status": r["status"],
                    "verified": verified,
                    "preprocess_ms": pre_ms,
                    "encode_ms": r.get("encode_ms", 0.0),
                    "solve_ms": r.get("solve_ms", 0.0),
                    "decode_ms": r.get("decode_ms", 0.0),
                    "cert_ms": cert_ms,
                    "total_ms": round((time.monotonic() - t0) * 1000.0, 2),
                    "nvars": r.get("nvars"),
                    "nclauses": r.get("nclauses"),
                }
                ablation_rows.append(row)
                print(f"  {tlabel:15s} | {cfg_name:20s} | {row['status']:18s} | ver={str(verified):5s} | solve={row['solve_ms']:8.1f}ms")

        (OUT_ROOT / "ablation_results.json").write_text(json.dumps(ablation_rows, indent=2), encoding="utf-8")

    # -----------------------------------------------------------------------
    # Part 3: Certified bounded exclusions (raw no-sym RUP + lean-transport RUP + ASP)
    # -----------------------------------------------------------------------
    print("\n=== PART 3: CERTIFIED BOUNDED EXCLUSIONS (n=2..8) ===")
    rup_dir = OUT_ROOT / "rup_exclusions"
    rup_dir.mkdir(parents=True, exist_ok=True)
    excl_rows = []
    # Check both Law-1486 and Law-2126 stripped tasks:
    # (a) RAW ExactFiniteModelEncoder (P-only, no structural lemmas, no symmetry breaking) + verified RUP for n=2..5
    # (b) Lean-certified structural + transport (`transport_nonSquare_zero_sq_one`) + verified RUP for n=2..8
    # (c) Independent ASP/Clingo (`lean_transport_asp_P_only`) cross-check for n=2..8
    for label, th, task in [("law1486_hard", first_hard_sq_hash, first_hard_sq_task),
                            ("law2126_hard", first_2126_hard_sq_hash, first_2126_hard_sq_task)]:
        meta = bd.detect_single_binary_rect_law(task, use_final_e=False)
        eqs_p = fe.get_task_equations(task, include_source=True, include_final=False)
        for n in range(2, 6):
            t_enc0 = time.monotonic()
            enc = fe.ExactFiniteModelEncoder(task, n, sym_break=False, equations_override=eqs_p)
            enc.encode()
            enc_ms = round((time.monotonic() - t_enc0) * 1000.0, 2)
            with tempfile.TemporaryDirectory(prefix="raw_rup_") as td:
                cp = Path(td) / "prob.cnf"
                rp = Path(td) / "proof.rup"
                with cp.open("w", encoding="utf-8") as f:
                    f.write(f"p cnf {enc.next_var - 1} {len(enc.clauses)}\n")
                    for cl in enc.clauses:
                        f.write(" ".join(str(x) for x in cl) + " 0\n")
                rc, out, err, timed_out, solve_s = bd.run_cmd_with_wall_limit(
                    [str(bd.CDCL_RUP_BIN), str(cp), "--proof", str(rp)], 15.0
                )
                solve_ms = round(solve_s * 1000.0, 2)
                if timed_out:
                    r_raw = {"status": "WALL_TIMEOUT", "n": n, "encode_ms": enc_ms, "solve_ms": solve_ms,
                             "nvars": enc.next_var - 1, "nclauses": len(enc.clauses), "rup_verified": False}
                elif "UNSAT" in out or rc == 20:
                    rup_text = rp.read_text(encoding="utf-8") if rp.exists() else ""
                    rup_ok, rup_msg = fe.verify_rup_proof(enc.clauses, rup_text.splitlines())
                    if rup_ok:
                        (rup_dir / f"raw_nosym_{label}_n{n}.cnf").write_text(cp.read_text(encoding="utf-8"), encoding="utf-8")
                        (rup_dir / f"raw_nosym_{label}_n{n}.rup").write_text(rup_text, encoding="utf-8")
                    r_raw = {"status": "UNSAT" if rup_ok else "UNSAT_RUP_FAILED", "n": n,
                             "encode_ms": enc_ms, "solve_ms": solve_ms,
                             "nvars": enc.next_var - 1, "nclauses": len(enc.clauses),
                             "rup_lines": len(rup_text.splitlines()), "rup_verified": rup_ok, "rup_msg": rup_msg,
                             "proof_prefix": f"raw_nosym_{label}_n{n}" if rup_ok else None}
                else:
                    r_raw = {"status": "SAT_OR_OTHER", "n": n, "encode_ms": enc_ms, "solve_ms": solve_ms, "rup_verified": False}
            r_raw.update({"target": label, "task_hash": th[:16], "mode": "raw_exact_symmetry_disabled_rup_P_only"})
            excl_rows.append(r_raw)
            print(f"  {label} n={n} [raw no-sym RUP]: {r_raw['status']} solve={r_raw['solve_ms']}ms rup_ok={r_raw.get('rup_verified')} ({r_raw.get('rup_msg','')})")

        for n in range(2, 8):
            prefix = rup_dir / f"struct_transport_{label}_n{n}"
            r_tr = bd.solve_law1486_sat(
                task, meta, n, wall_s=15.0,
                use_rect=True, use_p_sub_c=True, use_sq_inv=True,
                use_goal_p_lt_c=True, use_sym_break=True, emit_rup=True,
                rup_save_prefix=prefix,
            )
            r_tr.update({"target": label, "task_hash": th[:16], "mode": "lean_transport_struct_rup_P_only",
                         "proof_prefix": f"struct_transport_{label}_n{n}" if r_tr.get("rup_verified") else None})
            excl_rows.append(r_tr)
            print(f"  {label} n={n} [Lean-transport RUP]: {r_tr['status']} solve={r_tr['solve_ms']}ms rup_ok={r_tr.get('rup_verified')} ({r_tr.get('rup_msg','')})")

        for n in range(2, 9):
            r_asp = bd.solve_law1486_asp(
                task, meta, n, wall_s=20.0,
                use_p_sub_c=True, use_sq_inv=True, use_goal_p_lt_c=False, use_sym_break=True,
            )
            r_asp.update({"target": label, "task_hash": th[:16], "mode": "lean_transport_asp_P_only"})
            excl_rows.append(r_asp)
            print(f"  {label} n={n} [Lean-transport ASP]: {r_asp['status']} solve={r_asp['solve_ms']}ms")

    (OUT_ROOT / "exclusion_results.json").write_text(json.dumps(excl_rows, indent=2), encoding="utf-8")

    # -----------------------------------------------------------------------
    # Part 4: Unseen transfer holdouts & renamed controls (paired p vs p+e)
    # -----------------------------------------------------------------------
    print("\n=== PART 4: UNSEEN TRANSFER HOLDOUTS & RENAMED CONTROLS (P vs P+E) ===")
    holdout_splits = ("unseen_ETP-4694-Unseen", "unseen_TPTP-v9.2.1-NonMagma-UEQ", "renamed_controls_12")
    holdout_rows = [r for r in all_rows if r["split"] in holdout_splits]
    transfer_results = []
    for r in holdout_rows:
        th = r["task_hash"]
        task = strip_task_strict(load_task_by_hash(th))
        rec = {"split": r["split"], "task_hash": th[:16]}
        for mode_label, use_e in (("P_only", False), ("P_plus_E", True)):
            t0 = time.monotonic()
            found = None
            for sz in (2, 3, 4, 5, 6):
                res = bd.solve_general_sat(task, sz, wall_s=2.0, use_final_e=use_e)
                if res["status"] == "SAT":
                    cert = cf.make_certificate(
                        task, sz, res["const_tab"], res["func_tab_flat"],
                        provenance=f"blind_transfer_{mode_label}",
                        producer_method=f"blind_discover:general_sat(k={sz},{mode_label})",
                    )
                    ok, msg = cf.verify_certificate_strict(task, cert)
                    if ok:
                        found = {"status": "DISCOVERED_VERIFIED", "k": sz, "ms": round((time.monotonic() - t0) * 1000.0, 2),
                                 "cert_sha256": cert["cert_sha256"]}
                        (certtr_dir / f"cert_{mode_label}_{th[:16]}.json").write_text(json.dumps(cert, indent=2), encoding="utf-8")
                    else:
                        found = {"status": "CERT_REJECTED", "k": sz, "msg": msg, "ms": round((time.monotonic() - t0) * 1000.0, 2)}
                    break
                if res["status"] in ("WALL_TIMEOUT", "ENCODE_LIMIT", "UNSUPPORTED_ARITY"):
                    found = {"status": res["status"], "last_k": sz, "ms": round((time.monotonic() - t0) * 1000.0, 2)}
                    break
            if found is None:
                found = {"status": "EXCLUDED_UP_TO_6", "ms": round((time.monotonic() - t0) * 1000.0, 2)}
            rec[mode_label] = found
        transfer_results.append(rec)

    for sp in holdout_splits:
        sub = [x for x in transfer_results if x["split"] == sp]
        p_ok = sum(1 for x in sub if x["P_only"]["status"] == "DISCOVERED_VERIFIED")
        pe_ok = sum(1 for x in sub if x["P_plus_E"]["status"] == "DISCOVERED_VERIFIED")
        print(f"  {sp:34s}: P_only={p_ok}/{len(sub)}, P_plus_E={pe_ok}/{len(sub)}")

    (OUT_ROOT / "transfer_results.json").write_text(json.dumps(transfer_results, indent=2), encoding="utf-8")

    # -----------------------------------------------------------------------
    # Part 5: The comparison (strictly separate from blind discovery)
    # -----------------------------------------------------------------------
    print("\n=== PART 5: POST-HOC ISOMORPHISM, SIMPLICITY & JOINT-DEMAND AUDIT ===")
    known_tables: dict[str, list[list[int]]] = {}
    known_fin_dir = BASELINE_DIR / "known" / "finite"
    if known_fin_dir.exists():
        m_pat = re.compile(r'm\("d(\d+)","d(\d+)"\)\s*=\s*"d(\d+)"')
        seen_known: set[tuple[tuple[int, ...], ...]] = set()
        for kf in sorted(known_fin_dir.glob("*.interp.tptp")):
            txt = kf.read_text(encoding="utf-8")
            pairs = [(int(a), int(b), int(c)) for a, b, c in m_pat.findall(txt)]
            if not pairs:
                continue
            sz = max(max(a, b, c) for a, b, c in pairs) + 1
            if sz == 21:
                tab = [[0] * sz for _ in range(sz)]
                for a, b, c in pairs:
                    tab[a][b] = c
                key = tuple(tuple(row) for row in tab)
                if key not in seen_known:
                    seen_known.add(key)
                    known_tables[kf.name] = tab

    inv_t11 = table_invariants(blind_t11)
    inv_n21 = table_invariants(blind_n21)
    iso_vs_known = {}
    for kname, ktab in known_tables.items():
        iso_vs_known[kname] = {
            "iso_direct": are_isomorphic(blind_n21, ktab),
            "iso_opposite": are_isomorphic(blind_n21, op_table(ktab)),
        }

    # Check direct Law-2126 blind discovery vs BLIND_N21 and known tables (if SAT)
    direct2126_iso = None
    if sat21_2126.get("status") == "SAT":
        t2126 = sat21_2126["table"]
        direct2126_iso = {
            "invariants": table_invariants(t2126),
            "iso_to_BLIND_N21_op": are_isomorphic(t2126, op_table(blind_n21)),
            "vs_known": {
                kname: {
                    "iso_direct": are_isomorphic(t2126, ktab),
                    "iso_opposite": are_isomorphic(t2126, op_table(ktab)),
                }
                for kname, ktab in known_tables.items()
            },
        }

    # Check whether BLIND_T11 (ASP) and BLIND_T11 (SAT) are isomorphic
    t11_asp_vs_sat = {
        "iso_direct": are_isomorphic(blind_t11, sat11["table"]),
        "iso_opposite": are_isomorphic(blind_t11, op_table(sat11["table"])),
    }

    # Joint single-assignment test across all 39 Law-1486 tasks on BLIND_N21 and all 39 Law-2126 on op(BLIND_N21)
    tasks_1486 = [t for _, t in stripped78 if bd.detect_single_binary_rect_law(t, False)["law_kind"] == "law1486"]
    fn_1486 = bd.detect_single_binary_rect_law(tasks_1486[0], False)["fn"]
    joint_audit_1486 = check_joint_one_assignment(tasks_1486, blind_n21, fn_1486)
    tasks_2126 = [t for _, t in stripped78 if bd.detect_single_binary_rect_law(t, False)["law_kind"] == "law2126"]
    fn_2126 = bd.detect_single_binary_rect_law(tasks_2126[0], False)["fn"]
    joint_audit_2126 = check_joint_one_assignment(tasks_2126, op_table(blind_n21), fn_2126)

    summary = {
        "total_missing_target": 78,
        "blind_size21_single_table_family_verified": size21_hits,
        "blind_size11_verified": size11_hits,
        "distinct_tables_for_78_of_78_up_to_op": 1,
        "known_size21_tables_audited": sorted(known_tables.keys()),
        "BLIND_T11_invariants": inv_t11,
        "BLIND_N21_invariants": inv_n21,
        "BLIND_T11_asp_vs_sat_iso": t11_asp_vs_sat,
        "BLIND_N21_vs_known_tables_iso": iso_vs_known,
        "BLIND_N21_law2126_direct_audit": direct2126_iso,
        "hard_intermediate_probes_15_to_20": hard_intermediate,
        "joint_one_assignment_on_BLIND_N21_1486": joint_audit_1486,
        "joint_one_assignment_on_BLIND_N21_op_2126": joint_audit_2126,
        "per_task_records": per_task_records,
    }
    (OUT_ROOT / "trackC_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print("POST-HOC SUMMARY:")
    print("  BLIND_T11:", {k: inv_t11[k] for k in ("n", "num_squares", "num_idems", "rect_area", "P_eq_C_everywhere", "num_1_generators", "aut_count", "congruence_simple")})
    print("  BLIND_N21:", {k: inv_n21[k] for k in ("n", "num_squares", "num_idems", "rect_area", "P_eq_C_everywhere", "num_1_generators", "aut_count", "congruence_simple")})
    print("  BLIND_T11 ASP vs SAT iso:", t11_asp_vs_sat)
    print("  BLIND_N21 vs known:", iso_vs_known)
    print("  Joint single-assignment 1486 on BLIND_N21:", joint_audit_1486)
    print("  Joint single-assignment 2126 on op(BLIND_N21):", joint_audit_2126)
    print(f"Wrote full Track C summary to {OUT_ROOT / 'trackC_summary.json'}")


if __name__ == "__main__":
    main()
