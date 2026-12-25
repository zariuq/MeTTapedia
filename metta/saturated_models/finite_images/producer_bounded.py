#!/usr/bin/env python3
"""
Producer A: Complete Fixed-Bound SAT Producer with Independently Verified RUP Exclusions.

Method :
- Exact propositional flattening encoding for arbitrary ranked signatures:
  constants (not necessarily distinct), arbitrary function arities (1, 2, 3, ...),
  repeated variables, ATP-introduced auxiliary symbols, every final equation and
  every lifted source obligation under every valuation, and all required goal pairs Δ.
- Distinguishes exact carrier size k from bounded exclusion (≤ K):
  bounded exclusion up to K requires verified RUP UNSAT proofs for every k ∈ {1, ..., K}
  with symmetry breaking strictly disabled.
- Calls the compiled C11 CDCL solver `cdcl_rup` (emitting RUP proofs for UNSAT).
- Independently verifies every RUP proof in pure Python before certifying an exclusion.
- Independently verifies every candidate model with `cert_format.verify_certificate_strict`
  (and shrinks to its generated subalgebra via BFS DAG) before accepting a hit.
- Includes a completely independent tiny brute-force enumerator for exhaustive
  differential cross-checking on small signatures.
"""

from __future__ import annotations

import itertools
import json
import subprocess
import tempfile
import time
from pathlib import Path
from research_paths import DATA, program
from typing import Any, Dict, List, Optional, Sequence, Tuple

from cert_format import (
    ast_vars,
    eval_ast,
    make_certificate,
    sha256_json,
    verify_certificate_strict,
)

HERE = Path(__file__).resolve().parent
CDCL_BIN = program("cdcl_rup")


from finite_encoding import ExactFiniteModelEncoder, get_task_equations, lift_ast, verify_rup_proof


def func_tab_flat_from_dense(
    functions: Sequence[Tuple[str, int]],
    k: int,
    dense_tables: Dict[str, List[int]],
) -> Dict[str, List[Dict[str, Any]]]:
    out: Dict[str, List[Dict[str, Any]]] = {}
    for fname, ar in functions:
        flat = dense_tables[fname]
        rows: List[Dict[str, Any]] = []
        for idx, tup in enumerate(itertools.product(range(k), repeat=ar)):
            rows.append({"args": list(tup), "val": flat[idx]})
        out[fname] = rows
    return out


# ---------------------------------------------------------------------------
# Subalgebra Shrinking (Guaranteed Generated Quotient of Size <= k)
# ---------------------------------------------------------------------------

def shrink_to_generated_subalgebra(
    constants: Sequence[str],
    functions: Sequence[Tuple[str, int]],
    k: int,
    const_interp: Dict[str, int],
    func_tables: Dict[str, List[int]],
) -> Tuple[int, Dict[str, int], Dict[str, List[int]]]:
    """Compute the Σ-generated subalgebra inside Fin k via BFS from constants."""
    if not constants:
        return k, const_interp, func_tables

    reached: set[int] = set()
    order: List[int] = []
    for c in sorted(constants):
        v = const_interp[c]
        if v not in reached:
            reached.add(v)
            order.append(v)

    changed = True
    while changed and len(reached) < k:
        changed = False
        snapshot = list(order)
        for fname, ar in functions:
            if ar == 0:
                continue
            tbl = func_tables[fname]
            for tup in itertools.product(snapshot, repeat=ar):
                idx = 0
                for x in tup:
                    idx = idx * k + x
                out = tbl[idx]
                if out not in reached:
                    reached.add(out)
                    order.append(out)
                    changed = True
                    if len(reached) == k:
                        break
            if len(reached) == k:
                break

    k_gen = len(order)
    relabel = {old: new for new, old in enumerate(order)}
    new_const = {c: relabel[v] for c, v in const_interp.items()}
    new_funcs: Dict[str, List[int]] = {}
    for fname, ar in functions:
        old_tbl = func_tables[fname]
        new_tbl: List[int] = []
        for new_tup in itertools.product(range(k_gen), repeat=ar):
            old_idx = 0
            for nv in new_tup:
                old_idx = old_idx * k + order[nv]
            new_tbl.append(relabel[old_tbl[old_idx]])
        new_funcs[fname] = new_tbl
    return k_gen, new_const, new_funcs


# ---------------------------------------------------------------------------
# Producer A Driver (Exact k and Iterative 1..max_k with Certified RUP Exclusions)
# ---------------------------------------------------------------------------

def solve_exact_k(
    task: Dict[str, Any],
    k: int,
    timeout_s: float = 5.0,
    seed: int = 202601,
    sym_break: bool = False,
    certify_rup: bool = True,
    max_clauses: int = 2_500_000,
    source_only: bool = False,
    work_dir: Optional[Path] = None,
) -> Dict[str, Any]:
    """
    Solve exact carrier size `k` using `cdcl_rup`.
    When `source_only=True`, encodes only the original source problem P = (Σ₀, E₀, Δ₀)
    (used for the §4C direct bounded-encoding-on-P baseline).
    """
    t0 = time.perf_counter()
    if k < 1:
        return {"status": "ERROR", "k": k, "reason": "k must be >= 1"}

    if source_only:
        # Build original-signature task view for source_only baseline
        sig_use = task["original_signature"]
        inc = task["inclusion"]
        inv_c = {v: k0 for k0, v in inc["const_map"].items()}
        inv_f = {v: k0 for k0, v in inc["func_map"].items()}
        def unlift(ast):
            if ast[0] == "V": return ast
            if ast[0] == "C":
                if ast[1] not in inv_c:
                    raise ValueError(f"goal mentions non-original constant {ast[1]}")
                return ["C", inv_c[ast[1]]]
            if ast[1] not in inv_f:
                raise ValueError(f"goal mentions non-original function {ast[1]}")
            return ["F", inv_f[ast[1]], [unlift(x) for x in ast[2]]]
        try:
            goals_use = [(unlift(g[0]), unlift(g[1])) for g in task["goal_distinctions"]]
        except ValueError as exc:
            return {"status": "UNSUPPORTED_SOURCE_ONLY", "k": k, "reason": str(exc), "elapsed_s": 0.0}
        eqs_use = [(e[0], e[1]) for e in task["source_obligations"]]
        enc = ExactFiniteModelEncoder(
            task, k, sym_break=sym_break, max_clauses=max_clauses,
            equations_override=eqs_use, signature_override=sig_use, goals_override=goals_use,
        )
    else:
        enc = ExactFiniteModelEncoder(task, k, sym_break=sym_break, max_clauses=max_clauses)

    ok = enc.encode()
    t_enc = time.perf_counter() - t0
    if not ok:
        return {
            "status": "ENCODING_LIMIT",
            "k": k,
            "reason": enc.abort_reason,
            "encode_s": round(t_enc, 6),
            "elapsed_s": round(time.perf_counter() - t0, 6),
            "nvars": enc.next_var - 1,
            "nclauses": len(enc.clauses),
        }

    if enc.trivially_unsat:
        rup_ok, rup_msg = (True, "empty clause in CNF") if not sym_break else (False, "sym_break enabled")
        return {
            "status": "UNSAT_RUP_VERIFIED" if (certify_rup and not sym_break) else "UNSAT_UNVERIFIED",
            "k": k,
            "sym_break": sym_break,
            "rup_verified": rup_ok,
            "rup_msg": rup_msg,
            "rup_steps": 0,
            "nvars": enc.next_var - 1,
            "nclauses": len(enc.clauses),
            "encode_s": round(t_enc, 6),
            "solve_s": 0.0,
            "rup_check_s": 0.0,
            "elapsed_s": round(time.perf_counter() - t0, 6),
        }

    tmp_ctx = None
    if work_dir is None:
        tmp_ctx = tempfile.TemporaryDirectory(prefix="fi_prodA_")
        wdir = Path(tmp_ctx.name)
    else:
        wdir = work_dir
        wdir.mkdir(parents=True, exist_ok=True)

    try:
        cnf_path = wdir / f"k{k}.cnf"
        rup_path = wdir / f"k{k}.rup"
        enc.write_dimacs(cnf_path)

        cmd = [
            str(CDCL_BIN),
            str(cnf_path),
            "--timeout", f"{max(0.05, timeout_s):.3f}",
            "--seed", str(seed),
        ]
        if certify_rup and not sym_break:
            cmd.extend(["--proof", str(rup_path)])

        t_solve0 = time.perf_counter()
        try:
            proc = subprocess.run(
                cmd,
                capture_output=True,
                text=True,
                timeout=max(2.0, timeout_s + 2.0),
            )
        except subprocess.TimeoutExpired:
            return {
                "status": "TIMEOUT",
                "k": k,
                "sym_break": sym_break,
                "nvars": enc.next_var - 1,
                "nclauses": len(enc.clauses),
                "encode_s": round(t_enc, 6),
                "elapsed_s": round(time.perf_counter() - t0, 6),
            }
        t_solve = time.perf_counter() - t_solve0

        if proc.returncode == 10:
            model_lits: List[int] = []
            for line in proc.stdout.splitlines():
                if line.startswith("v "):
                    for tok in line[2:].split():
                        v = int(tok)
                        if v != 0:
                            model_lits.append(v)
            const_i, func_t = enc.decode_model(model_lits)
            k_gen, g_const, g_func = shrink_to_generated_subalgebra(
                enc.constants, enc.functions, k, const_i, func_t
            )
            flat_tabs = func_tab_flat_from_dense(enc.functions, k_gen, g_func)

            if source_only:
                # Build synthetic source-only task wrapper so strict verifier checks P exactly.
                p_task = {
                    "signature": enc.task["original_signature"],
                    "original_signature": enc.task["original_signature"],
                    "inclusion": {
                        "const_map": {c: c for c in enc.constants},
                        "func_map": {f: f for f, _ in enc.functions},
                    },
                    "final_equations": enc.task["source_obligations"],
                    "source_obligations": enc.task["source_obligations"],
                    "goal_distinctions": [[g[0], g[1]] for g in enc.goals],
                }
                p_task["task_hash"] = sha256_json(p_task)
                cert = make_certificate(
                    p_task, k_gen, g_const, flat_tabs,
                    provenance="producer_A_source_P_only",
                    producer_method=f"cdcl_rup_source_only(k={k},sb={sym_break},seed={seed})",
                )
                t_chk0 = time.perf_counter()
                chk_ok, chk_diag = verify_certificate_strict(p_task, cert)
                t_chk = time.perf_counter() - t_chk0
            else:
                cert = make_certificate(
                    task, k_gen, g_const, flat_tabs,
                    provenance="producer_A_cdcl_rup",
                    producer_method=f"cdcl_rup_final_E(k={k},sb={sym_break},seed={seed})",
                )
                t_chk0 = time.perf_counter()
                chk_ok, chk_diag = verify_certificate_strict(task, cert)
                t_chk = time.perf_counter() - t_chk0

            if not chk_ok:
                return {
                    "status": "ERROR",
                    "k": k,
                    "reason": f"decoded SAT model failed strict verification: {chk_diag}",
                    "elapsed_s": round(time.perf_counter() - t0, 6),
                }
            return {
                "status": "SAT_VERIFIED",
                "k": k,
                "k_generated": k_gen,
                "sym_break": sym_break,
                "certificate": cert,
                "nvars": enc.next_var - 1,
                "nclauses": len(enc.clauses),
                "encode_s": round(t_enc, 6),
                "solve_s": round(t_solve, 6),
                "verify_s": round(t_chk, 6),
                "elapsed_s": round(time.perf_counter() - t0, 6),
            }

        if proc.returncode == 20:
            if certify_rup and not sym_break and rup_path.exists():
                t_rup0 = time.perf_counter()
                rup_lines = rup_path.read_text().splitlines()
                rup_ok, rup_msg = verify_rup_proof(enc.clauses, rup_lines)
                t_rup = time.perf_counter() - t_rup0
                return {
                    "status": "UNSAT_RUP_VERIFIED" if rup_ok else "UNSAT_UNVERIFIED",
                    "k": k,
                    "sym_break": False,
                    "rup_verified": rup_ok,
                    "rup_msg": rup_msg,
                    "rup_steps": len(rup_lines),
                    "rup_bytes": rup_path.stat().st_size,
                    "nvars": enc.next_var - 1,
                    "nclauses": len(enc.clauses),
                    "encode_s": round(t_enc, 6),
                    "solve_s": round(t_solve, 6),
                    "rup_check_s": round(t_rup, 6),
                    "elapsed_s": round(time.perf_counter() - t0, 6),
                }
            return {
                "status": "UNSAT_UNVERIFIED",
                "k": k,
                "sym_break": sym_break,
                "rup_verified": False,
                "rup_msg": "sym_break enabled or RUP not requested",
                "nvars": enc.next_var - 1,
                "nclauses": len(enc.clauses),
                "encode_s": round(t_enc, 6),
                "solve_s": round(t_solve, 6),
                "elapsed_s": round(time.perf_counter() - t0, 6),
            }

        if proc.returncode in (0, 30):
            return {
                "status": "TIMEOUT",
                "k": k,
                "sym_break": sym_break,
                "nvars": enc.next_var - 1,
                "nclauses": len(enc.clauses),
                "encode_s": round(t_enc, 6),
                "solve_s": round(t_solve, 6),
                "elapsed_s": round(time.perf_counter() - t0, 6),
            }

        return {
            "status": "ERROR",
            "k": k,
            "reason": f"cdcl_rup rc={proc.returncode} stderr={proc.stderr.strip()}",
            "elapsed_s": round(time.perf_counter() - t0, 6),
        }
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


def search_bounded(
    task: Dict[str, Any],
    max_k: int = 8,
    total_budget_s: float = 5.0,
    seed: int = 202601,
    certify_exclusions: bool = True,
    sym_break_above_k: int = 4,
    source_only: bool = False,
) -> Dict[str, Any]:
    """
    Iterative ascending search `k = 1 . max_k` within `total_budget_s`.
    """
    t0 = time.perf_counter()
    for s, t in task["goal_distinctions"]:
        if s == t:
            return {
                "producer": "producer_A_source_P" if source_only else "producer_A_final_E",
                "outcome": "NO_MODEL_SYNTAX_EQUAL_GOAL",
                "certified_excluded_up_to": None,
                "unbounded_impossible_reason": "goal pair (s, s) is syntactically identical",
                "per_k": [],
                "elapsed_s": round(time.perf_counter() - t0, 6),
            }

    per_k: List[Dict[str, Any]] = []
    certified_excluded_up_to = 0
    continuous_rup = True

    for k in range(1, max_k + 1):
        rem = total_budget_s - (time.perf_counter() - t0)
        if rem <= 0.05:
            break
        use_sb = (not certify_exclusions) or (k > sym_break_above_k)
        slice_budget = min(rem, max(0.25, rem * 0.65))
        res = solve_exact_k(
            task,
            k=k,
            timeout_s=slice_budget,
            seed=seed,
            sym_break=use_sb,
            certify_rup=(not use_sb),
            source_only=source_only,
        )
        per_k.append({kk: vv for kk, vv in res.items() if kk != "certificate"})
        if res["status"] == "SAT_VERIFIED":
            return {
                "producer": "producer_A_source_P" if source_only else "producer_A_final_E",
                "outcome": "DISCOVERED_VERIFIED",
                "k_found": res["k_generated"],
                "certified_minimal_up_to": certified_excluded_up_to,
                "certificate": res["certificate"],
                "per_k": per_k,
                "elapsed_s": round(time.perf_counter() - t0, 6),
            }
        elif res["status"] == "UNSAT_RUP_VERIFIED":
            if continuous_rup:
                certified_excluded_up_to = k
        else:
            continuous_rup = False
            if res["status"] in ("TIMEOUT", "ENCODING_LIMIT", "UNSUPPORTED_SOURCE_ONLY"):
                break

    outcome = (
        "BOUNDED_EXCLUSION_CERTIFIED"
        if certified_excluded_up_to > 0
        else "BUDGET_EXHAUSTED"
    )
    return {
        "producer": "producer_A_source_P" if source_only else "producer_A_final_E",
        "outcome": outcome,
        "certified_excluded_up_to": certified_excluded_up_to,
        "per_k": per_k,
        "elapsed_s": round(time.perf_counter() - t0, 6),
    }


# ---------------------------------------------------------------------------
# Completely Independent Tiny Brute-Force Enumerator (Cross-Check Oracle)
# ---------------------------------------------------------------------------

def brute_force_enumerate_exact_k(
    task: Dict[str, Any],
    k: int,
    max_candidates: int = 200_000,
) -> Tuple[Optional[Tuple[Dict[str, int], Dict[str, Dict[Tuple[int, ...], int]]]], int]:
    """
    Completely independent brute-force enumerator over all total Fin k structures.
    """
    sig = task["signature"]
    constants = list(sig["constants"])
    functions = sorted((str(f), int(a)) for f, a in sig["functions"].items())
    equations = get_task_equations(task)
    goals = task["goal_distinctions"]

    func_tuples_keys = [list(itertools.product(range(k), repeat=ar)) for _, ar in functions]
    total_space = (k ** len(constants)) * (k ** sum(len(ks) for ks in func_tuples_keys))
    if total_space > max_candidates:
        raise ValueError(f"Brute-force space {total_space} > max_candidates {max_candidates}")

    eq_vars = [sorted(ast_vars(l) | ast_vars(r)) for l, r in equations]

    checked = 0
    for c_vals in itertools.product(range(k), repeat=len(constants)):
        c_interp = dict(zip(constants, c_vals))
        func_iters = [itertools.product(range(k), repeat=len(ks)) for ks in func_tuples_keys]
        for f_vals in itertools.product(*func_iters):
            checked += 1
            f_tables = {
                fname: dict(zip(ks, vals))
                for (fname, _), ks, vals in zip(functions, func_tuples_keys, f_vals)
            }
            goals_ok = True
            for s, t in goals:
                if eval_ast(s, {}, c_interp, f_tables) == eval_ast(t, {}, c_interp, f_tables):
                    goals_ok = False
                    break
            if not goals_ok:
                continue
            eqs_ok = True
            for (l, r), vs in zip(equations, eq_vars):
                for vals in itertools.product(range(k), repeat=len(vs)):
                    env = dict(zip(vs, vals))
                    if eval_ast(l, env, c_interp, f_tables) != eval_ast(r, env, c_interp, f_tables):
                        eqs_ok = False
                        break
                if not eqs_ok:
                    break
            if eqs_ok:
                return (c_interp, f_tables), checked
    return None, checked


# ---------------------------------------------------------------------------
# Self-Test & Exhaustive Differential Validation vs Brute Force + Planted Controls
# ---------------------------------------------------------------------------

def _make_mini_task(consts: List[str], funcs: Dict[str, int], eqs: List[Any], goals: List[Any]) -> Dict[str, Any]:
    sig = {"constants": consts, "functions": funcs}
    inc = {"const_map": {c: c for c in consts}, "func_map": {f: f for f in funcs}}
    core = {
        "signature": sig,
        "original_signature": sig,
        "inclusion": inc,
        "final_equations": eqs,
        "source_obligations": eqs,
        "goal_distinctions": goals,
    }
    core["task_hash"] = sha256_json(core)
    return core


def run_self_tests() -> None:
    print("=== Producer A Self-Tests & Exhaustive Brute-Force Differential ===")

    tiny_tasks = [
        ("T1_unary_invol", ["a", "b"], {"f": 1},
         [[["F", "f", [["F", "f", [["V", "X"]]]]], ["V", "X"]]],
         [[["C", "a"], ["C", "b"]]], [1, 2, 3]),
        ("T2_dedekind_inf", ["a"], {"f": 1, "g": 1},
         [[["F", "f", [["F", "g", [["V", "X"]]]]], ["V", "X"]]],
         [[["F", "g", [["F", "f", [["C", "a"]]]]], ["C", "a"]]], [1, 2, 3]),
        ("T3_non_monotone_2yes_3no", ["e", "a"], {"m": 2},
         [
             [["F", "m", [["F", "m", [["V", "X"], ["V", "Y"]]], ["V", "Z"]]],
              ["F", "m", [["V", "X"], ["F", "m", [["V", "Y"], ["V", "Z"]]]]]],
             [["F", "m", [["V", "X"], ["C", "e"]]], ["V", "X"]],
             [["F", "m", [["V", "X"], ["V", "X"]]], ["C", "e"]],
         ],
         [[["C", "a"], ["C", "e"]]], [1, 2]),
        ("T4_ternary_repeated_var", ["a", "b"], {"t": 3},
         [
             [["F", "t", [["V", "X"], ["V", "X"], ["V", "Y"]]], ["V", "Y"]],
             [["F", "t", [["V", "X"], ["V", "Y"], ["V", "Y"]]], ["V", "X"]],
         ],
         [[["C", "a"], ["C", "b"]]], [1, 2]),
        ("T5_multi_goal_cycle3", ["a"], {"f": 1},
         [[["F", "f", [["F", "f", [["F", "f", [["V", "X"]]]]]]], ["V", "X"]]],
         [
             [["F", "f", [["C", "a"]]], ["C", "a"]],
             [["F", "f", [["F", "f", [["C", "a"]]]]], ["C", "a"]],
         ], [1, 2, 3]),
        ("T6_inconsistent_const_eq", ["a", "b"], {"f": 1},
         [
             [["F", "f", [["V", "X"]]], ["C", "a"]],
             [["F", "f", [["C", "a"]]], ["C", "b"]],
         ],
         [[["C", "a"], ["C", "b"]]], [1, 2, 3]),
    ]

    for name, consts, funcs, eqs, goals, ks in tiny_tasks:
        task = _make_mini_task(consts, funcs, eqs, goals)
        for k in ks:
            bf_wit, bf_n = brute_force_enumerate_exact_k(task, k)
            sat_res = solve_exact_k(task, k, timeout_s=5.0, sym_break=False, certify_rup=True)
            bf_sat = bf_wit is not None
            sat_sat = sat_res["status"] == "SAT_VERIFIED"
            assert bf_sat == sat_sat, f"MISMATCH on {name} k={k}: bf={bf_sat}, sat={sat_res}"
            if not bf_sat:
                assert sat_res["status"] == "UNSAT_RUP_VERIFIED", f"UNSAT not RUP-verified: {sat_res}"
            print(f"  [DIFF OK] {name:24s} k={k}: bf={'SAT' if bf_sat else 'UNSAT'} ({bf_n:5d}) == ProducerA {sat_res['status']}")

    # Non-monotone spectrum: Spec(2) & ~Spec(3) (RUP) & Spec(4)
    nm = tiny_tasks[2]
    nm_task = _make_mini_task(nm[1], nm[2], nm[3], nm[4])
    r2 = solve_exact_k(nm_task, 2, timeout_s=5.0, sym_break=False, certify_rup=True)
    r3 = solve_exact_k(nm_task, 3, timeout_s=5.0, sym_break=False, certify_rup=True)
    r4 = solve_exact_k(nm_task, 4, timeout_s=5.0, sym_break=False, certify_rup=True)
    assert r2["status"] == "SAT_VERIFIED"
    assert r3["status"] == "UNSAT_RUP_VERIFIED"
    assert r4["status"] == "SAT_VERIFIED"
    print(f"  [NON-MONOTONE OK] k=2:{r2['status']} k=3:{r3['status']} ({r3['rup_steps']} RUP steps) k=4:{r4['status']}")

    # Fail-closed RUP control
    bad_ok, bad_msg = verify_rup_proof([[1, 2], [-1, -2]], ["1 0", "0"])
    assert not bad_ok
    print(f"  [FAIL-CLOSED RUP OK] Rejected non-RUP proof: {bad_msg}")

    # Test on all 12 frozen planted controls if present
    truth_path = (DATA / "frozen_benchmark/evaluator_truth_private.json")
    inputs_dir = (DATA / "frozen_benchmark/producer_inputs")
    if truth_path.exists():
        print("\n=== Producer A on 12 Frozen Planted Controls ===")
        truth = json.loads(truth_path.read_text())
        for rec in truth["planted_controls_12"]:
            tpath = inputs_dir / f"task_{rec['task_hash'][:16]}.json"
            task = json.loads(tpath.read_text())
            res = search_bounded(task, max_k=7, total_budget_s=4.0, seed=202601, certify_exclusions=True, sym_break_above_k=4)
            print(f"  {rec['control_id']:32s} expected={rec['expected']:22s} -> {res['outcome']:28s} k={res.get('k_found')} excl<={res.get('certified_excluded_up_to')} ({res['elapsed_s']:.3f}s)")


if __name__ == "__main__":
    run_self_tests()
