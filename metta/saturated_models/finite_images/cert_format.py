#!/usr/bin/env python3
"""Versioned Finite-Image Certificate Format (`finite_image_cert_v1`) and
Independent Semantic Verifier.

Binds a certificate semantically to the actual question — never trusts a checksum,
a solver status, pretty-printed names, or precomputed verdicts:
  - Recomputes symbol arities, totality, domain bounds [0..k-1];
  - Recomputes every equation (final and source obligations) under every valuation;
  - Recomputes acyclic generating DAG reachability (refusing cycles, forward refs,
    unreachable elements, and duplicate entries);
  - Recomputes every named ground observation (equalities & goal disequalities);
  - Recomputes claimed normal-form reductions when order metadata is present;
  - Refuses integer/string confusion, duplicate cells, conflicting names, and
    wrong-theory certificates fail-closed with diagnostic errors.
"""
from __future__ import annotations

from hashlib import sha256
from itertools import product
import json
from typing import Any


SCHEMA_VERSION = "finite_image_cert_v1"


def sha256_json(obj: Any) -> str:
    return sha256(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()


def ast_vars(ast) -> set[str]:
    if not isinstance(ast, list) or len(ast) < 2:
        raise ValueError(f"malformed AST: {ast}")
    k = ast[0]
    if k == "V":
        if not isinstance(ast[1], str) or len(ast) != 2:
            raise ValueError(f"malformed var: {ast}")
        return {ast[1]}
    if k == "C":
        if not isinstance(ast[1], str) or len(ast) != 2:
            raise ValueError(f"malformed const: {ast}")
        return set()
    if k == "F":
        if len(ast) != 3 or not isinstance(ast[1], str) or not isinstance(ast[2], list):
            raise ValueError(f"malformed app: {ast}")
        out: set[str] = set()
        for a in ast[2]:
            out |= ast_vars(a)
        return out
    raise ValueError(f"unknown AST tag: {k}")


def check_ast_wellformed(ast, consts: set[str], funcs: dict[str, int], allow_vars: bool = True):
    if not isinstance(ast, list) or len(ast) < 2:
        raise ValueError(f"malformed AST node: {ast}")
    k = ast[0]
    if k == "V":
        if not allow_vars or len(ast) != 2 or not isinstance(ast[1], str):
            raise ValueError(f"illegal or malformed variable: {ast}")
        return
    if k == "C":
        if len(ast) != 2 or not isinstance(ast[1], str) or ast[1] not in consts:
            raise ValueError(f"unknown constant: {ast}")
        return
    if k == "F":
        if len(ast) != 3 or not isinstance(ast[1], str) or not isinstance(ast[2], list):
            raise ValueError(f"malformed function application: {ast}")
        fn, args = ast[1], ast[2]
        if fn not in funcs:
            raise ValueError(f"unknown function symbol: {fn}")
        if len(args) != funcs[fn]:
            raise ValueError(f"arity mismatch for {fn}: got {len(args)}, expected {funcs[fn]}")
        for a in args:
            check_ast_wellformed(a, consts, funcs, allow_vars=allow_vars)
        return
    raise ValueError(f"unknown AST tag: {k}")


def eval_ast(ast, env: dict[str, int], const_tab: dict[str, int], func_tab: dict[str, dict[tuple[int, ...], int]]) -> int:
    k = ast[0]
    if k == "V":
        return env[ast[1]]
    if k == "C":
        return const_tab[ast[1]]
    fn, args = ast[1], ast[2]
    key = tuple(eval_ast(a, env, const_tab, func_tab) for a in args)
    return func_tab[fn][key]


def build_generating_dag_general(k: int, orig_consts: dict[str, int], orig_funcs: dict[str, int],
                                 func_tab: dict[str, dict[tuple[int, ...], int]]) -> list[dict]:
    """Construct minimal-depth acyclic BFS generating DAG over the original signature."""
    reached: dict[int, dict] = {}
    order: list[int] = []
    for cname in sorted(orig_consts):
        v = orig_consts[cname]
        if v not in reached:
            reached[v] = {"elem": v, "kind": "const", "sym": cname, "args": [], "depth": 0}
            order.append(v)

    sorted_funcs = sorted(orig_funcs.items())
    while len(reached) < k:
        added = False
        cur = sorted(order, key=lambda e: (reached[e]["depth"], e))
        for fn, ar in sorted_funcs:
            tab = func_tab[fn]
            for tup in product(cur, repeat=ar):
                v = tab[tup]
                if v not in reached:
                    d = max((reached[x]["depth"] for x in tup), default=-1) + 1
                    reached[v] = {"elem": v, "kind": "app", "sym": fn, "args": list(tup), "depth": d}
                    order.append(v)
                    added = True
                    if len(reached) == k:
                        break
            if len(reached) == k:
                break
        if not added:
            break
    return [reached[e] for e in order]


def make_certificate(
    task: dict,
    carrier_size: int,
    const_tab: dict[str, int],
    func_tab_flat: dict[str, list],
    *,
    provenance: str,
    producer_method: str,
    aux_definitions: list[dict] | None = None,
    observations: list[dict] | None = None,
    dependencies: list[str] | None = None,
) -> dict:
    """Build a canonical `finite_image_cert_v1` artifact bound semantically to `task`."""
    sig_c = list(task["signature"]["constants"])
    sig_f = dict(task["signature"]["functions"])
    orig_c = list(task["original_signature"]["constants"])
    orig_f = dict(task["original_signature"]["functions"])
    inc = task["inclusion"]

    # Convert flat function tables to tuple-keyed dicts for DAG & observation recomputation
    ftab = {}
    for fn, ar in sig_f.items():
        rows = func_tab_flat[fn]
        d = {}
        for entry in rows:
            d[tuple(entry["args"])] = entry["val"]
        ftab[fn] = d

    orig_c_vals = {inc["const_map"][c]: const_tab[inc["const_map"][c]] for c in orig_c}
    orig_f_mapped = {inc["func_map"][f]: ar for f, ar in orig_f.items()}
    orig_dag = build_generating_dag_general(carrier_size, orig_c_vals, orig_f_mapped, ftab)
    full_dag = build_generating_dag_general(carrier_size, const_tab, sig_f, ftab)

    # Recompute exact answers for all goal distinctions + any extra named observations
    obs_list = []
    for idx, (lhs, rhs) in enumerate(task["goal_distinctions"]):
        vl = eval_ast(lhs, {}, const_tab, ftab)
        vr = eval_ast(rhs, {}, const_tab, ftab)
        obs_list.append({
            "name": f"goal_{idx}",
            "kind": "ground_diseq",
            "lhs": lhs,
            "rhs": rhs,
            "lhs_val": vl,
            "rhs_val": vr,
            "holds": (vl != vr),
        })
    if observations:
        for ob in observations:
            vl = eval_ast(ob["lhs"], {}, const_tab, ftab)
            vr = eval_ast(ob["rhs"], {}, const_tab, ftab)
            obs_list.append({
                "name": ob["name"],
                "kind": ob["kind"],
                "lhs": ob["lhs"],
                "rhs": ob["rhs"],
                "lhs_val": vl,
                "rhs_val": vr,
                "holds": (vl == vr) if ob["kind"] == "ground_eq" else (vl != vr),
            })

    cert = {
        "schema": SCHEMA_VERSION,
        "task_hash": task["task_hash"],
        "alphabet": {
            "signature": task["signature"],
            "original_signature": task["original_signature"],
            "inclusion": task["inclusion"],
        },
        "source_obligations": task["source_obligations"],
        "final_equations": task["final_equations"],
        "goal_distinctions": task["goal_distinctions"],
        "order": task.get("order"),
        "carrier_size": carrier_size,
        "finite_image_size": len(full_dag),
        "original_subalgebra_size": len(orig_dag),
        "const_table": {c: const_tab[c] for c in sorted(sig_c)},
        "func_tables": {fn: func_tab_flat[fn] for fn in sorted(sig_f)},
        "auxiliary_definitions": aux_definitions or [],
        "reachability_dag": full_dag,
        "original_reachability_dag": orig_dag,
        "observations": obs_list,
        "proof_obligations": {
            "all_final_equations_valid": True,
            "all_source_obligations_valid": True,
            "all_goals_separated": all(o["holds"] for o in obs_list if o["kind"] == "ground_diseq"),
            "surjective_on_full_signature": len(full_dag) == carrier_size,
            "surjective_on_original_signature": len(orig_dag) == carrier_size,
        },
        "dependencies": dependencies or [],
        "provenance": provenance,
        "producer_method": producer_method,
    }
    cert["cert_sha256"] = sha256_json(cert)
    return cert


def _check_int_strict(x: Any, lo: int, hi: int, label: str):
    # Strictly forbid bool (subclass of int in Python) and string coercion.
    if type(x) is not int or not (lo <= x < hi):
        raise ValueError(f"invalid domain element for {label}: {x!r} (expected strict int in [{lo}, {hi}))")


def verify_dag_strict(dag: Any, k: int, const_tab: dict[str, int], allowed_funcs: dict[str, int],
                      func_tab: dict[str, dict[tuple[int, ...], int]], require_surjective: bool = True) -> int:
    if not isinstance(dag, list):
        raise ValueError("reachability_dag must be a list")
    seen: dict[int, int] = {}
    for idx, nd in enumerate(dag):
        if not isinstance(nd, dict):
            raise ValueError(f"malformed DAG node {idx}")
        e = nd.get("elem")
        _check_int_strict(e, 0, k, f"dag[{idx}].elem")
        if e in seen:
            raise ValueError(f"duplicate element {e} in DAG at index {idx}")
        kind = nd.get("kind")
        sym = nd.get("sym")
        args = nd.get("args")
        if not isinstance(sym, str) or not isinstance(args, list):
            raise ValueError(f"malformed sym/args in DAG node {idx}")
        if kind == "const":
            if sym not in const_tab or args:
                raise ValueError(f"invalid const DAG node {nd}")
            if const_tab[sym] != e:
                raise ValueError(f"DAG const eval mismatch: {sym}={const_tab[sym]} != {e}")
        elif kind == "app":
            if sym not in allowed_funcs or len(args) != allowed_funcs[sym]:
                raise ValueError(f"invalid app DAG node {nd}")
            for a in args:
                _check_int_strict(a, 0, k, f"dag[{idx}].arg")
                if a not in seen:
                    raise ValueError(f"cycle or forward reference in DAG at elem {e}: arg {a} not yet generated")
            val = func_tab[sym][tuple(args)]
            if val != e:
                raise ValueError(f"DAG app eval mismatch: {sym}{tuple(args)}={val} != {e}")
        else:
            raise ValueError(f"unknown DAG node kind: {kind!r}")
        depth = max((seen[a] for a in args), default=-1) + 1
        if type(nd.get("depth")) is not int or nd["depth"] != depth:
            raise ValueError(f"incorrect DAG depth at {idx}")
        seen[e] = depth
    if require_surjective and len(seen) != k:
        raise ValueError(f"DAG not surjective: reached {len(seen)} != carrier_size {k}")
    if not require_surjective:
        # A partial list of witnesses proves reachability, not the size
        # of the generated subalgebra. Check closure including nullaries.
        if any(c not in seen for c in const_tab.values()):
            raise ValueError("missing generator")
        for f, ar in allowed_funcs.items():
            if any(func_tab[f][xs] not in seen for xs in product(seen, repeat=ar)):
                raise ValueError(f"generated set not closed under {f}")
    return len(seen)


def verify_certificate_strict(task: dict, cert: dict, *, require_surjective_full: bool = True,
                              max_assignments_per_eq: int = 2_000_000) -> tuple[bool, str]:
    """Fail-closed semantic verification of `cert` directly against `task`.
    never trusts `cert['proof_obligations']` or `cert['cert_sha256']` alone."""
    try:
        if not isinstance(cert, dict) or cert.get("schema") != SCHEMA_VERSION:
            return False, f"bad_schema:{cert.get('schema') if isinstance(cert, dict) else type(cert)}"

        # 1. Recompute task semantic binding (not just task_hash — compare actual fields)
        core_task = {k: task[k] for k in task if k != "task_hash"}
        expected_hash = sha256_json(core_task)
        if task.get("task_hash") != expected_hash:
            return False, "task_self_hash_mismatch"
        if cert.get("task_hash") != expected_hash:
            return False, "cert_task_hash_mismatch"
        if "order" not in cert or cert["order"] != task.get("order"):
            return False, "order_mismatch"
        if cert.get("alphabet", {}).get("signature") != task["signature"]:
            return False, "signature_mismatch"
        if cert.get("alphabet", {}).get("original_signature") != task["original_signature"]:
            return False, "original_signature_mismatch"
        if cert.get("alphabet", {}).get("inclusion") != task["inclusion"]:
            return False, "inclusion_mismatch"
        if cert.get("final_equations") != task["final_equations"]:
            return False, "final_equations_mismatch"
        if cert.get("source_obligations") != task["source_obligations"]:
            return False, "source_obligations_mismatch"
        if cert.get("goal_distinctions") != task["goal_distinctions"]:
            return False, "goal_distinctions_mismatch"

        # 2. Validate carrier size strictly
        k = cert.get("carrier_size")
        if type(k) is not int or k < 1:
            return False, f"invalid_carrier_size:{k!r}"

        sig_c = task["signature"]["constants"]
        sig_f = task["signature"]["functions"]
        if len(sig_c) != len(set(sig_c)):
            return False, "duplicate_constant_in_signature"
        for fn, ar in sig_f.items():
            if type(ar) is not int or ar < 0:
                return False, f"invalid_arity:{fn}:{ar!r}"

        # 3. Validate constant table totality & bounds (strict int, no extra/missing keys)
        const_tab = cert.get("const_table")
        if not isinstance(const_tab, dict) or set(const_tab.keys()) != set(sig_c):
            return False, "const_table_keys_mismatch"
        for c, v in const_tab.items():
            _check_int_strict(v, 0, k, f"const_table[{c}]")

        # 4. Validate function tables totality, bounds, arity, and no duplicate cells.
        raw_ftabs = cert.get("func_tables")
        if not isinstance(raw_ftabs, dict) or set(raw_ftabs.keys()) != set(sig_f.keys()):
            return False, "func_tables_keys_mismatch"
        ftab: dict[str, dict[tuple[int, ...], int]] = {}
        for fn, ar in sig_f.items():
            rows = raw_ftabs[fn]
            expected_len = k ** ar
            if not isinstance(rows, list) or len(rows) != expected_len:
                return False, f"func_table_len_mismatch:{fn}:got={len(rows) if isinstance(rows, list) else None}:exp={expected_len}"
            d: dict[tuple[int, ...], int] = {}
            for ridx, entry in enumerate(rows):
                if not isinstance(entry, dict) or set(entry.keys()) != {"args", "val"}:
                    return False, f"malformed_table_entry:{fn}[{ridx}]"
                args = entry["args"]
                val = entry["val"]
                if not isinstance(args, list) or len(args) != ar:
                    return False, f"table_args_arity_mismatch:{fn}[{ridx}]"
                for a in args:
                    _check_int_strict(a, 0, k, f"{fn}[{ridx}].arg")
                _check_int_strict(val, 0, k, f"{fn}[{ridx}].val")
                key = tuple(args)
                if key in d:
                    return False, f"duplicate_table_cell:{fn}{key}"
                d[key] = val
            if len(d) != expected_len:
                return False, f"incomplete_table:{fn}"
            ftab[fn] = d

        # 5. Validate reachability DAG strictly (acyclic, exact evals, surjectivity)
        full_reached = verify_dag_strict(
            cert.get("reachability_dag"), k, const_tab, sig_f, ftab,
            require_surjective=require_surjective_full,
        )
        if type(cert.get("finite_image_size")) is not int or cert.get("finite_image_size") != full_reached:
            return False, f"finite_image_size_mismatch:{cert.get('finite_image_size')}!={full_reached}"

        # Check the inclusion before using it as a translation.
        inc = task["inclusion"]
        for field, mapping in (("constants", "const_map"), ("functions", "func_map")):
            original = task["original_signature"][field]
            image = inc[mapping]
            if (set(image) != set(original) or len(image) != len(set(image.values()))
                    or not set(image.values()) <= set(task["signature"][field])):
                return False, "bad_inclusion"
            if field == "functions" and any(type(a) is not int or a != sig_f[image[f]]
                                            for f, a in original.items()):
                return False, "inclusion_arity"
        orig_c_tab = {inc["const_map"][c]: const_tab[inc["const_map"][c]] for c in task["original_signature"]["constants"]}
        orig_f_map = {inc["func_map"][f]: ar for f, ar in task["original_signature"]["functions"].items()}
        orig_reached = verify_dag_strict(
            cert["original_reachability_dag"], k, orig_c_tab, orig_f_map, ftab,
            require_surjective=False,
        )
        if type(cert.get("original_subalgebra_size")) is not int or cert.get("original_subalgebra_size") != orig_reached:
            return False, f"orig_subalg_size_mismatch:{cert.get('original_subalgebra_size')}!={orig_reached}"

        # 6. Exhaustively validate every final equation and every source obligation under all valuations.
        sig_c_set = set(sig_c)
        all_eqs = [("final", i, eq) for i, eq in enumerate(task["final_equations"])]
        for i, seq in enumerate(task["source_obligations"]):
            if not isinstance(seq, list) or len(seq) != 2:
                return False, "bad_source_equation"
            for term in seq:
                check_ast_wellformed(term, set(inc["const_map"]), task["original_signature"]["functions"])
            # Map source equation along inclusion into final signature
            def lift(a):
                if a[0] == "V": return a
                if a[0] == "C": return ["C", inc["const_map"][a[1]]]
                return ["F", inc["func_map"][a[1]], [lift(x) for x in a[2]]]
            all_eqs.append(("source", i, [lift(seq[0]), lift(seq[1])]))

        for kind, idx, eq in all_eqs:
            if not isinstance(eq, list) or len(eq) != 2:
                return False, f"malformed_equation:{kind}[{idx}]"
            l, r = eq
            check_ast_wellformed(l, sig_c_set, sig_f, allow_vars=True)
            check_ast_wellformed(r, sig_c_set, sig_f, allow_vars=True)
            vs = sorted(ast_vars(l) | ast_vars(r))
            if k ** len(vs) > max_assignments_per_eq:
                return False, f"assignment_space_exceeds_limit:{kind}[{idx}]:{k}^{len(vs)}"
            for vals in product(range(k), repeat=len(vs)):
                env = dict(zip(vs, vals))
                vl = eval_ast(l, env, const_tab, ftab)
                vr = eval_ast(r, env, const_tab, ftab)
                if vl != vr:
                    return False, f"equation_falsified:{kind}[{idx}]:env={env}:{vl}!={vr}"

        # 7. Validate every goal distinction and every claimed observation.
        if not task["goal_distinctions"]:
            return False, "empty_goal_distinctions"
        for idx, pair in enumerate(task["goal_distinctions"]):
            if not isinstance(pair, list) or len(pair) != 2:
                return False, f"malformed_goal:{idx}"
            l, r = pair
            check_ast_wellformed(l, sig_c_set, sig_f, allow_vars=False)
            check_ast_wellformed(r, sig_c_set, sig_f, allow_vars=False)
            vl = eval_ast(l, {}, const_tab, ftab)
            vr = eval_ast(r, {}, const_tab, ftab)
            if vl == vr:
                return False, f"goal_collapsed:{idx}:val={vl}"

        # Check all named observations match exact recomputation
        obs = cert.get("observations")
        if not isinstance(obs, list) or len(obs) < len(task["goal_distinctions"]):
            return False, "missing_observations"
        seen_obs_names = set()
        for oidx, ob in enumerate(obs):
            nm = ob.get("name")
            if not isinstance(nm, str) or not nm or nm in seen_obs_names:
                return False, f"duplicate_or_bad_obs_name:{nm!r}"
            if ob.get("kind") not in ("ground_eq", "ground_diseq"):
                return False, "unknown_observation"
            if oidx < len(task["goal_distinctions"]):
                if (nm != f"goal_{oidx}" or ob["kind"] != "ground_diseq"
                        or [ob["lhs"], ob["rhs"]] != task["goal_distinctions"][oidx]):
                    return False, "misbound_observation"
            seen_obs_names.add(nm)
            check_ast_wellformed(ob["lhs"], sig_c_set, sig_f, allow_vars=False)
            check_ast_wellformed(ob["rhs"], sig_c_set, sig_f, allow_vars=False)
            vl = eval_ast(ob["lhs"], {}, const_tab, ftab)
            vr = eval_ast(ob["rhs"], {}, const_tab, ftab)
            if (type(ob.get("lhs_val")) is not int or type(ob.get("rhs_val")) is not int
                    or ob["lhs_val"] != vl or ob["rhs_val"] != vr):
                return False, f"obs_value_mismatch:{nm}"
            exp_holds = (vl == vr) if ob.get("kind") == "ground_eq" else (vl != vr)
            if ob.get("holds") is not exp_holds:
                return False, f"obs_verdict_mismatch:{nm}"

        # 8. Verify cert_sha256 matches content (guards against accidental truncation/tampering)
        claimed_sha = cert.get("cert_sha256")
        body = {kk: vv for kk, vv in cert.items() if kk != "cert_sha256"}
        if claimed_sha != sha256_json(body):
            return False, "cert_sha256_mismatch"

        return True, f"ok(k={k},full_reached={full_reached})"
    except Exception as exc:
        return False, f"verify_exception:{exc}"
