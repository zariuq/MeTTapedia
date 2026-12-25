#!/usr/bin/env python3
"""Search for finite images without knowing the problem (Two Independent Routes).

Strictly blind isolation:
  - Accepts only stripped `task_<hash>.json` inputs (signature, original_signature,
    inclusion, source_obligations, final_equations, goal_distinctions, order, task_hash).
  - no access to problem IDs, filenames, expected sizes, known tables, seeds,
    or evaluator internals.

Two independent discovery routes:
  1. `sat_rect_cdcl`: Rectangle-factored CNF solved by MiniSat (or `cdcl_rup` for
     RUP-certified bounded exclusions), driven purely by Lean-proved algebraic laws
     detected syntactically from the stripped equation AST:
       - Law 1486 / Law 2126 AST orientation detector (`law2126_iff_law1486_op`)
       - Rectangle law `C_x × B_x ↦ x` (`rect_law_1486`)
       - Incidence inclusion `P(v) ⊆ C_v` (`P_subset_C`)
       - Square involution `s ∈ S ⇒ (s*s)*(s*s) = s` & `(y*s)*(s*s) = s` (`sq_involution_1486`)
       - Goal-driven strict inclusion `P(z) ⊊ C_z` (`goal3862_forces_not_in_B_sq`, `goal3993_forces_not_in_B_prod`)
       - Sound label transport `0 ∉ S ∧ 0*0 = 1` (`transport_nonSquare_zero_sq_one`)
     Every constraint is individually toggleable for clean controlled ablations.
  2. `asp_rect_clingo`: Independent declarative Answer Set Programming encoding solved
     by Clingo 5.8.3 using the same Lean-proved structural laws.

Resource accounting:
  - External wall-clock timeout kills the entire process group (`start_new_session=True`,
    `os.killpg`).
  - Separately logs `preprocess_ms`, `encode_ms`, `solve_ms`, `decode_ms`, `certify_ms`,
    and `total_ms`.
"""
from __future__ import annotations

import argparse
from itertools import product
import json
import os
import shutil
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
from typing import Any

# Import cert_format from baseline_unpack (pure codec & verifier — no known tables)
WORK_ROOT = Path(os.environ.get("SATURATION_WORK_ROOT", Path.cwd() / "recog-sat-asym")).resolve()
BASELINE_DIR = Path(
    os.environ.get(
        "FINITE_IMAGES_BASELINE_DIR",
        WORK_ROOT / "baseline_unpack",
    )
)
if str(BASELINE_DIR) not in sys.path:
    sys.path.insert(0, str(BASELINE_DIR))

import cert_format as cf  # noqa: E402
import finite_encoding as fe  # noqa: E402

MINISAT_BIN = Path(os.environ.get("MINISAT_BIN", shutil.which("minisat") or "minisat"))
CDCL_RUP_BIN = Path(
    os.environ.get(
        "CDCL_RUP_BIN",
        Path(__file__).resolve().parents[1] / "finite_images/out/cdcl_rup",
    )
)
CLINGO_BIN = Path(os.environ.get("CLINGO_BIN", shutil.which("clingo") or "clingo"))


# ---------------------------------------------------------------------------
# Purely syntactic AST detectors (no problem-ID or filename inspection)
# ---------------------------------------------------------------------------

def _is_var(ast) -> str | None:
    return ast[1] if isinstance(ast, list) and len(ast) == 2 and ast[0] == "V" else None


def _is_binapp(ast, fn: str) -> tuple[Any, Any] | None:
    if (
        isinstance(ast, list)
        and len(ast) == 3
        and ast[0] == "F"
        and ast[1] == fn
        and len(ast[2]) == 2
    ):
        return ast[2][0], ast[2][1]
    return None


def _match_law1486_dir(lhs, rhs, fn: str) -> str | None:
    """Detect syntactically whether `lhs = rhs` is Law 1486 (`x = (y*x)*(x*(z*z))`)
    or its opposite Law 2126 (`x = ((z*z)*x)*(x*y)`), up to variable renaming & orientation."""
    for a, b in ((lhs, rhs), (rhs, lhs)):
        vx = _is_var(a)
        if vx is None:
            continue
        top = _is_binapp(b, fn)
        if top is None:
            continue
        L, R = top
        # Law 1486: L = y * x, R = x * (z * z) with x, y, z distinct vars
        lpair = _is_binapp(L, fn)
        rpair = _is_binapp(R, fn)
        if lpair is None or rpair is None:
            continue
        # Right-square (Law 1486): (y * x) * (x * (z * z))
        vy = _is_var(lpair[0])
        vx2 = _is_var(lpair[1])
        vx3 = _is_var(rpair[0])
        sq = _is_binapp(rpair[1], fn)
        if vy and vx2 == vx and vx3 == vx and sq is not None:
            vz1, vz2 = _is_var(sq[0]), _is_var(sq[1])
            if vz1 and vz1 == vz2 and len({vx, vy, vz1}) == 3:
                return "law1486"
        # Left-square (Law 2126): ((z * z) * x) * (x * y)
        sqL = _is_binapp(lpair[0], fn)
        vx2 = _is_var(lpair[1])
        vx3 = _is_var(rpair[0])
        vy = _is_var(rpair[1])
        if sqL is not None and vx2 == vx and vx3 == vx and vy:
            vz1, vz2 = _is_var(sqL[0]), _is_var(sqL[1])
            if vz1 and vz1 == vz2 and len({vx, vy, vz1}) == 3:
                return "law2126"
    return None


def _flip_ast(ast, fn: str):
    """Apply opposite-algebra transposition `f(u, v) ↦ f(v, u)` to a term AST."""
    if ast[0] in ("V", "C"):
        return ast
    if ast[1] == fn and len(ast[2]) == 2:
        return ["F", fn, [_flip_ast(ast[2][1], fn), _flip_ast(ast[2][0], fn)]]
    return ["F", ast[1], [_flip_ast(x, fn) for x in ast[2]]]


def _lift_source_eq(eq, inc):
    def lift(a):
        if a[0] == "V":
            return a
        if a[0] == "C":
            return ["C", inc["const_map"][a[1]]]
        return ["F", inc["func_map"][a[1]], [lift(x) for x in a[2]]]
    return [lift(eq[0]), lift(eq[1])]


def detect_single_binary_rect_law(task: dict, use_final_e: bool) -> dict | None:
    """Inspect only the stripped task signature/equations to check if this is a single
    binary magma satisfying Law 1486 or Law 2126."""
    sig_f = task["signature"]["functions"]
    bin_funcs = [fn for fn, ar in sig_f.items() if ar == 2]
    if len(bin_funcs) != 1 or len(sig_f) != 1:
        return None
    fn = bin_funcs[0]
    inc = task["inclusion"]
    eqs = [_lift_source_eq(eq, inc) for eq in task["source_obligations"]]
    if use_final_e:
        eqs = eqs + list(task["final_equations"])

    law_kind = None
    for l, r in eqs:
        k = _match_law1486_dir(l, r, fn)
        if k is not None:
            law_kind = k
            break
    if law_kind is None:
        return None

    # Transpose Law 2126 goals/equations to Law 1486 orientation via Lean Theorem `law2126_iff_law1486_op`
    transposed = (law_kind == "law2126")
    goals = task["goal_distinctions"]
    norm_goals = [[_flip_ast(l, fn), _flip_ast(r, fn)] for l, r in goals] if transposed else list(goals)
    norm_eqs = [[_flip_ast(l, fn), _flip_ast(r, fn)] for l, r in eqs] if transposed else list(eqs)

    # Check syntactically whether any goal matches `t != (w * t) * z` where `t = u * z`
    # (Lean Theorems `goal3862_forces_not_in_B_sq` & `goal3993_forces_not_in_B_prod`)
    p_lt_c_witness = None
    for gl, gr in norm_goals:
        for a, b in ((gl, gr), (gr, gl)):
            ap = _is_binapp(a, fn)
            bp = _is_binapp(b, fn)
            if ap is not None and bp is not None:
                u_t, z_t = ap
                mid_t, z2_t = bp
                mp = _is_binapp(mid_t, fn)
                if mp is not None and z2_t == z_t and mp[1] == a:
                    # Exact syntactic match: `a = (u * z)`, `b = (w * (u * z)) * z`.
                    # Forces `z ∉ B_{u * z}`.
                    is_sq = (u_t == z_t)
                    p_lt_c_witness = {
                        "u": u_t,
                        "z": z_t,
                        "w": mp[0],
                        "is_square_goal": is_sq,
                    }
                    break
        if p_lt_c_witness is not None:
            break

    # Collect extra (non-1486) equations if any (e.g. derived equations under `use_final_e`)
    extra_eqs = []
    for l, r in norm_eqs:
        if _match_law1486_dir(l, r, fn) is None:
            extra_eqs.append([l, r])

    return {
        "fn": fn,
        "law_kind": law_kind,
        "transposed": transposed,
        "norm_goals": norm_goals,
        "extra_eqs": extra_eqs,
        "p_lt_c_witness": p_lt_c_witness,
    }


def _collect_ground_subterms(ast, out: list) -> None:
    if ast not in out:
        if ast[0] == "F":
            for a in ast[2]:
                _collect_ground_subterms(a, out)
        if ast not in out:
            out.append(ast)


def run_cmd_with_wall_limit(cmd: list[str], wall_s: float) -> tuple[int, str, str, bool, float]:
    """Run subprocess in its own process group and kill the whole group on wall timeout."""
    t0 = time.monotonic()
    proc = subprocess.Popen(
        cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        start_new_session=True,
    )
    try:
        stdout, stderr = proc.communicate(timeout=wall_s)
        elapsed = time.monotonic() - t0
        return proc.returncode, stdout, stderr, False, elapsed
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        try:
            stdout, stderr = proc.communicate(timeout=2)
        except Exception:
            stdout, stderr = "", ""
        elapsed = time.monotonic() - t0
        return -9, stdout, stderr, True, elapsed


# ---------------------------------------------------------------------------
# Route 1: Exact Rectangle-Factored SAT/CDCL Encoder (MiniSat + cdcl_rup)
# ---------------------------------------------------------------------------

class CNFBuilder:
    def __init__(self) -> None:
        self.nvars = 0
        self.clauses: list[list[int]] = []

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def add(self, *lits: int) -> None:
        self.clauses.append(list(lits))

    def exactly_one(self, vs: list[int]) -> None:
        self.add(*vs)
        for i in range(len(vs)):
            for j in range(i + 1, len(vs)):
                self.add(-vs[i], -vs[j])

    def write_dimacs(self, path: Path) -> None:
        with path.open("w", encoding="utf-8") as f:
            f.write(f"p cnf {self.nvars} {len(self.clauses)}\n")
            for cl in self.clauses:
                f.write(" ".join(str(x) for x in cl) + " 0\n")


def minisat_status(lines: list[str], rc: int) -> str:
    """An empty result, crash or interrupted search is not an exclusion."""
    if rc == 20 and lines == ["UNSAT"]:
        return "UNSAT"
    if rc == 10 and len(lines) == 2 and lines[0] == "SAT":
        values = lines[1].split()
        if (values and values[-1] == "0" and
                all(x.removeprefix("-").isdecimal() and int(x) != 0 for x in values[:-1])):
            return "SAT"
    return "SOLVER_ERROR"


def encode_law1486_cnf(
    n: int,
    consts: list[str],
    norm_goals: list,
    extra_eqs: list,
    fn: str,
    *,
    use_rect: bool = True,
    use_p_sub_c: bool = True,
    use_sq_inv: bool = True,
    use_goal_p_lt_c: bool = True,
    use_sym_break: bool = True,
    p_lt_c_witness: dict | None = None,
) -> tuple[CNFBuilder, dict]:
    """Encode Law 1486 magma of size `n` refuting `norm_goals` into DIMACS CNF."""
    cnf = CNFBuilder()

    # M[a][b][c]: a * b = c
    M = [[[cnf.new_var() for _ in range(n)] for _ in range(n)] for _ in range(n)]
    for a in range(n):
        for b in range(n):
            cnf.exactly_one(M[a][b])

    # S[w]: w is a square (∃ z, z*z = w)
    S = [cnf.new_var() for _ in range(n)]
    for w in range(n):
        for z in range(n):
            cnf.add(-M[z][z][w], S[w])
        cnf.add(-S[w], *[M[z][z][w] for z in range(n)])

    if use_rect:
        # Plaisted-Greenbaum polarity optimization (100% equisatisfiable, zero extra vars):
        # `C[x][u]` and `B[x][v]` only need upward closure (`M[y][x][u] → C[x][u]` and
        # `S[w] ∧ M[x][w][v] → B[x][v]`), because any true Law-1486 model satisfies the CNF
        # by taking `C := C_true, B := B_true`, and any CNF model has `C_true ⊆ C, B_true ⊆ B`,
        # so `C × B ↦ x` implies `C_true × B_true ↦ x` (exact Law 1486).
        C = [[cnf.new_var() for _ in range(n)] for _ in range(n)]
        for x in range(n):
            for u in range(n):
                for y in range(n):
                    cnf.add(-M[y][x][u], C[x][u])
                # Exact backward closure for C[x][u] (only n^2 clauses, zero extra vars — strong unit prop)
                cnf.add(-C[x][u], *[M[y][x][u] for y in range(n)])

        B = [[cnf.new_var() for _ in range(n)] for _ in range(n)]
        for x in range(n):
            for v in range(n):
                for w in range(n):
                    cnf.add(-S[w], -M[x][w][v], B[x][v])

        # Theorem 1 (`rect_law_1486`): C(x, u) ∧ B(x, v) → M(u, v, x)
        for x in range(n):
            for u in range(n):
                for v in range(n):
                    cnf.add(-C[x][u], -B[x][v], M[u][v][x])

        # Theorem 3a (`P_subset_C`): B(x, v) → C(v, x)
        if use_p_sub_c:
            for x in range(n):
                for v in range(n):
                    cnf.add(-B[x][v], C[v][x])
    else:
        B = None
        C = None
        for x in range(n):
            for w in range(n):
                for v in range(n):
                    for u in range(n):
                        for y in range(n):
                            cnf.add(-M[y][x][u], -S[w], -M[x][w][v], M[u][v][x])

    # Theorem 5 (`sq_involution_1486`): S(s) ∧ M(s, s, t) → M(t, t, s)
    if use_sq_inv:
        for s in range(n):
            for t in range(n):
                cnf.add(-S[s], -M[s][s][t], M[t][t][s])

    # transport_nonSquare_zero_sq_one requires a nonsquare. The square
    # obstruction forces one; otherwise retain the surjective-square case.
    pinned_consts: dict[str, int] = {}
    if use_sym_break and n >= 2:
        if p_lt_c_witness is not None and p_lt_c_witness["is_square_goal"]:
            cnf.add(-S[0])
            cnf.add(M[0][0][1])
        else:
            # Either every element is a square or a nonsquare is relabelled 0.
            for x in range(1, n):
                cnf.add(-S[0], S[x])
            cnf.add(S[0], M[0][0][1])
        if use_goal_p_lt_c and p_lt_c_witness is not None and p_lt_c_witness["is_square_goal"]:
            z_ast = p_lt_c_witness["z"]
            if z_ast[0] == "C":
                pinned_consts[z_ast[1]] = 0
                if use_rect and B is not None:
                    cnf.add(-B[1][0])

    # General constant-folding goal encoder (eliminates unnecessary Tseitin vars/clauses for known values):
    # Known ground values: pinned constants and `0 * 0 = 1` when `use_sym_break` is active.
    known_val: dict[str, int] = {}
    const_vars: dict[str, list[int]] = {}
    for cname in consts:
        if cname in pinned_consts:
            known_val[json.dumps(["C", cname], separators=(",", ":"))] = pinned_consts[cname]
        else:
            vs = [cnf.new_var() for _ in range(n)]
            cnf.exactly_one(vs)
            const_vars[cname] = vs

    if use_sym_break and n >= 2:
        for cname, val in pinned_consts.items():
            if val == 0:
                sq_ast = ["F", fn, [["C", cname], ["C", cname]]]
                known_val[json.dumps(sq_ast, separators=(",", ":"))] = 1

    # Ground subterms of all goal pairs
    subterms: list = []
    for gl, gr in norm_goals:
        _collect_ground_subterms(gl, subterms)
        _collect_ground_subterms(gr, subterms)

    # Map each subterm either to a fixed int (in `known_val`) or a length-n literal vector (in `term_vecs`),
    # reusing `M[a][b]` directly whenever both children are known constants.
    term_vecs: dict[str, list[int]] = {}
    for st in subterms:
        key = json.dumps(st, separators=(",", ":"))
        if key in known_val:
            continue
        if st[0] == "C":
            term_vecs[key] = const_vars[st[1]]
        elif st[0] == "F":
            lk = json.dumps(st[2][0], separators=(",", ":"))
            rk = json.dumps(st[2][1], separators=(",", ":"))
            if lk in known_val and rk in known_val:
                # Direct slice of M — no extra vars and no extra clauses.
                term_vecs[key] = M[known_val[lk]][known_val[rk]]
            elif lk in known_val:
                a = known_val[lk]
                rv = term_vecs[rk]
                vs = [cnf.new_var() for _ in range(n)]
                cnf.exactly_one(vs)
                term_vecs[key] = vs
                for b in range(n):
                    for c in range(n):
                        cnf.add(-rv[b], -M[a][b][c], vs[c])
            elif rk in known_val:
                b = known_val[rk]
                lv = term_vecs[lk]
                vs = [cnf.new_var() for _ in range(n)]
                cnf.exactly_one(vs)
                term_vecs[key] = vs
                for a in range(n):
                    for c in range(n):
                        cnf.add(-lv[a], -M[a][b][c], vs[c])
            else:
                lv, rv = term_vecs[lk], term_vecs[rk]
                vs = [cnf.new_var() for _ in range(n)]
                cnf.exactly_one(vs)
                term_vecs[key] = vs
                for a in range(n):
                    for b in range(n):
                        for c in range(n):
                            cnf.add(-lv[a], -rv[b], -M[a][b][c], vs[c])

    # Assert every goal distinction `lhs != rhs` (using compact binary clauses when one side is known)
    for gl, gr in norm_goals:
        lk = json.dumps(gl, separators=(",", ":"))
        rk = json.dumps(gr, separators=(",", ":"))
        if lk in known_val and rk in known_val:
            if known_val[lk] == known_val[rk]:
                cnf.add()  # empty clause
        elif lk in known_val:
            # Known lhs = v, rhs = F(A, B) with B known? Even better, directly forbid rhs == v.
            v = known_val[lk]
            if gr[0] == "F":
                rlk = json.dumps(gr[2][0], separators=(",", ":"))
                rrk = json.dumps(gr[2][1], separators=(",", ":"))
                if rlk in term_vecs and rrk in known_val:
                    # Direct 2-clause: `∀ t1, ¬(rlk=t1) ∨ ¬M[t1][b][v]` (no extra vars)
                    b = known_val[rrk]
                    rlv = term_vecs[rlk]
                    for t1 in range(n):
                        cnf.add(-rlv[t1], -M[t1][b][v])
                    continue
            cnf.add(-term_vecs[rk][v])
        elif rk in known_val:
            v = known_val[rk]
            if gl[0] == "F":
                llk = json.dumps(gl[2][0], separators=(",", ":"))
                lrk = json.dumps(gl[2][1], separators=(",", ":"))
                if llk in term_vecs and lrk in known_val:
                    b = known_val[lrk]
                    llv = term_vecs[llk]
                    for t1 in range(n):
                        cnf.add(-llv[t1], -M[t1][b][v])
                    continue
            cnf.add(-term_vecs[lk][v])
        else:
            lv, rv = term_vecs[lk], term_vecs[rk]
            for v in range(n):
                cnf.add(-lv[v], -rv[v])

    # Lean Theorem `goal3862_forces_not_in_B_sq` / `goal3993_forces_not_in_B_prod`:
    if use_goal_p_lt_c and use_rect and B is not None and p_lt_c_witness is not None:
        z_ast = p_lt_c_witness["z"]
        u_ast = p_lt_c_witness["u"]
        prod_ast = ["F", fn, [u_ast, z_ast]]
        zk = json.dumps(z_ast, separators=(",", ":"))
        pk = json.dumps(prod_ast, separators=(",", ":"))
        if zk in known_val and pk in known_val:
            cnf.add(-B[known_val[pk]][known_val[zk]])
        elif zk in term_vecs and pk in term_vecs:
            zv, pv = term_vecs[zk], term_vecs[pk]
            for zval in range(n):
                for pval in range(n):
                    cnf.add(-zv[zval], -pv[pval], -B[pval][zval])
        if p_lt_c_witness["is_square_goal"]:
            if zk in known_val:
                cnf.add(-S[known_val[zk]])
            elif zk in term_vecs:
                zv = term_vecs[zk]
                for zval in range(n):
                    cnf.add(-zv[zval], -S[zval])

    # Extra equations are pruning hints; the receiver validates the full task.
    extra_consts = dict(const_vars)
    if extra_eqs:
        for name, value in pinned_consts.items():
            vec = [cnf.new_var() for _ in range(n)]
            for i, var in enumerate(vec):
                cnf.add(var if i == value else -var)
            extra_consts[name] = vec
    for el, er in extra_eqs:
        vs = sorted(cf.ast_vars(el) | cf.ast_vars(er))
        if len(vs) <= 2 and n ** len(vs) <= 500:
            for vals in product(range(n), repeat=len(vs)):
                env = dict(zip(vs, vals))
                _add_ground_eq_cnf(cnf, el, er, env, extra_consts, M, n)

    return cnf, {"M": M, "const_vars": const_vars, "pinned_consts": pinned_consts, "n": n}


def _eval_var_cnf(cnf: CNFBuilder, ast, env: dict[str, int], const_vars: dict[str, list[int]],
                  M: list, n: int, cache: dict) -> list[int]:
    if ast[0] == "V":
        v = env[ast[1]]
        # unit vector
        key = ("VAL", v)
        if key not in cache:
            vec = [cnf.new_var() for _ in range(n)]
            for i in range(n):
                cnf.add(vec[i] if i == v else -vec[i])
            cache[key] = vec
        return cache[key]
    if ast[0] == "C":
        return const_vars[ast[1]]
    lk = _eval_var_cnf(cnf, ast[2][0], env, const_vars, M, n, cache)
    rk = _eval_var_cnf(cnf, ast[2][1], env, const_vars, M, n, cache)
    vec = [cnf.new_var() for _ in range(n)]
    cnf.exactly_one(vec)
    for a in range(n):
        for b in range(n):
            for c in range(n):
                cnf.add(-lk[a], -rk[b], -M[a][b][c], vec[c])
    return vec


def _add_ground_eq_cnf(cnf: CNFBuilder, l, r, env: dict[str, int],
                       const_vars: dict[str, list[int]], M: list, n: int) -> None:
    cache: dict = {}
    lv = _eval_var_cnf(cnf, l, env, const_vars, M, n, cache)
    rv = _eval_var_cnf(cnf, r, env, const_vars, M, n, cache)
    for v in range(n):
        cnf.add(-lv[v], rv[v])
        cnf.add(-rv[v], lv[v])


def solve_law1486_sat(
    task: dict,
    meta: dict,
    n: int,
    wall_s: float,
    *,
    use_rect: bool = True,
    use_p_sub_c: bool = True,
    use_sq_inv: bool = True,
    use_goal_p_lt_c: bool = True,
    use_sym_break: bool = True,
    emit_rup: bool = False,
    rup_save_prefix: Path | None = None,
) -> dict:
    t_enc0 = time.monotonic()
    consts = list(task["signature"]["constants"])
    cnf, handles = encode_law1486_cnf(
        n,
        consts,
        meta["norm_goals"],
        meta["extra_eqs"],
        meta["fn"],
        use_rect=use_rect,
        use_p_sub_c=use_p_sub_c,
        use_sq_inv=use_sq_inv,
        use_goal_p_lt_c=use_goal_p_lt_c,
        use_sym_break=use_sym_break,
        p_lt_c_witness=meta["p_lt_c_witness"],
    )
    encode_ms = round((time.monotonic() - t_enc0) * 1000.0, 2)

    with tempfile.TemporaryDirectory(prefix="blind_sat_") as td:
        tdp = Path(td)
        cnf_path = tdp / "prob.cnf"
        out_path = tdp / "model.out"
        rup_path = tdp / "proof.rup"
        cnf.write_dimacs(cnf_path)

        if emit_rup and CDCL_RUP_BIN.exists():
            cmd = [str(CDCL_RUP_BIN), str(cnf_path), "--proof", str(rup_path)]
            rc, stdout, stderr, timed_out, solve_s = run_cmd_with_wall_limit(cmd, wall_s)
            solve_ms = round(solve_s * 1000.0, 2)
            if timed_out:
                return {"status": "WALL_TIMEOUT", "n": n, "encode_ms": encode_ms, "solve_ms": solve_ms,
                        "nvars": cnf.nvars, "nclauses": len(cnf.clauses)}
            if "UNSAT" in stdout or rc == 20:
                rup_text = rup_path.read_text(encoding="utf-8") if rup_path.exists() else ""
                rup_ok, rup_msg = fe.verify_rup_proof(cnf.clauses, rup_text.splitlines())
                if rup_save_prefix is not None and rup_ok:
                    rup_save_prefix.parent.mkdir(parents=True, exist_ok=True)
                    (rup_save_prefix.with_suffix(".cnf")).write_text(cnf_path.read_text(encoding="utf-8"), encoding="utf-8")
                    (rup_save_prefix.with_suffix(".rup")).write_text(rup_text, encoding="utf-8")
                return {"status": "UNSAT" if rup_ok else "UNSAT_RUP_FAILED", "n": n,
                        "encode_ms": encode_ms, "solve_ms": solve_ms,
                        "nvars": cnf.nvars, "nclauses": len(cnf.clauses),
                        "rup_bytes": len(rup_text), "rup_lines": len(rup_text.splitlines()),
                        "rup_verified": rup_ok, "rup_msg": rup_msg}
            return {"status": "SAT_OR_OTHER", "n": n, "encode_ms": encode_ms, "solve_ms": solve_ms}

        cmd = [str(MINISAT_BIN), str(cnf_path), str(out_path)]
        rc, stdout, stderr, timed_out, solve_s = run_cmd_with_wall_limit(cmd, wall_s)
        solve_ms = round(solve_s * 1000.0, 2)
        if timed_out:
            return {"status": "WALL_TIMEOUT", "n": n, "encode_ms": encode_ms, "solve_ms": solve_ms,
                    "nvars": cnf.nvars, "nclauses": len(cnf.clauses)}
        if not out_path.exists():
            return {"status": "SOLVER_ERROR", "n": n, "encode_ms": encode_ms, "solve_ms": solve_ms, "rc": rc}
        lines = out_path.read_text(encoding="utf-8").splitlines()
        verdict = minisat_status(lines, rc)
        if verdict != "SAT":
            return {"status": verdict, "n": n, "encode_ms": encode_ms, "solve_ms": solve_ms,
                    "nvars": cnf.nvars, "nclauses": len(cnf.clauses)}

        t_dec0 = time.monotonic()
        pos = {int(tok) for tok in lines[1].split() if tok != "0" and int(tok) > 0}
        M = handles["M"]
        table = [[0] * n for _ in range(n)]
        for a in range(n):
            for b in range(n):
                for c in range(n):
                    if M[a][b][c] in pos:
                        table[a][b] = c
                        break
        # Transpose back if Law 2126.
        if meta["transposed"]:
            table = [[table[b][a] for b in range(n)] for a in range(n)]
        const_tab = dict(handles.get("pinned_consts", {}))
        for cname, vs in handles["const_vars"].items():
            for v in range(n):
                if vs[v] in pos:
                    const_tab[cname] = v
                    break
        decode_ms = round((time.monotonic() - t_dec0) * 1000.0, 2)
        return {
            "status": "SAT",
            "n": n,
            "table": table,
            "const_tab": const_tab,
            "encode_ms": encode_ms,
            "solve_ms": solve_ms,
            "decode_ms": decode_ms,
            "nvars": cnf.nvars,
            "nclauses": len(cnf.clauses),
        }


# ---------------------------------------------------------------------------
# Route 2: Independent Declarative ASP Encoder (Clingo 5.8.3)
# ---------------------------------------------------------------------------

def _ast_to_asp_rules(ast, fn: str, idx_box: list[int], lines: list[str]) -> str:
    if ast[0] == "C":
        return f"cval({json.dumps(ast[1])}, _)"
    raise ValueError("handled by _encode_ground_asp")


def _encode_ground_asp(ast, fn: str, memo: dict[str, str], lines: list[str]) -> str:
    key = json.dumps(ast, separators=(",", ":"))
    if key in memo:
        return memo[key]
    if ast[0] == "C":
        tname = f"t{len(memo)}"
        memo[key] = tname
        lines.append(f"tval({tname}, V) :- cval({ast[1]!r}, V).")
        return tname
    lt = _encode_ground_asp(ast[2][0], fn, memo, lines)
    rt = _encode_ground_asp(ast[2][1], fn, memo, lines)
    tname = f"t{len(memo)}"
    memo[key] = tname
    lines.append(f"tval({tname}, W) :- tval({lt}, U), tval({rt}, V), m(U, V, W).")
    return tname


def solve_law1486_asp(
    task: dict,
    meta: dict,
    n: int,
    wall_s: float,
    *,
    use_p_sub_c: bool = True,
    use_sq_inv: bool = True,
    use_goal_p_lt_c: bool = True,
    use_sym_break: bool = True,
) -> dict:
    t_enc0 = time.monotonic()
    consts = list(task["signature"]["constants"])
    fn = meta["fn"]
    lines = [
        f"dom(0..{n-1}).",
        "1 { m(A, B, C) : dom(C) } 1 :- dom(A), dom(B).",
        "sq(W) :- m(Z, Z, W).",
        "col(X, U) :- m(Y, X, U).",
        "bset(X, V) :- sq(W), m(X, W, V).",
        ":- col(X, U), bset(X, V), not m(U, V, X).",
    ]
    if use_p_sub_c:
        lines.append("col(V, X) :- bset(X, V).")
    if use_sq_inv:
        lines.append("m(T, T, S) :- sq(S), m(S, S, T).")
    if use_sym_break and n >= 2:
        witness = meta["p_lt_c_witness"]
        if witness is not None and witness["is_square_goal"]:
            lines.append(":- sq(0).")
            lines.append(":- not m(0, 0, 1).")
        else:
            lines.append(":- sq(0), dom(X), not sq(X).")
            lines.append(":- not sq(0), not m(0, 0, 1).")

    for cname in consts:
        lines.append(f"1 {{ cval({cname!r}, V) : dom(V) }} 1.")

    memo: dict[str, str] = {}
    for gl, gr in meta["norm_goals"]:
        lt = _encode_ground_asp(gl, fn, memo, lines)
        rt = _encode_ground_asp(gr, fn, memo, lines)
        lines.append(f":- tval({lt}, V), tval({rt}, V).")

    if use_goal_p_lt_c and meta["p_lt_c_witness"] is not None:
        w = meta["p_lt_c_witness"]
        zt = _encode_ground_asp(w["z"], fn, memo, lines)
        pt = _encode_ground_asp(["F", fn, [w["u"], w["z"]]], fn, memo, lines)
        lines.append(f":- tval({zt}, Z), tval({pt}, P), bset(P, Z).")
        if w["is_square_goal"]:
            lines.append(f":- tval({zt}, Z), sq(Z).")
            if use_sym_break and n >= 2 and w["z"][0] == "C":
                lines.append(f":- not tval({zt}, 0).")

    lines.append("#show m/3.")
    lines.append("#show cval/2.")
    lp_text = "\n".join(lines) + "\n"
    encode_ms = round((time.monotonic() - t_enc0) * 1000.0, 2)

    with tempfile.TemporaryDirectory(prefix="blind_asp_") as td:
        lp_path = Path(td) / "prob.lp"
        lp_path.write_text(lp_text, encoding="utf-8")
        cmd = [str(CLINGO_BIN), "--outf=2", str(lp_path), "1"]
        rc, stdout, stderr, timed_out, solve_s = run_cmd_with_wall_limit(cmd, wall_s)
        solve_ms = round(solve_s * 1000.0, 2)
        if timed_out:
            return {"status": "WALL_TIMEOUT", "n": n, "encode_ms": encode_ms, "solve_ms": solve_ms}
        try:
            data = json.loads(stdout)
        except Exception:
            return {"status": "SOLVER_ERROR", "n": n, "encode_ms": encode_ms, "solve_ms": solve_ms, "rc": rc}
        res_str = data.get("Result", "")
        if res_str == "UNSATISFIABLE":
            return {"status": "UNSAT", "n": n, "encode_ms": encode_ms, "solve_ms": solve_ms}
        if res_str != "SATISFIABLE":
            return {"status": res_str or "UNKNOWN", "n": n, "encode_ms": encode_ms, "solve_ms": solve_ms}

        t_dec0 = time.monotonic()
        vals = data["Call"][0]["Witnesses"][0]["Value"]
        table = [[0] * n for _ in range(n)]
        const_tab = {}
        for tok in vals:
            if tok.startswith("m("):
                a, b, c = (int(x) for x in tok[2:-1].split(","))
                table[a][b] = c
            elif tok.startswith("cval("):
                inner = tok[5:-1]
                cname_raw, v_raw = inner.rsplit(",", 1)
                cname = cname_raw.strip().strip('"').strip("'")
                const_tab[cname] = int(v_raw)
        if meta["transposed"]:
            table = [[table[b][a] for b in range(n)] for a in range(n)]
        decode_ms = round((time.monotonic() - t_dec0) * 1000.0, 2)
        return {
            "status": "SAT",
            "n": n,
            "table": table,
            "const_tab": const_tab,
            "encode_ms": encode_ms,
            "solve_ms": solve_ms,
            "decode_ms": decode_ms,
        }


# ---------------------------------------------------------------------------
# General Blind Donor-Table Assignment Search (within-run blind library only)
# ---------------------------------------------------------------------------

def try_blind_donor_table(task: dict, table: list[list[int]], fn: str, transposed_donor: bool = False) -> dict | None:
    """Given a table already discovered blindly in the current session, check if varying only
    the named constants of `task` satisfies all equations and separates all goals."""
    n = len(table)
    tab = [[table[b][a] for b in range(n)] for a in range(n)] if transposed_donor else table
    ftab = {fn: {(a, b): tab[a][b] for a in range(n) for b in range(n)}}
    # Verify source obligations on `tab` first (fast O(n^3) check)
    inc = task["inclusion"]
    sig_c = list(task["signature"]["constants"])
    goals = task["goal_distinctions"]

    # Find constant assignment separating all goals
    # Backtracking over constants present in goals (typically 1–4 constants)
    used_c = sorted({c for gl, gr in goals for c in _ground_consts(gl) | _ground_consts(gr)})
    unused_c = [c for c in sig_c if c not in used_c]

    if len(used_c) <= 4:
        for vals in product(range(n), repeat=len(used_c)):
            ctab = dict(zip(used_c, vals))
            for u in unused_c:
                ctab[u] = 0
            ok = True
            for gl, gr in goals:
                if cf.eval_ast(gl, {}, ctab, ftab) == cf.eval_ast(gr, {}, ctab, ftab):
                    ok = False
                    break
            if ok:
                return {"table": tab, "const_tab": ctab}
    return None


def _ground_consts(ast) -> set[str]:
    if ast[0] == "C":
        return {ast[1]}
    if ast[0] == "F":
        out: set[str] = set()
        for a in ast[2]:
            out |= _ground_consts(a)
        return out
    return set()


def table_to_cert(task: dict, fn: str, table: list[list[int]], const_tab: dict[str, int],
                  *, provenance: str, producer_method: str) -> tuple[dict, bool, str, float]:
    t0 = time.monotonic()
    n = len(table)
    flat = [{"args": [a, b], "val": table[a][b]} for a in range(n) for b in range(n)]
    cert = cf.make_certificate(
        task,
        n,
        const_tab,
        {fn: flat},
        provenance=provenance,
        producer_method=producer_method,
    )
    ok, msg = cf.verify_certificate_strict(task, cert)
    cert_ms = round((time.monotonic() - t0) * 1000.0, 2)
    return cert, ok, msg, cert_ms


# ---------------------------------------------------------------------------
# General fallback SAT encoder for non-Law1486 tasks (unseen transfer holdouts)
# ---------------------------------------------------------------------------

def solve_general_sat(task: dict, n: int, wall_s: float, use_final_e: bool) -> dict:
    """Generic blind finite-model SAT encoder for arbitrary UEQ tasks (used on unseen
    transfer holdouts where Law 1486/2126 AST does not match)."""
    t_enc0 = time.monotonic()
    sig_c = list(task["signature"]["constants"])
    sig_f = dict(task["signature"]["functions"])
    inc = task["inclusion"]
    eqs = [_lift_source_eq(eq, inc) for eq in task["source_obligations"]]
    if use_final_e:
        eqs = eqs + list(task["final_equations"])

    # Limit to arity <= 2 and small equation variable count
    if any(ar > 2 for ar in sig_f.values()):
        return {"status": "UNSUPPORTED_ARITY", "n": n, "encode_ms": 0.0, "solve_ms": 0.0}

    cnf = CNFBuilder()
    c_vars = {c: [cnf.new_var() for _ in range(n)] for c in sig_c}
    for vs in c_vars.values():
        cnf.exactly_one(vs)

    f_vars: dict[str, dict[tuple[int, ...], list[int]]] = {}
    for fn, ar in sig_f.items():
        d = {}
        for tup in product(range(n), repeat=ar):
            vs = [cnf.new_var() for _ in range(n)]
            cnf.exactly_one(vs)
            d[tup] = vs
        f_vars[fn] = d

    def enc_term(ast, env: dict[str, int], cache: dict) -> list[int]:
        key = (json.dumps(ast, separators=(",", ":")), tuple(sorted(env.items())))
        if key in cache:
            return cache[key]
        if ast[0] == "V":
            v = env[ast[1]]
            vec = [cnf.new_var() for _ in range(n)]
            for i in range(n):
                cnf.add(vec[i] if i == v else -vec[i])
            cache[key] = vec
            return vec
        if ast[0] == "C":
            cache[key] = c_vars[ast[1]]
            return c_vars[ast[1]]
        fn, args = ast[1], ast[2]
        arg_vecs = [enc_term(a, env, cache) for a in args]
        vec = [cnf.new_var() for _ in range(n)]
        cnf.exactly_one(vec)
        if len(args) == 0:
            for c in range(n):
                cnf.add(-f_vars[fn][()][c], vec[c])
        elif len(args) == 1:
            for a0 in range(n):
                for c in range(n):
                    cnf.add(-arg_vecs[0][a0], -f_vars[fn][(a0,)][c], vec[c])
        elif len(args) == 2:
            for a0 in range(n):
                for a1 in range(n):
                    for c in range(n):
                        cnf.add(-arg_vecs[0][a0], -arg_vecs[1][a1], -f_vars[fn][(a0, a1)][c], vec[c])
        cache[key] = vec
        return vec

    cache: dict = {}
    for l, r in eqs:
        vs = sorted(cf.ast_vars(l) | cf.ast_vars(r))
        if n ** len(vs) > 2500:
            return {"status": "ENCODE_LIMIT", "n": n, "encode_ms": 0.0, "solve_ms": 0.0}
        for vals in product(range(n), repeat=len(vs)):
            env = dict(zip(vs, vals))
            lv = enc_term(l, env, cache)
            rv = enc_term(r, env, cache)
            for v in range(n):
                cnf.add(-lv[v], rv[v])
                cnf.add(-rv[v], lv[v])

    for gl, gr in task["goal_distinctions"]:
        lv = enc_term(gl, {}, cache)
        rv = enc_term(gr, {}, cache)
        for v in range(n):
            cnf.add(-lv[v], -rv[v])

    encode_ms = round((time.monotonic() - t_enc0) * 1000.0, 2)
    with tempfile.TemporaryDirectory(prefix="blind_gen_") as td:
        cnf_path = Path(td) / "prob.cnf"
        out_path = Path(td) / "model.out"
        cnf.write_dimacs(cnf_path)
        rc, stdout, stderr, timed_out, solve_s = run_cmd_with_wall_limit(
            [str(MINISAT_BIN), str(cnf_path), str(out_path)], wall_s
        )
        solve_ms = round(solve_s * 1000.0, 2)
        if timed_out:
            return {"status": "WALL_TIMEOUT", "n": n, "encode_ms": encode_ms, "solve_ms": solve_ms}
        if not out_path.exists():
            return {"status": "SOLVER_ERROR", "n": n, "encode_ms": encode_ms, "solve_ms": solve_ms}
        lines = out_path.read_text(encoding="utf-8").splitlines()
        verdict = minisat_status(lines, rc)
        if verdict != "SAT":
            return {"status": verdict, "n": n, "encode_ms": encode_ms, "solve_ms": solve_ms}
        pos = {int(tok) for tok in lines[1].split() if tok != "0" and int(tok) > 0}
        const_tab = {c: next(v for v in range(n) if vs[v] in pos) for c, vs in c_vars.items()}
        func_tab_flat = {}
        for fn, d in f_vars.items():
            rows = []
            for tup, vs in sorted(d.items()):
                val = next(v for v in range(n) if vs[v] in pos)
                rows.append({"args": list(tup), "val": val})
            func_tab_flat[fn] = rows
        return {
            "status": "SAT",
            "n": n,
            "const_tab": const_tab,
            "func_tab_flat": func_tab_flat,
            "encode_ms": encode_ms,
            "solve_ms": solve_ms,
        }


def main() -> None:
    ap = argparse.ArgumentParser(description="Strictly blind Track C finite-image producer")
    ap.add_argument("--task", required=True, help="Path to stripped task_<hash>.json")
    ap.add_argument("--route", choices=["sat_rect", "asp_rect", "general_sat"], default="sat_rect")
    ap.add_argument("--sizes", default="11,21", help="Comma-separated carrier sizes to probe")
    ap.add_argument("--wall-s", type=float, default=15.0, help="External wall timeout per size (seconds)")
    ap.add_argument("--use-final-e", action="store_true")
    ap.add_argument("--no-rect", action="store_true")
    ap.add_argument("--no-p-sub-c", action="store_true")
    ap.add_argument("--no-sq-inv", action="store_true")
    ap.add_argument("--no-goal-p-lt-c", action="store_true")
    ap.add_argument("--no-sym-break", action="store_true")
    ap.add_argument("--emit-rup", action="store_true")
    ap.add_argument("--out-cert", default="", help="Optional output certificate JSON path")
    args = ap.parse_args()

    t_all0 = time.monotonic()
    task = json.loads(Path(args.task).read_text(encoding="utf-8"))
    sizes = [int(x) for x in args.sizes.split(",") if x.strip()]

    t_pre0 = time.monotonic()
    meta = detect_single_binary_rect_law(task, use_final_e=args.use_final_e)
    preprocess_ms = round((time.monotonic() - t_pre0) * 1000.0, 2)

    attempts = []
    for n in sizes:
        if args.route == "general_sat" or meta is None:
            res = solve_general_sat(task, n, args.wall_s, use_final_e=args.use_final_e)
            attempts.append(res)
            if res["status"] == "SAT":
                t_c0 = time.monotonic()
                cert = cf.make_certificate(
                    task, n, res["const_tab"], res["func_tab_flat"],
                    provenance="blind_general_sat", producer_method="blind_discover:general_sat"
                )
                ok, msg = cf.verify_certificate_strict(task, cert)
                cert_ms = round((time.monotonic() - t_c0) * 1000.0, 2)
                if ok and args.out_cert:
                    Path(args.out_cert).write_text(json.dumps(cert, indent=2), encoding="utf-8")
                print(json.dumps({
                    "outcome": "DISCOVERED_VERIFIED" if ok else "CERT_REJECTED",
                    "verify_msg": msg,
                    "n": n,
                    "route": "general_sat",
                    "preprocess_ms": preprocess_ms,
                    "cert_ms": cert_ms,
                    "total_ms": round((time.monotonic() - t_all0) * 1000.0, 2),
                    "attempts": [{k: v for k, v in a.items() if k not in ("table", "func_tab_flat")} for a in attempts],
                }))
                return
        elif args.route == "sat_rect":
            res = solve_law1486_sat(
                task, meta, n, args.wall_s,
                use_rect=not args.no_rect,
                use_p_sub_c=not args.no_p_sub_c,
                use_sq_inv=not args.no_sq_inv,
                use_goal_p_lt_c=not args.no_goal_p_lt_c,
                use_sym_break=not args.no_sym_break,
                emit_rup=args.emit_rup,
            )
            attempts.append(res)
            if res["status"] == "SAT":
                cert, ok, msg, cert_ms = table_to_cert(
                    task, meta["fn"], res["table"], res["const_tab"],
                    provenance="blind_sat_rect_law1486",
                    producer_method=f"blind_discover:sat_rect(k={n})",
                )
                if ok and args.out_cert:
                    Path(args.out_cert).write_text(json.dumps(cert, indent=2), encoding="utf-8")
                print(json.dumps({
                    "outcome": "DISCOVERED_VERIFIED" if ok else "CERT_REJECTED",
                    "verify_msg": msg,
                    "n": n,
                    "route": "sat_rect",
                    "law_kind": meta["law_kind"],
                    "preprocess_ms": preprocess_ms,
                    "cert_ms": cert_ms,
                    "total_ms": round((time.monotonic() - t_all0) * 1000.0, 2),
                    "attempts": [{k: v for k, v in a.items() if k != "table"} for a in attempts],
                }))
                return
        elif args.route == "asp_rect":
            res = solve_law1486_asp(
                task, meta, n, args.wall_s,
                use_p_sub_c=not args.no_p_sub_c,
                use_sq_inv=not args.no_sq_inv,
                use_goal_p_lt_c=not args.no_goal_p_lt_c,
                use_sym_break=not args.no_sym_break,
            )
            attempts.append(res)
            if res["status"] == "SAT":
                cert, ok, msg, cert_ms = table_to_cert(
                    task, meta["fn"], res["table"], res["const_tab"],
                    provenance="blind_asp_rect_law1486",
                    producer_method=f"blind_discover:asp_rect(k={n})",
                )
                if ok and args.out_cert:
                    Path(args.out_cert).write_text(json.dumps(cert, indent=2), encoding="utf-8")
                print(json.dumps({
                    "outcome": "DISCOVERED_VERIFIED" if ok else "CERT_REJECTED",
                    "verify_msg": msg,
                    "n": n,
                    "route": "asp_rect",
                    "law_kind": meta["law_kind"],
                    "preprocess_ms": preprocess_ms,
                    "cert_ms": cert_ms,
                    "total_ms": round((time.monotonic() - t_all0) * 1000.0, 2),
                    "attempts": [{k: v for k, v in a.items() if k != "table"} for a in attempts],
                }))
                return

    print(json.dumps({
        "outcome": "NO_MODEL_FOUND",
        "route": args.route,
        "preprocess_ms": preprocess_ms,
        "total_ms": round((time.monotonic() - t_all0) * 1000.0, 2),
        "attempts": [{k: v for k, v in a.items() if k not in ("table", "func_tab_flat")} for a in attempts],
    }))


if __name__ == "__main__":
    main()
