#!/usr/bin/env python3
"""Replay all 210 STAMP finite-impossibility proofs (78 direct + 132 reconstructed from E)
through native CeTTa higher-order GSLT -> Transform (`FiniteBijectivity.module`),
using one isolated GSLT theory per input law, scoped hypothetical goal `goalNeq`,
exact endpoint verification, and 210/210 changed-conclusion refusal controls.
"""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
import sys
import tempfile
import time
from hashlib import sha256
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

HERE = Path(__file__).resolve().parent
SAT_DIR = HERE.parent
AIHUB = (SAT_DIR / "../../..").resolve()
sys.path.insert(0, str(SAT_DIR))

import subprocess
from stamp_replay import problem, require
import vampire_extract as v
import re
from gslt import check_gslt_transform as engine
from gslt.check_gslt_transform_stamp78 import compile_law

def run_tcalc_budget(program_text: str, queries: List[str], tag: str, budget: int = 500000) -> Tuple[int, List[str], str]:
    qpath = engine.WORK / f"run_{tag}.tcalc"
    qpath.write_text(program_text + "\n" + "\n".join(queries) + "\n")
    res = subprocess.run(
        [str(engine.CETTA), "--lang", "tcalc", "--profile", f"budget={budget}", str(qpath)],
        capture_output=True, text=True, timeout=60,
    )
    return res.returncode, res.stdout.splitlines(), res.stderr.strip()

def confirm_budget(program: str, proof: str, left: str, right: str) -> Tuple[str, str]:
    cmd = f"(derive proves {proof})"
    rc, lines, err = run_tcalc_budget(program, [cmd], "orient")
    answers = [s for s in lines if s.startswith("(answer ")]
    if rc or len(answers) != 1:
        raise ValueError(f"expected a unique equation: {err} {lines[:1]}")
    if answers[0].startswith(f"(answer proves (arguments {right} {left}) (evidence "):
        proof = f'("PSymm" {proof})'
    elif not answers[0].startswith(f"(answer proves (arguments {left} {right}) (evidence "):
        raise ValueError("proof concludes a different equation")
    goal = f"(refutes {proof} {left} {right})"
    rc2, lines2, err2 = run_tcalc_budget(program, [f"(derive {goal[1:]}"], "derive_refute")
    answered = [ln for ln in lines2 if ln.startswith("(queried ") and ln.endswith(" answered)")]
    receipts = [ln for ln in lines2 if ln.startswith("(derivation ")]
    if rc2 or not answered or not receipts:
        raise ValueError(f"refute not answered: {err2} {lines2[-3:]}")
    receipt = receipts[-1]
    return proof, receipt


BASE = AIHUB / "scratch/effective-models-20261221"
RECEIPTS_PATH = BASE / "step3_132/kernel_210_receipts.json"

# --- Raw term helpers matching ClauseArticle (`fresh d false = 2*i`, `fresh d true = 2*i+1`) ---

def term_slots(t) -> set:
    if t[0] == "slot":
        return {t[1]}
    out = set()
    for a in t[2]:
        out |= term_slots(a)
    return out

def apply_sub(sub: Dict[int, Any], t):
    if t[0] == "slot":
        return sub.get(t[1], t)
    return ["node", t[1], [apply_sub(sub, a) for a in t[2]]]

def map_slots(fn, t):
    if t[0] == "slot":
        return ["slot", fn(t[1])]
    return ["node", t[1], [map_slots(fn, a) for a in t[2]]]

def occurs_slot(v: int, t) -> bool:
    if t[0] == "slot":
        return t[1] == v
    return any(occurs_slot(v, a) for a in t[2])

def unify_terms(t1, t2) -> Optional[Dict[int, Any]]:
    eqs = [(t1, t2)]
    sub: Dict[int, Any] = {}
    while eqs:
        a, b = eqs.pop(0)
        a = apply_sub(sub, a)
        b = apply_sub(sub, b)
        if a == b:
            continue
        if a[0] == "slot":
            v = a[1]
            if occurs_slot(v, b):
                return None
            new_sub = {k: apply_sub({v: b}, val) for k, val in sub.items()}
            new_sub[v] = b
            sub = new_sub
        elif b[0] == "slot":
            v = b[1]
            if occurs_slot(v, a):
                return None
            new_sub = {k: apply_sub({v: a}, val) for k, val in sub.items()}
            new_sub[v] = a
            sub = new_sub
        else:
            if a[1] != b[1] or len(a[2]) != len(b[2]):
                return None
            for x, y in zip(a[2], b[2]):
                eqs.append((x, y))
    return sub

def subterm_at(t, path: List[int]):
    cur = t
    for idx in path:
        cur = cur[2][idx]
    return cur

def replace_at(t, path: List[int], rep):
    if not path:
        return rep
    i = path[0]
    args = list(t[2])
    args[i] = replace_at(args[i], path[1:], rep)
    return ["node", t[1], args]

@dataclass(frozen=True)
class Diagonal:
    """Keeps paths into a unary application valid until scoped emission."""
    body: list
    first: int
    second: int


def diagonal_rows(st, stock, ops):
    """Eliminate this fresh extension in favor of a scoped diagonal proof."""
    x, y, w = st["x0"], st["y0"], st["w0"]
    i, name = st["srcIdx"], st["invName"]
    if (type(i) is not int or not 0 <= i < len(stock) or stock[i]["kind"] != "pos"
            or type(st["flip"]) is not bool or not isinstance(name, str)
            or not name or name in {f for f, _ in ops} | {"eq"}):
        raise ValueError("missing positive premise or nonfresh inverse")
    if len({x, y, w}) != 3 or any(type(v) is not int or v < 0 for v in (x, y, w)):
        raise ValueError("expected three distinct inverse parameters")
    L, G, H = st["L"], st["G"], st["Gbody"]
    if not term_slots(L) <= {x, y} or not term_slots(H) <= {w, x}:
        raise ValueError("open parameter in diagonal or factorization")
    X, Y = ["slot", x], ["slot", y]
    S = apply_sub({x: Y}, L)
    lhs = apply_sub({x: G}, L)
    src = stock[i]
    if apply_sub({w: S}, H) != G or src["lits"] != [
            (True, X, lhs) if st["flip"] else (True, lhs, X)]:
        raise ValueError("premise does not justify this diagonal")
    cite = mk_symm(src["pf"]) if st["flip"] else src["pf"]
    # S(y) = L(y,y), D(t) = H(t,t). Rotate the cited equation in x
    # at x=y to get D(S(y))=y. Rotate once more to get S(D(t))=t.
    inv = Diagonal(H, w, x)

    def inverse(t):
        return ["node", inv, [t]]

    def left(t, ctr):
        z = fresh_var(ctr, "z")
        env = {y: t, x: z}
        return (f'("PRotate" ({z}. {raw_to_tcalc(L, env)}) ({z}. {raw_to_tcalc(G, env)}) '
                f'({z}. {cite(env, ctr)}) {t})')

    def right(t, ctr):
        z = fresh_var(ctr, "z")
        d = raw_to_tcalc(H, {w: z, x: z})
        return f'("PRotate" ({z}. {d}) ({z}. {raw_to_tcalc(S, {y: z})}) ({z}. {left(z, ctr)}) {t})'

    def row(term, proof):
        return {"vars": {y}, "lits": [(True, term, Y)], "kind": "pos",
                "pf": lambda bm, ctr: proof(bm.get(y, '("A")'), ctr)}

    return row(apply_sub({y: inverse(Y)}, S), right), row(inverse(S), left)


def raw_to_tcalc(t, bmap: Dict[int, str], fallback: str = '("A")') -> str:
    if t[0] == "slot":
        return bmap.get(t[1], fallback)
    args = t[2]
    if isinstance(t[1], Diagonal):
        diag, (arg,) = t[1], args
        value = raw_to_tcalc(arg, bmap, fallback)
        return raw_to_tcalc(diag.body, {diag.first: value, diag.second: value})
    fn = t[1].upper()
    if not args:
        return f'("{fn}")'
    return f'("{fn}" ' + " ".join(raw_to_tcalc(a, bmap, fallback) for a in args) + ")"

def raw_to_module(t, vmap: Dict[int, str]) -> str:
    if t[0] == "slot":
        return vmap[t[1]]
    fn = t[1].upper()
    args = ", ".join(raw_to_module(a, vmap) for a in t[2])
    return f'"{fn}"({args})'

def make_module_for_item(item: dict) -> str:
    ax_clause = item["inputs"][0]
    eq_node = ax_clause["lits"][0][1]
    lhs, rhs = eq_node[2][0], eq_node[2][1]
    width = ax_clause["width"]
    vars_list = list(range(width))
    arg_names = [f"v{i}" for i in vars_list]
    vmap = dict(zip(vars_list, arg_names))
    params = ", ".join(f"{a}:Term" for a in arg_names)
    l_mod = raw_to_module(lhs, vmap)
    r_mod = raw_to_module(rhs, vmap)

    source = (HERE / "FiniteBijectivity.module").read_text()
    prefix, end, _ = source.partition("  Theory Stamp477(")
    if not end:
        raise ValueError("missing FiniteQuestion theory")

    extra_consts = [name for name, ar in item["ops"] if ar == 0 and name.lower() not in ("a", "b")]
    const_decls = "\n".join(f'      {c.upper()} . |- "{c}" : Term;' for c in extra_consts)

    return prefix + f'''  Theory Law(base:FiniteQuestion) {{
    base
    Terms {{
{const_decls}
      PAx . {params} |- "ax" {" ".join(arg_names)} : Proof;
    }}
    Inferences {{
      Ax . {params} |- proves("PAx"({", ".join(arg_names)}), {l_mod}, {r_mod});
    }}
  }}
  Theory RunLaw() {{ Law(FiniteQuestion(MagmaSig(Base()))) }}
  theory RunLaw()
}}
'''


def fresh_var(ctr: List[int], pfx: str = "x") -> str:
    ctr[0] += 1
    return f"{pfx}{ctr[0]}"

def mk_refl(t, fb):
    return lambda bmap, ctr: f'("PRefl" {raw_to_tcalc(t, bmap, fb)})'

def mk_symm(pf):
    return lambda bmap, ctr: f'("PSymm" {pf(bmap, ctr)})'

def mk_trans(p1, p2):
    return lambda bmap, ctr: f'("PTrans" {p1(bmap, ctr)} {p2(bmap, ctr)})'

def mk_cong(host_term, path: List[int], p_sub, fb):
    if not path:
        return p_sub
    def build(bmap, ctr):
        z = fresh_var(ctr, "z")
        hole_id = -1 - ctr[0]
        ctx_raw = replace_at(host_term, path, ["slot", hole_id])
        b_ctx = dict(bmap)
        b_ctx[hole_id] = z
        return f'("PCong" ({z}. {raw_to_tcalc(ctx_raw, b_ctx, fb)}) {p_sub(bmap, ctr)})'
    return build

def subst_pf(pf, sub: Dict[int, Any], fb):
    def build(bmap, ctr):
        new_bmap = dict(bmap)
        for k, raw_t in sub.items():
            new_bmap[k] = raw_to_tcalc(raw_t, bmap, fb)
        return pf(new_bmap, ctr)
    return build

def remap_pf(pf, slot_fn, mu: Dict[int, Any], all_vars: set, fb):
    """Build proof `pf` evaluated at `k ↦ mu(slot_fn(k))` in caller's `bmap`."""
    def build(bmap, ctr):
        inner = {}
        for k in all_vars:
            t_mapped = apply_sub(mu, ["slot", slot_fn(k)])
            inner[k] = raw_to_tcalc(t_mapped, bmap, fb)
        return pf(inner, ctr)
    return build


def translate_kernel_receipt_to_ho_proof(item: dict) -> str:
    c_fallback_name = next(name for name, ar in item["ops"] if ar == 0)
    fb = f'("{c_fallback_name.upper()}")'
    stock: List[dict] = []
    extended = False

    c0 = item["inputs"][0]
    w0 = c0["width"]
    eq0 = c0["lits"][0][1]
    l0, r0 = eq0[2][0], eq0[2][1]
    def ax0_pf(bmap, ctr, w=w0, fb_=fb):
        args = " ".join(bmap.get(i, fb_) for i in range(w))
        return f'("PAx" {args})' if args else '("PAx")'
    stock.append({"vars": set(range(w0)), "lits": [(True, l0, r0)], "kind": "pos", "pf": ax0_pf})

    c1 = item["inputs"][1]
    eq1 = c1["lits"][0][1]
    gL, gR = eq1[2][0], eq1[2][1]
    stock.append({"vars": set(range(c1["width"])), "lits": [(False, gL, gR)], "kind": "neg", "mk_refute": lambda p: p})

    final_goal_pf = None

    for st in item["steps"]:
        kind = st["kind"]
        if kind == "rotate":
            src = stock[st["srcIdx"]]
            assert src["kind"] == "pos"
            x0, F, G = st["x0"], st["F"], st["G"]
            src_pf = mk_symm(src["pf"]) if st["flip"] else src["pf"]
            lhs_new = apply_sub({x0: F}, G)
            rhs_new = ["slot", x0]
            def make_rot(F_=F, G_=G, x0_=x0, p_=src_pf):
                def build(bmap, ctr):
                    bx = fresh_var(ctr, "x")
                    b_in = dict(bmap); b_in[x0_] = bx
                    return f'("PRotate" ({bx}. {raw_to_tcalc(F_, b_in, fb)}) ({bx}. {raw_to_tcalc(G_, b_in, fb)}) ({bx}. {p_(b_in, ctr)}) {bmap.get(x0_, fb)})'
                return build
            stock.append({"vars": term_slots(lhs_new) | term_slots(rhs_new), "lits": [(True, lhs_new, rhs_new)], "kind": "pos", "pf": make_rot()})

        elif kind == "rotateImage":
            src = stock[st["srcIdx"]]
            assert src["kind"] == "pos"
            x0, F, G, H = st["x0"], st["F"], st["G"], st["H"]
            h_vars = sorted(term_slots(H))
            assert len(h_vars) == 2
            u_v, v_v = h_vars[0], h_vars[1]
            envF_d = dict(st["envF"])
            envG_d = dict(st["envG"])
            aF1, aF2 = envF_d[u_v], envF_d[v_v]
            aG1, aG2 = envG_d[u_v], envG_d[v_v]
            src_pf = mk_symm(src["pf"]) if st["flip"] else src["pf"]
            lhs_new = apply_sub({x0: apply_sub({x0: H}, F)}, G)
            rhs_new = H
            def make_roti(F_=F, G_=G, H_=H, x0_=x0, u_=u_v, v_=v_v, aF1_=aF1, aF2_=aF2, aG1_=aG1, aG2_=aG2, p_=src_pf):
                def build(bmap, ctr):
                    bx, bu, bv = fresh_var(ctr, "x"), fresh_var(ctr, "u"), fresh_var(ctr, "v")
                    b_x = dict(bmap); b_x[x0_] = bx
                    b_uv = dict(bmap); b_uv[u_] = bu; b_uv[v_] = bv
                    return (
                        f'("PRotateImage2" ({bx}. {raw_to_tcalc(F_, b_x, fb)}) ({bx}. {raw_to_tcalc(G_, b_x, fb)}) '
                        f'({bu}. ({bv}. {raw_to_tcalc(H_, b_uv, fb)})) '
                        f'({bx}. {raw_to_tcalc(aF1_, b_x, fb)}) ({bx}. {raw_to_tcalc(aF2_, b_x, fb)}) '
                        f'({bx}. {raw_to_tcalc(aG1_, b_x, fb)}) ({bx}. {raw_to_tcalc(aG2_, b_x, fb)}) '
                        f'({bu}. ({bv}. {p_(b_uv, ctr)})) {bmap.get(u_, fb)} {bmap.get(v_, fb)})'
                    )
                return build
            stock.append({"vars": term_slots(lhs_new) | term_slots(rhs_new), "lits": [(True, lhs_new, rhs_new)], "kind": "pos", "pf": make_roti()})

        elif kind == "uniqueRightInv":
            src = stock[st["srcIdx"]]
            assert src["kind"] == "pos"
            p1 = mk_symm(src["pf"]) if st["flip"] else src["pf"]
            x0, F, G = st["x0"], st["F"], st["G"]
            ren_sub = {old: ["slot", new] for old, new in st["ren"]}
            K = apply_sub(ren_sub, G)
            p2 = subst_pf(p1, ren_sub, fb)
            def make_uri(F_=F, G_=G, K_=K, x0_=x0, p1_=p1, p2_=p2):
                def build(bmap, ctr):
                    bx = fresh_var(ctr, "x")
                    b_in = dict(bmap); b_in[x0_] = bx
                    return (
                        f'("PUniqueRightInv" ({bx}. {raw_to_tcalc(F_, b_in, fb)}) '
                        f'({bx}. {raw_to_tcalc(G_, b_in, fb)}) ({bx}. {raw_to_tcalc(K_, b_in, fb)}) '
                        f'({bx}. {p1_(b_in, ctr)}) ({bx}. {p2_(b_in, ctr)}) {bmap.get(x0_, fb)})'
                    )
                return build
            stock.append({"vars": term_slots(G) | term_slots(K), "lits": [(True, G, K)], "kind": "pos", "pf": make_uri()})

        elif kind == "cancelLeft":
            src = stock[st["srcIdx"]]
            assert src["kind"] == "pos"
            p_fg = mk_symm(src["pf"]) if st["flip"] else src["pf"]
            x0, u_v, v_v, F, G = st["x0"], st["uVar"], st["vVar"], st["F"], st["G"]
            Fu = apply_sub({x0: ["slot", u_v]}, F)
            Fv = apply_sub({x0: ["slot", v_v]}, F)
            def make_cancel_horn(F_=F, G_=G, x0_=x0, u_=u_v, v_=v_v, pfg_=p_fg):
                def mk_pos(p_eq):
                    def build(bmap, ctr):
                        bx = fresh_var(ctr, "x")
                        b_in = dict(bmap); b_in[x0_] = bx
                        return (
                            f'("PCancelL" ({bx}. {raw_to_tcalc(F_, b_in, fb)}) '
                            f'({bx}. {raw_to_tcalc(G_, b_in, fb)}) {bmap.get(u_, fb)} {bmap.get(v_, fb)} '
                            f'({bx}. {pfg_(b_in, ctr)}) {p_eq(bmap, ctr)})'
                        )
                    return build
                return mk_pos
            stock.append({
                "vars": term_slots(Fu) | term_slots(Fv) | {u_v, v_v},
                "lits": [(False, Fu, Fv), (True, ["slot", u_v], ["slot", v_v])],
                "kind": "horn",
                "mk_pos": make_cancel_horn(),
            })

        elif kind == "binarySwapFiber":
            src = stock[st["srcIdx"]]
            assert src["kind"] == "pos"
            p_lg = mk_symm(src["pf"]) if st["flip"] else src["pf"]
            x0, y0, z0 = st["x0"], st["y0"], st["z0"]
            y1_v, y2_v = st["y1Var"], st["y2Var"]
            L, G, f_t = st["L"], st["G"], st["f"]
            L1 = apply_sub({y0: ["slot", y1_v]}, L)
            L2 = apply_sub({y0: ["slot", y2_v]}, L)
            f1 = apply_sub({z0: L1}, f_t)
            f2 = apply_sub({z0: L2}, f_t)
            def make_bsf_horn(L_=L, G_=G, f_=f_t, x0_=x0, y0_=y0, z0_=z0, y1_=y1_v, y2_=y2_v, plg_=p_lg):
                def mk_pos(p_coll):
                    def build(bmap, ctr):
                        by, bx, bz = fresh_var(ctr, "y"), fresh_var(ctr, "x"), fresh_var(ctr, "z")
                        b_yx = dict(bmap); b_yx[y0_] = by; b_yx[x0_] = bx
                        b_xz = dict(bmap); b_xz[x0_] = bx; b_xz[z0_] = bz
                        return (
                            f'("PBinarySwapFiber" ({by}. ({bx}. {raw_to_tcalc(L_, b_yx, fb)})) '
                            f'({by}. ({bx}. {raw_to_tcalc(G_, b_yx, fb)})) '
                            f'({bx}. ({bz}. {raw_to_tcalc(f_, b_xz, fb)})) '
                            f'{bmap.get(x0_, fb)} {bmap.get(y1_, fb)} {bmap.get(y2_, fb)} '
                            f'({by}. ({bx}. {plg_(b_yx, ctr)})) ({by}. ({bx}. {plg_(b_yx, ctr)})) {p_coll(bmap, ctr)})'
                        )
                    return build
                return mk_pos
            stock.append({
                "vars": term_slots(f1) | term_slots(f2) | term_slots(L1) | term_slots(L2),
                "lits": [(False, f1, f2), (True, L1, L2)],
                "kind": "horn",
                "mk_pos": make_bsf_horn(),
            })

        elif kind == "introInjectiveInverse":
            if extended:
                raise ValueError("multiple inverse extensions outside this reader")
            stock.extend(diagonal_rows(st, stock, item["ops"]))
            extended = True

        elif kind == "inst":
            src = stock[st["srcIdx"]]
            sub_map = {k: v for k, v in st["sub"]}
            new_lits = [(pol, apply_sub(sub_map, l), apply_sub(sub_map, r)) for pol, l, r in src["lits"]]
            new_vars = set().union(*(term_slots(l) | term_slots(r) for _, l, r in new_lits)) if new_lits else set()
            if src["kind"] == "pos":
                stock.append({"vars": new_vars, "lits": new_lits, "kind": "pos", "pf": subst_pf(src["pf"], sub_map, fb)})
            elif src["kind"] == "neg":
                mk_r = src["mk_refute"]
                def make_inst_neg(mk_r_=mk_r, sm=sub_map):
                    return lambda p: lambda bmap, ctr: mk_r_(lambda _bm, c: p(bmap, c))(
                        {**bmap, **{k: raw_to_tcalc(v, bmap, fb) for k, v in sm.items()}}, ctr)
                stock.append({"vars": new_vars, "lits": new_lits, "kind": "neg", "mk_refute": make_inst_neg()})
            elif src["kind"] == "horn":
                mk_p = src["mk_pos"]
                def make_inst_horn(mk_p_=mk_p, sm=sub_map):
                    return lambda p: lambda bmap, ctr: mk_p_(lambda _bm, c: p(bmap, c))(
                        {**bmap, **{k: raw_to_tcalc(v, bmap, fb) for k, v in sm.items()}}, ctr)
                stock.append({"vars": new_vars, "lits": new_lits, "kind": "horn", "mk_pos": make_inst_horn()})
            else:
                raise ValueError(f"inst on {src['kind']}")

        elif kind == "fo":
            inst = st["inst"]
            op = inst["op"]
            if op == "superpose":
                a_ent = stock[inst["a"]]
                b_ent = stock[inst["b"]]
                assert a_ent["kind"] == "pos" and inst["i"] == 0
                rev = inst["rev"]
                j = inst["j"]
                path = inst["path"]  # 1-indexed in ClauseReplay. path[0] ∈ {1, 2}
                side_idx = path[0] - 1
                inner_path = [p - 1 for p in path[1:]]

                # Exact ClauseArticle.fresh freshening: a uses 2*v, b uses 2*v+1.
                a_l_sh = map_slots(lambda v: 2 * v, a_ent["lits"][0][1])
                a_r_sh = map_slots(lambda v: 2 * v, a_ent["lits"][0][2])
                if rev:
                    src_l, src_r = a_r_sh, a_l_sh
                    p_a_base = mk_symm(a_ent["pf"])
                else:
                    src_l, src_r = a_l_sh, a_r_sh
                    p_a_base = a_ent["pf"]

                b_lits_sh = [(pol, map_slots(lambda v: 2 * v + 1, l), map_slots(lambda v: 2 * v + 1, r))
                             for pol, l, r in b_ent["lits"]]
                tgt_pol, tgt_l, tgt_r = b_lits_sh[j]
                host = tgt_l if side_idx == 0 else tgt_r
                sub_t = subterm_at(host, inner_path)
                mu = unify_terms(src_l, sub_t)
                if mu is None:
                    raise ValueError(f"{item['id']}: superpose unify failed on {src_l} vs {sub_t}")

                new_host = replace_at(host, inner_path, src_r)
                new_l = apply_sub(mu, new_host if side_idx == 0 else tgt_l)
                new_r = apply_sub(mu, tgt_r if side_idx == 0 else new_host)
                # Exact ClauseReplay.Addressed.superpose literal ordering:
                # `.rewrite` places the rewritten literal first: `[new_lit] + [lits[k] for k != j]`.
                new_lits = [(tgt_pol, new_l, new_r)]
                for idx_l, (pol, l, r) in enumerate(b_lits_sh):
                    if idx_l != j:
                        new_lits.append((pol, apply_sub(mu, l), apply_sub(mu, r)))
                new_vars = set().union(*(term_slots(l) | term_slots(r) for _, l, r in new_lits)) if new_lits else set()

                host_mu = apply_sub(mu, host)
                p_a_mu = remap_pf(p_a_base, lambda v: 2 * v, mu, a_ent["vars"], fb)
                p_step = mk_cong(host_mu, inner_path, p_a_mu, fb)

                if b_ent["kind"] == "pos":
                    assert j == 0
                    p_b_mu = remap_pf(b_ent["pf"], lambda v: 2 * v + 1, mu, b_ent["vars"], fb)
                    p_new = mk_trans(mk_symm(p_step), p_b_mu) if side_idx == 0 else mk_trans(p_b_mu, p_step)
                    stock.append({"vars": new_vars, "lits": new_lits, "kind": "pos", "pf": p_new})

                elif b_ent["kind"] == "neg":
                    assert j == 0
                    mk_r_b = b_ent["mk_refute"]
                    bvars = b_ent["vars"]
                    def make_neg_lift(mk_b=mk_r_b, p_st=p_step, s_idx=side_idx, mu_=mu, bv=bvars):
                        def mk_refute(p_new):
                            p_old = mk_trans(p_st, p_new) if s_idx == 0 else mk_trans(p_new, mk_symm(p_st))
                            def build(bmap, ctr):
                                b_sub = {k: raw_to_tcalc(apply_sub(mu_, ["slot", 2 * k + 1]), bmap, fb) for k in bv}
                                return mk_b(lambda _bm, c: p_old(bmap, c))(b_sub, ctr)
                            return build
                        return mk_refute
                    stock.append({"vars": new_vars, "lits": new_lits, "kind": "neg", "mk_refute": make_neg_lift()})

                elif b_ent["kind"] == "horn":
                    mk_p_b = b_ent["mk_pos"]
                    bvars = b_ent["vars"]
                    if tgt_pol is False:
                        def make_horn_prem_lift(mk_b=mk_p_b, p_st=p_step, s_idx=side_idx, mu_=mu, bv=bvars):
                            def mk_pos(p_new):
                                p_old = mk_trans(p_st, p_new) if s_idx == 0 else mk_trans(p_new, mk_symm(p_st))
                                def build(bmap, ctr):
                                    b_sub = {k: raw_to_tcalc(apply_sub(mu_, ["slot", 2 * k + 1]), bmap, fb) for k in bv}
                                    return mk_b(lambda _bm, c: p_old(bmap, c))(b_sub, ctr)
                                return build
                            return mk_pos
                        stock.append({"vars": new_vars, "lits": new_lits, "kind": "horn", "mk_pos": make_horn_prem_lift()})
                    else:
                        def make_horn_conc_lift(mk_b=mk_p_b, p_st=p_step, s_idx=side_idx, mu_=mu, bv=bvars):
                            def mk_pos(p_prem):
                                def p_old_conc(bmap, ctr):
                                    b_sub = {k: raw_to_tcalc(apply_sub(mu_, ["slot", 2 * k + 1]), bmap, fb) for k in bv}
                                    return mk_b(lambda _bm, c: p_prem(bmap, c))(b_sub, ctr)
                                return mk_trans(mk_symm(p_st), p_old_conc) if s_idx == 0 else mk_trans(p_old_conc, p_st)
                            return mk_pos
                        stock.append({"vars": new_vars, "lits": new_lits, "kind": "horn", "mk_pos": make_horn_conc_lift()})

            elif op == "delete":
                a_ent = stock[inst["a"]]
                i = inst["i"]
                pol, l, r = a_ent["lits"][i]
                assert pol is False
                mu = unify_terms(l, r)
                if mu is None:
                    raise ValueError(f"{item['id']}: delete unify failed on {l} vs {r}")
                l_mu = apply_sub(mu, l)
                p_refl = mk_refl(l_mu, fb)
                avars = a_ent["vars"]
                if a_ent["kind"] == "neg":
                    def mk_final(mk_r=a_ent["mk_refute"], p_r=p_refl, mu_=mu, av=avars):
                        def build(bmap, ctr):
                            b_sub = {k: raw_to_tcalc(apply_sub(mu_, ["slot", k]), bmap, fb) for k in av}
                            return mk_r(lambda _bm, c: p_r(bmap, c))(b_sub, ctr)
                        return build
                    final_goal_pf = mk_final()
                    stock.append({"vars": set(), "lits": [], "kind": "empty", "pf": final_goal_pf})
                elif a_ent["kind"] == "horn":
                    other = [lit for idx_l, lit in enumerate(a_ent["lits"]) if idx_l != i]
                    assert len(other) == 1 and other[0][0] is True
                    _, c_l, c_r = other[0]
                    new_l, new_r = apply_sub(mu, c_l), apply_sub(mu, c_r)
                    def mk_pos_del(mk_p=a_ent["mk_pos"], p_r=p_refl, mu_=mu, av=avars):
                        def build(bmap, ctr):
                            b_sub = {k: raw_to_tcalc(apply_sub(mu_, ["slot", k]), bmap, fb) for k in av}
                            return mk_p(lambda _bm, c: p_r(bmap, c))(b_sub, ctr)
                        return build
                    stock.append({"vars": term_slots(new_l) | term_slots(new_r), "lits": [(True, new_l, new_r)], "kind": "pos", "pf": mk_pos_del()})
                else:
                    raise ValueError(f"delete on {a_ent['kind']}")

            elif op == "resolve":
                a_ent = stock[inst["a"]]
                b_ent = stock[inst["b"]]
                assert a_ent["kind"] == "pos" and inst["i"] == 0
                j = inst["j"]
                a_l_sh = map_slots(lambda v: 2 * v, a_ent["lits"][0][1])
                a_r_sh = map_slots(lambda v: 2 * v, a_ent["lits"][0][2])
                b_lits_sh = [(pol, map_slots(lambda v: 2 * v + 1, l), map_slots(lambda v: 2 * v + 1, r))
                             for pol, l, r in b_ent["lits"]]
                b_pol, b_l, b_r = b_lits_sh[j]
                assert b_pol is False
                mu = unify_terms(["node", "eq", [a_l_sh, a_r_sh]], ["node", "eq", [b_l, b_r]])
                if mu is None:
                    raise ValueError(f"{item['id']}: resolve unify failed")
                p_a_mu = remap_pf(a_ent["pf"], lambda v: 2 * v, mu, a_ent["vars"], fb)
                bvars = b_ent["vars"]
                if b_ent["kind"] == "neg":
                    def mk_res_final(mk_r=b_ent["mk_refute"], p_a_=p_a_mu, mu_=mu, bv=bvars):
                        def build(bmap, ctr):
                            b_sub = {k: raw_to_tcalc(apply_sub(mu_, ["slot", 2 * k + 1]), bmap, fb) for k in bv}
                            return mk_r(lambda _bm, c: p_a_(bmap, c))(b_sub, ctr)
                        return build
                    final_goal_pf = mk_res_final()
                    stock.append({"vars": set(), "lits": [], "kind": "empty", "pf": final_goal_pf})
                elif b_ent["kind"] == "horn":
                    other = [lit for idx_l, lit in enumerate(b_lits_sh) if idx_l != j]
                    assert len(other) == 1 and other[0][0] is True
                    _, c_l, c_r = other[0]
                    new_l, new_r = apply_sub(mu, c_l), apply_sub(mu, c_r)
                    def mk_res_horn(mk_p=b_ent["mk_pos"], p_a_=p_a_mu, mu_=mu, bv=bvars):
                        def build(bmap, ctr):
                            b_sub = {k: raw_to_tcalc(apply_sub(mu_, ["slot", 2 * k + 1]), bmap, fb) for k in bv}
                            return mk_p(lambda _bm, c: p_a_(bmap, c))(b_sub, ctr)
                        return build
                    stock.append({"vars": term_slots(new_l) | term_slots(new_r), "lits": [(True, new_l, new_r)], "kind": "pos", "pf": mk_res_horn()})
                else:
                    raise ValueError(f"resolve on {b_ent['kind']}")
            else:
                raise ValueError(f"Unknown FO op {op}")
        else:
            raise ValueError(f"Unknown step kind {kind}")

    if final_goal_pf is None:
        raise ValueError(f"{item['id']}: no contradiction reached")
    return final_goal_pf({}, [0])


def problem_view(row):
    """The question comes from the reader's CNF, not a proof producer."""
    clauses, _ = problem(row)
    inputs = []
    for (lit,) in clauses:
        slots = {}

        def term(t):
            if isinstance(t, v.Var):
                return ["slot", slots.setdefault(t.name, len(slots))]
            if isinstance(t, v.Const):
                return ["node", t.name, []]
            return ["node", t.func, [term(a) for a in t.args]]

        pair = [term(lit.lhs), term(lit.rhs)]
        inputs.append({"width": len(slots), "lits": [[lit.pos, ["node", "eq", pair]]]})
    require(not v.collect_signature(clauses[:1])[0], "constant in STAMP premise")
    cs, fs, _ = v.collect_signature(clauses)
    return {"id": row["id"], "cnf_sha256": row["cnf_sha256"],
            "ops": [[name, 0] for name in sorted(cs)] + [["m", 2]], "inputs": inputs}


def validate_item(expected, item):
    for field in ("id", "cnf_sha256", "ops", "inputs"):
        require(json.dumps(item[field], sort_keys=True) == json.dumps(expected[field], sort_keys=True),
                f"{expected['id']}: different {field}")


def single_form(text, head):
    # The receipt vocabulary uses only quoted identifiers, indices and names.
    # Do not let a submitted proof splice a second command into the program.
    require(re.fullmatch(r'(?:[A-Za-z0-9._@^()= \-]|"[a-zA-Z0-9_.\-]+")+', text)
            and text.startswith("(" + head), "bad form")
    depth = 0
    for i, c in enumerate(text):
        depth += (c == "(") - (c == ")")
        require(depth > 0 or i == len(text)-1, "trailing expression")
    require(depth == 0, "unfinished expression")

def replay(program, proof, receipt, left, right):
    single_form(proof, '"')
    single_form(receipt, "derivation ")
    require(left != right, "degenerate negative control")
    goal = f"(refutes {proof} {left} {right})"
    rc, lines, err = run_tcalc_budget(program, [
        f"(read-judgment {receipt} (conclusion {goal}))"], "proof")
    if (rc or len(lines) != 1 or not lines[0].startswith("(judgment-proof checked (refutes ")
            or not lines[0].endswith(f" {left} {right}) arguments))")):
        raise ValueError(f"replay failed: {err} {lines[:1]}")
    rc, lines, err = run_tcalc_budget(program, [
        f"(read-judgment {receipt} (conclusion (refutes {proof} {left} {left})))"], "other")
    require(rc == 0 and lines == ["(judgment-proof invalid)"], "wrong endpoint not refused")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=BASE / "bundle-verify/inputs")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--receipts", type=Path, help="translate a kernel certificate list")
    mode.add_argument("--replay", type=Path, help="read saved Transform proofs without translation")
    parser.add_argument("--save", type=Path, help="new directory for replayable receipts")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.replay and args.save:
        parser.error("--save needs a translation run")
    start = time.perf_counter()
    rows = json.loads((args.data / "manifest_817.json").read_text())["rows"]
    targets = {r["id"]: r for r in rows if r["needs_infin_color"]}
    require(len(rows) == len({r["id"] for r in rows}) == 817 and len(targets) == 304,
            "wrong STAMP manifest")
    if args.replay:
        entries = {p.stem: json.loads(p.read_text()) for p in args.replay.glob("*.json")}
    else:
        items = json.loads((args.receipts or RECEIPTS_PATH).read_text())
        entries = {e["id"]: e for e in items}
        require(len(items) == len(entries), "duplicate receipt")
    require(len(entries) == 210 and entries.keys() <= targets.keys(), "wrong receipt set")
    if args.save:
        args.save.mkdir(parents=True, exist_ok=False)
    laws = set()
    with tempfile.TemporaryDirectory(prefix="stamp210-") as directory:
        engine.WORK = Path(directory)
        for index, (pid, item) in enumerate(sorted(entries.items()), 1):
            require(re.fullmatch(r"[0-9]+_[0-9]+", pid), "bad problem identifier")
            source = problem_view(targets[pid])
            mod = make_module_for_item(source)
            program = compile_law(mod, engine.WORK)
            laws.add(sha256(mod.encode()).hexdigest())
            left, right = [raw_to_tcalc(t, {}) for t in source["inputs"][1]["lits"][0][1][2]]
            identity = {"id": pid, "cnf_sha256": source["cnf_sha256"],
                        "program_sha256": sha256(program.encode()).hexdigest()}
            if args.replay:
                require(all(item[k] == v for k, v in identity.items()), f"{pid}: different source")
                proof, receipt = item["proof"], item["receipt"]
            else:
                validate_item(source, item)
                candidate = translate_kernel_receipt_to_ho_proof(item)
                single_form(candidate, '"')
                proof, receipt = confirm_budget(program, candidate, left, right)
            replay(program, proof, receipt, left, right)
            if args.save:
                payload = dict(identity, proof=proof, receipt=receipt)
                (args.save / f"{pid}.json").write_text(json.dumps(payload) + "\n")
            if index % 35 == 0:
                print(f"{index}/210 checked including changed conclusion", flush=True)
    summary = {"total_verified": len(entries), "changed_conclusions_refused": len(entries),
               "mode": "replay" if args.replay else "translate",
               "isolated_law_theories": len(laws), "elapsed_s": round(time.perf_counter()-start, 2)}
    print(json.dumps(summary))
    if args.report:
        args.report.write_text(json.dumps(summary, indent=2) + "\n")


if __name__ == "__main__":
    main()
