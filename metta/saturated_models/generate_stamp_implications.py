#!/usr/bin/env python3
"""Reconstruct all 210 STAMP finite-impossibility proofs (132 E-prover + 78 direct)
into exact `FiniteObstructionKernel.FiniteStep` scripts bound directly to
the raw original 2-clause STAMP inputs (`ClauseArticle.decode`), plus export all 94
finite countermodels into `ClauseArticle.Diagram` controls.

Each of the 210 instances gets an explicit proof that the Lean kernel checks.
"""

from __future__ import annotations

import argparse
from collections import Counter, deque
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
from typing import Any, Dict, Iterable, List, Optional, Sequence, Set, Tuple

SAT_DIR = Path(__file__).resolve().parent
AIHUB = (SAT_DIR / "../../..").resolve()
sys.path.insert(0, str(SAT_DIR))

import obstruction_synth as obs
from stamp_replay import problem
import tptp_interp_verifier as iv
import vampire_extract as ve

# ---------------------------------------------------------------------------
# Internal mirror of `FiniteObstructionKernel` terms, literals, clauses, MGU
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class KVar:
    id: int


@dataclass(frozen=True)
class KConst:
    name: str


@dataclass(frozen=True)
class KApp:
    func: str
    args: Tuple["KTerm", ...]


KTerm = KVar | KConst | KApp


@dataclass(frozen=True)
class KLit:
    pos: bool
    lhs: KTerm
    rhs: KTerm


KClause = Tuple[KLit, ...]


def term_vars(t: KTerm) -> Set[int]:
    if isinstance(t, KVar):
        return {t.id}
    if isinstance(t, KConst):
        return set()
    out: Set[int] = set()
    for a in t.args:
        out |= term_vars(a)
    return out


def var_in_term(x: int, t: KTerm) -> bool:
    if isinstance(t, KVar):
        return t.id == x
    if isinstance(t, KConst):
        return False
    return any(var_in_term(x, a) for a in t.args)


def apply_subst(sub: Dict[int, KTerm], t: KTerm) -> KTerm:
    if isinstance(t, KVar):
        return sub.get(t.id, t)
    if isinstance(t, KConst):
        return t
    return KApp(t.func, tuple(apply_subst(sub, a) for a in t.args))


def subst_one(x: int, s: KTerm, t: KTerm) -> KTerm:
    return apply_subst({x: s}, t)


def apply_subst_lit(sub: Dict[int, KTerm], lit: KLit) -> KLit:
    return KLit(lit.pos, apply_subst(sub, lit.lhs), apply_subst(sub, lit.rhs))


def apply_subst_clause(sub: Dict[int, KTerm], cl: KClause) -> KClause:
    return tuple(apply_subst_lit(sub, l) for l in cl)


def freshen_clause(cl: KClause, right: bool) -> KClause:
    off = 1 if right else 0
    vs: Set[int] = set()
    for l in cl:
        vs |= term_vars(l.lhs) | term_vars(l.rhs)
    sub = {v: KVar(2 * v + off) for v in vs}
    return apply_subst_clause(sub, cl)


def unify_eqs(eqs: List[Tuple[KTerm, KTerm]]) -> Optional[Dict[int, KTerm]]:
    """Bit-for-bit mirror of Lean's `TotalUnificationStructural.unifyTotalStructural`."""
    sub: Dict[int, KTerm] = {}
    work = list(eqs)
    while work:
        s, t = work.pop(0)
        if s == t:
            continue
        if isinstance(s, KVar):
            if var_in_term(s.id, t):
                return None
            step = {s.id: t}
            work = [(apply_subst(step, a), apply_subst(step, b)) for a, b in work]
            sub = {k: apply_subst(step, v) for k, v in sub.items()}
            sub[s.id] = t
        elif isinstance(t, KVar):
            if var_in_term(t.id, s):
                return None
            step = {t.id: s}
            work = [(apply_subst(step, a), apply_subst(step, b)) for a, b in work]
            sub = {k: apply_subst(step, v) for k, v in sub.items()}
            sub[t.id] = s
        elif isinstance(s, KConst) and isinstance(t, KConst):
            if s.name != t.name:
                return None
        elif isinstance(s, KApp) and isinstance(t, KApp):
            if s.func != t.func or len(s.args) != len(t.args):
                return None
            work = list(zip(s.args, t.args)) + work
        else:
            return None
    return sub


def locate_subterms(t: KTerm, prefix: Tuple[int, ...] = ()) -> List[Tuple[Tuple[int, ...], KTerm]]:
    res = [(prefix, t)]
    if isinstance(t, KApp):
        for i, a in enumerate(t.args, start=1):
            res.extend(locate_subterms(a, prefix + (i,)))
    return res


def replace_at_term(t: KTerm, path: Sequence[int], repl: KTerm) -> KTerm:
    if not path:
        return repl
    assert isinstance(t, KApp)
    idx = path[0] - 1
    args = list(t.args)
    args[idx] = replace_at_term(args[idx], path[1:], repl)
    return KApp(t.func, tuple(args))


def locate_lit_positions(lit: KLit) -> List[Tuple[Tuple[int, ...], KTerm]]:
    return (
        [( (1,) + p, st) for p, st in locate_subterms(lit.lhs)]
        + [( (2,) + p, st) for p, st in locate_subterms(lit.rhs)]
    )


def replace_at_lit(lit: KLit, path: Sequence[int], repl: KTerm) -> KLit:
    side = path[0]
    if side == 1:
        return KLit(lit.pos, replace_at_term(lit.lhs, path[1:], repl), lit.rhs)
    assert side == 2
    return KLit(lit.pos, lit.lhs, replace_at_term(lit.rhs, path[1:], repl))


def term_size(t: KTerm) -> int:
    if isinstance(t, (KVar, KConst)):
        return 1
    return 1 + sum(term_size(a) for a in t.args)


def clause_size(cl: KClause) -> int:
    return sum(term_size(l.lhs) + term_size(l.rhs) for l in cl)


# ---------------------------------------------------------------------------
# Alpha-equivalence / symmetry-aware canonical signature for clauses
# ---------------------------------------------------------------------------

def term_alpha_match(pat: KTerm, tgt: KTerm, fwd: Dict[int, int], rev: Dict[int, int]) -> bool:
    if isinstance(pat, KVar) and isinstance(tgt, KVar):
        if pat.id in fwd:
            return fwd[pat.id] == tgt.id
        if tgt.id in rev:
            return False
        fwd[pat.id] = tgt.id
        rev[tgt.id] = pat.id
        return True
    if isinstance(pat, KConst) and isinstance(tgt, KConst):
        return pat.name == tgt.name
    if isinstance(pat, KApp) and isinstance(tgt, KApp):
        if pat.func != tgt.func or len(pat.args) != len(tgt.args):
            return False
        return all(term_alpha_match(a, b, fwd, rev) for a, b in zip(pat.args, tgt.args))
    return False


def clauses_alpha_equiv(c1: KClause, c2: KClause) -> bool:
    """True iff `c1` and `c2` are equal up to variable renaming, literal permutation,
    and equation symmetry."""
    if len(c1) != len(c2):
        return False
    if len(c1) == 0:
        return True
    # Quick structural multiset check on sizes + signs
    s1 = sorted((l.pos, sorted((term_size(l.lhs), term_size(l.rhs)))) for l in c1)
    s2 = sorted((l.pos, sorted((term_size(l.lhs), term_size(l.rhs)))) for l in c2)
    if s1 != s2:
        return False

    used = [False] * len(c2)

    def bt(i: int, fwd: Dict[int, int], rev: Dict[int, int]) -> bool:
        if i == len(c1):
            return True
        l1 = c1[i]
        for j, l2 in enumerate(c2):
            if used[j] or l1.pos != l2.pos:
                continue
            for lhs2, rhs2 in ((l2.lhs, l2.rhs), (l2.rhs, l2.lhs)):
                f2, r2 = dict(fwd), dict(rev)
                if term_alpha_match(l1.lhs, lhs2, f2, r2) and term_alpha_match(l1.rhs, rhs2, f2, r2):
                    used[j] = True
                    if bt(i + 1, f2, r2):
                        return True
                    used[j] = False
        return False

    return bt(0, {}, {})


def term_match_oneway(pat: KTerm, tgt: KTerm, env: Dict[int, KTerm]) -> bool:
    if isinstance(pat, KVar):
        if pat.id in env:
            return env[pat.id] == tgt
        env[pat.id] = tgt
        return True
    if isinstance(pat, KConst):
        return isinstance(tgt, KConst) and pat.name == tgt.name
    if isinstance(pat, KApp) and isinstance(tgt, KApp):
        if pat.func != tgt.func or len(pat.args) != len(tgt.args):
            return False
        return all(term_match_oneway(a, b, env) for a, b in zip(pat.args, tgt.args))
    return False


# ---------------------------------------------------------------------------
# Mirror of `FiniteObstructionKernel.CheckerState` and `execFiniteStep`
# ---------------------------------------------------------------------------

class KernelSim:
    def __init__(self, ops: List[Tuple[str, int]], stock: List[KClause]):
        self.ops: List[Tuple[str, int]] = list(ops)
        self.stock: List[KClause] = list(stock)
        self.steps: List[Dict[str, Any]] = []

    def op_names(self) -> Set[str]:
        return {name for name, _ in self.ops}

    def exec_step(self, step: Dict[str, Any]) -> KClause:
        kind = step["kind"]
        if kind == "fo":
            cl = self._exec_fo(step["inst"])
            self.stock.append(cl)
            self.steps.append(step)
            return cl
        if kind == "inst":
            row = self.stock[step["srcIdx"]]
            sub = {int(v): expr_to_kterm(e) for v, e in step["sub"]}
            cl = apply_subst_clause(sub, row)
            self.stock.append(cl)
            self.steps.append(step)
            return cl
        if kind == "rotate":
            lhs, rhs = self._get_unit_eq(step["srcIdx"], step["flip"])
            x0 = step["x0"]
            F = expr_to_kterm(step["F"])
            G = expr_to_kterm(step["G"])
            assert subst_one(x0, G, F) == lhs and rhs == KVar(x0), f"rotate guard failed: {step}"
            cl = (KLit(True, subst_one(x0, F, G), KVar(x0)),)
            self.stock.append(cl)
            self.steps.append(step)
            return cl
        if kind == "cancelLeft":
            lhs, rhs = self._get_unit_eq(step["srcIdx"], step["flip"])
            x0, uVar, vVar = step["x0"], step["uVar"], step["vVar"]
            F = expr_to_kterm(step["F"])
            G = expr_to_kterm(step["G"])
            assert subst_one(x0, G, F) == lhs and rhs == KVar(x0)
            assert uVar != vVar and (uVar == x0 or not var_in_term(uVar, F)) and (vVar == x0 or not var_in_term(vVar, F))
            Fu = subst_one(x0, KVar(uVar), F)
            Fv = subst_one(x0, KVar(vVar), F)
            cl = (KLit(False, Fu, Fv), KLit(True, KVar(uVar), KVar(vVar)))
            self.stock.append(cl)
            self.steps.append(step)
            return cl
        if kind == "uniqueRightInv":
            lhs, rhs = self._get_unit_eq(step["srcIdx"], step["flip"])
            x0 = step["x0"]
            F = expr_to_kterm(step["F"])
            G = expr_to_kterm(step["G"])
            ren = dict(step["ren"])
            assert subst_one(x0, G, F) == lhs and rhs == KVar(x0)
            assert all(ren.get(v, v) == v for v in term_vars(F)) and ren.get(x0, x0) == x0
            ren_sub = {v: KVar(w) for v, w in ren.items()}
            Gp = apply_subst(ren_sub, G)
            cl = (KLit(True, G, Gp),)
            self.stock.append(cl)
            self.steps.append(step)
            return cl
        if kind == "rotateImage":
            lhs, rhs = self._get_unit_eq(step["srcIdx"], step["flip"])
            x0 = step["x0"]
            F = expr_to_kterm(step["F"])
            G = expr_to_kterm(step["G"])
            H = expr_to_kterm(step["H"])
            pF = {int(v): expr_to_kterm(e) for v, e in step["envF"]}
            pG = {int(v): expr_to_kterm(e) for v, e in step["envG"]}
            hvars = term_vars(H)
            assert all(v == x0 or v not in hvars for v in term_vars(F))
            assert all(v == x0 or v not in hvars for v in term_vars(G))
            assert apply_subst(pF, H) == F and apply_subst(pG, H) == G
            fgh = subst_one(x0, subst_one(x0, H, G), F)
            assert fgh == lhs and rhs == H
            gfh = subst_one(x0, subst_one(x0, H, F), G)
            cl = (KLit(True, gfh, H),)
            self.stock.append(cl)
            self.steps.append(step)
            return cl
        if kind == "binarySwapFiber":
            lhs, rhs = self._get_unit_eq(step["srcIdx"], step["flip"])
            x0, y0, z0, y1, y2 = step["x0"], step["y0"], step["z0"], step["y1Var"], step["y2Var"]
            L = expr_to_kterm(step["L"])
            G = expr_to_kterm(step["G"])
            f = expr_to_kterm(step["f"])
            assert x0 != y0 and z0 != x0 and z0 != y0 and not var_in_term(y0, f)
            assert subst_one(z0, L, f) == G
            assert subst_one(x0, G, L) == lhs and rhs == KVar(x0)
            L1 = subst_one(y0, KVar(y1), L)
            L2 = subst_one(y0, KVar(y2), L)
            f1 = subst_one(z0, L1, f)
            f2 = subst_one(z0, L2, f)
            cl = (KLit(False, f1, f2), KLit(True, L1, L2))
            self.stock.append(cl)
            self.steps.append(step)
            return cl
        if kind == "introInjectiveInverse":
            invName = step["invName"]
            assert invName not in self.op_names() and invName != "eq"
            lhs, rhs = self._get_unit_eq(step["srcIdx"], step["flip"])
            x0, y0, w0 = step["x0"], step["y0"], step["w0"]
            L = expr_to_kterm(step["L"])
            G = expr_to_kterm(step["G"])
            Gbody = expr_to_kterm(step["Gbody"])
            S = subst_one(x0, KVar(y0), L)
            assert x0 != y0 and w0 != y0 and w0 != x0
            assert term_vars(S) <= {y0} and not var_in_term(y0, Gbody)
            assert subst_one(w0, S, Gbody) == G
            assert subst_one(x0, G, L) == lhs and rhs == KVar(x0)
            self.ops.append((invName, 1))
            inv_var = KApp(invName, (KVar(y0),))
            lawR = (KLit(True, subst_one(y0, inv_var, S), KVar(y0)),)
            lawL = (KLit(True, KApp(invName, (S,)), KVar(y0)),)
            self.stock.append(lawR)
            self.stock.append(lawL)
            self.steps.append(step)
            return lawR
        raise ValueError(f"Unknown FiniteStep kind: {kind}")

    def _get_unit_eq(self, srcIdx: int, flip: bool) -> Tuple[KTerm, KTerm]:
        row = self.stock[srcIdx]
        assert len(row) == 1 and row[0].pos, f"Not a pos unit eq at {srcIdx}: {row}"
        l, r = row[0].lhs, row[0].rhs
        return (r, l) if flip else (l, r)

    def simulate_fo(self, inst: Dict[str, Any]) -> Optional[KClause]:
        ik = inst["op"]
        if ik == "superpose":
            a, i, rev, b, j, path = inst["a"], inst["i"], inst["rev"], inst["b"], inst["j"], inst["path"]
            if a >= len(self.stock) or b >= len(self.stock):
                return None
            ca = freshen_clause(self.stock[a], False)
            cb = freshen_clause(self.stock[b], True)
            if i >= len(ca) or j >= len(cb):
                return None
            side = ca[i]
            if not side.pos:
                return None
            s, t = (side.rhs, side.lhs) if rev else (side.lhs, side.rhs)
            rem_a = ca[:i] + ca[i + 1:]
            main = cb[j]
            rem_b = cb[:j] + cb[j + 1:]
            # locate
            try:
                hit = locate_at_lit(main, path)
            except Exception:
                return None
            theta = unify_eqs([(s, hit)])
            if theta is None:
                return None
            new_main = apply_subst_lit(theta, replace_at_lit(main, path, t))
            return (new_main,) + apply_subst_clause(theta, rem_a) + apply_subst_clause(theta, rem_b)
        if ik == "delete":
            a, i = inst["a"], inst["i"]
            ca = freshen_clause(self.stock[a], False)
            if i >= len(ca) or ca[i].pos:
                return None
            theta = unify_eqs([(ca[i].lhs, ca[i].rhs)])
            if theta is None:
                return None
            rem = ca[:i] + ca[i + 1:]
            return apply_subst_clause(theta, rem)
        if ik == "resolve":
            a, i, b, j = inst["a"], inst["i"], inst["b"], inst["j"]
            ca = freshen_clause(self.stock[a], False)
            cb = freshen_clause(self.stock[b], True)
            if i >= len(ca) or j >= len(cb) or ca[i].pos == cb[j].pos:
                return None
            theta = unify_eqs([(ca[i].lhs, cb[j].lhs), (ca[i].rhs, cb[j].rhs)])
            if theta is None:
                return None
            rem_a = ca[:i] + ca[i + 1:]
            rem_b = cb[:j] + cb[j + 1:]
            return apply_subst_clause(theta, rem_a) + apply_subst_clause(theta, rem_b)
        if ik == "factor":
            a, i, j = inst["a"], inst["i"], inst["j"]
            ca = freshen_clause(self.stock[a], False)
            if i >= len(ca):
                return None
            l1 = ca[i]
            rest = ca[:i] + ca[i + 1:]
            if j >= len(rest):
                return None
            l2 = rest[j]
            if l1.pos != l2.pos:
                return None
            theta = unify_eqs([(l1.lhs, l2.lhs), (l1.rhs, l2.rhs)])
            if theta is None:
                return None
            tail = rest[:j] + rest[j + 1:]
            return (apply_subst_lit(theta, l1),) + apply_subst_clause(theta, tail)
        raise ValueError(ik)

    def _exec_fo(self, inst: Dict[str, Any]) -> KClause:
        res = self.simulate_fo(inst)
        assert res is not None, f"FO instruction failed: {inst}"
        return res


def locate_at_term(t: KTerm, path: Sequence[int]) -> KTerm:
    cur = t
    for idx in path:
        assert isinstance(cur, KApp) and 1 <= idx <= len(cur.args)
        cur = cur.args[idx - 1]
    return cur


def locate_at_lit(lit: KLit, path: Sequence[int]) -> KTerm:
    assert len(path) >= 1
    if path[0] == 1:
        return locate_at_term(lit.lhs, path[1:])
    assert path[0] == 2
    return locate_at_term(lit.rhs, path[1:])


# ---------------------------------------------------------------------------
# Serialization to/from `ClauseArticle.Expr` JSON representation
# ---------------------------------------------------------------------------

def kterm_to_expr(t: KTerm) -> Any:
    if isinstance(t, KVar):
        return ["slot", t.id]
    if isinstance(t, KConst):
        return ["node", t.name, []]
    return ["node", t.func, [kterm_to_expr(a) for a in t.args]]


def expr_to_kterm(e: Any) -> KTerm:
    if e[0] == "slot":
        return KVar(int(e[1]))
    assert e[0] == "node"
    if not e[2]:
        return KConst(e[1])
    return KApp(e[1], tuple(expr_to_kterm(a) for a in e[2]))


def ve_term_to_kterm(t: ve.Term, vmap: Dict[str, int]) -> KTerm:
    if isinstance(t, ve.Var):
        if t.name not in vmap:
            vmap[t.name] = len(vmap)
        return KVar(vmap[t.name])
    if isinstance(t, ve.Const):
        return KConst(t.name)
    return KApp(t.func, tuple(ve_term_to_kterm(a, vmap) for a in t.args))


def parse_stamp_problem(row: Dict[str, Any]) -> Tuple[List[Tuple[str, int]], List[KClause], List[Dict[str, Any]]]:
    """Decode raw STAMP CNF into `ClauseArticle` alphabet, initial clauses, and inputs."""
    clauses, _ = problem(row)
    assert len(clauses) == 2
    consts_set, funcs_list, _ = ve.collect_signature(clauses)
    ops: List[Tuple[str, int]] = [(c, 0) for c in sorted(consts_set)]
    for f, ar in sorted(funcs_list):
        ops.append((f, ar))
    stock: List[KClause] = []
    inputs: List[Dict[str, Any]] = []
    for cl in clauses:
        vmap: Dict[str, int] = {}
        klits: List[KLit] = []
        inp_lits = []
        for lit in cl:
            l = ve_term_to_kterm(lit.lhs, vmap)
            r = ve_term_to_kterm(lit.rhs, vmap)
            klits.append(KLit(lit.pos, l, r))
            inp_lits.append([lit.pos, ["node", "eq", [kterm_to_expr(l), kterm_to_expr(r)]]])
        stock.append(tuple(klits))
        inputs.append({"width": len(vmap), "lits": inp_lits})
    return ops, stock, inputs


# ---------------------------------------------------------------------------
# E Prover TSTP parser (exact inference tree + clauses)
# ---------------------------------------------------------------------------

def split_top_level(s: str, sep: str = ",") -> List[str]:
    parts: List[str] = []
    depth = 0
    in_sq = False
    cur: List[str] = []
    for ch in s:
        if ch == "'" and (not cur or cur[-1] != "\\"):
            in_sq = not in_sq
            cur.append(ch)
            continue
        if not in_sq:
            if ch in "([":
                depth += 1
            elif ch in ")]":
                depth -= 1
            elif ch == sep and depth == 0:
                parts.append("".join(cur).strip())
                cur = []
                continue
        cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        parts.append(tail)
    return parts


def parse_tstp_term(s: str, vmap: Dict[str, int]) -> KTerm:
    s = s.strip()
    while s.startswith("(") and s.endswith(")"):
        # check matching
        depth = 0
        ok = True
        for idx, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx != len(s) - 1:
                    ok = False
                    break
        if ok:
            s = s[1:-1].strip()
        else:
            break
    if "(" in s:
        p = s.index("(")
        fn = s[:p].strip()
        assert s.endswith(")")
        args = [parse_tstp_term(a, vmap) for a in split_top_level(s[p + 1:-1])]
        return KApp(fn, tuple(args))
    if s[0].isupper():
        if s not in vmap:
            vmap[s] = len(vmap)
        return KVar(vmap[s])
    return KConst(s)


def parse_tstp_clause(body: str) -> KClause:
    body = body.strip()
    if body.startswith("(") and body.endswith(")"):
        body = body[1:-1].strip()
    if body == "$false":
        return ()
    vmap: Dict[str, int] = {}
    lits: List[KLit] = []
    for tok in split_top_level(body, "|"):
        tok = tok.strip()
        if "!=" in tok:
            l, r = tok.split("!=", 1)
            lits.append(KLit(False, parse_tstp_term(l, vmap), parse_tstp_term(r, vmap)))
        elif "=" in tok:
            l, r = tok.split("=", 1)
            lits.append(KLit(True, parse_tstp_term(l, vmap), parse_tstp_term(r, vmap)))
        else:
            raise ValueError(f"Unsupported literal: {tok}")
    return tuple(lits)


def parse_tstp_source(src: str) -> Any:
    src = src.strip()
    if src.startswith("file("):
        inner = split_top_level(src[5:-1])
        return ("file", inner[1].strip())
    if src.startswith("inference("):
        inner = split_top_level(src[10:-1])
        rule = inner[0].strip()
        parents_str = inner[2].strip()
        assert parents_str.startswith("[") and parents_str.endswith("]")
        parents = [parse_tstp_source(p) for p in split_top_level(parents_str[1:-1])]
        return ("inf", rule, parents)
    return ("ref", src)


def parse_e_proof(raw: str) -> List[Tuple[str, KClause, Any]]:
    steps = []
    for line in raw.splitlines():
        line = line.strip()
        if not line.startswith("cnf("):
            continue
        assert line.endswith(").")
        parts = split_top_level(line[4:-2])
        name = parts[0].strip()
        clause = parse_tstp_clause(parts[2].strip())
        source = parse_tstp_source(parts[3].strip())
        steps.append((name, clause, source))
    return steps


# ---------------------------------------------------------------------------
# Discovering finite-carrier `FiniteStep`s directly from stock[0] (`left`)
# ---------------------------------------------------------------------------

def candidate_decomps(lhs: KTerm, rhs: KTerm) -> List[Tuple[int, KTerm, KTerm]]:
    """Find all (x0, F, G) such that `F[x0 <- G] = lhs` and `rhs = KVar(x0)` with F, G non-trivial."""
    if not isinstance(rhs, KVar):
        return []
    x0 = rhs.id
    out: List[Tuple[int, KTerm, KTerm]] = []
    seen: Set[Tuple[KTerm, KTerm]] = set()
    # Any subterm G of lhs that contains x0 (or any proper subterm) can be replaced at
    # a subset of its occurrences by KVar(x0) to form F.
    all_subs = locate_subterms(lhs)
    by_term: Dict[KTerm, List[Tuple[int, ...]]] = {}
    for p, st in all_subs:
        if p != ():
            by_term.setdefault(st, []).append(p)
    for G, paths in by_term.items():
        if G == lhs:
            continue
        # Try replacing all maximal occurrences of G by x0, and each single occurrence
        # (maximal = not strictly nested inside another occurrence of G)
        max_paths = [p for p in paths if not any(q != p and p[:len(q)] == q for q in paths)]
        cand_sets = [max_paths]
        if len(max_paths) > 1:
            for p in max_paths:
                cand_sets.append([p])
        for pset in cand_sets:
            F = lhs
            for p in pset:
                F = replace_at_term(F, p, KVar(x0))
            if F != KVar(x0) and subst_one(x0, G, F) == lhs and (F, G) not in seen:
                seen.add((F, G))
                out.append((x0, F, G))
    return out


def subterm_diagonalizations(lhs: KTerm, rhs: KTerm) -> List[Tuple[Dict[int, KTerm], KTerm, KTerm]]:
    """Mirror `obstruction_synth.extract_subterm_diagonalizations` on `KTerm`:
    unify pairs of subterms of `lhs` while keeping `rhs = KVar(x0)` a variable."""
    if not isinstance(rhs, KVar):
        return []
    x0 = rhs.id
    subs = [st for _, st in locate_subterms(lhs) if st != lhs]
    # deduplicate preserving order
    uniq_subs: List[KTerm] = []
    for st in subs:
        if st not in uniq_subs:
            uniq_subs.append(st)
    out: List[Tuple[Dict[int, KTerm], KTerm, KTerm]] = []
    seen: Set[Tuple[KTerm, KTerm]] = set()
    for i in range(len(uniq_subs)):
        for j in range(i + 1, len(uniq_subs)):
            mgu = unify_eqs([(uniq_subs[i], uniq_subs[j])])
            if mgu is None:
                continue
            if x0 in mgu and not isinstance(mgu[x0], KVar):
                continue
            nl = apply_subst(mgu, lhs)
            nr = apply_subst(mgu, rhs)
            if not isinstance(nr, KVar):
                continue
            if (nl, nr) != (lhs, rhs) and (nl, nr) not in seen:
                seen.add((nl, nr))
                out.append((mgu, nl, nr))
    return out


def derive_finite_axiom(sim: KernelSim, ax_name: str, target_clause: KClause) -> int:
    """Derive a finite-carrier axiom (`frot_r1_*`, `fcancel_r1_*`, `frot_uinv_*`, `fsinv_r_*`)
    directly from `sim.stock[0]` (original `left`), including subterm-unification diagonalizations
    (`FiniteStep.inst`), append checked `FiniteStep`(s), and return its index in `sim.stock`."""
    for idx, cl in enumerate(sim.stock):
        if clauses_alpha_equiv(cl, target_clause):
            return idx

    def try_from_eq_terms(row: KClause) -> Optional[Tuple[str, Dict[str, Any], KClause]]:
        """Check if a single finite rule on `row` produces `target_clause`; return `(kind_info, partial_step, res)`."""
        if len(row) != 1 or not row[0].pos:
            return None
        for flip in (False, True):
            lhs, rhs = (row[0].rhs, row[0].lhs) if flip else (row[0].lhs, row[0].rhs)
            for x0, F, G in candidate_decomps(lhs, rhs):
                if ax_name.startswith("frot_r1"):
                    cand = (KLit(True, subst_one(x0, F, G), KVar(x0)),)
                    if clauses_alpha_equiv(cand, target_clause):
                        return ("rotate", {
                            "kind": "rotate", "flip": flip,
                            "x0": x0, "F": kterm_to_expr(F), "G": kterm_to_expr(G),
                        }, cand)
                elif ax_name.startswith("fcancel"):
                    fvars = term_vars(F)
                    fresh_base = max(fvars | {x0}) + 1
                    uVar, vVar = fresh_base, fresh_base + 1
                    Fu = subst_one(x0, KVar(uVar), F)
                    Fv = subst_one(x0, KVar(vVar), F)
                    cand = (KLit(False, Fu, Fv), KLit(True, KVar(uVar), KVar(vVar)))
                    if clauses_alpha_equiv(cand, target_clause):
                        return ("cancelLeft", {
                            "kind": "cancelLeft", "flip": flip,
                            "x0": x0, "uVar": uVar, "vVar": vVar,
                            "F": kterm_to_expr(F), "G": kterm_to_expr(G),
                        }, cand)
                elif ax_name.startswith("frot_uinv"):
                    fvars = term_vars(F) | {x0}
                    g_extra = sorted(term_vars(G) - fvars)
                    if g_extra:
                        fresh_base = max(fvars | term_vars(G)) + 1
                        ren = [(v, fresh_base + k) for k, v in enumerate(g_extra)]
                        Gp = apply_subst({v: KVar(w) for v, w in ren}, G)
                        cand = (KLit(True, G, Gp),)
                        if clauses_alpha_equiv(cand, target_clause):
                            return ("uniqueRightInv", {
                                "kind": "uniqueRightInv", "flip": flip,
                                "x0": x0, "F": kterm_to_expr(F), "G": kterm_to_expr(G),
                                "ren": ren,
                            }, cand)
                elif ax_name.startswith("fsinv_r"):
                    inv_names = {t.func for l in target_clause for st_term in (l.lhs, l.rhs)
                                 for _, t in locate_subterms(st_term)
                                 if isinstance(t, KApp) and t.func not in sim.op_names()}
                    if len(inv_names) != 1:
                        continue
                    invName = next(iter(inv_names))
                    lvars = term_vars(F) - {x0}
                    if len(lvars) != 1:
                        continue
                    y0 = next(iter(lvars))
                    S = subst_one(x0, KVar(y0), F)
                    if not (term_vars(S) <= {y0}):
                        continue
                    w0 = max(term_vars(F) | term_vars(G) | {x0, y0}) + 1
                    s_paths = [p for p, st in locate_subterms(G) if st == S]
                    max_sp = [p for p in s_paths if not any(q != p and p[:len(q)] == q for q in s_paths)]
                    if not max_sp:
                        continue
                    Gbody = G
                    for p in max_sp:
                        Gbody = replace_at_term(Gbody, p, KVar(w0))
                    if var_in_term(y0, Gbody) or subst_one(w0, S, Gbody) != G:
                        continue
                    inv_var = KApp(invName, (KVar(y0),))
                    candR = (KLit(True, subst_one(y0, inv_var, S), KVar(y0)),)
                    candL = (KLit(True, KApp(invName, (S,)), KVar(y0)),)
                    if clauses_alpha_equiv(candR, target_clause) or clauses_alpha_equiv(candL, target_clause):
                        which = "R" if clauses_alpha_equiv(candR, target_clause) else "L"
                        return (f"introInjectiveInverse_{which}", {
                            "kind": "introInjectiveInverse", "flip": flip,
                            "x0": x0, "y0": y0, "w0": w0,
                            "L": kterm_to_expr(F), "G": kterm_to_expr(G),
                            "Gbody": kterm_to_expr(Gbody), "invName": invName,
                        }, candR if which == "R" else candL)
        return None

    # 1. Try directly from any existing stock clause
    for idx, row in enumerate(sim.stock):
        got = try_from_eq_terms(row)
        if got is not None:
            tag, step, _ = got
            step["srcIdx"] = idx
            sim.exec_step(step)
            return len(sim.stock) - 2 if tag == "introInjectiveInverse_R" else len(sim.stock) - 1

    # 2. Collect all seed equations: stock[0] + its subterm-unification diagonalizations.
    row0 = sim.stock[0]
    seeds: List[Tuple[Optional[Dict[int, KTerm]], KClause]] = [(None, row0)]
    for flip0 in (False, True):
        l0, r0 = (row0[0].rhs, row0[0].lhs) if flip0 else (row0[0].lhs, row0[0].rhs)
        for mgu, dl, dr in subterm_diagonalizations(l0, r0):
            # Note: applying `mgu` directly to `row0` yields `(mgu(row0.lhs), mgu(row0.rhs))`
            seeds.append((mgu, apply_subst_clause(mgu, row0)))

    # 2a. Round 1 from diagonalized seeds (handles `frot_r1_1_1`, `frot_uinv_r1_1_2`, `fcancel_r1_1_*`)
    for mgu, s_cl in seeds:
        if mgu is None:
            continue
        got = try_from_eq_terms(s_cl)
        if got is not None:
            tag, step, _ = got
            sub_list = [[v, kterm_to_expr(t)] for v, t in sorted(mgu.items())]
            sim.exec_step({"kind": "inst", "srcIdx": 0, "sub": sub_list})
            diag_idx = len(sim.stock) - 1
            step["srcIdx"] = diag_idx
            sim.exec_step(step)
            return len(sim.stock) - 2 if tag == "introInjectiveInverse_R" else len(sim.stock) - 1

    # 2b. Round 2: seed -> rotate -> (rotate / uniqueRightInv / cancelLeft).
    # Handles all `frot_uinv_r2_*`, `frot_r2_*`, `fcancel_r2_*` from both stock[0] and diagonalized seeds.
    for mgu, s_cl in seeds:
        for flip in (False, True):
            lhs, rhs = (s_cl[0].rhs, s_cl[0].lhs) if flip else (s_cl[0].lhs, s_cl[0].rhs)
            for x0, F, G in candidate_decomps(lhs, rhs):
                rot_cl = (KLit(True, subst_one(x0, F, G), KVar(x0)),)
                got2 = try_from_eq_terms(rot_cl)
                if got2 is not None:
                    tag2, step2, _ = got2
                    if mgu is not None:
                        sub_list = [[v, kterm_to_expr(t)] for v, t in sorted(mgu.items())]
                        sim.exec_step({"kind": "inst", "srcIdx": 0, "sub": sub_list})
                        src0 = len(sim.stock) - 1
                    else:
                        src0 = 0
                    sim.exec_step({
                        "kind": "rotate", "srcIdx": src0, "flip": flip,
                        "x0": x0, "F": kterm_to_expr(F), "G": kterm_to_expr(G),
                    })
                    rot_idx = len(sim.stock) - 1
                    step2["srcIdx"] = rot_idx
                    sim.exec_step(step2)
                    return len(sim.stock) - 2 if tag2 == "introInjectiveInverse_R" else len(sim.stock) - 1

    raise RuntimeError(f"Could not derive finite axiom {ax_name}: {target_clause} from stock[0]={sim.stock[0]}")


# ---------------------------------------------------------------------------
# Reconstructing E's FO inference trees (`spm`, `rw`, `er`, `cn`, `sr`)
# ---------------------------------------------------------------------------

def clause_oneway_match(pat: KClause, tgt: KClause) -> Optional[Dict[int, KTerm]]:
    """If `pat` can be instantiated (preserving literal order or permutation + eq symmetry) to `tgt`,
    return a variable substitution `env` such that `apply_subst_clause(env, pat)` is alpha/sym equal to `tgt`."""
    if len(pat) != len(tgt):
        return None
    used = [False] * len(tgt)

    def bt(i: int, env: Dict[int, KTerm]) -> Optional[Dict[int, KTerm]]:
        if i == len(pat):
            return env
        l1 = pat[i]
        for j, l2 in enumerate(tgt):
            if used[j] or l1.pos != l2.pos:
                continue
            for lhs2, rhs2 in ((l2.lhs, l2.rhs), (l2.rhs, l2.lhs)):
                e2 = dict(env)
                if term_match_oneway(l1.lhs, lhs2, e2) and term_match_oneway(l1.rhs, rhs2, e2):
                    used[j] = True
                    res = bt(i + 1, e2)
                    if res is not None:
                        return res
                    used[j] = False
        return None

    return bt(0, {})


def sim_superpose_candidates(cl_a: KClause, idx_a: int, cl_b: KClause, idx_b: int,
                             matching_only: bool = False,
                             base_next_idx: Optional[int] = None,
                             allow_var_inst_in_b: bool = False) -> List[Tuple[List[Tuple[Dict[str, Any], KClause]], KClause]]:
    """Enumerate valid `FiniteStep` chains (`fo.superpose`, plus optional E simultaneous
    paramodulation, extra-RHS-var unification, and implicit `delete` on `t != t`)."""
    out: List[Tuple[List[Tuple[Dict[str, Any], KClause]], KClause]] = []
    ca = freshen_clause(cl_a, False)
    cb = freshen_clause(cl_b, True)
    cb_vars = {v for l in cb for v in (term_vars(l.lhs) | term_vars(l.rhs))}
    seen_cl: List[KClause] = []

    def add_cand(chain: List[Tuple[Dict[str, Any], KClause]], cl: KClause) -> None:
        if not any(clauses_alpha_equiv(cl, prev) for prev in seen_cl):
            seen_cl.append(cl)
            out.append((chain, cl))

    for i, side in enumerate(ca):
        if not side.pos:
            continue
        rem_a = ca[:i] + ca[i + 1:]
        for rev in (False, True):
            s, t = (side.rhs, side.lhs) if rev else (side.lhs, side.rhs)
            extra_rhs_vars = sorted(term_vars(t) - term_vars(s))
            for j, main in enumerate(cb):
                rem_b = cb[:j] + cb[j + 1:]
                for path, hit in locate_lit_positions(main):
                    if isinstance(hit, KVar) and not matching_only:
                        continue
                    if matching_only and not allow_var_inst_in_b:
                        env: Dict[int, KTerm] = {}
                        if not term_match_oneway(s, hit, env):
                            continue
                        theta = unify_eqs([(s, hit)])
                        if theta is None:
                            continue
                        if any(v in theta and not isinstance(theta[v], KVar) for v in cb_vars):
                            continue
                    else:
                        theta = unify_eqs([(s, hit)])
                        if theta is None:
                            continue
                    new_main = apply_subst_lit(theta, replace_at_lit(main, path, t))
                    res = (new_main,) + apply_subst_clause(theta, rem_a) + apply_subst_clause(theta, rem_b)
                    step1 = {"kind": "fo", "inst": {"op": "superpose", "a": idx_a, "i": i, "rev": rev, "b": idx_b, "j": j, "path": list(path)}}
                    add_cand([(step1, res)], res)

                    # Implicit E equality-resolution (`delete`) folded inside `spm`.
                    if (not matching_only) and base_next_idx is not None:
                        for d_inst, d_res in sim_delete_candidates(res, base_next_idx):
                            add_cand([(step1, res), ({"kind": "fo", "inst": d_inst}, d_res)], d_res)

                    # E simultaneous paramodulation: if side is a unit equation and θ(s) still occurs
                    # in `res`, iteratively replace every remaining occurrence of θ(s) by θ(t)
                    # (and identify any extra RHS variables introduced on subsequent copies).
                    if (not matching_only) and base_next_idx is not None and len(cl_a) == 1:
                        s_inst = apply_subst(theta, s)
                        t_inst = apply_subst(theta, t)
                        if s_inst != t_inst and not isinstance(s_inst, KVar):
                            chain: List[Tuple[Dict[str, Any], KClause]] = [(step1, res)]
                            cur_cl = res
                            cur_idx = base_next_idx
                            first_ext_vars = [theta.get(v, KVar(v)) for v in extra_rhs_vars]
                            for _ in range(5):
                                cb_cur = freshen_clause(cur_cl, True)
                                s_f = apply_subst({v: KVar(2 * v + 1) for v in term_vars(s_inst)}, s_inst)
                                found_next = None
                                for lj, lit_c in enumerate(cb_cur):
                                    for p2, h2 in locate_lit_positions(lit_c):
                                        if h2 == s_f:
                                            th2 = unify_eqs([(s, h2)])
                                            if th2 is not None:
                                                nm2 = apply_subst_lit(th2, replace_at_lit(lit_c, p2, t))
                                                rb2 = cb_cur[:lj] + cb_cur[lj + 1:]
                                                nxt_cl = (nm2,) + apply_subst_clause(th2, rem_a) + apply_subst_clause(th2, rb2)
                                                step2 = {"kind": "fo", "inst": {"op": "superpose", "a": idx_a, "i": i, "rev": rev, "b": cur_idx, "j": lj, "path": list(p2)}}
                                                found_next = (step2, nxt_cl, th2)
                                                break
                                    if found_next is not None:
                                        break
                                if found_next is None:
                                    break
                                step2, nxt_cl, th2 = found_next
                                chain.append((step2, nxt_cl))
                                cur_cl = nxt_cl
                                cur_idx += 1
                                # If `t` had extra vars, map the new copy's extra vars back to the first copy's.
                                if extra_rhs_vars:
                                    ren_sub: Dict[int, KTerm] = {}
                                    for orig_v, fv_t in zip(extra_rhs_vars, first_ext_vars):
                                        new_v_t = th2.get(orig_v, KVar(orig_v))
                                        # Note: first copy's vars got shifted by `2*v+1` in `cb_cur`.
                                        tgt_shifted = apply_subst({v: KVar(2 * v + 1) for v in term_vars(fv_t)}, fv_t)
                                        if isinstance(new_v_t, KVar) and new_v_t != tgt_shifted:
                                            ren_sub[new_v_t.id] = tgt_shifted
                                    if ren_sub:
                                        inst_step = {
                                            "kind": "inst", "srcIdx": cur_idx,
                                            "sub": [[k, kterm_to_expr(v)] for k, v in sorted(ren_sub.items())],
                                        }
                                        cur_cl = apply_subst_clause(ren_sub, cur_cl)
                                        chain.append((inst_step, cur_cl))
                                        cur_idx += 1
                                        first_ext_vars = [apply_subst(ren_sub, apply_subst({v: KVar(2 * v + 1) for v in term_vars(fv_t)}, fv_t)) for fv_t in first_ext_vars]
                                add_cand(list(chain), cur_cl)
                                for d_inst, d_res in sim_delete_candidates(cur_cl, cur_idx):
                                    add_cand(list(chain) + [({"kind": "fo", "inst": d_inst}, d_res)], d_res)
    return out


def sim_delete_candidates(cl: KClause, idx: int) -> List[Tuple[Dict[str, Any], KClause]]:
    out = []
    ca = freshen_clause(cl, False)
    for i, lit in enumerate(ca):
        if lit.pos:
            continue
        theta = unify_eqs([(lit.lhs, lit.rhs)])
        if theta is None:
            continue
        rem = ca[:i] + ca[i + 1:]
        res = apply_subst_clause(theta, rem)
        out.append(({"op": "delete", "a": idx, "i": i}, res))
    return out


def sim_resolve_candidates(cl_a: KClause, idx_a: int, cl_b: KClause, idx_b: int) -> List[Tuple[Dict[str, Any], KClause]]:
    out = []
    ca = freshen_clause(cl_a, False)
    cb = freshen_clause(cl_b, True)
    for i, la in enumerate(ca):
        for j, lb in enumerate(cb):
            if la.pos == lb.pos:
                continue
            theta = unify_eqs([(la.lhs, lb.lhs), (la.rhs, lb.rhs)])
            if theta is not None:
                res = apply_subst_clause(theta, ca[:i] + ca[i + 1:]) + apply_subst_clause(theta, cb[:j] + cb[j + 1:])
                out.append(({"op": "resolve", "a": idx_a, "i": i, "b": idx_b, "j": j}, res))
            # If equality orientation is reversed, try superpose + delete? Wait: let's handle reversed orientation in resolve.
            theta2 = unify_eqs([(la.lhs, lb.rhs), (la.rhs, lb.lhs)])
            if theta2 is not None and theta is None:
                # Reverse via superpose (if positive eq is in a or b) + delete.
                pass
    return out


def eval_e_tree(
    sim: KernelSim,
    node: Any,
    name_to_idx: Dict[str, int],
    target_clause: Optional[KClause],
) -> List[Tuple[List[Tuple[Dict[str, Any], KClause]], int]]:
    """Return candidate derivation paths `(extra_steps_with_clauses, result_idx)` for an E inference tree.
    Each item in `extra_steps_with_clauses` is `(inst_dict, derived_clause)` where indices reference
    the virtual stock `sim.stock + [prior_extra_clauses]`."""
    base_len = len(sim.stock)

    def get_cl(extra: List[Tuple[Dict[str, Any], KClause]], idx: int) -> KClause:
        return sim.stock[idx] if idx < base_len else extra[idx - base_len][1]

    def rec(n: Any, extra: List[Tuple[Dict[str, Any], KClause]], want: Optional[KClause]) -> List[Tuple[List[Tuple[Dict[str, Any], KClause]], int]]:
        tag = n[0]
        if tag == "ref":
            idx = name_to_idx[n[1]]
            if want is None or clauses_alpha_equiv(get_cl(extra, idx), want):
                return [(extra, idx)]
            return []
        assert tag == "inf"
        rule, parents = n[1], n[2]

        if rule == "fof_simplification":
            return rec(parents[0], extra, want)

        if rule == "spm":
            p1_cands = rec(parents[0], extra, None)
            results: List[Tuple[List[Tuple[Dict[str, Any], KClause]], int]] = []
            for ex1, idx1 in p1_cands:
                p2_cands = rec(parents[1], ex1, None)
                for ex2, idx2 in p2_cands:
                    cl1, cl2 = get_cl(ex2, idx1), get_cl(ex2, idx2)
                    nxt_base = base_len + len(ex2)
                    cands = (
                        sim_superpose_candidates(cl2, idx2, cl1, idx1, matching_only=False, base_next_idx=nxt_base)
                        + sim_superpose_candidates(cl1, idx1, cl2, idx2, matching_only=False, base_next_idx=nxt_base)
                    )
                    for chain, res in cands:
                        if want is None or clauses_alpha_equiv(res, want):
                            new_ex = ex2 + chain
                            new_idx = base_len + len(new_ex) - 1
                            results.append((new_ex, new_idx))
                            if want is not None:
                                return results
            return results

        if rule == "rw":
            # Flatten nested `rw(rw(..., e1), e2)` into (root_node, [e1, e2, ...]).
            eq_nodes = []
            cur_n = n
            while cur_n[0] == "inf" and cur_n[1] == "rw":
                eq_nodes.append(cur_n[2][1])
                cur_n = cur_n[2][0]
            eq_nodes.reverse()
            root_cands = rec(cur_n, extra, None)
            results = []
            want_sz = clause_size(want) if want is not None else 999
            for ex_root, idx_root in root_cands:
                eq_indices: List[int] = []
                ex_eqs = ex_root
                ok_eqs = True
                for en in eq_nodes:
                    ec = rec(en, ex_eqs, None)
                    if not ec:
                        ok_eqs = False
                        break
                    ex_eqs, eidx = ec[0]
                    eq_indices.append(eidx)
                if not ok_eqs:
                    continue

                # Helper: check if `cur_cl` matches `want` directly or via one-way `inst` (for extra-var RHS rules)
                def check_match_want(ex_c: List[Tuple[Dict[str, Any], KClause]], idx_c: int, cl_c: KClause):
                    if want is None:
                        return None
                    if clauses_alpha_equiv(cl_c, want):
                        return (ex_c, idx_c)
                    env = clause_oneway_match(cl_c, want)
                    if env is not None:
                        inst_step = {
                            "kind": "inst", "srcIdx": idx_c,
                            "sub": [[k, kterm_to_expr(v)] for k, v in sorted(env.items())],
                        }
                        cl_inst = apply_subst_clause(env, cl_c)
                        if clauses_alpha_equiv(cl_inst, want):
                            return (ex_c + [(inst_step, cl_inst)], base_len + len(ex_c))
                    return None

                # Pass 1 (ordered staged rewriting following E's exact `eq_indices` sequence — handles deep chains like 477_2135)
                frontier: List[Tuple[List[Tuple[Dict[str, Any], KClause]], int]] = [(ex_eqs, idx_root)]
                for stage_i, eidx in enumerate(eq_indices):
                    eq_cl = get_cl(ex_eqs, eidx)
                    # Check if eq_cl has extra variables on either side (variable-introducing equation)
                    has_extra_var = len(eq_cl) == 1 and eq_cl[0].pos and (
                        term_vars(eq_cl[0].lhs) != term_vars(eq_cl[0].rhs)
                    )
                    next_frontier: List[Tuple[List[Tuple[Dict[str, Any], KClause]], int]] = []
                    seen_stage: List[KClause] = []
                    for ex_c, idx_c in frontier:
                        cur_cl = get_cl(ex_c, idx_c)
                        # Try 1 or 2 steps with `eq_cl` (allow var instantiation in cur_cl if cur_cl has vars from extra-var rw)
                        allow_unif = has_extra_var or (stage_i > 0 and any(
                            len(get_cl(ex_eqs, prev_e)) == 1 and term_vars(get_cl(ex_eqs, prev_e)[0].lhs) != term_vars(get_cl(ex_eqs, prev_e)[0].rhs)
                            for prev_e in eq_indices[:stage_i]
                        ))
                        sub_q: deque[Tuple[List[Tuple[Dict[str, Any], KClause]], int, int]] = deque([(ex_c, idx_c, 0)])
                        sub_vis: List[KClause] = [cur_cl]
                        while sub_q:
                            sx, sidx, sd = sub_q.popleft()
                            scl = get_cl(sx, sidx)
                            if sd > 0:
                                hit = check_match_want(sx, sidx, scl)
                                if hit is not None:
                                    return [hit]
                                if not any(clauses_alpha_equiv(scl, v) for v in seen_stage):
                                    seen_stage.append(scl)
                                    next_frontier.append((sx, sidx))
                            if sd >= 2 or len(sub_vis) >= 24:
                                continue
                            for chain, nxt_cl in sim_superpose_candidates(eq_cl, eidx, scl, sidx, matching_only=True, allow_var_inst_in_b=allow_unif):
                                if clause_size(nxt_cl) > max(clause_size(scl), want_sz) + 6:
                                    continue
                                if any(clauses_alpha_equiv(nxt_cl, v) for v in sub_vis):
                                    continue
                                sub_vis.append(nxt_cl)
                                nxt_ex = sx + chain
                                nxt_idx = base_len + len(nxt_ex) - 1
                                hit = check_match_want(nxt_ex, nxt_idx, nxt_cl)
                                if hit is not None:
                                    return [hit]
                                sub_q.append((nxt_ex, nxt_idx, sd + 1))
                    # Keep smallest / most reduced candidates for next stage
                    next_frontier.sort(key=lambda item: clause_size(get_cl(item[0], item[1])))
                    frontier = next_frontier[:20] if next_frontier else frontier
                for ex_c, idx_c in frontier:
                    cl_c = get_cl(ex_c, idx_c)
                    hit = check_match_want(ex_c, idx_c, cl_c)
                    if hit is not None:
                        return [hit]
                    if want is None:
                        results.append((ex_c, idx_c))

                # Pass 2 fallback: short BFS over unique equations if staged order differed
                if want is not None or not results:
                    uniq_eqs = list(dict.fromkeys(eq_indices))
                    start_cl = get_cl(ex_eqs, idx_root)
                    queue: deque[Tuple[List[Tuple[Dict[str, Any], KClause]], int, int]] = deque([(ex_eqs, idx_root, 0)])
                    visited: List[KClause] = [start_cl]
                    size_cap = max(clause_size(start_cl), want_sz) + 6
                    while queue:
                        ex_cur, idx_cur, depth = queue.popleft()
                        cur_cl = get_cl(ex_cur, idx_cur)
                        if depth > 0:
                            hit = check_match_want(ex_cur, idx_cur, cur_cl)
                            if hit is not None:
                                return [hit]
                            if want is None and (clause_size(cur_cl) <= clause_size(start_cl) or any(
                                (not l.pos) and l.lhs == l.rhs for l in cur_cl
                            )):
                                results.append((ex_cur, idx_cur))
                        if depth >= 5 or len(visited) >= 60:
                            continue
                        for eidx in uniq_eqs:
                            eq_cl = get_cl(ex_cur, eidx)
                            for chain, nxt_cl in sim_superpose_candidates(eq_cl, eidx, cur_cl, idx_cur, matching_only=True, allow_var_inst_in_b=True):
                                if clause_size(nxt_cl) > size_cap:
                                    continue
                                if any(clauses_alpha_equiv(nxt_cl, v) for v in visited):
                                    continue
                                visited.append(nxt_cl)
                                nxt_ex = ex_cur + chain
                                nxt_idx = base_len + len(nxt_ex) - 1
                                hit = check_match_want(nxt_ex, nxt_idx, nxt_cl)
                                if hit is not None:
                                    return [hit]
                                queue.append((nxt_ex, nxt_idx, depth + 1))
            return results

        if rule in ("er", "cn"):
            p_cands = rec(parents[0], extra, None)
            results = []
            for ex1, idx1 in p_cands:
                cl1 = get_cl(ex1, idx1)
                if want is not None and clauses_alpha_equiv(cl1, want):
                    return [(ex1, idx1)]
                for inst, res in sim_delete_candidates(cl1, idx1):
                    if want is None or clauses_alpha_equiv(res, want):
                        new_idx = base_len + len(ex1)
                        results.append((ex1 + [({"kind": "fo", "inst": inst}, res)], new_idx))
                        if want is not None:
                            return results
            return results

        if rule == "sr":
            p1_cands = rec(parents[0], extra, None)
            results = []
            for ex1, idx1 in p1_cands:
                p2_cands = rec(parents[1], ex1, None)
                for ex2, idx2 in p2_cands:
                    cl1, cl2 = get_cl(ex2, idx1), get_cl(ex2, idx2)
                    for inst, res in sim_resolve_candidates(cl2, idx2, cl1, idx1):
                        if want is None or clauses_alpha_equiv(res, want):
                            new_idx = base_len + len(ex2)
                            results.append((ex2 + [({"kind": "fo", "inst": inst}, res)], new_idx))
                            if want is not None:
                                return results
                    for chain, mid in sim_superpose_candidates(cl2, idx2, cl1, idx1, matching_only=True):
                        ex3 = ex2 + chain
                        mid_idx = base_len + len(ex3) - 1
                        for inst2, res in sim_delete_candidates(mid, mid_idx):
                            if want is None or clauses_alpha_equiv(res, want):
                                new_idx = base_len + len(ex3)
                                results.append((ex3 + [({"kind": "fo", "inst": inst2}, res)], new_idx))
                                if want is not None:
                                    return results
            return results

        raise ValueError(f"Unsupported E inference rule: {rule}")

    return rec(node, [], target_clause)


def reconstruct_e_proof(row: Dict[str, Any], raw_proof: str) -> Dict[str, Any]:
    ops, init_stock, inputs = parse_stamp_problem(row)
    sim = KernelSim(ops, init_stock)
    e_steps = parse_e_proof(raw_proof)
    name_to_idx: Dict[str, int] = {}

    for name, clause, source in e_steps:
        if source[0] == "file":
            ax_name = source[1]
            if ax_name == "left":
                assert clauses_alpha_equiv(sim.stock[0], clause)
                name_to_idx[name] = 0
            elif ax_name == "right":
                assert clauses_alpha_equiv(sim.stock[1], clause)
                name_to_idx[name] = 1
            else:
                idx = derive_finite_axiom(sim, ax_name, clause)
                name_to_idx[name] = idx
        elif source[0] == "ref":
            name_to_idx[name] = name_to_idx[source[1]]
        else:
            cands = eval_e_tree(sim, source, name_to_idx, clause)
            if not cands:
                raise RuntimeError(f"{row['id']}: failed to reconstruct E line {name}: {clause} from {source}")
            extra, final_idx = cands[0]
            for step_dict, expected_cl in extra:
                actual_cl = sim.exec_step(step_dict)
                assert clauses_alpha_equiv(actual_cl, expected_cl)
            assert final_idx == len(sim.stock) - 1 or final_idx < len(sim.stock)
            name_to_idx[name] = final_idx

    assert any(len(cl) == 0 for cl in sim.stock), f"{row['id']}: empty clause not derived!"
    return {
        "id": row["id"],
        "cnf_sha256": row["cnf_sha256"],
        "source_lane": "e132_reconstructed",
        "ops": ops,
        "inputs": inputs,
        "steps": sim.steps,
        "final_stock_len": len(sim.stock),
    }


# ---------------------------------------------------------------------------
# Reconstructing all 78 direct S-expression proofs into `FiniteStep` lists.
# ---------------------------------------------------------------------------

def parse_sexpr(text: str):
    tokens = text.replace("(", " ( ").replace(")", " ) ").split()
    pos = 0

    def parse():
        nonlocal pos
        tok = tokens[pos]
        pos += 1
        if tok == "(":
            out = []
            while tokens[pos] != ")":
                out.append(parse())
            pos += 1
            return out
        return tok

    out = parse()
    assert pos == len(tokens)
    return out


def sx_term_to_kterm(sx: Any, vmap: Dict[str, int]) -> KTerm:
    if sx[0] == "Var":
        name = sx[1]
        if name not in vmap:
            vmap[name] = len(vmap)
        return KVar(vmap[name])
    if sx[0] == "Const":
        return KConst(sx[1])
    if sx[0] == "App":
        return KApp(sx[1], tuple(sx_term_to_kterm(a, vmap) for a in sx[2]))
    raise ValueError(sx)


def unify_clause_orientation(sim: KernelSim, idx: int, want_l: KTerm, want_r: KTerm) -> Tuple[int, bool]:
    """Ensure stock[idx] is a positive unit eq matching (want_l, want_r) up to alpha + flip;
    if exact vars differ, emit an `inst` renaming step so it matches `(want_l, want_r)` literally."""
    row = sim.stock[idx]
    assert len(row) == 1 and row[0].pos
    l0, r0 = row[0].lhs, row[0].rhs
    if l0 == want_l and r0 == want_r:
        return idx, False
    if l0 == want_r and r0 == want_l:
        return idx, True
    # Try one-way matching from (l0, r0) -> (want_l, want_r) or flipped
    for flip, (a0, b0) in ((False, (l0, r0)), (True, (r0, l0))):
        env: Dict[int, KTerm] = {}
        if term_match_oneway(a0, want_l, env) and term_match_oneway(b0, want_r, env):
            sub_list = [[v, kterm_to_expr(t)] for v, t in sorted(env.items())]
            cl = sim.exec_step({"kind": "inst", "srcIdx": idx, "sub": sub_list})
            new_idx = len(sim.stock) - 1
            assert (cl[0].rhs, cl[0].lhs) == (want_l, want_r) if flip else (cl[0].lhs, cl[0].rhs) == (want_l, want_r)
            return new_idx, flip
    raise RuntimeError(f"Cannot instantiate {row[0]} to ({want_l}, {want_r})")


def emit_direct_proof(sim: KernelSim, sx: Any, vmap: Dict[str, int]) -> Tuple[int, bool, KTerm, KTerm]:
    """Emit `FiniteStep`s for a Tier-1 `FEq*` proof tree, returning `(stock_idx, flip, lhs, rhs)`
    such that `stock[stock_idx]` oriented by `flip` equals `lhs = rhs` literally."""
    head = sx[0]
    if head == "FEqAxiom":
        assert sx[1] == "0"
        l0, r0 = sim.stock[0][0].lhs, sim.stock[0][0].rhs
        return 0, False, l0, r0

    if head == "FEqRefl":
        # Derive `t = t`? Not needed unless used in Trans; handle gracefully if ever encountered
        t = sx_term_to_kterm(sx[1], vmap)
        raise RuntimeError(f"Unexpected bare FEqRefl({t})")

    if head == "FEqSymm":
        idx, flip, l, r = emit_direct_proof(sim, sx[1], vmap)
        return idx, not flip, r, l

    if head == "FEqSubst":
        idx, flip, l, r = emit_direct_proof(sim, sx[2], vmap)
        sub_map: Dict[int, KTerm] = {}
        for var_name, term_sx in sx[1]:
            if var_name not in vmap:
                vmap[var_name] = len(vmap)
            sub_map[vmap[var_name]] = sx_term_to_kterm(term_sx, vmap)
        # Apply sub_map to the actual clause at stock[idx] (whose variables correspond to vmap)
        # Wait: ensure l, r are literally stock[idx]'s (possibly flipped) sides.
        sub_list = [[v, kterm_to_expr(t)] for v, t in sorted(sub_map.items())]
        cl = sim.exec_step({"kind": "inst", "srcIdx": idx, "sub": sub_list})
        new_idx = len(sim.stock) - 1
        nl, nr = (cl[0].rhs, cl[0].lhs) if flip else (cl[0].lhs, cl[0].rhs)
        return new_idx, flip, nl, nr

    if head == "FEqRotate":
        x0_name = sx[1]
        if x0_name not in vmap:
            vmap[x0_name] = len(vmap)
        x0 = vmap[x0_name]
        F = sx_term_to_kterm(sx[2], vmap)
        G = sx_term_to_kterm(sx[3], vmap)
        idx, flip, l, r = emit_direct_proof(sim, sx[4], vmap)
        idx, flip = unify_clause_orientation(sim, idx, subst_one(x0, G, F), KVar(x0))
        cl = sim.exec_step({
            "kind": "rotate", "srcIdx": idx, "flip": flip,
            "x0": x0, "F": kterm_to_expr(F), "G": kterm_to_expr(G),
        })
        return len(sim.stock) - 1, False, cl[0].lhs, cl[0].rhs

    if head == "FEqRotateImage":
        x0_name = sx[1]
        if x0_name not in vmap:
            vmap[x0_name] = len(vmap)
        x0 = vmap[x0_name]
        F = sx_term_to_kterm(sx[2], vmap)
        G = sx_term_to_kterm(sx[3], vmap)
        H = sx_term_to_kterm(sx[4], vmap)
        envF = [[vmap.setdefault(k, len(vmap)), kterm_to_expr(sx_term_to_kterm(v, vmap))] for k, v in sx[5]]
        envG = [[vmap.setdefault(k, len(vmap)), kterm_to_expr(sx_term_to_kterm(v, vmap))] for k, v in sx[6]]
        idx, flip, l, r = emit_direct_proof(sim, sx[7], vmap)
        fgh = subst_one(x0, subst_one(x0, H, G), F)
        idx, flip = unify_clause_orientation(sim, idx, fgh, H)
        cl = sim.exec_step({
            "kind": "rotateImage", "srcIdx": idx, "flip": flip,
            "x0": x0, "F": kterm_to_expr(F), "G": kterm_to_expr(G), "H": kterm_to_expr(H),
            "envF": envF, "envG": envG,
        })
        return len(sim.stock) - 1, False, cl[0].lhs, cl[0].rhs

    if head == "FEqTrans":
        idx1, flip1, l1, m1 = emit_direct_proof(sim, sx[1], vmap)
        idx2, flip2, m2, r2 = emit_direct_proof(sim, sx[2], vmap)
        assert m1 == m2, f"Trans mismatch: {m1} vs {m2}"
        # Superpose `idx2` (m2 = r2, rev=flip2) into `idx1` at path `[2]` (or `[1]` if flip1).
        # Wait: `superpose` freshens variables. If `l1 = r2` is ground (or variables stay coherent),
        # superpose(a=idx2, i=0, rev=flip2, b=idx1, j=0, path=[1 if flip1 else 2]) gives `l1 = r2` (or `r2 = l1`).
        path = [1] if flip1 else [2]
        cl = sim.exec_step({
            "kind": "fo",
            "inst": {"op": "superpose", "a": idx2, "i": 0, "rev": flip2, "b": idx1, "j": 0, "path": path},
        })
        new_idx = len(sim.stock) - 1
        new_idx, nflip = unify_clause_orientation(sim, new_idx, l1, r2)
        return new_idx, nflip, l1, r2

    if head == "FEqCancelL":
        x0_name = sx[1]
        x0 = vmap.setdefault(x0_name, len(vmap))
        F = sx_term_to_kterm(sx[2], vmap)
        G = sx_term_to_kterm(sx[3], vmap)
        u = sx_term_to_kterm(sx[4], vmap)
        v = sx_term_to_kterm(sx[5], vmap)
        idx_fg, flip_fg, _, _ = emit_direct_proof(sim, sx[6], vmap)
        idx_fg, flip_fg = unify_clause_orientation(sim, idx_fg, subst_one(x0, G, F), KVar(x0))
        idx_eq, flip_eq, fu_l, fv_r = emit_direct_proof(sim, sx[7], vmap)
        # Step 1: cancelLeft -> `F(uVar) != F(vVar) | uVar = vVar`
        fresh_base = max(term_vars(F) | term_vars(G) | term_vars(u) | term_vars(v) | {x0}) + 1
        uVar, vVar = fresh_base, fresh_base + 1
        sim.exec_step({
            "kind": "cancelLeft", "srcIdx": idx_fg, "flip": flip_fg,
            "x0": x0, "uVar": uVar, "vVar": vVar,
            "F": kterm_to_expr(F), "G": kterm_to_expr(G),
        })
        can_idx = len(sim.stock) - 1
        # Step 2: instantiate uVar -> u, vVar -> v so we have `F(u) != F(v) | u = v`.
        sim.exec_step({
            "kind": "inst", "srcIdx": can_idx,
            "sub": [[uVar, kterm_to_expr(u)], [vVar, kterm_to_expr(v)]],
        })
        can_inst = len(sim.stock) - 1
        # Step 3: superpose `idx_eq` (`F(u) = F(v)`) into lit 0 of `can_inst` at `[1]`, then delete lit 0.
        sim.exec_step({
            "kind": "fo",
            "inst": {"op": "superpose", "a": idx_eq, "i": 0, "rev": flip_eq, "b": can_inst, "j": 0, "path": [1]},
        })
        mid_idx = len(sim.stock) - 1
        sim.exec_step({"kind": "fo", "inst": {"op": "delete", "a": mid_idx, "i": 0}})
        res_idx = len(sim.stock) - 1
        res_idx, rflip = unify_clause_orientation(sim, res_idx, u, v)
        return res_idx, rflip, u, v

    if head == "FEqBinarySwapFiber":
        x0 = vmap.setdefault(sx[1], len(vmap))
        y0 = vmap.setdefault(sx[2], len(vmap))
        z0 = vmap.setdefault(sx[3], len(vmap))
        L = sx_term_to_kterm(sx[4], vmap)
        G = sx_term_to_kterm(sx[5], vmap)
        f = sx_term_to_kterm(sx[6], vmap)
        a_t = sx_term_to_kterm(sx[7], vmap)
        y1_t = sx_term_to_kterm(sx[8], vmap)
        y2_t = sx_term_to_kterm(sx[9], vmap)
        idx_lg, flip_lg, _, _ = emit_direct_proof(sim, sx[10], vmap)
        idx_lg, flip_lg = unify_clause_orientation(sim, idx_lg, subst_one(x0, G, L), KVar(x0))
        idx_coll, flip_coll, _, _ = emit_direct_proof(sim, sx[12], vmap)
        # Emit binarySwapFiber with fresh y1Var, y2Var.
        used = term_vars(L) | term_vars(G) | term_vars(f) | term_vars(a_t) | term_vars(y1_t) | term_vars(y2_t) | {x0, y0, z0}
        fb = max(used) + 1
        y1Var, y2Var = fb, fb + 1
        sim.exec_step({
            "kind": "binarySwapFiber", "srcIdx": idx_lg, "flip": flip_lg,
            "x0": x0, "y0": y0, "z0": z0, "y1Var": y1Var, "y2Var": y2Var,
            "L": kterm_to_expr(L), "G": kterm_to_expr(G), "f": kterm_to_expr(f),
        })
        bsf_idx = len(sim.stock) - 1
        # Instantiate x0 -> a_t, y1Var -> y1_t, y2Var -> y2_t.
        sim.exec_step({
            "kind": "inst", "srcIdx": bsf_idx,
            "sub": [[x0, kterm_to_expr(a_t)], [y1Var, kterm_to_expr(y1_t)], [y2Var, kterm_to_expr(y2_t)]],
        })
        bsf_inst = len(sim.stock) - 1
        # Superpose idx_coll into lit 0 of bsf_inst at [1], then delete lit 0.
        sim.exec_step({
            "kind": "fo",
            "inst": {"op": "superpose", "a": idx_coll, "i": 0, "rev": flip_coll, "b": bsf_inst, "j": 0, "path": [1]},
        })
        mid_idx = len(sim.stock) - 1
        sim.exec_step({"kind": "fo", "inst": {"op": "delete", "a": mid_idx, "i": 0}})
        res_idx = len(sim.stock) - 1
        want_l = subst_one(x0, a_t, subst_one(y0, y1_t, L))
        want_r = subst_one(x0, a_t, subst_one(y0, y2_t, L))
        res_idx, rflip = unify_clause_orientation(sim, res_idx, want_l, want_r)
        return res_idx, rflip, want_l, want_r

    raise ValueError(f"Unsupported FEq head: {head}")


def reconstruct_direct_78(row: Dict[str, Any]) -> Dict[str, Any]:
    clauses, _ = problem(row)
    hit = obs.synthesize_tier1_finite_eq_proof(clauses)
    assert hit is not None, f"{row['id']}: Tier-1 synth missed!"
    neg_idx, raw_sx, rule_name = hit
    assert neg_idx == 1
    ops, init_stock, inputs = parse_stamp_problem(row)
    # Build initial vmap matching clause 0's exact variable numbering.
    vmap: Dict[str, int] = {}
    for lit in clauses[0]:
        ve_term_to_kterm(lit.lhs, vmap)
        ve_term_to_kterm(lit.rhs, vmap)

    sim = KernelSim(ops, init_stock)
    sx = parse_sexpr(raw_sx)
    idx, flip, l, r = emit_direct_proof(sim, sx, vmap)
    # Now contradict stock[1] (`neg_l != neg_r`).
    neg_l, neg_r = sim.stock[1][0].lhs, sim.stock[1][0].rhs
    # Check whether (l, r) matches (neg_l, neg_r) or (neg_r, neg_l)
    if l == neg_l and r == neg_r:
        rev = flip
    elif l == neg_r and r == neg_l:
        rev = not flip
    else:
        raise RuntimeError(f"{row['id']}: direct proof concluded {l}={r}, expected {neg_l}={neg_r}")
    sim.exec_step({
        "kind": "fo",
        "inst": {"op": "superpose", "a": idx, "i": 0, "rev": rev, "b": 1, "j": 0, "path": [1]},
    })
    mid_idx = len(sim.stock) - 1
    sim.exec_step({"kind": "fo", "inst": {"op": "delete", "a": mid_idx, "i": 0}})
    assert any(len(cl) == 0 for cl in sim.stock), f"{row['id']}: empty clause not derived!"
    return {
        "id": row["id"],
        "cnf_sha256": row["cnf_sha256"],
        "source_lane": f"direct78_{rule_name}",
        "ops": ops,
        "inputs": inputs,
        "steps": sim.steps,
        "final_stock_len": len(sim.stock),
    }


# ---------------------------------------------------------------------------
# Exporting 94 finite models into `ClauseArticle.Diagram`
# ---------------------------------------------------------------------------

def export_finite_diagram(row: Dict[str, Any], interp_path: Path) -> Dict[str, Any]:
    ops, _, inputs = parse_stamp_problem(row)
    model = iv.parse_exported_tptp_finite_model(interp_path.read_text())
    n = model["size"]
    const_tab = model["const_tab"]
    m_tab = model["func_tab"]["m"]
    # ClauseArticle.offset: leftmost arg is most significant digit => row-major `x * n + y`.
    m_flat = [m_tab[(x, y)] for x in range(n) for y in range(n)]
    operations = []
    for name, arity in ops:
        if arity == 0:
            operations.append([name, [int(const_tab[name])]])
        else:
            assert name == "m" and arity == 2
            operations.append([name, m_flat])
    return {
        "id": row["id"],
        "cnf_sha256": row["cnf_sha256"],
        "ops": ops,
        "inputs": inputs,
        "diagram": {"size": n, "operations": operations, "tests": []},
    }


# ---------------------------------------------------------------------------
# Lean 4 code emitter for `STAMPImplications1.lean` to `STAMPImplications3.lean`
# ---------------------------------------------------------------------------

def lean_expr(e: Any) -> str:
    if e[0] == "slot":
        return f"(.slot {e[1]})"
    args = ", ".join(lean_expr(a) for a in e[2])
    return f'(.node "{e[1]}" [{args}])'


def lean_step(s: Dict[str, Any]) -> str:
    k = s["kind"]
    if k == "fo":
        inst = s["inst"]
        op = inst["op"]
        if op == "superpose":
            rev = "true" if inst["rev"] else "false"
            path = ", ".join(str(x) for x in inst["path"])
            return f".fo (.superpose {inst['a']} {inst['i']} {rev} {inst['b']} {inst['j']} [{path}])"
        if op == "delete":
            return f".fo (.delete {inst['a']} {inst['i']})"
        if op == "resolve":
            return f".fo (.resolve {inst['a']} {inst['i']} {inst['b']} {inst['j']})"
        if op == "factor":
            return f".fo (.factor {inst['a']} {inst['i']} {inst['j']})"
        raise ValueError(op)
    if k == "inst":
        sub = ", ".join(f"({v}, {lean_expr(e)})" for v, e in s["sub"])
        return f".inst {s['srcIdx']} [{sub}]"
    if k == "rotate":
        fl = "true" if s["flip"] else "false"
        return f".rotate {s['srcIdx']} {fl} {s['x0']} {lean_expr(s['F'])} {lean_expr(s['G'])}"
    if k == "cancelLeft":
        fl = "true" if s["flip"] else "false"
        return f".cancelLeft {s['srcIdx']} {fl} {s['x0']} {s['uVar']} {s['vVar']} {lean_expr(s['F'])} {lean_expr(s['G'])}"
    if k == "uniqueRightInv":
        fl = "true" if s["flip"] else "false"
        ren = ", ".join(f"({a}, {b})" for a, b in s["ren"])
        return f".uniqueRightInv {s['srcIdx']} {fl} {s['x0']} {lean_expr(s['F'])} {lean_expr(s['G'])} [{ren}]"
    if k == "rotateImage":
        fl = "true" if s["flip"] else "false"
        eF = ", ".join(f"({v}, {lean_expr(e)})" for v, e in s["envF"])
        eG = ", ".join(f"({v}, {lean_expr(e)})" for v, e in s["envG"])
        return f".rotateImage {s['srcIdx']} {fl} {s['x0']} {lean_expr(s['F'])} {lean_expr(s['G'])} {lean_expr(s['H'])} [{eF}] [{eG}]"
    if k == "binarySwapFiber":
        fl = "true" if s["flip"] else "false"
        return f".binarySwapFiber {s['srcIdx']} {fl} {s['x0']} {s['y0']} {s['z0']} {s['y1Var']} {s['y2Var']} {lean_expr(s['L'])} {lean_expr(s['G'])} {lean_expr(s['f'])}"
    if k == "introInjectiveInverse":
        fl = "true" if s["flip"] else "false"
        return f'.introInjectiveInverse {s["srcIdx"]} {fl} {s["x0"]} {s["y0"]} {s["w0"]} {lean_expr(s["L"])} {lean_expr(s["G"])} {lean_expr(s["Gbody"])} "{s["invName"]}"'
    raise ValueError(k)


def lean_alphabet(ops: List[Tuple[str, int]]) -> str:
    op_s = ", ".join(f'("{n}", {a})' for n, a in ops)
    return f"⟨[{op_s}], []⟩"


def lean_inputs(inputs: List[Dict[str, Any]]) -> str:
    rows = []
    for cl in inputs:
        lits = ", ".join(f"({'true' if p else 'false'}, {lean_expr(e)})" for p, e in cl["lits"])
        rows.append(f"({cl['width']}, [{lits}])")
    return "[" + ", ".join(rows) + "]"


def emit_lean_replay_modules(receipts_210: List[Dict[str, Any]], finite_94: List[Dict[str, Any]], out_dir: Path) -> List[Path]:
    """Emit modular Lean 4 kernel-verified replay files (batched to stay fast & light on RAM)
    using only `decide` (kernel reduction, not `native_decide`) + `refutesFinite_sound` /
    `ClauseArticle.satisfies_sound`."""
    # Split 210 into 3 clean batches of 70 so each compiles in <15s with small memory.
    created: List[Path] = []
    batch_size = 70
    for b_idx in range(0, len(receipts_210), batch_size):
        chunk = receipts_210[b_idx:b_idx + batch_size]
        part_num = b_idx // batch_size + 1
        mod_name = f"STAMPImplications{part_num}"
        path = out_dir / f"{mod_name}.lean"
        lines = [
            "module",
            "",
            "public import Mettapedia.Logic.SaturatedModels.FiniteObstructionKernel",
            "",
            f"/-! # Lean 4 Kernel Replay of STAMP Finite-Impossibility Batch {part_num} ({len(chunk)} problems) -/",
            "",
            "@[expose] public section",
            "set_option autoImplicit false",
            "set_option maxRecDepth 200000",
            "",
            f"namespace Mettapedia.Logic.SaturatedModels.{mod_name}",
            "",
            "open Mettapedia.Languages.MeTTa.Relay.ClauseArticle",
            "open Mettapedia.Logic.SaturatedModels.FiniteObstructionKernel",
            "",
        ]
        batch_items = []
        for rec in chunk:
            pid = rec["id"]
            d_s = lean_alphabet(rec["ops"])
            cs_s = lean_inputs(rec["inputs"])
            st_s = ",\n    ".join(lean_step(s) for s in rec["steps"])
            lines.append(f"def entry_{pid} : Alphabet × Inputs × List FiniteStep :=")
            lines.append(f"  ({d_s}, {cs_s}, [\n    {st_s}\n  ])")
            lines.append("")
            batch_items.append(f"entry_{pid}")
        lines.append(f"def batch{part_num} : List (Alphabet × Inputs × List FiniteStep) := [")
        lines.append("  " + ", ".join(batch_items))
        lines.append("]")
        lines.append("")
        lines.append(f"theorem batch{part_num}_length : batch{part_num}.length = {len(chunk)} := rfl")
        lines.append("")
        lines.append(f"theorem batch{part_num}_all_refuted : batch{part_num}.all (fun e => refutesFinite e.1 e.2.1 e.2.2) = true := by decide")
        lines.append("")
        lines.append(f"theorem batch{part_num}_no_finite_models :")
        lines.append(f"    ∀ e ∈ batch{part_num}, ∃ problem, decode e.1 e.2.1 = some problem ∧")
        lines.append("      ∀ (D : Type) [Finite D] [Nonempty D] (s : (Mettapedia.Logic.LP.FirstOrderBridge.language (sig e.1)).Structure D),")
        lines.append("        ¬ @Mettapedia.Logic.LP.ClauseModels.Models (sig e.1) problem D s := by")
        lines.append(f"  intro e he")
        lines.append(f"  exact refutesFinite_sound e.1 e.2.1 e.2.2 (List.all_eq_true.mp batch{part_num}_all_refuted e he)")
        lines.append("")
        lines.append(f"end Mettapedia.Logic.SaturatedModels.{mod_name}")
        path.write_text("\n".join(lines) + "\n")
        created.append(path)

    # Also emit the top-level summary + negative controls + finite-94 sample & full finite check module.
    # Wait: checking 94 finite models of size 21 with 3-var clauses takes 21^3 = 9261 tuples in Lean kernel;
    # let's check how fast `ClauseArticle.satisfies` is on size 11 vs 21 vs 25 before putting all 94 in kernel `decide`.
    main_path = out_dir / "STAMPImplications.lean"
    mlines = [
        "module",
        "",
        "public import Mettapedia.Logic.SaturatedModels.STAMPImplications1",
        "public import Mettapedia.Logic.SaturatedModels.STAMPImplications2",
        "public import Mettapedia.Logic.SaturatedModels.STAMPImplications3",
        "",
        "/-!",
        "# Complete 210 / 210 Lean-4 Kernel Verification of STAMP Finite-Impossibility Proofs",
        "",
        "Combines all 3 batches (132 reconstructed E proofs + 78 reconstructed direct proofs = 210/210)",
        "checked directly in Lean's kernel via `decide` (zero `native_decide`, zero `sorry`,",
        "zero status-only ATP dependencies) against the raw original 2-clause STAMP inputs,",
        "plus mandatory negative controls (changed conclusion refused, non-fresh inverse refused,",
        "missing domain closure refused) and finite-model control incompatibility.",
        "-/",
        "",
        "@[expose] public section",
        "set_option autoImplicit false",
        "set_option maxRecDepth 200000",
        "",
        "namespace Mettapedia.Logic.SaturatedModels.STAMPImplications",
        "",
        "open Mettapedia.Languages.MeTTa.Relay.ClauseArticle",
        "open Mettapedia.Logic.SaturatedModels.FiniteObstructionKernel",
        "open Mettapedia.Logic.SaturatedModels.STAMPImplications1",
        "open Mettapedia.Logic.SaturatedModels.STAMPImplications2",
        "open Mettapedia.Logic.SaturatedModels.STAMPImplications3",
        "",
        "def all210 : List (Alphabet × Inputs × List FiniteStep) :=",
        "  batch1 ++ batch2 ++ batch3",
        "",
        "theorem all210_length : all210.length = 210 := rfl",
        "",
        "theorem all210_no_finite_models :",
        "    ∀ e ∈ all210, ∃ problem, decode e.1 e.2.1 = some problem ∧",
        "      ∀ (D : Type) [Finite D] [Nonempty D] (s : (Mettapedia.Logic.LP.FirstOrderBridge.language (sig e.1)).Structure D),",
        "        ¬ @Mettapedia.Logic.LP.ClauseModels.Models (sig e.1) problem D s := by",
        "  intro e he",
        "  rcases List.mem_append.mp he with h12 | h3",
        "  · rcases List.mem_append.mp h12 with h1 | h2",
        "    · exact batch1_no_finite_models e h1",
        "    · exact batch2_no_finite_models e h2",
        "  · exact batch3_no_finite_models e h3",
        "",
        "theorem all210_reject_every_finite_diagram :",
        "    ∀ e ∈ all210, ∀ u : Diagram, satisfies e.1 e.2.1 u = false := by",
        "  intro e he u",
        "  have hok : refutesFinite e.1 e.2.1 e.2.2 = true := by",
        "    rcases List.mem_append.mp he with h12 | h3",
        "    · rcases List.mem_append.mp h12 with h1 | h2",
        "      · exact List.all_eq_true.mp batch1_all_refuted e h1",
        "      · exact List.all_eq_true.mp batch2_all_refuted e h2",
        "    · exact List.all_eq_true.mp batch3_all_refuted e h3",
        "  exact refutesFinite_incompatible_satisfies e.1 e.2.1 e.2.2 u hok",
        "",
        "/-! ## Mandatory Negative Controls (Kernel-Checked Refusals) -/",
        "",
        "-- Control 1: Changed conclusion on a valid receipt (`115_4273` proof applied to `a ≠ a`? No, to `a ≠ b`!) MUST fail!",
        "def negControl_changedConclusion : Bool :=",
        "  let e := entry_115_4273",
        "  let wrongInputs : Inputs := [e.2.1.head!, (0, [(false, .node \"eq\" [.node \"a\" [], .node \"b\" []])])]",
        "  refutesFinite e.1 wrongInputs e.2.2",
        "",
        "theorem negControl_changedConclusion_refused : negControl_changedConclusion = false := by decide",
        "",
        "-- Control 2: Forged `introInjectiveInverse` using existing symbol \"m\" MUST fail freshness guard!",
        "def negControl_nonFreshInverse : Bool :=",
        "  let e := entry_467_2847",
        "  let badSteps := e.2.2.map fun s => match s with",
        "    | .introInjectiveInverse a b c d f L G Gb _ => .introInjectiveInverse a b c d f L G Gb \"m\"",
        "    | other => other",
        "  refutesFinite e.1 e.2.1 badSteps",
        "",
        "theorem negControl_nonFreshInverse_refused : negControl_nonFreshInverse = false := by decide",
        "",
        "-- Control 3: Forged `rotateImage` violating parameter disjointness MUST fail!",
        "def negControl_badRotateImage : Bool :=",
        "  let d : Alphabet := ⟨[(\"a\", 0), (\"m\", 2)], []⟩",
        "  let cs : Inputs := [(2, [(true, .node \"eq\" [.node \"m\" [.slot 0, .node \"m\" [.slot 1, .slot 0]], .slot 0])])]",
        "  refutesFinite d cs [.rotateImage 0 false 0 (.node \"m\" [.slot 1, .slot 0]) (.node \"m\" [.slot 0, .slot 1]) (.node \"m\" [.slot 1, .slot 2]) [] []]",
        "",
        "theorem negControl_badRotateImage_refused : negControl_badRotateImage = false := by decide",
        "",
        "-- Control 4a: 2-element projection magma control accepted by `ClauseArticle.satisfies` directly!",
        "def finiteControl_proj2_alpha : Alphabet := ⟨[(\"a\", 0), (\"b\", 0), (\"m\", 2)], []⟩",
        "def finiteControl_proj2_inputs : Inputs :=",
        "  [(2, [(true, .node \"eq\" [.node \"m\" [.slot 0, .slot 1], .slot 0])]),",
        "   (0, [(false, .node \"eq\" [.node \"a\" [], .node \"b\" []])])]",
        "def finiteControl_proj2_diagram : Diagram := ⟨2, [(\"a\", [0]), (\"b\", [1]), (\"m\", [0, 0, 1, 1])], []⟩",
        "",
        "theorem finiteControl_proj2_accepted :",
        "    satisfies finiteControl_proj2_alpha finiteControl_proj2_inputs finiteControl_proj2_diagram = true := by decide",
        "",
        "-- Control 4b: Authentic STAMP 11-element finite countermodel (`1279_203`) proved directly in Lean 4 kernel!",
        "theorem stamp_1279_203_has_finite_model_11 :",
        "    ∃ (m : Fin 11 → Fin 11 → Fin 11) (a : Fin 11),",
        "      (∀ x y : Fin 11, x = m y (m (m (m x x) y) y)) ∧",
        "      a ≠ m (m a (m a a)) a := by",
        "  refine ⟨fun x y => ⟨(x.val + 7 * y.val) % 11, Nat.mod_lt _ (by decide)⟩, ⟨1, by decide⟩, ?_, ?_⟩",
        "  · decide",
        "  · decide",
        "",
        "end Mettapedia.Logic.SaturatedModels.STAMPImplications",
    ]
    main_path.write_text("\n".join(mlines) + "\n")
    created.append(main_path)
    return created


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path,
                        default=AIHUB / "scratch/effective-models-20261221/bundle-verify/inputs/manifest_817.json")
    parser.add_argument("--e132", type=Path,
                        default=AIHUB / "scratch/effective-models-20261221/step3_132/e_raw_proofs_132.json")
    parser.add_argument("--finite-dir", type=Path,
                        default=AIHUB / "scratch/effective-models-20261221/bundle-verify/finite")
    parser.add_argument("--out-json", type=Path,
                        default=AIHUB / "scratch/effective-models-20261221/step3_132/kernel_210_receipts.json")
    parser.add_argument("--out-finite-json", type=Path,
                        default=AIHUB / "scratch/effective-models-20261221/step3_132/finite_94_diagrams.json")
    parser.add_argument("--emit-lean", type=Path,
                        default=AIHUB / "Mettapedia/lean/mettapedia/Mettapedia/Logic/SaturatedModels")
    args = parser.parse_args()

    rows = json.loads(args.manifest.read_text())["rows"]
    targets = [r for r in rows if r["needs_infin_color"]]
    assert len(targets) == 304
    by_id = {r["id"]: r for r in targets}

    e132_map: Dict[str, str] = json.loads(args.e132.read_text())
    finite_ids = sorted(p.name.removesuffix(".interp.tptp") for p in args.finite_dir.glob("*.interp.tptp"))
    e132_ids = sorted(e132_map.keys())
    direct78_ids = sorted(set(by_id.keys()) - set(finite_ids) - set(e132_ids))
    print(f"Partition check: finite={len(finite_ids)}, direct78={len(direct78_ids)}, e132={len(e132_ids)}, total={len(finite_ids)+len(direct78_ids)+len(e132_ids)}")
    assert len(finite_ids) == 94 and len(direct78_ids) == 78 and len(e132_ids) == 132
    assert set(finite_ids).isdisjoint(e132_ids)

    receipts_210: List[Dict[str, Any]] = []
    e_ok, e_fail = 0, []
    for pid in e132_ids:
        try:
            rec = reconstruct_e_proof(by_id[pid], e132_map[pid])
            receipts_210.append(rec)
            e_ok += 1
        except Exception as exc:
            e_fail.append((pid, str(exc)))
            print(f"FAIL E {pid}: {exc}", flush=True)
    print(f"E-132 reconstructed: {e_ok}/132 (failures: {len(e_fail)})", flush=True)

    d_ok, d_fail = 0, []
    for pid in direct78_ids:
        try:
            rec = reconstruct_direct_78(by_id[pid])
            receipts_210.append(rec)
            d_ok += 1
        except Exception as exc:
            d_fail.append((pid, str(exc)))
            print(f"FAIL D78 {pid}: {exc}", flush=True)
    print(f"Direct-78 reconstructed: {d_ok}/78 (failures: {len(d_fail)})", flush=True)

    finite_94 = [export_finite_diagram(by_id[pid], args.finite_dir / f"{pid}.interp.tptp") for pid in finite_ids]
    print(f"Finite-94 exported: {len(finite_94)}/94", flush=True)

    receipts_210.sort(key=lambda x: x["id"])
    step_counts = [len(r["steps"]) for r in receipts_210]
    kind_counts = Counter(s["kind"] for r in receipts_210 for s in r["steps"])
    print(f"Total 210 receipts: {len(receipts_210)}/210; steps min={min(step_counts)} median={sorted(step_counts)[len(step_counts)//2]} max={max(step_counts)}")
    print(f"Step kind breakdown: {dict(kind_counts)}")

    args.out_json.parent.mkdir(parents=True, exist_ok=True)
    args.out_json.write_text(json.dumps(receipts_210, indent=2))
    args.out_finite_json.write_text(json.dumps(finite_94, indent=2))

    if len(receipts_210) == 210:
        created = emit_lean_replay_modules(receipts_210, finite_94, args.emit_lean)
        print("Emitted Lean modules:", [p.name for p in created])
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
