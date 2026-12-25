#!/usr/bin/env python3
"""
General History-Free Ordered Completion & Ground Joinability (GJ) Certificate
Producer and Independent Producer-Disabled Replay Engine (KBO + LPO).

Producer: searches for KBO/LPO order-closure & GJ proofs for every
non-trivial extended critical pair and every original open axiom, emits a
self-contained `.occ.metta` certificate tied to the exact original CNF input.

Independent replay: invokes CeTTa with only `trs_model.metta` and
`ordered_completion_cert.metta` loaded (no producer code, no ATP search,
no cached results) and records strict Scoreboard rows.
"""

from __future__ import annotations

import itertools
import json
import pathlib
import sys
import tempfile
import time
from collections import deque
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Set, Tuple

HERE = pathlib.Path(__file__).resolve().parent
AIHUB = HERE.parents[2]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from outcomes import Claim, Outcome, ScoreRow, Scoreboard, sha256_str
from vampire_extract import (
    App,
    Clause,
    Const,
    EqLit,
    TPTPParser,
    Term,
    Var,
    collect_signature,
    match_term,
    nonvar_positions,
    occurs_in,
    rename_term,
    replace_at,
    run_cetta_metta,
    safe_sym,
    subst_term,
    term_size,
    term_to_metta,
    term_vars,
    unify_terms,
)


# ============================================================================
# 1. KBO & LPO Order Specs (Python mirror of TermOrders.lean / ordered_completion_cert.metta)
#    Precedence convention: prec is largest-first (index 0 = strictly highest prec).
# ============================================================================

@dataclass(frozen=True)
class KBOSpecPy:
    w0: int
    weights: Dict[str, int]
    prec: Tuple[str, ...]

    def to_metta(self) -> str:
        sw = " ".join(f"({safe_sym(k)} {v})" for k, v in sorted(self.weights.items()))
        pr = " ".join(safe_sym(s) for s in self.prec)
        return f"(KBOSpec {self.w0} ({sw}) ({pr}))"


@dataclass(frozen=True)
class LPOSpecPy:
    prec: Tuple[str, ...]

    def to_metta(self) -> str:
        pr = " ".join(safe_sym(s) for s in self.prec)
        return f"(LPOSpec ({pr}))"


OrderSpecPy = KBOSpecPy | LPOSpecPy


def prec_gt(prec: Tuple[str, ...], f: str, g: str) -> bool:
    return prec.index(f) < prec.index(g)


def var_counts(t: Term) -> Dict[str, int]:
    if isinstance(t, Var):
        return {t.name: 1}
    if isinstance(t, Const):
        return {}
    assert isinstance(t, App)
    out: Dict[str, int] = {}
    for a in t.args:
        for k, v in var_counts(a).items():
            out[k] = out.get(k, 0) + v
    return out


def kbo_weight(spec: KBOSpecPy, t: Term) -> int:
    if isinstance(t, Var):
        return spec.w0
    if isinstance(t, Const):
        return spec.weights[t.name]
    assert isinstance(t, App)
    return spec.weights[t.func] + sum(kbo_weight(spec, a) for a in t.args)


def kbo_gt(spec: KBOSpecPy, s: Term, t: Term) -> bool:
    if isinstance(s, Var):
        return False
    vs, vt = var_counts(s), var_counts(t)
    for k, cv in vt.items():
        if vs.get(k, 0) < cv:
            return False
    ws, wt = kbo_weight(spec, s), kbo_weight(spec, t)
    if ws > wt:
        return True
    if ws < wt:
        return False
    if isinstance(t, Var):
        return (
            isinstance(s, App)
            and len(s.args) == 1
            and spec.weights[s.func] == 0
            and occurs_in(t.name, s)
        )
    sh, sargs = (s.name, ()) if isinstance(s, Const) else (s.func, s.args)
    th, targs = (t.name, ()) if isinstance(t, Const) else (t.func, t.args)
    if prec_gt(spec.prec, sh, th):
        return True
    if sh == th and len(sargs) == len(targs):
        for a, b in zip(sargs, targs):
            if a == b:
                continue
            return kbo_gt(spec, a, b)
    return False


def lpo_gt_py(spec: LPOSpecPy, s: Term, t: Term) -> bool:
    if isinstance(s, Var):
        return False
    if isinstance(t, Var):
        return occurs_in(t.name, s)
    sh, sargs = (s.name, ()) if isinstance(s, Const) else (s.func, s.args)
    th, targs = (t.name, ()) if isinstance(t, Const) else (t.func, t.args)
    if any(a == t or lpo_gt_py(spec, a, t) for a in sargs):
        return True
    if prec_gt(spec.prec, sh, th):
        return all(lpo_gt_py(spec, s, b) for b in targs)
    if sh == th and len(sargs) == len(targs):
        lex = False
        for a, b in zip(sargs, targs):
            if a == b:
                continue
            lex = lpo_gt_py(spec, a, b)
            break
        return lex and all(lpo_gt_py(spec, s, b) for b in targs)
    return False


def direct_gt(ord_spec: OrderSpecPy, s: Term, t: Term) -> bool:
    if isinstance(ord_spec, KBOSpecPy):
        return kbo_gt(ord_spec, s, t)
    return lpo_gt_py(ord_spec, s, t)


def oriented_rules(ord_spec: OrderSpecPy, eqs: Sequence[Tuple[Term, Term]]) -> List[Tuple[Term, Term]]:
    out: List[Tuple[Term, Term]] = []
    for l, r in eqs:
        if direct_gt(ord_spec, l, r):
            out.append((l, r))
        elif direct_gt(ord_spec, r, l):
            out.append((r, l))
    return out


def active_dir_eqs(ord_spec: OrderSpecPy, eqs: Sequence[Tuple[Term, Term]]) -> List[Tuple[int, str, Term, Term]]:
    out: List[Tuple[int, str, Term, Term]] = []
    for idx, (l, r) in enumerate(eqs):
        if direct_gt(ord_spec, l, r):
            out.append((idx, "Fwd", l, r))
        elif direct_gt(ord_spec, r, l):
            out.append((idx, "Bwd", r, l))
        else:
            out.append((idx, "Fwd", l, r))
            out.append((idx, "Bwd", r, l))
    return out


def step_orules(orules: Sequence[Tuple[Term, Term]], t: Term) -> Optional[Term]:
    for l, r in orules:
        env = match_term(l, t, {})
        if env is not None:
            return subst_term(r, env)
    if isinstance(t, App):
        for i, a in enumerate(t.args):
            na = step_orules(orules, a)
            if na is not None:
                args = list(t.args)
                args[i] = na
                return App(t.func, tuple(args))
    return None


def norm_orules(orules: Sequence[Tuple[Term, Term]], t: Term, fuel: int = 80) -> Optional[Term]:
    cur = t
    for _ in range(fuel):
        nxt = step_orules(orules, cur)
        if nxt is None:
            return cur
        cur = nxt
    return None if step_orules(orules, cur) is not None else cur


# ============================================================================
# 2. Untrusted EqClosure, KBOClosure / LPOClosure, and GJ Proof Synthesizer
# ============================================================================

def sym_term_to_metta(t: Term) -> str:
    """Term-to-MeTTa preserving structured renamed variables (L X) / (R X)."""
    if isinstance(t, Var):
        if t.name.startswith("L_") or t.name.startswith("R_"):
            tag, rest = t.name.split("_", 1)
            return f"(Var ({tag} {safe_sym(rest)}))"
        return f"(Var {safe_sym(t.name)})"
    if isinstance(t, Const):
        return f"(Const {safe_sym(t.name)})"
    assert isinstance(t, App)
    return f"(App {safe_sym(t.func)} ({' '.join(sym_term_to_metta(a) for a in t.args)}))"


def env_to_metta(env: Dict[str, Term]) -> str:
    parts = []
    for k, v in sorted(env.items()):
        if k.startswith("L_") or k.startswith("R_"):
            tag, rest = k.split("_", 1)
            ks = f"({tag} {safe_sym(rest)})"
        else:
            ks = safe_sym(k)
        parts.append(f"({ks} {sym_term_to_metta(v)})")
    return "(" + " ".join(parts) + ")"


def find_eqc_proof(eqC: Sequence[Tuple[Term, Term]], s: Term, t: Term, depth: int = 4) -> Optional[str]:
    if s == t:
        return "(EqRefl)"
    if (s, t) in eqC or (t, s) in eqC:
        return "(EqBase)"
    if depth <= 0:
        return None
    # BFS over symmetric eqC graph
    adj: Dict[Term, List[Term]] = {}
    for a, b in eqC:
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)
    if s in adj:
        q = deque([(s, [])])
        seen = {s}
        while q:
            cur, chain = q.popleft()
            if len(chain) >= 4:
                continue
            for nxt in adj.get(cur, ()):
                if nxt == t:
                    # Build right-associated EqTrans chain
                    nodes = [s] + chain + [t]
                    pf = "(EqBase)"
                    for k in range(len(nodes) - 2, 0, -1):
                        pf = f"(EqTrans {sym_term_to_metta(nodes[k])} (EqBase) {pf})"
                    return pf
                if nxt not in seen:
                    seen.add(nxt)
                    q.append((nxt, chain + [nxt]))
    if isinstance(s, App) and isinstance(t, App) and s.func == t.func and len(s.args) == len(t.args):
        sub_pfs = []
        for a, b in zip(s.args, t.args):
            sp = find_eqc_proof(eqC, a, b, depth - 1)
            if sp is None:
                return None
            sub_pfs.append(sp)
        return f"(EqApp ({' '.join(sub_pfs)}))"
    return None


def find_ord_proof(
    ord_spec: OrderSpecPy,
    eqC: Sequence[Tuple[Term, Term]],
    gtC: Sequence[Tuple[Term, Term]],
    s: Term,
    t: Term,
    depth: int = 4,
) -> Optional[str]:
    if (s, t) in gtC:
        return "(OrdBase)"
    if direct_gt(ord_spec, s, t):
        return "(OrdDirect)"
    if depth <= 0:
        return None

    # Try EqL / EqR from eqC partners
    for a, b in eqC:
        for x, y in ((a, b), (b, a)):
            if x == s and y != s:
                p = find_ord_proof(ord_spec, eqC, gtC, y, t, depth - 1)
                if p is not None:
                    return f"(OrdEqL {sym_term_to_metta(y)} (EqBase) {p})"
            if x == t and y != t:
                p = find_ord_proof(ord_spec, eqC, gtC, s, y, depth - 1)
                if p is not None:
                    return f"(OrdEqR {sym_term_to_metta(y)} (EqBase) {p})"

    # Try transitivity through direct gtC graph (BFS shortest path)
    gt_adj: Dict[Term, List[Term]] = {}
    for a, b in gtC:
        gt_adj.setdefault(a, []).append(b)
    if s in gt_adj:
        q = deque([(s, [])])
        seen = {s}
        while q:
            cur, chain = q.popleft()
            if len(chain) >= 4:
                continue
            for nxt in gt_adj.get(cur, ()):
                if nxt == t:
                    nodes = [s] + chain + [t]
                    pf = "(OrdBase)"
                    for k in range(len(nodes) - 2, 0, -1):
                        pf = f"(OrdTrans {sym_term_to_metta(nodes[k])} (OrdBase) {pf})"
                    return pf
                if nxt not in seen:
                    seen.add(nxt)
                    q.append((nxt, chain + [nxt]))

    # Subterm property
    if isinstance(s, App):
        for i, a in enumerate(s.args):
            eqp = find_eqc_proof(eqC, a, t, 2)
            if eqp is not None:
                return f"(OrdSubEq {i} {eqp})"
        for i, a in enumerate(s.args):
            subp = find_ord_proof(ord_spec, eqC, gtC, a, t, depth - 1)
            if subp is not None:
                return f"(OrdSubGt {i} {subp})"

    # Context monotonicity (including multi-position monotone descent via OrdTrans, e.g. m(u,u) > m(v,v))
    if isinstance(s, App) and isinstance(t, App) and s.func == t.func and len(s.args) == len(t.args):
        diff_idxs = []
        eq_pfs: Dict[int, str] = {}
        gt_pfs: Dict[int, str] = {}
        all_ok = True
        for i, (a, b) in enumerate(zip(s.args, t.args)):
            ep = find_eqc_proof(eqC, a, b, 2)
            if ep is not None:
                eq_pfs[i] = ep
            else:
                gp = find_ord_proof(ord_spec, eqC, gtC, a, b, depth - 1)
                if gp is not None:
                    gt_pfs[i] = gp
                    diff_idxs.append(i)
                else:
                    all_ok = False
                    break
        if all_ok and diff_idxs:
            if len(diff_idxs) == 1:
                pos = diff_idxs[0]
                other_eps = [eq_pfs[j] for j in range(len(s.args)) if j != pos]
                return f"(OrdCtx {pos} {gt_pfs[pos]} ({' '.join(other_eps)}))"
            # Multi-position descent: step one position at a time using OrdTrans.
            cur_args = list(s.args)
            step_pfs = []
            mids = []
            for k_idx, pos in enumerate(diff_idxs):
                nxt_args = list(cur_args)
                nxt_args[pos] = t.args[pos]
                # For intermediate steps, other positions are syntactically equal (EqRefl) except last step uses eq_pfs
                other_eps = [
                    (eq_pfs[j] if (k_idx == len(diff_idxs) - 1 and j in eq_pfs) else "(EqRefl)")
                    for j in range(len(s.args)) if j != pos
                ]
                step_pfs.append(f"(OrdCtx {pos} {gt_pfs[pos]} ({' '.join(other_eps)}))")
                if k_idx < len(diff_idxs) - 1:
                    mids.append(App(s.func, tuple(nxt_args)))
                cur_args = nxt_args
            pf = step_pfs[-1]
            for k in range(len(step_pfs) - 2, -1, -1):
                pf = f"(OrdTrans {sym_term_to_metta(mids[k])} {step_pfs[k]} {pf})"
            return pf

    # Order-specific closures: KBOHead / KBOLex or LPOPrec / LPOLex
    if isinstance(ord_spec, KBOSpecPy):
        if kbo_weight(ord_spec, s) == kbo_weight(ord_spec, t) and var_counts(s) == var_counts(t):
            if not isinstance(s, Var) and not isinstance(t, Var):
                sh = s.name if isinstance(s, Const) else s.func
                th = t.name if isinstance(t, Const) else t.func
                if prec_gt(ord_spec.prec, sh, th):
                    return "(OrdKBOHead)"
                if isinstance(s, App) and isinstance(t, App) and sh == th and len(s.args) == len(t.args):
                    pref_eqs: List[str] = []
                    for pos, (a, b) in enumerate(zip(s.args, t.args)):
                        ep = find_eqc_proof(eqC, a, b, 2)
                        if ep is not None:
                            pref_eqs.append(ep)
                            continue
                        gp = find_ord_proof(ord_spec, eqC, gtC, a, b, depth - 1)
                        if gp is not None:
                            return f"(OrdKBOLex {pos} ({' '.join(pref_eqs)}) {gp})"
                        break
    else:
        # LPOClosure: OrdLPOPrec / OrdLPOLex
        if not isinstance(s, Var) and not isinstance(t, Var):
            sh = s.name if isinstance(s, Const) else s.func
            th, targs = (t.name, ()) if isinstance(t, Const) else (t.func, t.args)
            if prec_gt(ord_spec.prec, sh, th):
                all_pfs = []
                for b in targs:
                    bp = find_ord_proof(ord_spec, eqC, gtC, s, b, depth - 1)
                    if bp is None:
                        all_pfs = []
                        break
                    all_pfs.append(bp)
                if len(all_pfs) == len(targs):
                    return f"(OrdLPOPrec ({' '.join(all_pfs)}))"
            if isinstance(s, App) and isinstance(t, App) and sh == th and len(s.args) == len(t.args):
                pref_eqs = []
                for pos, (a, b) in enumerate(zip(s.args, t.args)):
                    ep = find_eqc_proof(eqC, a, b, 2)
                    if ep is not None:
                        pref_eqs.append(ep)
                        continue
                    gp = find_ord_proof(ord_spec, eqC, gtC, a, b, depth - 1)
                    if gp is not None:
                        all_pfs = []
                        for b2 in targs:
                            bp = find_ord_proof(ord_spec, eqC, gtC, s, b2, depth - 1)
                            if bp is None:
                                all_pfs = []
                                break
                            all_pfs.append(bp)
                        if len(all_pfs) == len(targs):
                            return f"(OrdLPOLex {pos} ({' '.join(pref_eqs)}) {gp} ({' '.join(all_pfs)}))"
                    break
    return None


def find_infeasible_proof(
    ord_spec: OrderSpecPy,
    eqC: Sequence[Tuple[Term, Term]],
    gtC: Sequence[Tuple[Term, Term]],
) -> Optional[str]:
    for u, v in gtC:
        # Cycle u > v >= u
        eqp = find_eqc_proof(eqC, v, u, 2)
        if eqp is not None:
            return f"(GJInfeasible {sym_term_to_metta(u)} (OrdEqR {sym_term_to_metta(v)} {eqp} (OrdBase)))"
        back = find_ord_proof(ord_spec, eqC, gtC, v, u, 2)
        if back is not None:
            return f"(GJInfeasible {sym_term_to_metta(u)} (OrdTrans {sym_term_to_metta(v)} (OrdBase) {back}))"
    return None


def find_one_ordered_step(
    ord_spec: OrderSpecPy,
    eqs: Sequence[Tuple[Term, Term]],
    eqC: Sequence[Tuple[Term, Term]],
    gtC: Sequence[Tuple[Term, Term]],
    t: Term,
    unoriented_only: bool = True,
    min_const: Optional[str] = None,
) -> Optional[Tuple[int, str, Tuple[int, ...], Dict[str, Term], str, Term]]:
    """Find the first enabled ordered rewrite step inside t whose decrease is provable under (eqC, gtC)."""
    for path, sub in nonvar_positions(t):
        for idx, (l, r) in enumerate(eqs):
            is_orient = direct_gt(ord_spec, l, r) or direct_gt(ord_spec, r, l)
            if unoriented_only and is_orient:
                continue
            for direction, pat, repl in (("Fwd", l, r), ("Bwd", r, l)):
                env = match_term(pat, sub, {})
                if env is None:
                    continue
                extra = term_vars(repl) - set(env.keys())
                if extra:
                    cands: List[Term] = []
                    if min_const is not None:
                        cands.append(Const(min_const))
                    cands.extend(list({v for pair in gtC for v in pair} | {Var(x) for x in term_vars(t)}))
                    for val in cands[:8]:
                        env2 = dict(env)
                        for ex in extra:
                            env2[ex] = val
                        sr = subst_term(repl, env2)
                        if sr == sub:
                            continue
                        ordp = find_ord_proof(ord_spec, eqC, gtC, sub, sr, 3)
                        if ordp is not None:
                            return (idx, direction, path, env2, ordp, replace_at(t, path, sr))
                else:
                    sr = subst_term(repl, env)
                    if sr == sub:
                        continue
                    ordp = find_ord_proof(ord_spec, eqC, gtC, sub, sr, 3)
                    if ordp is not None:
                        return (idx, direction, path, env, ordp, replace_at(t, path, sr))
    return None


def term_size(t: Term) -> int:
    if isinstance(t, (Var, Const)):
        return 1
    return 1 + sum(term_size(a) for a in t.args)


def suggest_split_pairs(
    ord_spec: OrderSpecPy,
    eqs: Sequence[Tuple[Term, Term]],
    eqC: Sequence[Tuple[Term, Term]],
    gtC: Sequence[Tuple[Term, Term]],
    s: Term,
    t: Term,
) -> List[Tuple[Term, Term]]:
    """Collect promising incomparable pairs (u, v) — unoriented-redex slots & smallest terms first."""
    pairs: List[Tuple[Term, Term]] = []
    seen: Set[Tuple[Term, Term]] = set()

    def add_pair(u: Term, v: Term) -> None:
        if u == v or (u, v) in seen or (v, u) in seen:
            return
        if find_eqc_proof(eqC, u, v, 2) is not None:
            return
        if find_ord_proof(ord_spec, eqC, gtC, u, v, 2) is not None:
            return
        if find_ord_proof(ord_spec, eqC, gtC, v, u, 2) is not None:
            return
        seen.add((u, v))
        pairs.append((u, v))

    # 0. Variables appearing at extra-variable-replaceable slots of unoriented equations
    active_vars: List[str] = []
    consts_in: List[str] = []
    def _collect_consts(tm: Term) -> None:
        if isinstance(tm, Const):
            if tm.name not in consts_in:
                consts_in.append(tm.name)
        elif isinstance(tm, App):
            for a in tm.args:
                _collect_consts(a)
    _collect_consts(s)
    _collect_consts(t)
    for side in (s, t):
        for _, sub in nonvar_positions(side):
            for l, r in eqs:
                if direct_gt(ord_spec, l, r) or direct_gt(ord_spec, r, l):
                    continue
                for pat, repl in ((l, r), (r, l)):
                    env = match_term(pat, sub, {})
                    if env is not None and (term_vars(repl) - set(env.keys())):
                        for dv in sorted(set(env.keys()) - term_vars(repl)):
                            val = env[dv]
                            if isinstance(val, Var) and val.name not in active_vars:
                                active_vars.append(val.name)
    prio_pairs: List[Tuple[Term, Term]] = []
    for v in active_vars:
        for c in consts_in:
            add_pair(Var(v), Const(c))
    for i in range(len(active_vars)):
        for j in range(i + 1, len(active_vars)):
            add_pair(Var(active_vars[i]), Var(active_vars[j]))
    prio_pairs = list(pairs)
    pairs = []

    # 1. Blocking arg pairs from matching unoriented equations against subterms of s, t
    for side in (s, t):
        for _, sub in nonvar_positions(side):
            for l, r in eqs:
                if direct_gt(ord_spec, l, r) or direct_gt(ord_spec, r, l):
                    continue
                for pat, repl in ((l, r), (r, l)):
                    env = match_term(pat, sub, {})
                    if env is not None and term_vars(repl) <= set(env.keys()):
                        sr = subst_term(repl, env)
                        if isinstance(sub, App) and isinstance(sr, App) and sub.func == sr.func:
                            for a, b in zip(sub.args, sr.args):
                                if a != b:
                                    add_pair(a, b)
                                    break
    # 2. All pairs of distinct variables appearing in s and t
    vs = sorted(term_vars(s) | term_vars(t))
    for i in range(len(vs)):
        for j in range(i + 1, len(vs)):
            add_pair(Var(vs[i]), Var(vs[j]))
    pairs.sort(key=lambda p: (term_size(p[0]) + term_size(p[1]), str(p[0]), str(p[1])))
    return (prio_pairs + pairs)[:6]


def synthesize_gj_proof(
    ord_spec: OrderSpecPy,
    eqs: Sequence[Tuple[Term, Term]],
    orules: Sequence[Tuple[Term, Term]],
    eqC: List[Tuple[Term, Term]],
    gtC: List[Tuple[Term, Term]],
    s: Term,
    t: Term,
    fuel: int = 80,
    split_budget: int = 5,
    step_budget: int = 24,
    node_budget: Optional[List[int]] = None,
    min_const: Optional[str] = None,
) -> Optional[str]:
    if node_budget is None:
        node_budget = [4000]
    if node_budget[0] <= 0:
        return None
    node_budget[0] -= 1

    if s == t:
        return "(GJRefl)"

    # 1. Direct oriented normalization first.
    ns = norm_orules(orules, s, fuel)
    nt = norm_orules(orules, t, fuel)
    if ns is not None and nt is not None:
        if ns == nt:
            return f"(GJDirectJoin {fuel})"
        if ns != s or nt != t:
            inner = synthesize_gj_proof(
                ord_spec, eqs, orules, eqC, gtC, ns, nt, fuel, split_budget, step_budget, node_budget, min_const
            )
            if inner is not None:
                return f"(GJNormThen {fuel} {inner})"
            return None

    # 2. Congruence closure eqC
    eqp = find_eqc_proof(eqC, s, t, 3)
    if eqp is not None:
        return f"(GJEqC {eqp})"

    # 3. Constraint infeasibility
    infp = find_infeasible_proof(ord_spec, eqC, gtC)
    if infp is not None:
        return infp

    # 4. Direct 1-step root join (including extra-variable equations like m(X0,X0)=m(X1,X1))
    if step_budget > 0:
        for idx, (l, r) in enumerate(eqs):
            for direction, pat, repl in (("Fwd", l, r), ("Bwd", r, l)):
                env = match_term(pat, s, {})
                if env is not None:
                    env2 = match_term(repl, t, env)
                    if env2 is not None and term_vars(repl) <= set(env2.keys()):
                        ordp = find_ord_proof(ord_spec, eqC, gtC, s, t, 3)
                        if ordp is not None:
                            return f"(GJStepL {idx} {direction} () {env_to_metta(env2)} {ordp} (GJRefl))"
                env = match_term(pat, t, {})
                if env is not None:
                    env2 = match_term(repl, s, env)
                    if env2 is not None and term_vars(repl) <= set(env2.keys()):
                        ordp = find_ord_proof(ord_spec, eqC, gtC, t, s, 3)
                        if ordp is not None:
                            return f"(GJStepR {idx} {direction} () {env_to_metta(env2)} {ordp} (GJRefl))"

        # Greedy deterministic ordered step on s, then t (terminating under well-founded >).
        step_l = find_one_ordered_step(ord_spec, eqs, eqC, gtC, s, unoriented_only=True, min_const=min_const)
        if step_l is not None:
            idx, direction, path, env, ordp, s2 = step_l
            sub = synthesize_gj_proof(
                ord_spec, eqs, orules, eqC, gtC, s2, t, fuel, split_budget, step_budget - 1, node_budget, min_const
            )
            if sub is not None:
                path_s = "(" + " ".join(str(i) for i in path) + ")"
                return f"(GJStepL {idx} {direction} {path_s} {env_to_metta(env)} {ordp} {sub})"

        step_r = find_one_ordered_step(ord_spec, eqs, eqC, gtC, t, unoriented_only=True, min_const=min_const)
        if step_r is not None:
            idx, direction, path, env, ordp, t2 = step_r
            sub = synthesize_gj_proof(
                ord_spec, eqs, orules, eqC, gtC, s, t2, fuel, split_budget, step_budget - 1, node_budget, min_const
            )
            if sub is not None:
                path_s = "(" + " ".join(str(i) for i in path) + ")"
                return f"(GJStepR {idx} {direction} {path_s} {env_to_metta(env)} {ordp} {sub})"

    # 5. Congruence decomposition if same head (bounded sub-budget so a false
    #    congruence split can never starve Step 6 GJSplit)
    if isinstance(s, App) and isinstance(t, App) and s.func == t.func and len(s.args) == len(t.args):
        if any(a == b for a, b in zip(s.args, t.args)):
            sub_pfs = []
            cong_budget = [min(200, max(40, node_budget[0] // 4))]
            for a, b in zip(s.args, t.args):
                sp = synthesize_gj_proof(
                    ord_spec, eqs, orules, eqC, gtC, a, b, fuel,
                    min(1, max(0, split_budget - 1)), step_budget, cong_budget, min_const
                )
                if sp is None:
                    sub_pfs = []
                    break
                sub_pfs.append(sp)
            if len(sub_pfs) == len(s.args):
                return f"(GJCong ({' '.join(sub_pfs)}))"

    # 6. Covering 3-way trichotomy split on one blocking incomparable pair (u, v).
    if split_budget > 0:
        for u, v in suggest_split_pairs(ord_spec, eqs, eqC, gtC, s, t)[:3]:
            p_gt = synthesize_gj_proof(
                ord_spec, eqs, orules, eqC, [(u, v)] + gtC, s, t, fuel, split_budget - 1, step_budget, node_budget, min_const
            )
            if p_gt is None:
                continue
            # Prefer GJVarElim first when u or v is an acyclic variable (avoids burning budget on uneliminated eqC)
            p_eq = None
            if isinstance(u, Var) and not occurs_in(u.name, v):
                sub = {u.name: v}
                p_el = synthesize_gj_proof(
                    ord_spec, eqs, orules,
                    [(subst_term(a, sub), subst_term(b, sub)) for a, b in [(u, v)] + eqC],
                    [(subst_term(a, sub), subst_term(b, sub)) for a, b in gtC],
                    subst_term(s, sub), subst_term(t, sub),
                    fuel, split_budget - 1, step_budget, node_budget, min_const,
                )
                if p_el is not None:
                    uname = f"({u.name.split('_',1)[0]} {safe_sym(u.name.split('_',1)[1])})" if (u.name.startswith("L_") or u.name.startswith("R_")) else safe_sym(u.name)
                    p_eq = f"(GJVarElim {uname} {sym_term_to_metta(v)} (EqBase) {p_el})"
            elif isinstance(v, Var) and not occurs_in(v.name, u):
                sub = {v.name: u}
                p_el = synthesize_gj_proof(
                    ord_spec, eqs, orules,
                    [(subst_term(a, sub), subst_term(b, sub)) for a, b in [(u, v)] + eqC],
                    [(subst_term(a, sub), subst_term(b, sub)) for a, b in gtC],
                    subst_term(s, sub), subst_term(t, sub),
                    fuel, split_budget - 1, step_budget, node_budget, min_const,
                )
                if p_el is not None:
                    vname = f"({v.name.split('_',1)[0]} {safe_sym(v.name.split('_',1)[1])})" if (v.name.startswith("L_") or v.name.startswith("R_")) else safe_sym(v.name)
                    p_eq = f"(GJVarElim {vname} {sym_term_to_metta(u)} (EqSymm (EqBase)) {p_el})"
            if p_eq is None:
                p_eq = synthesize_gj_proof(
                    ord_spec, eqs, orules, [(u, v)] + eqC, gtC, s, t, fuel, split_budget - 1, step_budget, node_budget, min_const
                )
            if p_eq is None:
                continue
            p_lt = synthesize_gj_proof(
                ord_spec, eqs, orules, eqC, [(v, u)] + gtC, s, t, fuel, split_budget - 1, step_budget, node_budget, min_const
            )
            if p_lt is None:
                continue
            return f"(GJSplit {sym_term_to_metta(u)} {sym_term_to_metta(v)} {p_gt} {p_eq} {p_lt})"
    return None


# ============================================================================
# 3. Full Certificate Generation & Producer-Disabled CeTTa Replay
# ============================================================================

def build_occ_certificate(
    orig_clauses: Sequence[Clause],
    sat_eqs: Sequence[Tuple[Term, Term]],
    ord_spec: OrderSpecPy,
    fuel: int = 80,
) -> Tuple[Optional[str], Dict]:
    """Generate a self-contained OrderedCompletionCert s-expression (Producer)."""
    t0 = time.perf_counter()
    orig_consts, orig_funcs, orig_rels = collect_signature(orig_clauses)
    if orig_rels or not all(len(cl) == 1 and isinstance(cl[0], EqLit) for cl in orig_clauses):
        return None, {"error": "NonUnitOrRelationalInput"}
    orig_pos = [(cl[0].lhs, cl[0].rhs) for cl in orig_clauses if cl[0].pos]
    orig_neg = [(cl[0].lhs, cl[0].rhs) for cl in orig_clauses if not cl[0].pos]

    # Extended signature = union of original signature + saturated equations
    ext_clauses = list(orig_clauses) + [(EqLit(True, l, r),) for l, r in sat_eqs]
    ext_consts, ext_funcs, _ = collect_signature(ext_clauses)
    prec_rank = {s: i for i, s in enumerate(ord_spec.prec)}
    min_const = max(ext_consts, key=lambda c: prec_rank.get(c, -1)) if ext_consts else None

    orules = oriented_rules(ord_spec, sat_eqs)
    deqs = active_dir_eqs(ord_spec, sat_eqs)

    # Enumerate all extended critical pairs across active orientations
    cp_entries: List[str] = []
    n_cps_total = 0
    n_cps_nontriv = 0
    per_cp_budget = 600 if len(sat_eqs) > 30 else 4000
    for i1, d1, l1, r1 in deqs:
        rl1, rr1 = rename_term("L", l1), rename_term("L", r1)
        for path, sub in nonvar_positions(rl1):
            for i2, d2, l2, r2 in deqs:
                rl2, rr2 = rename_term("R", l2), rename_term("R", r2)
                mgu = unify_terms([(sub, rl2)])
                if mgu is None:
                    continue
                n_cps_total += 1
                lhs = subst_term(rr1, mgu)
                rhs = subst_term(replace_at(rl1, path, rr2), mgu)
                if lhs == rhs:
                    continue
                n_cps_nontriv += 1
                gtC = [
                    (subst_term(rl1, mgu), lhs),
                    (subst_term(rl2, mgu), subst_term(rr2, mgu)),
                ]
                pf = synthesize_gj_proof(
                    ord_spec, sat_eqs, orules, [], gtC, lhs, rhs,
                    fuel=fuel, node_budget=[per_cp_budget], min_const=min_const
                )
                if pf is None:
                    return None, {
                        "error": f"CPProofNotFound({i1},{d1},{path},{i2},{d2})",
                        "lhs": str(lhs), "rhs": str(rhs),
                    }
                path_s = "(" + " ".join(str(i) for i in path) + ")"
                cp_entries.append(f"(({i1} {d1} {path_s} {i2} {d2}) {pf})")

    # Synthesize GJ proofs for all original open positive axioms
    ax_entries: List[str] = []
    for aidx, (al, ar) in enumerate(orig_pos):
        pf = synthesize_gj_proof(
            ord_spec, sat_eqs, orules, [], [], al, ar,
            fuel=fuel, node_budget=[4000], min_const=min_const
        )
        if pf is None:
            return None, {"error": f"AxiomGJNotFound({aidx})", "lhs": str(al), "rhs": str(ar)}
        ax_entries.append(pf)

    orig_sig_s = f"(Sig ({' '.join(safe_sym(c) for c in orig_consts)}) ({' '.join(f'({safe_sym(f)} {ar})' for f, ar in orig_funcs)}))"
    ext_sig_s = f"(Sig ({' '.join(safe_sym(c) for c in ext_consts)}) ({' '.join(f'({safe_sym(f)} {ar})' for f, ar in ext_funcs)}))"
    orig_pos_s = " ".join(f"(Eq {term_to_metta(l)} {term_to_metta(r)})" for l, r in orig_pos)
    orig_neg_s = " ".join(f"(Neq {term_to_metta(l)} {term_to_metta(r)})" for l, r in orig_neg)
    eqs_s = " ".join(f"(Eq {term_to_metta(l)} {term_to_metta(r)})" for l, r in sat_eqs)

    packet = (
        f"!(occ:verify-certificate\n"
        f"  (Problem {orig_sig_s} ({orig_pos_s}) ({orig_neg_s}))\n"
        f"  (OrderedCompletionCert\n"
        f"    {ext_sig_s}\n"
        f"    {ord_spec.to_metta()}\n"
        f"    ({eqs_s})\n"
        f"    ({' '.join(cp_entries)})\n"
        f"    ({' '.join(ax_entries)})\n"
        f"    {fuel}))\n"
    )
    gen_ms = (time.perf_counter() - t0) * 1000.0
    return packet, {
        "gen_ms": gen_ms,
        "eqs": len(sat_eqs),
        "active_dirs": len(deqs),
        "cps_total": n_cps_total,
        "cps_nontriv": n_cps_nontriv,
        "cert_bytes": len(packet.encode("utf-8")),
    }


def replay_occ_packet_producer_disabled(packet: str) -> Tuple[str, float]:
    """Independent replay in CeTTa with only checker libraries loaded."""
    trs_lib = (HERE / "trs_model.metta").read_text()
    occ_lib = (HERE / "ordered_completion_cert.metta").read_text()
    t0 = time.perf_counter()
    verdict = run_cetta_metta(f"{trs_lib}\n{occ_lib}\n{packet}")
    replay_ms = (time.perf_counter() - t0) * 1000.0
    return verdict, replay_ms


def build_order_spec_from_vampire_record(
    rec: Dict,
    ext_consts: Sequence[str],
    ext_funcs: Sequence[Tuple[str, int]],
) -> OrderSpecPy:
    """Build exact KBOSpecPy or LPOSpecPy from Vampire's `--show_ordering on` output.
    Vampire prints `smallest symbols first`, so we reverse to get largest-first `prec`.
    """
    all_syms = list(ext_consts) + [f for f, _ in ext_funcs]
    # prec_sf is [[sym, arity], ...] smallest-first
    sf_syms = [s for s, _ in rec["prec_sf"] if s in all_syms]
    for s in all_syms:
        if s not in sf_syms:
            sf_syms.insert(0, s)
    prec_lf = tuple(reversed(sf_syms))
    if rec.get("uses_lpo"):
        return LPOSpecPy(prec=prec_lf)
    wmap: Dict[str, int] = {s: 1 for s in all_syms}
    for sym, _ar, w in rec.get("weights", []):
        if sym in wmap:
            wmap[sym] = int(w)
    return KBOSpecPy(w0=1, weights=wmap, prec=prec_lf)


def smoke_test_reference_cases() -> int:
    """Run the reference cases: Reg1, GapOpenSubsumptionKBO, ExtraVar, Fig. 1 118_274, and 4 unoriented STAMP families."""
    failures = 0

    # 1. Reg1: m(a, X) = m(X, a), m(a, a) != a
    tptp_r1 = "cnf(c, axiom, m(a, X) = m(X, a)).\ncnf(g, negated_conjecture, m(a, a) != a).\n"
    cl_r1 = [cl for _, _, cl in TPTPParser(tptp_r1, strict=True).parse_cnfs()]
    pkt, meta = build_occ_certificate(
        cl_r1, [(App("m", (Const("a"), Var("X"))), App("m", (Var("X"), Const("a"))))],
        KBOSpecPy(1, {"a": 1, "m": 1}, ("m", "a")),
    )
    assert pkt is not None, f"R1 gen failed: {meta}"
    v, rms = replay_occ_packet_producer_disabled(pkt)
    print(f"[Reg1 m(a,X)=m(X,a)] gen={meta['gen_ms']:.1f}ms replay={rms:.1f}ms bytes={meta['cert_bytes']} -> {v}")
    if not v.startswith("(AcceptedOrderedCompletionModel"):
        failures += 1

    # 2. CeTA 3.10 Gap: AC + open input axiom m(X, m(Y, Z)) = m(Z, m(Y, X))
    tptp_gap = """
cnf(assoc, axiom, m(m(X, Y), Z) = m(X, m(Y, Z))).
cnf(comm, axiom, m(X, Y) = m(Y, X)).
cnf(rev, axiom, m(X, m(Y, Z)) = m(Z, m(Y, X))).
cnf(sep, negated_conjecture, m(a, b) != a).
"""
    cl_gap = [cl for _, _, cl in TPTPParser(tptp_gap, strict=True).parse_cnfs()]
    X, Y, Z = Var("X"), Var("Y"), Var("Z")
    ac_eqs = [
        (App("m", (App("m", (X, Y)), Z)), App("m", (X, App("m", (Y, Z))))),
        (App("m", (X, Y)), App("m", (Y, X))),
        (App("m", (X, App("m", (Y, Z)))), App("m", (Y, App("m", (X, Z))))),
    ]
    pkt, meta = build_occ_certificate(cl_gap, ac_eqs, KBOSpecPy(1, {"a": 1, "b": 1, "m": 1}, ("m", "b", "a")))
    assert pkt is not None, f"Gap gen failed: {meta}"
    v, rms = replay_occ_packet_producer_disabled(pkt)
    print(f"[GapOpenSubsumptionKBO (CeTA 3.10 rejects!)] gen={meta['gen_ms']:.1f}ms replay={rms:.1f}ms cps={meta['cps_nontriv']}/{meta['cps_total']} bytes={meta['cert_bytes']} -> {v}")
    if not v.startswith("(AcceptedOrderedCompletionModel"):
        failures += 1

    # 3. JRS PAAR 2026 Figure 1 (118_274, exact 16 rules from paper, strictly duplicating LPO)
    tptp_118 = """
cnf(eq118, axiom, X = m(Y, m(m(X, Y), Y))).
cnf(not274, negated_conjecture, a != m(m(m(b, a), b), b)).
"""
    fig1_cnf = """
cnf(r1,  axiom, m(f4, b) = f0(f3, b)).
cnf(r2,  axiom, m(f2, f4) = f0(b, f4)).
cnf(r3,  axiom, m(b, a) = f2).
cnf(r4,  axiom, f0(f0(f0(X, X), X), X) = X).
cnf(r5,  axiom, m(f2, a) = f0(b, a)).
cnf(r6,  axiom, m(f3, b) = f4).
cnf(r7,  axiom, f0(f2, b) = f4).
cnf(r8,  axiom, f1(Y, X) = X).
cnf(r9,  axiom, m(Y, f0(X, Y)) = X).
cnf(r10, axiom, m(f2, b) = f3).
cnf(r11, axiom, f0(X, f0(X, X)) = X).
cnf(r12, axiom, m(f0(X, Y), Y) = f0(m(X, Y), Y)).
cnf(r13, axiom, m(X, f0(X, Y)) = f0(Y, f0(X, Y))).
cnf(r14, axiom, m(b, f4) = f2).
cnf(r15, axiom, m(m(X, Y), Y) = f0(X, Y)).
cnf(r16, axiom, m(X, X) = f0(f0(X, X), X)).
"""
    manifest_p = AIHUB / "scratch/saturated-models/stamp/manifest_817.json"
    by_id: Dict[str, str] = {}
    if manifest_p.exists():
        m817 = json.loads(manifest_p.read_text())
        by_id = {r["id"]: r["cnf_raw"] for r in m817["rows"]}
        if "118_274" in by_id:
            tptp_118 = by_id["118_274"]
    cl_118 = [cl for _, _, cl in TPTPParser(tptp_118, strict=True).parse_cnfs()]
    fig1_eqs = [(cl[0].lhs, cl[0].rhs) for _, _, cl in TPTPParser(fig1_cnf, strict=True).parse_cnfs()]
    fig1_lpo = LPOSpecPy(prec=("m", "f1", "f0", "f4", "f3", "f2", "b", "a"))
    pkt, meta = build_occ_certificate(cl_118, fig1_eqs, fig1_lpo, fuel=80)
    if pkt is None:
        print(f"[JRS Fig.1 118_274 (LPO duplicating, CeTA 3.10 rejects!)] GEN FAILED: {meta}")
        failures += 1
    else:
        v, rms = replay_occ_packet_producer_disabled(pkt)
        print(f"[JRS Fig.1 118_274 (LPO duplicating, CeTA 3.10 rejects!)] gen={meta['gen_ms']:.1f}ms replay={rms:.1f}ms eqs={meta['eqs']} dirs={meta['active_dirs']} cps={meta['cps_nontriv']}/{meta['cps_total']} bytes={meta['cert_bytes']} -> {v}")
        if not v.startswith("(AcceptedOrderedCompletionModel"):
            failures += 1
    # Test 4 representative live unoriented STAMP runs from vampire_268_exact_orderings.json.
    v268_p = AIHUB / "scratch/saturated-models/stamp/vampire_268_exact_orderings.json"
    u42_p = AIHUB / "scratch/saturated-models/stamp/unor42_with_exact_ordering.json"
    if v268_p.exists() and u42_p.exists() and manifest_p.exists():
        v268 = {r["id"]: r for r in json.loads(v268_p.read_text())}
        u42_ids = [r["id"] for r in json.loads(u42_p.read_text())]
        seen_lhs = set()
        for pid in u42_ids:
            lhs = pid.split("_")[0]
            if lhs in seen_lhs:
                continue
            seen_lhs.add(lhs)
            rec = v268[pid]
            orig_cl = [cl for _, _, cl in TPTPParser(by_id[pid], strict=True).parse_cnfs()]
            sat_cl = [cl for _, _, cl in TPTPParser(rec["sat_raw"], strict=False).parse_cnfs(strict=False)]
            sat_eqs = [(cl[0].lhs, cl[0].rhs) for cl in sat_cl if len(cl) == 1 and isinstance(cl[0], EqLit) and cl[0].pos]
            ext_cl = list(orig_cl) + [(EqLit(True, l, r),) for l, r in sat_eqs]
            ec, ef, _ = collect_signature(ext_cl)
            ospec = build_order_spec_from_vampire_record(rec, ec, ef)
            pkt, meta = build_occ_certificate(orig_cl, sat_eqs, ospec, fuel=80)
            if pkt is None:
                print(f"[STAMP {pid}] GEN FAILED: {meta}")
                failures += 1
            else:
                v, rms = replay_occ_packet_producer_disabled(pkt)
                print(f"[STAMP {pid} (LPO={rec['uses_lpo']})] gen={meta['gen_ms']:.1f}ms replay={rms:.1f}ms eqs={meta['eqs']} dirs={meta['active_dirs']} cps={meta['cps_nontriv']}/{meta['cps_total']} bytes={meta['cert_bytes']} -> {v}")
                if not v.startswith("(AcceptedOrderedCompletionModel"):
                    failures += 1

    print(f"SMOKE FAILURES: {failures}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(smoke_test_reference_cases())
