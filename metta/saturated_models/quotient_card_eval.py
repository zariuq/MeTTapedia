#!/usr/bin/env python3
"""
quotient_card_eval.py — verification and empirical FMB comparison for
`quotient_cardinality.metta` (mirroring `QuotientCardinality.lean`).

Covers:
1. Arbitrary-size finite quotient tables (n = 17, n = 20, plus real STAMP 513 finite quotients)
   verified in `quotient_cardinality.metta` and cross-checked as Tarskian models
   in `finite_model_checker.metta` vs Vampire FMB smallest model size.
2. Exact left-linear NF-DTA productive-cycle verification (`CertifiedInfiniteByNFDTA`)
   on bicyclic monoid and associative semigroup — not finite-prefix heuristics.
3. Exact left-linear NF-DTA acyclic-rank verification (`CertifiedFiniteByAcyclicNFDTA`)
   on `s^11(c) -> c` (Regression 4), plus negative control with an invalid cycle.
4. Nonlinear rejection (`NonLinearRule`) on `m(X, X) -> a`, matching `nonlinear_nf_not_regular`.
5. Infinite quotient + finite model coexistence on associative semigroup (`InfiniteQuotient`
   via NF-DTA and `FiniteModel 2` via `finite_model_checker.metta`).
"""

from __future__ import annotations

import itertools
import json
import subprocess
import sys
import tempfile
import time
from collections import deque
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

HERE = Path(__file__).resolve().parent
AIHUB = HERE.parents[2]
sys.path.insert(0, str(HERE))

from vampire_extract import (
    App,
    Const,
    EqLit,
    TPTPParser,
    Term,
    Var,
    VAMPIRE_BIN,
    collect_signature,
    run_cetta_metta,
    verify_finite_model_in_cetta,
)
from ordered_cert_engine import term_to_metta, match_term, subst_term

TRS_LIB = (HERE / "trs_model.metta").read_text()
QCARD_LIB = (HERE / "quotient_cardinality.metta").read_text()


def run_qcard(expr: str) -> str:
    return run_cetta_metta(f"{TRS_LIB}\n{QCARD_LIB}\n!{expr}\n")


def norm_rules_py(rules: Sequence[Tuple[Term, Term]], t: Term, fuel: int = 100) -> Optional[Term]:
    """Deterministic innermost normalization for untrusted table synthesis."""
    cur = t
    for _ in range(fuel):
        nxt = step_once_py(rules, cur)
        if nxt is None:
            return cur
        cur = nxt
    return None


def step_once_py(rules: Sequence[Tuple[Term, Term]], t: Term) -> Optional[Term]:
    if isinstance(t, App):
        for i, a in enumerate(t.args):
            na = step_once_py(rules, a)
            if na is not None:
                args = list(t.args)
                args[i] = na
                return App(t.func, tuple(args))
    for l, r in rules:
        env = match_term(l, t, {})
        if env is not None:
            return subst_term(r, env)
    return None


def discover_finite_quotient_table(
    consts: Sequence[str],
    funcs: Sequence[Tuple[str, int]],
    rules: Sequence[Tuple[Term, Term]],
    max_elems: int = 64,
    fuel: int = 100,
) -> Optional[Tuple[List[Term], Dict[str, int], Dict[str, Dict[Tuple[int, ...], int]]]]:
    """Untrusted synthesizer: discover closed normal representatives + total tables up to max_elems."""
    reps: List[Term] = []
    rep_idx: Dict[Term, int] = {}
    const_tab: Dict[str, int] = {}
    func_tab: Dict[str, Dict[Tuple[int, ...], int]] = {f: {} for f, _ in funcs}

    def intern(t: Term) -> Optional[int]:
        nf = norm_rules_py(rules, t, fuel)
        if nf is None:
            return None
        if nf in rep_idx:
            return rep_idx[nf]
        if len(reps) >= max_elems:
            return None
        idx = len(reps)
        reps.append(nf)
        rep_idx[nf] = idx
        return idx

    for c in consts:
        idx = intern(Const(c))
        if idx is None:
            return None
        const_tab[c] = idx

    changed = True
    while changed:
        changed = False
        n = len(reps)
        for f, ar in funcs:
            for tup in itertools.product(range(n), repeat=ar):
                if tup in func_tab[f]:
                    continue
                term = App(f, tuple(reps[i] for i in tup))
                out = intern(term)
                if out is None:
                    return None
                func_tab[f][tup] = out
                if len(reps) > n:
                    changed = True
                    break
            if changed:
                break
    return reps, const_tab, func_tab


def verify_finite_table_in_cetta(
    consts: Sequence[str],
    funcs: Sequence[Tuple[str, int]],
    rules: Sequence[Tuple[Term, Term]],
    reps: Sequence[Term],
    const_tab: Dict[str, int],
    func_tab: Dict[str, Dict[Tuple[int, ...], int]],
    fuel: int = 100,
) -> str:
    sig_s = f"(Sig ({' '.join(consts)}) ({' '.join(f'({f} {ar})' for f, ar in funcs)}))"
    rules_s = " ".join(f"(Rule {term_to_metta(l)} {term_to_metta(r)})" for l, r in rules)
    reps_s = " ".join(term_to_metta(r) for r in reps)
    ctab_s = " ".join(f"({c} {const_tab[c]})" for c in consts)
    ftab_parts = []
    for f, _ar in funcs:
        entries = " ".join(
            f"(({' '.join(str(i) for i in tup)}) {out})"
            for tup, out in sorted(func_tab[f].items())
        )
        ftab_parts.append(f"({f} ({entries}))")
    ftab_s = " ".join(ftab_parts)
    return run_qcard(
        f"(qcard:verify-finite-table {sig_s} ({rules_s}) ({reps_s}) ({ctab_s}) ({ftab_s}) {fuel})"
    )


def build_nfdta_acyclic_ranks_py(
    consts: Sequence[str],
    funcs: Sequence[Tuple[str, int]],
    rules: Sequence[Tuple[Term, Term]],
) -> Optional[List[Tuple[Tuple[str, ...], int]]]:
    """Build exact pattern-subset NF-DTA in Python, compute topological rank if acyclic."""
    def anon(t: Term) -> Term:
        if isinstance(t, Var):
            return Var("_")
        if isinstance(t, Const):
            return t
        return App(t.func, tuple(anon(a) for a in t.args))

    def subterms(t: Term) -> List[Term]:
        if isinstance(t, Var):
            return [Var("_")]
        if isinstance(t, Const):
            return [t]
        out = [anon(t)]
        for a in t.args:
            out.extend(subterms(a))
        return out

    lhss = [anon(l) for l, _ in rules]
    raw_pats: List[Term] = []
    for l, _ in rules:
        raw_pats.extend(subterms(l))
    # Preserve exact same dedup order as `qcard:dedup` (keeps last occurrence)
    pats: List[Term] = []
    for p in reversed(raw_pats):
        if p not in pats:
            pats.append(p)
    pats.reverse()

    def const_state(c: str) -> Optional[Tuple[Term, ...]]:
        S = tuple(p for p in pats if isinstance(p, Var) or (isinstance(p, Const) and p.name == c))
        if any(lhs in S for lhs in lhss):
            return None
        return S

    def func_state(f: str, qs: Tuple[Tuple[Term, ...], ...]) -> Optional[Tuple[Term, ...]]:
        S = []
        for p in pats:
            if isinstance(p, Var):
                S.append(p)
            elif isinstance(p, App) and p.func == f and len(p.args) == len(qs):
                if all(arg in qs[i] for i, arg in enumerate(p.args)):
                    S.append(p)
        St = tuple(S)
        if any(lhs in St for lhs in lhss):
            return None
        return St

    reachable: Set[Tuple[Term, ...]] = set()
    q = deque()
    for c in consts:
        st = const_state(c)
        if st is not None and st not in reachable:
            reachable.add(st)
            q.append(st)

    # Fixed point closure of reachable states
    edges: Dict[Tuple[Term, ...], Set[Tuple[Term, ...]]] = {}
    while True:
        added = False
        cur_states = list(reachable)
        for f, ar in funcs:
            for tup in itertools.product(cur_states, repeat=ar):
                st = func_state(f, tup)
                if st is not None:
                    for src in tup:
                        edges.setdefault(src, set()).add(st)
                    if st not in reachable:
                        reachable.add(st)
                        added = True
        if not added:
            break

    # Topological sort (Kahn's algorithm) -> strict increasing rank iff DAG.
    indeg: Dict[Tuple[Term, ...], int] = {s: 0 for s in reachable}
    for src, dsts in edges.items():
        for d in dsts:
            indeg[d] += 1
    rank: Dict[Tuple[Term, ...], int] = {}
    ready = deque([s for s, d in indeg.items() if d == 0])
    for s in ready:
        rank[s] = 0
    visited = 0
    while ready:
        u = ready.popleft()
        visited += 1
        for v in edges.get(u, ()):
            rank[v] = max(rank.get(v, 0), rank[u] + 1)
            indeg[v] -= 1
            if indeg[v] == 0:
                ready.append(v)
    if visited < len(reachable):
        return None  # Has cycle -> infinite.
    return [(tuple(term_to_metta(p) for p in s), rank[s]) for s in sorted(reachable, key=lambda x: rank[x])]


def vampire_fmb_model(
    cnf_text: str, timeout_s: float = 5.0
) -> Optional[Tuple[int, Dict[str, int], Dict[str, Dict[Tuple[int, ...], int]], Dict[str, Dict[Tuple[int, ...], bool]]]]:
    """Run Vampire FMB (-sa fmb) and parse exact finite model tables (Producer)."""
    import re
    with tempfile.NamedTemporaryFile("w", suffix=".p", delete=False) as tf:
        tf.write(cnf_text)
        tname = tf.name
    try:
        proc = subprocess.run(
            [str(VAMPIRE_BIN), "-sa", "fmb", "-t", str(int(timeout_s)), tname],
            capture_output=True, text=True, timeout=timeout_s + 2.0,
        )
        out = proc.stdout
        if "Finite Model Found!" not in out:
            return None
        elems = sorted({int(x) for x in re.findall(r"fmb_\$i_(\d+)", out)})
        if not elems:
            return None
        n = len(elems)
        idx_of = {f"fmb_$i_{e}": i for i, e in enumerate(elems)}
        const_tab: Dict[str, int] = {}
        func_tab: Dict[str, Dict[Tuple[int, ...], int]] = {}
        pred_tab: Dict[str, Dict[Tuple[int, ...], bool]] = {}
        for m in re.finditer(r"tff\(\s*[a-zA-Z0-9_]+_definition\s*,\s*axiom\s*,\s*([a-zA-Z0-9_]+)\s*=\s*'(fmb_\$i_\d+)'\s*\)", out):
            const_tab[m.group(1)] = idx_of[m.group(2)]
        for m in re.finditer(r"([a-zA-Z0-9_]+)\(((?:'fmb_\$i_\d+'\s*,?\s*)+)\)\s*=\s*'(fmb_\$i_\d+)'", out):
            fn = m.group(1)
            args = tuple(idx_of[a] for a in re.findall(r"fmb_\$i_\d+", m.group(2)))
            func_tab.setdefault(fn, {})[args] = idx_of[m.group(3)]
        for m in re.finditer(r"(~?)\s*([a-zA-Z0-9_]+)\(((?:'fmb_\$i_\d+'\s*,?\s*)+)\)(?!\s*=)", out):
            neg = (m.group(1) == "~")
            pr = m.group(2)
            if pr in func_tab or pr in ("tff", "axiom", "type"):
                continue
            args = tuple(idx_of[a] for a in re.findall(r"fmb_\$i_\d+", m.group(3)))
            pred_tab.setdefault(pr, {})[args] = (not neg)
        return n, const_tab, func_tab, pred_tab
    except Exception:
        return None
    finally:
        Path(tname).unlink(missing_ok=True)


def main() -> int:
    passed = 0
    failed = 0

    def check(name: str, ok: bool, detail: str) -> None:
        nonlocal passed, failed
        print(f"[{'PASS' if ok else 'FAIL'}] {name:42s}: {detail}")
        passed += int(ok); failed += int(not ok)

    # 1. Arbitrary-size finite quotient table: 17 constants (Regression 3, beyond old 16-cap)
    c17 = [f"c{i}" for i in range(17)]
    r17 = [(App("f", (Var("X"),)), Const("c0"))]
    tbl17 = discover_finite_quotient_table(c17, [("f", 1)], r17, max_elems=32)
    assert tbl17 is not None
    v17 = verify_finite_table_in_cetta(c17, [("f", 1)], r17, *tbl17)
    check("Q1_finite_table_17_consts_beyond_cap", v17 in ("(CertifiedFiniteQuotientTable (Card 17) (TablesVerified true))", "(CertifiedFiniteQuotientTable (Card 17) (TablesVerified True))"), v17)

    # 2. Arbitrary-size finite quotient table: cyclic Z/20Z (`s^20(z) -> z`).
    def s_iter(k: int, base: Term) -> Term:
        t = base
        for _ in range(k):
            t = App("s", (t,))
        return t

    r20 = [(s_iter(20, Const("z")), Const("z"))]
    tbl20 = discover_finite_quotient_table(["z"], [("s", 1)], r20, max_elems=32)
    assert tbl20 is not None
    v20 = verify_finite_table_in_cetta(["z"], [("s", 1)], r20, *tbl20)
    check("Q2_finite_table_cyclic_Z20", v20 in ("(CertifiedFiniteQuotientTable (Card 20) (TablesVerified true))", "(CertifiedFiniteQuotientTable (Card 20) (TablesVerified True))"), v20)

    # 3. Exact Left-Linear NF-DTA AcyclicFinite on s^11(c) -> c (Regression 4)
    r11 = [(s_iter(11, Const("c")), Const("c"))]
    ranks11 = build_nfdta_acyclic_ranks_py(["c"], [("s", 1)], r11)
    assert ranks11 is not None and len(ranks11) == 11
    ranks11_s = " ".join(f"(({' '.join(pats)}) {rk})" for pats, rk in ranks11)
    r11_s = f"((Rule {term_to_metta(r11[0][0])} (Const c)))"
    v11_acyc = run_qcard(f"(qcard:verify-left-linear-nfdta (Sig (c) ((s 1))) {r11_s} (AcyclicFinite ({ranks11_s})))")
    check("Q3_nfdta_s11_acyclic_finite_card_11", v11_acyc == "(CertifiedFiniteByAcyclicNFDTA (PatternCount 12) (ReachableStateCount 11))", v11_acyc)

    # 4. Negative control: forged ProductiveCycle on s^11(c) -> c must BE rejected.
    v11_forged = run_qcard(
        f"(qcard:verify-left-linear-nfdta (Sig (c) ((s 1))) {r11_s} (ProductiveCycle (App s ((Hole))) (Const c)))"
    )
    check("Q4_nfdta_s11_forged_cycle_rejected", v11_forged.startswith("(Rejected (CycleStateMismatch"), v11_forged)

    # 5. Exact Left-Linear NF-DTA ProductiveCycle on Bicyclic Monoid (all k >= 0)
    # Note: p reaches transient state {p, _}; m(p, p) enters the exact cycle state {m(_,_), _}!
    bic_rules = (
        "((Rule (App m ((Const q) (Const p))) (Const e)) "
        " (Rule (App m ((Const e) (Var X))) (Var X)) "
        " (Rule (App m ((Var X) (Const e))) (Var X)) "
        " (Rule (App m ((App m ((Var X) (Var Y))) (Var Z))) (App m ((Var X) (App m ((Var Y) (Var Z)))))))"
    )
    v_bic = run_qcard(
        f"(qcard:verify-left-linear-nfdta (Sig (e p q) ((m 2))) {bic_rules} "
        f"(ProductiveCycle (App m ((Const p) (Hole))) (App m ((Const p) (Const p)))))"
    )
    check("Q5_nfdta_bicyclic_exact_productive_cycle", v_bic.startswith("(CertifiedInfiniteByNFDTA"), v_bic)

    # 6. Negative control: nonlinear rule m(X, X) -> a must BE rejected (`NonLinearRule`).
    nl_rules = "((Rule (App m ((Var X) (Var X))) (Const a)))"
    v_nl = run_qcard(
        f"(qcard:verify-left-linear-nfdta (Sig (a b) ((m 2))) {nl_rules} "
        f"(ProductiveCycle (App m ((Const a) (Hole))) (Const b)))"
    )
    check("Q6_nfdta_nonlinear_rejected", v_nl.startswith("(Rejected (NonLinearRule"), v_nl)

    # 7. Infinite quotient + finite model separation: Associative Semigroup (`m(a,b) != m(b,a)`).
    assoc_rules = "((Rule (App m ((App m ((Var X) (Var Y))) (Var Z))) (App m ((Var X) (App m ((Var Y) (Var Z)))))))"
    v_assoc_inf = run_qcard(
        f"(qcard:verify-left-linear-nfdta (Sig (a b) ((m 2))) {assoc_rules} "
        f"(ProductiveCycle (App m ((Const a) (Hole))) (App m ((Const a) (Const a)))))"
    )
    assoc_cnf = "cnf(assoc, axiom, m(m(X, Y), Z) = m(X, m(Y, Z))).\ncnf(sep, negated_conjecture, m(a, b) != m(b, a)).\n"
    assoc_cl = [cl for _, _, cl in TPTPParser(assoc_cnf, strict=True).parse_cnfs()]
    # Left-zero 2-element model: m(x, y) = x, a = 0, b = 1
    fmb_verdict, fmb_cert = verify_finite_model_in_cetta(
        assoc_cl, [0, 1], {"a": 0, "b": 1}, {"m": {(0, 0): 0, (0, 1): 0, (1, 0): 1, (1, 1): 1}}, {}
    )
    check(
        "Q7_assoc_infinite_quotient_AND_finite_2_model",
        v_assoc_inf.startswith("(CertifiedInfiniteByNFDTA") and fmb_verdict.startswith("(AcceptedFiniteModel"),
        f"NF-DTA={v_assoc_inf[:38]}... | FMB2={fmb_verdict}",
    )

    # 8. Real STAMP 513 finite-satisfiable saturations: finite quotient tables vs Vampire FMB.
    manifest_p = AIHUB / "scratch/saturated-models/stamp/manifest_817.json"
    stamp_fmb_comparisons = []
    if manifest_p.exists():
        m817 = json.loads(manifest_p.read_text())
        fin513 = [r for r in m817["rows"] if not r["needs_infin_color"]]
        # Sample 12 diverse finite-sat STAMP problems (distinct LHS IDs where possible)
        seen_lhs: Set[int] = set()
        sample = []
        for r in fin513:
            if r["lhs_id"] not in seen_lhs:
                seen_lhs.add(r["lhs_id"])
                sample.append(r)
            if len(sample) >= 12:
                break
        for r in sample:
            pid = r["id"]
            cnf = r["cnf_raw"]
            orig_cl = [cl for _, _, cl in TPTPParser(cnf, strict=True).parse_cnfs()]
            fmb_res = vampire_fmb_model(cnf, timeout_s=3.0)
            fmb_sz = None
            fmb_verified = False
            if fmb_res is not None:
                fmb_sz, ctab, ftab, ptab = fmb_res
                fv, _ = verify_finite_model_in_cetta(orig_cl, list(range(fmb_sz)), ctab, ftab, ptab)
                fmb_verified = fv.startswith("(AcceptedFiniteModel")
            # Also try Vampire superposition saturation for 2s to see if its quotient is finite.
            with tempfile.NamedTemporaryFile("w", suffix=".p", delete=False) as tf:
                tf.write(cnf)
                tname = tf.name
            q_card = None
            q_verdict = "not_finite_or_unoriented"
            try:
                proc = subprocess.run(
                    [str(VAMPIRE_BIN), "-sa", "discount", "-t", "2", tname],
                    capture_output=True, text=True, timeout=4.0,
                )
                if "Satisfiable" in proc.stdout:
                    sat_cl = [cl for _, _, cl in TPTPParser(proc.stdout, strict=False).parse_cnfs(strict=False)]
                    eqs = [(cl[0].lhs, cl[0].rhs) for cl in sat_cl if len(cl) == 1 and isinstance(cl[0], EqLit) and cl[0].pos]
                    cs, fs, _ = collect_signature(orig_cl + [(EqLit(True, l, r),) for l, r in eqs])
                    def tsz(t: Term) -> int:
                        return 1 if isinstance(t, (Var, Const)) else 1 + sum(tsz(a) for a in t.args)
                    orules = []
                    all_or = True
                    for l, r_t in eqs:
                        if tsz(l) > tsz(r_t):
                            orules.append((l, r_t))
                        elif tsz(r_t) > tsz(l):
                            orules.append((r_t, l))
                        else:
                            all_or = False
                            break
                    if all_or and orules:
                        tbl = discover_finite_quotient_table(cs, fs, orules, max_elems=24, fuel=80)
                        if tbl is not None:
                            q_verdict = verify_finite_table_in_cetta(cs, fs, orules, *tbl, fuel=80)
                            if q_verdict.startswith("(CertifiedFiniteQuotientTable"):
                                q_card = len(tbl[0])
                        else:
                            q_verdict = "quotient_infinite_or_gt_24"
            finally:
                Path(tname).unlink(missing_ok=True)
            stamp_fmb_comparisons.append({
                "id": pid,
                "vampire_fmb_min_size": fmb_sz,
                "fmb_zero_trust_verified": fmb_verified,
                "saturated_quotient_card": q_card,
                "quotient_status": q_verdict,
            })
        out_p = AIHUB / "scratch/saturated-models/stamp/quotient_vs_fmb_comparison.json"
        out_p.write_text(json.dumps(stamp_fmb_comparisons, indent=2))
        n_fmb = sum(1 for x in stamp_fmb_comparisons if x["fmb_zero_trust_verified"])
        n_fin_q = sum(1 for x in stamp_fmb_comparisons if x["saturated_quotient_card"] is not None)
        n_inf_q_fin_m = sum(1 for x in stamp_fmb_comparisons if x["fmb_zero_trust_verified"] and x["quotient_status"] == "quotient_infinite_or_gt_24")
        check(
            "Q8_stamp_513_quotient_vs_fmb_comparison",
            n_fmb >= 9,
            f"FMB verified={n_fmb}/{len(stamp_fmb_comparisons)}, certified_fin_quotient={n_fin_q}, inf_or_gt24_quotient_with_fin_model={n_inf_q_fin_m}",
        )
        for row in stamp_fmb_comparisons:
            print(f"    STAMP {row['id']:12s}  FMB_size={str(row['vampire_fmb_min_size']):4s} (cetta={str(row['fmb_zero_trust_verified']):5s})  quotient={row['quotient_status']}")

    print(f"\nQUOTIENT CARDINALITY EVAL: {passed}/{passed + failed} passed, {failed} failed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
