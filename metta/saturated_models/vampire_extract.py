#!/usr/bin/env python3
"""
Vampire 5.0.1 & E 3.3.3 Saturation-to-Certified-Model Extractor.

Covers all three model recovery problems alongside the
convergent TRS and Presburger/affine baselines:
  1. Convergent TRS models (LinearPoly & LPO, FiniteCover & PumpingRay)
  2. Ground-Ordered & AC TRS models (Comm, Comm+Idem, AC+Id, AC+Idem)
  3. Non-Unit / Constructor / Finite-State DTA / AVATAR-Split Quotient Models
  4. Automatically synthesized Affine/Presburger infinite FOL models
  5. Automatically synthesized General Equational Proof-Replay & Structural
     Infinity Obstructions (GeneralSurjNonInj, GeneralInjMiss, Cantor, StrictSerial, DirectInjMiss)

Every single certificate is independently verified inside CeTTa by 
MeTTa checkers (`trs_model.metta`, `ordered_trs_model.metta`,
`regular_quotient_model.metta`, `affine_fol_model.metta`,
`infinity_obstruction.metta`, `general_obstruction.metta`).
"""

from __future__ import annotations

import hashlib
import itertools
import math
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time
from collections import deque
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Set, Tuple

HERE = pathlib.Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
from outcomes import Claim, Outcome, ScoreRow, Scoreboard, sha256_str
AIHUB = (HERE / "../../..").resolve()
VAMPIRE_BIN = pathlib.Path(os.environ.get("VAMPIRE_BIN", AIHUB / "vampire/build/vampire"))
EPROVER_BIN = pathlib.Path(os.environ.get("EPROVER_BIN", AIHUB / "atps/eprover-standard/PROVER/eprover"))
CETTA_BIN = pathlib.Path(os.environ.get("CETTA_ROOT", AIHUB / "hyperon/cetta-shared-opt-audit-20260807")).resolve() / "cetta"


class UnsupportedInputError(ValueError):
    """Raised when an input uses a TPTP construct outside the supported CNF fragment."""


class MalformedInputError(ValueError):
    """Raised when an input contains unrecognized or malformed TPTP syntax."""


# ============================================================================
# 1. Term / Clause AST & TPTP CNF Parser
# ============================================================================

@dataclass(frozen=True)
class Var:
    name: str

@dataclass(frozen=True)
class Const:
    name: str

@dataclass(frozen=True)
class App:
    func: str
    args: Tuple["Term", ...]

@dataclass(frozen=True)
class Hole:
    pass

Term = Var | Const | App | Hole

@dataclass(frozen=True)
class EqLit:
    pos: bool
    lhs: Term
    rhs: Term

@dataclass(frozen=True)
class RelLit:
    pos: bool
    pred: str
    args: Tuple[Term, ...]

Lit = EqLit | RelLit
Clause = Tuple[Lit, ...]


PETTA_BUILTINS: Set[str] = {
    "cons", "car", "cdr", "head", "tail", "if", "let", "let*", "case", "and", "or", "not",
    "implies", "xor", "iff", "equiv", "equal", "eq", "neq", "member", "append", "reverse",
    "concat", "length", "size", "first", "second", "nth", "filter", "union", "intersection",
    "subtraction", "unique", "sort", "match", "collapse", "superpose", "println", "print",
    "id", "min", "max", "sum", "len", "map", "fold", "mod", "pow", "abs", "eval", "quote",
    "add", "sub", "mul", "div", "exp", "log", "sin", "cos", "sqrt",
    "empty", "true", "false", "True", "False", "Ok", "Fail", "None", "Some",
    "Var", "Const", "App", "Hole", "Rule", "Eq", "Neq", "Pos", "Neg", "Rel",
}


def safe_sym(name: str) -> str:
    if name in PETTA_BUILTINS or name.startswith("sym_"):
        return f"sym_{name}"
    return name


def term_to_metta(t: Term) -> str:
    if isinstance(t, Var):
        return f"(Var {safe_sym(t.name)})"
    if isinstance(t, Const):
        return f"(Const {safe_sym(t.name)})"
    if isinstance(t, Hole):
        return "(Hole)"
    assert isinstance(t, App)
    args_s = " ".join(term_to_metta(a) for a in t.args)
    return f"(App {safe_sym(t.func)} ({args_s}))"


def lit_to_metta(lit: Lit) -> str:
    tag = "Pos" if lit.pos else "Neg"
    if isinstance(lit, EqLit):
        return f"({tag} (Eq {term_to_metta(lit.lhs)} {term_to_metta(lit.rhs)}))"
    args_s = " ".join(term_to_metta(a) for a in lit.args)
    return f"({tag} (Rel {safe_sym(lit.pred)} ({args_s})))"


def clause_to_metta(cl: Clause) -> str:
    return "(" + " ".join(lit_to_metta(l) for l in cl) + ")"


class TPTPParser:
    TOKEN_RE = re.compile(r"\s*(?:(%[^\n]*)|(<=>|=>|!=|=|~|\||&|!|\?|:|\(|\)|,|\[|\]|\.)|([A-Za-z0-9_$']+))")

    def __init__(self, text: str, strict: bool = True):
        self.tokens: List[str] = []
        self.strict = strict
        pos = 0
        n = len(text)
        while pos < n:
            m = self.TOKEN_RE.match(text, pos)
            if not m:
                if text[pos].isspace():
                    pos += 1
                    continue
                if strict:
                    snippet = text[pos:pos + 24].replace("\n", " ")
                    raise MalformedInputError(f"Unrecognized TPTP token at offset {pos}: {snippet!r}")
                pos += 1
                continue
            if m.end() == pos:
                pos += 1
                continue
            pos = m.end()
            if m.group(1):
                continue
            tok = m.group(2) or m.group(3)
            if tok:
                self.tokens.append(tok)
        self.i = 0

    def peek(self) -> Optional[str]:
        return self.tokens[self.i] if self.i < len(self.tokens) else None

    def take(self, expected: Optional[str] = None) -> str:
        if self.i >= len(self.tokens):
            raise MalformedInputError(f"Unexpected EOF (expected {expected!r})")
        tok = self.tokens[self.i]
        if expected is not None and tok != expected:
            raise MalformedInputError(f"Expected {expected!r}, got {tok!r} at token {self.i}")
        self.i += 1
        return tok

    def parse_term(self) -> Term:
        name = self.take()
        if self.peek() == "(":
            self.take("(")
            args = [self.parse_term()]
            while self.peek() == ",":
                self.take(",")
                args.append(self.parse_term())
            self.take(")")
            return App(name, tuple(args))
        if name[0].isupper():
            return Var(name)
        return Const(name)

    def parse_lit(self) -> Lit:
        neg = False
        if self.peek() == "~":
            self.take("~")
            neg = True
        lhs = self.parse_term()
        if self.peek() in ("=", "!="):
            op = self.take()
            rhs = self.parse_term()
            pos = (op == "=") != neg
            return EqLit(pos, lhs, rhs)
        if isinstance(lhs, App):
            return RelLit(not neg, lhs.func, lhs.args)
        if isinstance(lhs, Const):
            return RelLit(not neg, lhs.name, ())
        raise MalformedInputError(f"Unexpected bare variable literal: {lhs}")

    def parse_clause_body(self) -> Clause:
        parens = False
        if self.peek() == "(":
            parens = True
            self.take("(")
        if self.peek() == "$false":
            self.take("$false")
            if parens:
                self.take(")")
            return ()
        lits = [self.parse_lit()]
        while self.peek() == "|":
            self.take("|")
            lits.append(self.parse_lit())
        if parens:
            self.take(")")
        return tuple(lits)

    def parse_cnfs(self, strict: Optional[bool] = None) -> List[Tuple[str, str, Clause]]:
        is_strict = self.strict if strict is None else strict
        out = []
        while self.peek() is not None:
            if self.peek() != "cnf":
                if is_strict:
                    tok = self.peek()
                    if tok in ("fof", "tff", "thf", "tcf", "include"):
                        raise UnsupportedInputError(f"Unsupported TPTP top-level form: {tok!r}")
                    raise MalformedInputError(f"Unexpected top-level token {tok!r} at token {self.i}")
                self.i += 1
                continue
            self.take("cnf")
            self.take("(")
            name = self.take()
            self.take(",")
            role = self.take()
            self.take(",")
            cl = self.parse_clause_body()
            depth = 0
            while self.peek() is not None:
                tok = self.peek()
                if tok == "(":
                    depth += 1
                    self.take()
                elif tok == ")":
                    if depth == 0:
                        self.take(")")
                        break
                    depth -= 1
                    self.take()
                else:
                    self.take()
            if is_strict:
                self.take(".")
            elif self.peek() == ".":
                self.take(".")
            out.append((name, role, cl))
        return out


def collect_signature(clauses: Sequence[Clause]) -> Tuple[List[str], List[Tuple[str, int]], List[Tuple[str, int]]]:
    consts: Set[str] = set()
    funcs: Dict[str, int] = {}
    rels: Dict[str, int] = {}

    def walk_term(t: Term) -> None:
        if isinstance(t, Const):
            consts.add(t.name)
        elif isinstance(t, App):
            funcs[t.func] = len(t.args)
            for a in t.args:
                walk_term(a)

    for cl in clauses:
        for lit in cl:
            if isinstance(lit, EqLit):
                walk_term(lit.lhs)
                walk_term(lit.rhs)
            else:
                rels[lit.pred] = len(lit.args)
                for a in lit.args:
                    walk_term(a)
    return sorted(consts), sorted(funcs.items()), sorted(rels.items())


# ============================================================================
# 2. Term Rewriting, Orientation Search & Cardinality Discovery
#    (Producer; CeTTa independently verifies every certificate)
# ============================================================================

def term_vars(t: Term) -> Set[str]:
    if isinstance(t, Var):
        return {t.name}
    if isinstance(t, App):
        out: Set[str] = set()
        for a in t.args:
            out |= term_vars(a)
        return out
    return set()


def term_size(t: Term) -> int:
    if isinstance(t, App):
        return 1 + sum(term_size(a) for a in t.args)
    return 1


def term_depth(t: Term) -> int:
    if isinstance(t, App):
        return 1 + max((term_depth(a) for a in t.args), default=0)
    return 0


def subst_term(t: Term, env: Dict[str, Term]) -> Term:
    if isinstance(t, Var):
        return env.get(t.name, t)
    if isinstance(t, App):
        return App(t.func, tuple(subst_term(a, env) for a in t.args))
    return t


def match_term(pat: Term, t: Term, env: Dict[str, Term]) -> Optional[Dict[str, Term]]:
    if isinstance(pat, Var):
        if pat.name in env:
            return env if env[pat.name] == t else None
        out = dict(env)
        out[pat.name] = t
        return out
    if isinstance(pat, Const):
        return env if t == pat else None
    if isinstance(pat, App) and isinstance(t, App) and pat.func == t.func and len(pat.args) == len(t.args):
        cur = env
        for pa, ta in zip(pat.args, t.args):
            nxt = match_term(pa, ta, cur)
            if nxt is None:
                return None
            cur = nxt
        return cur
    return None


def step_term(rules: Sequence[Tuple[Term, Term]], t: Term) -> Optional[Term]:
    for l, r in rules:
        env = match_term(l, t, {})
        if env is not None:
            return subst_term(r, env)
    if isinstance(t, App):
        for i, a in enumerate(t.args):
            na = step_term(rules, a)
            if na is not None:
                args = list(t.args)
                args[i] = na
                return App(t.func, tuple(args))
    return None


def norm_term(rules: Sequence[Tuple[Term, Term]], t: Term, fuel: int = 200) -> Optional[Term]:
    cur = t
    for _ in range(fuel):
        nxt = step_term(rules, cur)
        if nxt is None:
            return cur
        cur = nxt
    return None if step_term(rules, cur) is not None else cur


def lin_eval_poly(cw: Dict[str, int], fw: Dict[str, Tuple[int, Tuple[int, ...]]], t: Term) -> Tuple[int, Dict[str, int]]:
    if isinstance(t, Var):
        return 0, {t.name: 1}
    if isinstance(t, Const):
        return cw[t.name], {}
    assert isinstance(t, App)
    bias, coeffs = fw[t.func]
    c_total = bias
    v_total: Dict[str, int] = {}
    for a, arg in zip(coeffs, t.args):
        ac, av = lin_eval_poly(cw, fw, arg)
        c_total += a * ac
        for k, val in av.items():
            v_total[k] = v_total.get(k, 0) + a * val
    return c_total, v_total


def lin_gt(cw: Dict[str, int], fw: Dict[str, Tuple[int, Tuple[int, ...]]], l: Term, r: Term) -> bool:
    if isinstance(l, Var):
        return False
    lc, lv = lin_eval_poly(cw, fw, l)
    rc, rv = lin_eval_poly(cw, fw, r)
    if lc <= rc:
        return False
    for v in set(lv) | set(rv):
        if lv.get(v, 0) < rv.get(v, 0):
            return False
    return True


def rename_term(tag: str, t: Term) -> Term:
    if isinstance(t, Var):
        return Var(f"{tag}_{t.name}")
    if isinstance(t, App):
        return App(t.func, tuple(rename_term(tag, a) for a in t.args))
    return t


def occurs_in(v: str, t: Term) -> bool:
    if isinstance(t, Var):
        return t.name == v
    if isinstance(t, App):
        return any(occurs_in(v, a) for a in t.args)
    return False


def unify_terms(pairs: List[Tuple[Term, Term]]) -> Optional[Dict[str, Term]]:
    env: Dict[str, Term] = {}
    work = list(pairs)
    while work:
        a, b = work.pop(0)
        if a == b:
            continue
        if isinstance(a, Var):
            if occurs_in(a.name, b):
                return None
            sub = {a.name: b}
            work = [(subst_term(x, sub), subst_term(y, sub)) for x, y in work]
            env = {k: subst_term(v, sub) for k, v in env.items()}
            env[a.name] = b
        elif isinstance(b, Var):
            work.insert(0, (b, a))
        elif isinstance(a, App) and isinstance(b, App) and a.func == b.func and len(a.args) == len(b.args):
            work = list(zip(a.args, b.args)) + work
        else:
            return None
    return env


def nonvar_positions(t: Term, path: Tuple[int, ...] = ()) -> List[Tuple[Tuple[int, ...], Term]]:
    if isinstance(t, Var):
        return []
    if isinstance(t, Const):
        return [(path, t)]
    if isinstance(t, App):
        out = [(path, t)]
        for i, a in enumerate(t.args):
            out.extend(nonvar_positions(a, path + (i,)))
        return out
    return []


def all_positions(t: Term, path: Tuple[int, ...] = ()) -> List[Tuple[Tuple[int, ...], Term]]:
    out = [(path, t)]
    if isinstance(t, App):
        for i, a in enumerate(t.args):
            out.extend(all_positions(a, path + (i,)))
    return out


def replace_at(t: Term, path: Tuple[int, ...], new: Term) -> Term:
    if not path:
        return new
    assert isinstance(t, App)
    idx = path[0]
    args = list(t.args)
    args[idx] = replace_at(args[idx], path[1:], new)
    return App(t.func, tuple(args))


def is_confluent_trs(rules: Sequence[Tuple[Term, Term]], fuel: int = 120) -> bool:
    for i1, (l1, r1) in enumerate(rules):
        rl1, rr1 = rename_term("L", l1), rename_term("L", r1)
        for path, sub in nonvar_positions(rl1):
            for i2, (l2, r2) in enumerate(rules):
                if i1 == i2 and not path:
                    continue
                rl2, rr2 = rename_term("R", l2), rename_term("R", r2)
                mgu = unify_terms([(sub, rl2)])
                if mgu is None:
                    continue
                u = subst_term(rr1, mgu)
                v = subst_term(replace_at(rl1, path, rr2), mgu)
                nu = norm_term(rules, u, fuel=fuel)
                nv = norm_term(rules, v, fuel=fuel)
                if nu is None or nv is None or nu != nv:
                    return False
    return True


def interreduce(rules: List[Tuple[Term, Term]]) -> List[Tuple[Term, Term]]:
    kept = list(rules)
    kept.sort(key=lambda lr: (term_size(lr[0]), term_size(lr[1])))
    changed = True
    while changed:
        changed = False
        for idx in range(len(kept) - 1, -1, -1):
            l, r = kept[idx]
            others = kept[:idx] + kept[idx + 1:]
            nl = norm_term(others, l, fuel=150)
            nr = norm_term(others, r, fuel=150)
            if nl is not None and nr is not None and nl == nr:
                kept.pop(idx)
                changed = True
                break
    return kept


def find_linear_orientation(
    consts: List[str],
    funcs: List[Tuple[str, int]],
    eqs: Sequence[Tuple[Term, Term]],
) -> Optional[Tuple[Dict[str, int], Dict[str, Tuple[int, Tuple[int, ...]]], List[Tuple[Term, Term]]]]:
    if not eqs:
        cw = {c: 0 for c in consts}
        fw = {f: (1, (1,) * ar) for f, ar in funcs}
        return cw, fw, []

    if not consts or len(consts) > 6 or len(funcs) > 4:
        const_choices = [{c: 0 for c in consts}, {c: 1 for c in consts}]
    else:
        const_choices = [dict(zip(consts, vals)) for vals in itertools.product((0, 1), repeat=len(consts))]

    func_opts = []
    for f, ar in funcs:
        opts = []
        for bias in (0, 1):
            coeff_list = list(itertools.product((1, 2), repeat=ar))
            coeff_list.sort(key=lambda tup: (-sum(tup), tuple(-x for x in tup)))
            for coeffs in coeff_list:
                opts.append((f, (bias, coeffs)))
        func_opts.append(opts)

    first_terminating = None
    for cw in const_choices:
        for fcombo in itertools.product(*func_opts):
            fw = dict(fcombo)
            oriented: List[Tuple[Term, Term]] = []
            ok = True
            for l, r in eqs:
                if l == r:
                    continue
                if lin_gt(cw, fw, l, r):
                    oriented.append((l, r))
                elif lin_gt(cw, fw, r, l):
                    oriented.append((r, l))
                else:
                    ok = False
                    break
            if ok:
                core = interreduce(oriented)
                if is_confluent_trs(core):
                    return cw, fw, core
                if first_terminating is None:
                    first_terminating = (cw, fw, core)
    return first_terminating


def lpo_gt(rank: Dict[str, int], s: Term, t: Term) -> bool:
    if isinstance(s, Var):
        return False
    if isinstance(t, Var):
        return t.name in term_vars(s)
    s_head, s_args = (s.name, ()) if isinstance(s, Const) else (s.func, s.args)
    t_head, t_args = (t.name, ()) if isinstance(t, Const) else (t.func, t.args)
    if any(a == t or lpo_gt(rank, a, t) for a in s_args):
        return True
    if rank[s_head] < rank[t_head]:
        return all(lpo_gt(rank, s, b) for b in t_args)
    if s_head == t_head and len(s_args) == len(t_args):
        lex = False
        for a, b in zip(s_args, t_args):
            if a == b:
                continue
            lex = lpo_gt(rank, a, b)
            break
        return lex and all(lpo_gt(rank, s, b) for b in t_args)
    return False


def find_lpo_orientation(
    consts: List[str],
    funcs: List[Tuple[str, int]],
    eqs: Sequence[Tuple[Term, Term]],
) -> Optional[Tuple[List[str], List[Tuple[Term, Term]]]]:
    fnames = [f for f, _ in funcs]
    e_like = [c for c in consts if c in ("e", "zero", "0", "nil", "z")]
    other_c = [c for c in consts if c not in e_like]
    const_orders = [other_c + e_like]
    if e_like and other_c:
        const_orders.append(e_like + other_c)
    if len(consts) <= 4:
        const_orders = [list(p) for p in itertools.permutations(consts)]

    seen = set()
    for fperm in itertools.permutations(fnames):
        for cperm in const_orders:
            prec = list(fperm) + list(cperm)
            key = tuple(prec)
            if key in seen:
                continue
            seen.add(key)
            rank = {s: idx for idx, s in enumerate(prec)}
            oriented: List[Tuple[Term, Term]] = []
            unoriented: List[Tuple[Term, Term]] = []
            for l, r in eqs:
                if l == r:
                    continue
                if lpo_gt(rank, l, r):
                    oriented.append((l, r))
                elif lpo_gt(rank, r, l):
                    oriented.append((r, l))
                else:
                    unoriented.append((l, r))
            if not oriented and unoriented:
                continue
            core = interreduce(oriented)
            if all(
                (norm_term(core, l, 150) is not None and norm_term(core, l, 150) == norm_term(core, r, 150))
                for l, r in unoriented
            ) and is_confluent_trs(core):
                return prec, core
    return None


def discover_finite_cover(
    consts: List[str],
    funcs: List[Tuple[str, int]],
    rules: Sequence[Tuple[Term, Term]],
    max_size: int = 128,
) -> Optional[List[Term]]:
    cover: List[Term] = []
    seen: Set[Term] = set()
    for c in consts:
        nf = norm_term(rules, Const(c))
        if nf is None:
            return None
        if nf not in seen:
            seen.add(nf)
            cover.append(nf)
    while len(cover) <= max_size:
        grew = False
        for f, ar in funcs:
            for tup in itertools.product(cover, repeat=ar):
                nf = norm_term(rules, App(f, tup))
                if nf is None:
                    return None
                if nf not in seen:
                    seen.add(nf)
                    cover.append(nf)
                    grew = True
                    if len(cover) > max_size:
                        return None
        if not grew:
            return cover
    return None


def ctx_fill(ctx: Term, t: Term) -> Term:
    if isinstance(ctx, Hole):
        return t
    if isinstance(ctx, App):
        return App(ctx.func, tuple(ctx_fill(a, t) for a in ctx.args))
    return ctx


def ctx_iter(ctx: Term, k: int, base: Term) -> Term:
    cur = base
    for _ in range(k):
        cur = ctx_fill(ctx, cur)
    return cur


def discover_pumping_ray(
    consts: List[str],
    funcs: List[Tuple[str, int]],
    rules: Sequence[Tuple[Term, Term]],
) -> Optional[Tuple[Term, Term]]:
    candidates: List[Term] = []
    for f, ar in funcs:
        if ar == 1:
            candidates.append(App(f, (Hole(),)))
        elif ar == 2:
            for c in consts:
                candidates.append(App(f, (Const(c), Hole())))
                candidates.append(App(f, (Hole(), Const(c))))
    # Also try alternating depth-2 contexts for involutive magmas m(X,m(X,Y))->Y
    for f, ar in funcs:
        if ar == 2 and len(consts) >= 2:
            for c1, c2 in itertools.permutations(consts[:4], 2):
                candidates.append(App(f, (Const(c1), App(f, (Const(c2), Hole())))))
    d = max((term_depth(l) for l, _ in rules), default=0)
    limit = max(d + 3, 5)
    for ctx in candidates:
        for b in consts:
            base = Const(b)
            ok = True
            for k in range(limit + 1):
                t = ctx_iter(ctx, k, base)
                if step_term(rules, t) is not None:
                    ok = False
                    break
            if ok:
                return ctx, base
    return None


# ============================================================================
# 3. Engine 2: Ground-Ordered & AC TRS Extractor (Open Problem 1)
# ============================================================================

def is_comm_pair(l: Term, r: Term) -> Optional[str]:
    if (isinstance(l, App) and isinstance(r, App) and l.func == r.func
            and len(l.args) == 2 and len(r.args) == 2
            and isinstance(l.args[0], Var) and isinstance(l.args[1], Var)
            and l.args[0] != l.args[1]
            and r.args[0] == l.args[1] and r.args[1] == l.args[0]):
        return l.func
    return None


def is_idem_pair(l: Term, r: Term) -> Optional[str]:
    for a, b in ((l, r), (r, l)):
        if (isinstance(a, App) and len(a.args) == 2
                and isinstance(a.args[0], Var) and a.args[0] == a.args[1]
                and b == a.args[0]):
            return a.func
    return None


def is_idem_right_pair(l: Term, r: Term) -> Optional[str]:
    for a, b in ((l, r), (r, l)):
        if (isinstance(a, App) and len(a.args) == 2
                and isinstance(a.args[0], Var)
                and isinstance(a.args[1], App) and a.args[1].func == a.func and len(a.args[1].args) == 2
                and a.args[1].args[0] == a.args[0] and isinstance(a.args[1].args[1], Var)
                and a.args[1].args[1] != a.args[0]
                and b == a.args[1]):
            return a.func
    return None


def is_assoc_pair(l: Term, r: Term) -> Optional[str]:
    for a, b in ((l, r), (r, l)):
        if (isinstance(a, App) and len(a.args) == 2
                and isinstance(a.args[0], App) and a.args[0].func == a.func and len(a.args[0].args) == 2
                and isinstance(b, App) and b.func == a.func and len(b.args) == 2
                and isinstance(b.args[1], App) and b.args[1].func == a.func and len(b.args[1].args) == 2):
            x, y = a.args[0].args
            z = a.args[1]
            if (isinstance(x, Var) and isinstance(y, Var) and isinstance(z, Var)
                    and len({x, y, z}) == 3
                    and b.args[0] == x and b.args[1].args[0] == y and b.args[1].args[1] == z):
                return a.func
    return None


def is_lcomm_pair(l: Term, r: Term) -> Optional[str]:
    if (isinstance(l, App) and isinstance(r, App) and l.func == r.func
            and len(l.args) == 2 and len(r.args) == 2
            and isinstance(l.args[0], Var) and isinstance(r.args[0], Var)
            and isinstance(l.args[1], App) and l.args[1].func == l.func and len(l.args[1].args) == 2
            and isinstance(r.args[1], App) and r.args[1].func == l.func and len(r.args[1].args) == 2):
        x = l.args[0]
        y, z = l.args[1].args
        if (isinstance(y, Var) and isinstance(z, Var) and len({x, y, z}) == 3
                and r.args[0] == y and r.args[1].args[0] == x and r.args[1].args[1] == z):
            return l.func
    return None


def is_lid_pair(l: Term, r: Term) -> Optional[Tuple[str, str]]:
    for a, b in ((l, r), (r, l)):
        if (isinstance(a, App) and len(a.args) == 2
                and isinstance(a.args[0], Const) and isinstance(a.args[1], Var)
                and b == a.args[1]):
            return a.func, a.args[0].name
    return None


def is_rid_pair(l: Term, r: Term) -> Optional[Tuple[str, str]]:
    for a, b in ((l, r), (r, l)):
        if (isinstance(a, App) and len(a.args) == 2
                and isinstance(a.args[0], Var) and isinstance(a.args[1], Const)
                and b == a.args[0]):
            return a.func, a.args[1].name
    return None


def glpo_gt(rank: Dict[str, int], s: Term, t: Term) -> bool:
    if s == t:
        return False
    return lpo_gt(rank, s, t)


def ordered_step_ground(rank: Dict[str, int], oeqs: Sequence[Tuple[str, Term, Term]], t: Term) -> Optional[Term]:
    for kind, l, r in oeqs:
        env = match_term(l, t, {})
        if env is not None:
            rhs = subst_term(r, env)
            if glpo_gt(rank, t, rhs):
                return rhs
        if kind == "SymEq":
            env = match_term(r, t, {})
            if env is not None:
                rhs = subst_term(l, env)
                if glpo_gt(rank, t, rhs):
                    return rhs
    if isinstance(t, App):
        for i, a in enumerate(t.args):
            na = ordered_step_ground(rank, oeqs, a)
            if na is not None:
                args = list(t.args)
                args[i] = na
                return App(t.func, tuple(args))
    return None


def ordered_norm_ground(rank: Dict[str, int], oeqs: Sequence[Tuple[str, Term, Term]], t: Term, fuel: int = 120) -> Optional[Term]:
    cur = t
    for _ in range(fuel):
        nxt = ordered_step_ground(rank, oeqs, cur)
        if nxt is None:
            return cur
        cur = nxt
    return None if ordered_step_ground(rank, oeqs, cur) is not None else cur


def check_ordered_trs_from_saturation(
    name: str,
    input_clauses: List[Clause],
    sat_clauses: List[Clause],
    allow_ps_completion: bool = False,
) -> Dict[str, str]:
    if not all(len(cl) == 1 and isinstance(cl[0], EqLit) for cl in input_clauses):
        return {"model": "NonUnitInput", "cetta": "Skipped(NonUnit)"}

    consts, funcs, _ = collect_signature(list(input_clauses) + list(sat_clauses))
    pos_in = [(cl[0].lhs, cl[0].rhs) for cl in input_clauses if cl[0].pos]
    neg_in = [(cl[0].lhs, cl[0].rhs) for cl in input_clauses if not cl[0].pos]
    source_eqs = [(cl[0].lhs, cl[0].rhs) for cl in sat_clauses if len(cl) == 1 and isinstance(cl[0], EqLit) and cl[0].pos]
    if not source_eqs and allow_ps_completion:
        source_eqs = list(pos_in)

    # Detect binary symbol m with commutativity
    comm_m: Optional[str] = None
    has_assoc = False
    has_lcomm = False
    has_idem = False
    has_idem_right = False
    lid_e: Optional[str] = None
    rid_e: Optional[str] = None

    for l, r in source_eqs:
        m = is_comm_pair(l, r)
        if m:
            comm_m = m
    if comm_m is None:
        return {"model": "NoOrderedSchema", "cetta": "HonestDecline(NoOrderedSchema)"}

    for l, r in source_eqs:
        if is_assoc_pair(l, r) == comm_m:
            has_assoc = True
        if is_lcomm_pair(l, r) == comm_m:
            has_lcomm = True
        if is_idem_pair(l, r) == comm_m:
            has_idem = True
        if is_idem_right_pair(l, r) == comm_m:
            has_idem_right = True
        lid = is_lid_pair(l, r)
        if lid and lid[0] == comm_m:
            lid_e = lid[1]
        rid = is_rid_pair(l, r)
        if rid and rid[0] == comm_m:
            rid_e = rid[1]

    id_const = lid_e if (lid_e is not None and lid_e == rid_e) else None
    X, Y, Z = Var("X"), Var("Y"), Var("Z")
    oeqs: List[Tuple[str, Term, Term]] = []
    source_tag = "LiveSaturation"

    if has_assoc:
        if not has_lcomm:
            if not allow_ps_completion:
                return {"model": "IncompleteAC", "cetta": "HonestDecline(MissingACLeftComm)"}
            has_lcomm = True
            source_tag = "PS-AC-Completion"
        if has_idem and not has_idem_right:
            if not allow_ps_completion:
                return {"model": "IncompleteACIdem", "cetta": "HonestDecline(MissingACIdemRight)"}
            has_idem_right = True
            source_tag = "PS-AC-Completion"
        oeqs.append(("OrdRule", App(comm_m, (App(comm_m, (X, Y)), Z)), App(comm_m, (X, App(comm_m, (Y, Z))))))
        oeqs.append(("SymEq", App(comm_m, (X, Y)), App(comm_m, (Y, X))))
        oeqs.append(("SymEq", App(comm_m, (X, App(comm_m, (Y, Z)))), App(comm_m, (Y, App(comm_m, (X, Z))))))
        if id_const is not None:
            oeqs.append(("OrdRule", App(comm_m, (Const(id_const), X)), X))
            oeqs.append(("OrdRule", App(comm_m, (X, Const(id_const))), X))
        if has_idem:
            oeqs.append(("OrdRule", App(comm_m, (X, X)), X))
            oeqs.append(("OrdRule", App(comm_m, (X, App(comm_m, (X, Y)))), App(comm_m, (X, Y))))
        id_s = f"(Some {safe_sym(id_const)})" if id_const is not None else "None"
        idem_s = "True" if has_idem else "False"
        schema_s = f"(ACSchema {safe_sym(comm_m)} {id_s} {idem_s})"
    else:
        oeqs.append(("SymEq", App(comm_m, (X, Y)), App(comm_m, (Y, X))))
        if has_idem:
            oeqs.append(("OrdRule", App(comm_m, (X, X)), X))
        schema_s = f"(CommSchema {safe_sym(comm_m)})"

    # Build total ground precedence: functions > non-id constants (reversed so 'a' is min) > id_const
    other_funcs = [f for f, _ in funcs if f != comm_m]
    non_id_consts = [c for c in sorted(consts, reverse=True) if c != id_const]
    prec = [comm_m] + other_funcs + non_id_consts + ([id_const] if id_const is not None else [])
    rank = {s: idx for idx, s in enumerate(prec)}

    # Discover OrderedFiniteCover or OrderedRightRay
    cover: List[Term] = []
    seen_c: Set[Term] = set()
    finite_ok = True
    for c in consts:
        nf = ordered_norm_ground(rank, oeqs, Const(c))
        if nf is None:
            finite_ok = False
            break
        if nf not in seen_c:
            seen_c.add(nf)
            cover.append(nf)
    while finite_ok and len(cover) <= 16:
        grew = False
        for f, ar in funcs:
            for tup in itertools.product(cover, repeat=ar):
                nf = ordered_norm_ground(rank, oeqs, App(f, tup))
                if nf is None:
                    finite_ok = False
                    break
                if nf not in seen_c:
                    seen_c.add(nf)
                    cover.append(nf)
                    grew = True
                    if len(cover) > 16:
                        finite_ok = False
                        break
            if not finite_ok:
                break
        if not grew:
            break

    if finite_ok and len(cover) <= 16:
        card_s = f"(OrderedFiniteCover ({' '.join(term_to_metta(t) for t in cover)}))"
    else:
        ray_s = "CardinalityUnknown"
        # Pick smallest non-id c (highest rank index) and base with rank[base] <= rank[c]
        cand_consts = list(reversed(non_id_consts))
        for c in cand_consts:
            for b in cand_consts:
                if rank[b] <= rank[c]:
                    ctx = App(comm_m, (Const(c), Hole()))
                    if all(ordered_step_ground(rank, oeqs, ctx_iter(ctx, k, Const(b))) is None for k in range(5)):
                        ray_s = f"(OrderedRightRay {safe_sym(comm_m)} {safe_sym(c)} {safe_sym(b)})"
                        break
            if ray_s != "CardinalityUnknown":
                break
        card_s = ray_s

    # Build ground fork probe terms (depth <= 2 combinations of constants)
    probes: List[Term] = [Const(c) for c in consts[:3]]
    for c1 in consts[:3]:
        for c2 in consts[:3]:
            probes.append(App(comm_m, (Const(c1), Const(c2))))
    if len(consts) >= 2:
        c0, c1 = consts[0], consts[1]
        c2 = consts[2] if len(consts) >= 3 else consts[0]
        probes.append(App(comm_m, (App(comm_m, (Const(c1), Const(c0))), Const(c2))))
        probes.append(App(comm_m, (Const(c1), App(comm_m, (Const(c0), Const(c2))))))
        probes.append(App(comm_m, (App(comm_m, (Const(c1), Const(c0))), App(comm_m, (Const(c0), Const(c1))))))

    sig_cs = " ".join(safe_sym(c) for c in consts)
    sig_fs = " ".join(f"({safe_sym(f)} {ar})" for f, ar in funcs)
    pos_s = " ".join(f"(Eq {term_to_metta(l)} {term_to_metta(r)})" for l, r in pos_in)
    neg_s = " ".join(f"(Neq {term_to_metta(l)} {term_to_metta(r)})" for l, r in neg_in)
    eqs_s = " ".join(f"({k} {term_to_metta(l)} {term_to_metta(r)})" for k, l, r in oeqs)
    probes_s = " ".join(term_to_metta(p) for p in probes)

    trs_lib = (HERE / "trs_model.metta").read_text()
    otrs_lib = (HERE / "ordered_trs_model.metta").read_text()
    code = (
        f"{trs_lib}\n{otrs_lib}\n"
        f"!(otrs:verify-certificate "
        f"(Problem (Sig ({sig_cs}) ({sig_fs})) ({pos_s}) ({neg_s})) "
        f"(OrderedTRSCert ({' '.join(safe_sym(s) for s in prec)}) ({eqs_s}) {schema_s} {card_s} 120 ({probes_s})))\n"
    )
    verdict = run_cetta_metta(code)
    return {
        "source": source_tag,
        "schema": schema_s,
        "cetta": verdict,
    }


# ============================================================================
# 4. Engine 3: Regular Quotient (TRS + Constructors + DTA + AVATAR) (Open Problem 2)
# ============================================================================

def eval_dta_term(ctab: Dict[str, int], ftab: Dict[str, Dict[Tuple[int, ...], int]], qenv: Dict[str, int], t: Term) -> int:
    if isinstance(t, Var):
        return qenv[t.name]
    if isinstance(t, Const):
        return ctab[t.name]
    assert isinstance(t, App)
    qargs = tuple(eval_dta_term(ctab, ftab, qenv, a) for a in t.args)
    return ftab[t.func][qargs]


def dta_respects_rules_py(
    states: List[int],
    ctab: Dict[str, int],
    ftab: Dict[str, Dict[Tuple[int, ...], int]],
    rules: Sequence[Tuple[Term, Term]],
) -> bool:
    for l, r in rules:
        vs = sorted(term_vars(l) | term_vars(r))
        for vals in itertools.product(states, repeat=len(vs)):
            qenv = dict(zip(vs, vals))
            if eval_dta_term(ctab, ftab, qenv, l) != eval_dta_term(ctab, ftab, qenv, r):
                return False
    return True


def clause_vars(cl: Clause) -> List[str]:
    vs: Set[str] = set()
    for lit in cl:
        if isinstance(lit, EqLit):
            vs |= term_vars(lit.lhs) | term_vars(lit.rhs)
        else:
            for a in lit.args:
                vs |= term_vars(a)
    return sorted(vs)


def dta_satisfies_clauses_py(
    states: List[int],
    ctab: Dict[str, int],
    ftab: Dict[str, Dict[Tuple[int, ...], int]],
    rtab: Dict[str, Dict[Tuple[int, ...], bool]],
    clauses: Sequence[Clause],
) -> bool:
    for cl in clauses:
        vs = clause_vars(cl)
        for vals in itertools.product(states, repeat=len(vs)):
            qenv = dict(zip(vs, vals))
            sat = False
            for lit in cl:
                if isinstance(lit, RelLit):
                    qargs = tuple(eval_dta_term(ctab, ftab, qenv, a) for a in lit.args)
                    val = rtab[lit.pred][qargs]
                    if (val and lit.pos) or ((not val) and (not lit.pos)):
                        sat = True
                        break
                elif isinstance(lit, EqLit) and not lit.pos:
                    if eval_dta_term(ctab, ftab, qenv, lit.lhs) != eval_dta_term(ctab, ftab, qenv, lit.rhs):
                        sat = True
                        break
            if not sat:
                return False
    return True


def synthesize_dta(
    consts: List[str],
    funcs: List[Tuple[str, int]],
    rels: List[Tuple[str, int]],
    rules: Sequence[Tuple[Term, Term]],
    dta_clauses: Sequence[Clause],
    max_states: int = 8,
) -> Optional[Tuple[List[int], Dict[str, int], Dict[str, Dict[Tuple[int, ...], int]], Dict[str, Dict[Tuple[int, ...], bool]]]]:
    if not dta_clauses:
        states = [0]
        ctab = {c: 0 for c in consts}
        ftab = {f: {tup: 0 for tup in itertools.product(states, repeat=ar)} for f, ar in funcs}
        rtab = {r: {tup: True for tup in itertools.product(states, repeat=ar)} for r, ar in rels}
        return states, ctab, ftab, rtab

    # Delegate to the unrestricted k-state DTA synthesizer in nonunit_avatar_engine
    # (no hardcoded 3-state cap; handles k >= 4 modular/cyclic & general CNF).
    try:
        from nonunit_avatar_engine import synthesize_dta_general
        gen = synthesize_dta_general(consts, funcs, rels, rules, dta_clauses, max_states=max_states)
        if gen is not None:
            k, ctab, ftab, rtab = gen
            return list(range(k)), ctab, ftab, rtab
    except Exception:
        pass

    for k in range(1, min(max_states, 3) + 1):
        states = list(range(k))
        func_slots = sum(k ** ar for _, ar in funcs)
        rel_slots = sum(k ** ar for _, ar in rels)
        if len(consts) + func_slots > 10 or rel_slots > 12:
            if k > 1:
                continue
        c_combos = itertools.product(states, repeat=len(consts))
        f_keys = [(f, list(itertools.product(states, repeat=ar))) for f, ar in funcs]
        r_keys = [(r, list(itertools.product(states, repeat=ar))) for r, ar in rels]

        for cvals in c_combos:
            ctab = dict(zip(consts, cvals))
            for fvals in itertools.product(states, repeat=func_slots):
                ftab: Dict[str, Dict[Tuple[int, ...], int]] = {}
                idx = 0
                for f, tups in f_keys:
                    ftab[f] = {}
                    for tup in tups:
                        ftab[f][tup] = fvals[idx]
                        idx += 1
                if not dta_respects_rules_py(states, ctab, ftab, rules):
                    continue
                for rvals in itertools.product((False, True), repeat=rel_slots):
                    rtab: Dict[str, Dict[Tuple[int, ...], bool]] = {}
                    ridx = 0
                    for r, tups in r_keys:
                        rtab[r] = {}
                        for tup in tups:
                            rtab[r][tup] = rvals[ridx]
                            ridx += 1
                    if dta_satisfies_clauses_py(states, ctab, ftab, rtab, dta_clauses):
                        return states, ctab, ftab, rtab
    return None


def clause_has_cons_inj(cfuncs: Set[str], cl: Clause) -> bool:
    pos_eqs = {(l.lhs, l.rhs) for l in cl if isinstance(l, EqLit) and l.pos}
    pos_eqs |= {(r, l) for l, r in list(pos_eqs)}
    for lit in cl:
        if (isinstance(lit, EqLit) and not lit.pos
                and isinstance(lit.lhs, App) and isinstance(lit.rhs, App)
                and lit.lhs.func == lit.rhs.func and lit.lhs.func in cfuncs):
            for a, b in zip(lit.lhs.args, lit.rhs.args):
                if (a, b) in pos_eqs:
                    return True
    return False


def clause_has_cons_disj(cfuncs: Set[str], cconsts: Set[str], cl: Clause) -> bool:
    for lit in cl:
        if isinstance(lit, EqLit) and not lit.pos:
            s, t = lit.lhs, lit.rhs
            if isinstance(s, App) and isinstance(t, App) and s.func != t.func and s.func in cfuncs and t.func in cfuncs:
                return True
            if isinstance(s, App) and isinstance(t, Const) and s.func in cfuncs and t.name in cconsts:
                return True
            if isinstance(s, Const) and isinstance(t, App) and s.name in cconsts and t.func in cfuncs:
                return True
            if isinstance(s, Const) and isinstance(t, Const) and s.name != t.name and s.name in cconsts and t.name in cconsts:
                return True
    return False


def term_uses_only_sig(t: Term, cset: Set[str], fset: Set[str]) -> bool:
    if isinstance(t, Var):
        return True
    if isinstance(t, Const):
        return t.name in cset
    if isinstance(t, App):
        return t.func in fset and all(term_uses_only_sig(a, cset, fset) for a in t.args)
    return False


def check_regular_quotient_from_saturation(
    name: str,
    input_clauses: List[Clause],
    sat_clauses: List[Clause],
) -> Dict[str, str]:
    consts, funcs, rels = collect_signature(input_clauses)
    if not consts:
        return {"model": "NoConsts", "cetta": "Skipped(NoConsts)"}
    cset = set(consts)
    fset = {f for f, _ in funcs}

    # Collect positive unit equalities from saturation over the original signature
    # (automatically projects out AVATAR splitting symbols spl0_...)
    pos_unit_eqs: List[Tuple[Term, Term]] = []
    for cl in sat_clauses:
        if len(cl) == 1 and isinstance(cl[0], EqLit) and cl[0].pos:
            l, r = cl[0].lhs, cl[0].rhs
            if term_uses_only_sig(l, cset, fset) and term_uses_only_sig(r, cset, fset):
                pos_unit_eqs.append((l, r))

    lin = find_linear_orientation(consts, funcs, pos_unit_eqs)
    if lin is not None:
        cw, fw, rules = lin
        rules = interreduce(rules)
        cw_s = " ".join(f"({safe_sym(c)} {cw[c]})" for c in consts)
        fw_s = " ".join(f"({safe_sym(f)} ({fw[f][0]} ({' '.join(str(x) for x in fw[f][1])})))" for f, _ in funcs)
        term_cert_s = f"(LinearCert ({cw_s}) ({fw_s}))"
    else:
        lpo = find_lpo_orientation(consts, funcs, pos_unit_eqs)
        if lpo is None:
            return {"model": "UnorientableEqPart", "cetta": "HonestDecline(UnorientableEqPart)"}
        prec, rules = lpo
        term_cert_s = f"(LPOCert ({' '.join(safe_sym(s) for s in prec)}))"

    # Verified constructors: never at root of any LHS of R
    lhs_f = {l.func for l, _ in rules if isinstance(l, App)}
    lhs_c = {l.name for l, _ in rules if isinstance(l, Const)}
    cfuncs = [f for f, _ in funcs if f not in lhs_f]
    cconsts = [c for c in consts if c not in lhs_c]
    cfunc_set, cconst_set = set(cfuncs), set(cconsts)

    justs: List[str] = []
    dta_clauses: List[Clause] = []
    for cl in input_clauses:
        # 1. PosEq joinable in R?
        if any(isinstance(lit, EqLit) and lit.pos and norm_term(rules, lit.lhs) == norm_term(rules, lit.rhs) and norm_term(rules, lit.lhs) is not None for lit in cl):
            justs.append("ByPosEq")
        # 2. Neg ground Eq separated in R?
        elif any(isinstance(lit, EqLit) and not lit.pos and not term_vars(lit.lhs) and not term_vars(lit.rhs) and norm_term(rules, lit.lhs) != norm_term(rules, lit.rhs) for lit in cl):
            justs.append("ByNegGroundEq")
        # 3. Constructor injectivity?
        elif clause_has_cons_inj(cfunc_set, cl):
            justs.append("ByConsInj")
        # 4. Constructor disjointness?
        elif clause_has_cons_disj(cfunc_set, cconst_set, cl):
            justs.append("ByConsDisj")
        else:
            justs.append("ByDTA")
            dta_clauses.append(cl)

    dta = synthesize_dta(consts, funcs, rels, rules, dta_clauses, max_states=8)
    if dta is None:
        return {"model": "NoSmallDTA", "cetta": "HonestDecline(NoSmallDTA)"}
    states, ctab, ftab, rtab = dta

    cover = discover_finite_cover(consts, funcs, rules, max_size=128)
    if cover is not None:
        card_s = f"(FiniteCover ({' '.join(term_to_metta(t) for t in cover)}))"
    else:
        ray = discover_pumping_ray(consts, funcs, rules)
        if ray is not None:
            card_s = f"(PumpingRay {term_to_metta(ray[0])} {term_to_metta(ray[1])})"
        else:
            card_s = "CardinalityUnknown"

    # Format DTA s-expression
    st_s = " ".join(str(q) for q in states)
    ct_s = " ".join(f"({safe_sym(c)} {ctab[c]})" for c in consts)
    ft_parts = []
    for f, _ in funcs:
        rows = " ".join(f"(({' '.join(str(x) for x in tup)}) {q})" for tup, q in ftab[f].items())
        ft_parts.append(f"({safe_sym(f)} ({rows}))")
    rt_parts = []
    for r, _ in rels:
        rows = " ".join(f"(({' '.join(str(x) for x in tup)}) {'True' if b else 'False'})" for tup, b in rtab[r].items())
        rt_parts.append(f"({safe_sym(r)} ({rows}))")
    dta_s = f"(DTA ({st_s}) ({ct_s}) ({' '.join(ft_parts)}) ({' '.join(rt_parts)}))"

    cs_s = " ".join(safe_sym(c) for c in consts)
    fs_s = " ".join(f"({safe_sym(f)} {ar})" for f, ar in funcs)
    rs_s = " ".join(f"({safe_sym(r)} {ar})" for r, ar in rels)
    cls_s = " ".join(clause_to_metta(cl) for cl in input_clauses)
    rules_s = " ".join(f"(Rule {term_to_metta(l)} {term_to_metta(r)})" for l, r in rules)

    trs_lib = (HERE / "trs_model.metta").read_text()
    rqm_lib = (HERE / "regular_quotient_model.metta").read_text()
    code = (
        f"{trs_lib}\n{rqm_lib}\n"
        f"!(rqm:verify-certificate "
        f"(FOLProblem (FOLSig ({cs_s}) ({fs_s}) ({rs_s})) ({cls_s})) "
        f"(RegularQuotientCert ({rules_s}) {term_cert_s} ({' '.join(safe_sym(f) for f in cfuncs)}) ({' '.join(safe_sym(c) for c in cconsts)}) "
        f"{dta_s} {card_s} ({' '.join(justs)}) 100))\n"
    )
    verdict = run_cetta_metta(code)
    return {
        "states": str(len(states)),
        "rules": str(len(rules)),
        "justs": ",".join(justs),
        "cetta": verdict,
    }


# ============================================================================
# 5. Engine 4: Automatic Affine / Presburger FOL Model Synthesizer
# ============================================================================

def aff_eval_term(
    cval: Dict[str, int],
    fval: Dict[str, Tuple[int, Tuple[int, ...]]],
    t: Term,
) -> Tuple[int, Dict[str, int]]:
    if isinstance(t, Var):
        return 0, {t.name: 1}
    if isinstance(t, Const):
        return cval[t.name], {}
    assert isinstance(t, App)
    bias, coeffs = fval[t.func]
    k = bias
    vs: Dict[str, int] = {}
    for a, arg in zip(coeffs, t.args):
        ak, av = aff_eval_term(cval, fval, arg)
        k += a * ak
        for v, c in av.items():
            vs[v] = vs.get(v, 0) + a * c
    return k, vs


def aff_eval_rel(
    cval: Dict[str, int],
    fval: Dict[str, Tuple[int, Tuple[int, ...]]],
    rval: Dict[str, Tuple[int, Tuple[int, ...]]],
    pred: str,
    args: Sequence[Term],
) -> Tuple[int, Dict[str, int]]:
    bias, coeffs = rval[pred]
    k = bias
    vs: Dict[str, int] = {}
    for a, arg in zip(coeffs, args):
        ak, av = aff_eval_term(cval, fval, arg)
        k += a * ak
        for v, c in av.items():
            vs[v] = vs.get(v, 0) + a * c
    return k, vs


def aff_sub(a: Tuple[int, Dict[str, int]], b: Tuple[int, Dict[str, int]]) -> Tuple[int, Dict[str, int]]:
    k = a[0] - b[0]
    vs = dict(a[1])
    for v, c in b[1].items():
        nv = vs.get(v, 0) - c
        if nv == 0:
            vs.pop(v, None)
        else:
            vs[v] = nv
    return k, vs


def aff_neg_one_minus(a: Tuple[int, Dict[str, int]]) -> Tuple[int, Dict[str, int]]:
    return 1 - a[0], {v: -c for v, c in a[1].items() if c != 0}


def synth_clause_aff_cert(
    cval: Dict[str, int],
    fval: Dict[str, Tuple[int, Tuple[int, ...]]],
    rval: Dict[str, Tuple[int, Tuple[int, ...]]],
    cl: Clause,
) -> Optional[str]:
    # 1. Try EqEntail: Pos(Eq s t) entailed by Neg(Eq u v)
    for pidx, plit in enumerate(cl):
        if isinstance(plit, EqLit) and plit.pos:
            P = aff_sub(aff_eval_term(cval, fval, plit.lhs), aff_eval_term(cval, fval, plit.rhs))
            for nidx, nlit in enumerate(cl):
                if isinstance(nlit, EqLit) and not nlit.pos:
                    N = aff_sub(aff_eval_term(cval, fval, nlit.lhs), aff_eval_term(cval, fval, nlit.rhs))
                    all_vs = set(P[1]) | set(N[1])
                    for k in (1, 2, -1, -2):
                        for c in (1, -1, 2, -2):
                            if k * P[0] == c * N[0] and all(k * P[1].get(v, 0) == c * N[1].get(v, 0) for v in all_vs):
                                return f"(EqEntail {pidx} {k} (({nidx} {c})))"

    # 2. Try ModContra on any Neg(Eq u v)
    for nidx, nlit in enumerate(cl):
        if isinstance(nlit, EqLit) and not nlit.pos:
            N = aff_sub(aff_eval_term(cval, fval, nlit.lhs), aff_eval_term(cval, fval, nlit.rhs))
            coeffs = [abs(c) for c in N[1].values() if c != 0]
            if coeffs:
                g = math.gcd(*coeffs)
                if g >= 2 and (N[0] % g) != 0:
                    return f"(ModContra {g} (({nidx} 1)))"

    # 3. Try Farkas certificate (nonneg integer weights summing to K + sum(c_i x_i) <= 0 with K > 0, c_i >= 0)
    ineqs: List[Tuple[int, int, Tuple[int, Dict[str, int]]]] = []
    for idx, lit in enumerate(cl):
        if isinstance(lit, RelLit):
            F = aff_eval_rel(cval, fval, rval, lit.pred, lit.args)
            ineqs.append((idx, 0, aff_neg_one_minus(F) if lit.pos else F))
        elif isinstance(lit, EqLit) and not lit.pos:
            D = aff_sub(aff_eval_term(cval, fval, lit.lhs), aff_eval_term(cval, fval, lit.rhs))
            ineqs.append((idx, 0, D))
            ineqs.append((idx, 1, (-D[0], {v: -c for v, c in D[1].items()})))
    if not ineqs or len(ineqs) > 6:
        return None
    for ws in itertools.product((0, 1, 2), repeat=len(ineqs)):
        if not any(ws):
            continue
        k_tot = 0
        v_tot: Dict[str, int] = {}
        for w, (_, _, (ik, iv)) in zip(ws, ineqs):
            if w == 0:
                continue
            k_tot += w * ik
            for v, c in iv.items():
                v_tot[v] = v_tot.get(v, 0) + w * c
        if k_tot > 0 and all(c >= 0 for c in v_tot.values()):
            terms_s = " ".join(f"({idx} {sub} {w})" for w, (idx, sub, _) in zip(ws, ineqs) if w > 0)
            return f"(Farkas ({terms_s}))"
    return None


def synthesize_affine_certificate(clauses: List[Clause]) -> Optional[str]:
    consts, funcs, rels = collect_signature(clauses)
    if len(consts) > 3 or len(funcs) > 3 or len(rels) > 2:
        return None
    # Candidate values
    c_opts = [[(c, 0), (c, 1)] for c in consts]
    f_opts = []
    for f, ar in funcs:
        opts = []
        # Prefer small injective maps (bias 0/1, coeff 1/2)
        for coeffs in itertools.product((1, 2), repeat=ar):
            for bias in (0, 1):
                opts.append((f, (bias, coeffs)))
        f_opts.append(opts)
    r_opts = []
    for r, ar in rels:
        opts = []
        for coeffs in itertools.product((1, -1, 0), repeat=ar):
            if not any(coeffs):
                continue
            for bias in (1, 0, -1):
                opts.append((r, (bias, coeffs)))
        r_opts.append(opts)

    for ccomb in (itertools.product(*c_opts) if c_opts else [()]):
        cval = dict(ccomb)
        for fcomb in (itertools.product(*f_opts) if f_opts else [()]):
            fval = dict(fcomb)
            for rcomb in (itertools.product(*r_opts) if r_opts else [()]):
                rval = dict(rcomb)
                certs: List[str] = []
                ok = True
                for cl in clauses:
                    cc = synth_clause_aff_cert(cval, fval, rval, cl)
                    if cc is None:
                        ok = False
                        break
                    certs.append(cc)
                if ok:
                    cv_s = " ".join(f"({safe_sym(c)} {cval[c]})" for c in consts)
                    fv_s = " ".join(f"({safe_sym(f)} ({fval[f][0]} ({' '.join(str(x) for x in fval[f][1])})))" for f, _ in funcs)
                    rv_s = " ".join(f"({safe_sym(r)} ({rval[r][0]} ({' '.join(str(x) for x in rval[r][1])})))" for r, _ in rels)
                    return f"(AffCert (AffModel ({cv_s}) ({fv_s}) ({rv_s})) ({' '.join(certs)}))"
    return None


# ============================================================================
# 6. Engine 5: Automatic General Equational & Structural Infinity Obstructions
#    (Open Problem 3 -- no hardcoded obstruction strings)
# ============================================================================

EqStep = Tuple[int, str, Tuple[int, ...]]


def expand_eq_neighbors(
    pos_units: Sequence[Tuple[int, Term, Term]],
    t: Term,
    max_size: int,
) -> List[Tuple[Term, EqStep]]:
    out: List[Tuple[Term, EqStep]] = []
    for path, sub in all_positions(t):
        for cidx, lhs, rhs in pos_units:
            for direction, pat, repl in (("Fwd", lhs, rhs), ("Bwd", rhs, lhs)):
                # Avoid exploding Bwd with bare variable pattern unless needed at root
                if isinstance(pat, Var) and len(path) > 0:
                    continue
                env = match_term(pat, sub, {})
                if env is None:
                    continue
                nxt = replace_at(t, path, subst_term(repl, env))
                if nxt != t and term_size(nxt) <= max_size:
                    out.append((nxt, (cidx, direction, path)))
    return out


def invert_step(step: EqStep) -> EqStep:
    cidx, d, path = step
    return (cidx, "Bwd" if d == "Fwd" else "Fwd", path)


def find_eq_proof(
    pos_units: Sequence[Tuple[int, Term, Term]],
    start: Term,
    goal: Term,
    half_depth: int = 2,
    max_nodes: int = 300,
) -> Optional[List[EqStep]]:
    if start == goal:
        return []
    max_sz = max(term_size(start), term_size(goal)) + 4
    fwd: Dict[Term, List[EqStep]] = {start: []}
    bwd: Dict[Term, List[EqStep]] = {goal: []}
    qf: deque[Tuple[Term, int]] = deque([(start, 0)])
    qb: deque[Tuple[Term, int]] = deque([(goal, 0)])

    while qf and len(fwd) < max_nodes:
        cur, d = qf.popleft()
        if d >= half_depth:
            continue
        for nxt, step in expand_eq_neighbors(pos_units, cur, max_sz):
            if nxt in fwd:
                continue
            path_steps = fwd[cur] + [step]
            if nxt in bwd:
                return path_steps + [invert_step(s) for s in reversed(bwd[nxt])]
            fwd[nxt] = path_steps
            qf.append((nxt, d + 1))

    while qb and len(bwd) < max_nodes:
        cur, d = qb.popleft()
        if d >= half_depth:
            continue
        for nxt, step in expand_eq_neighbors(pos_units, cur, max_sz):
            if nxt in bwd:
                continue
            path_steps = bwd[cur] + [step]
            if nxt in fwd:
                return fwd[nxt] + [invert_step(s) for s in reversed(path_steps)]
            bwd[nxt] = path_steps
            qb.append((nxt, d + 1))
    return None


def steps_to_metta(steps: Sequence[EqStep]) -> str:
    return "(" + " ".join(
        f"(EqStep {cidx} {d} ({' '.join(str(i) for i in path)}))"
        for cidx, d, path in steps
    ) + ")"


def synthesize_obstructions(clauses: List[Clause]) -> List[str]:
    consts, funcs, rels = collect_signature(clauses)
    certs: List[str] = []

    # 1. General equational proof-replay obstructions (GeneralSurjNonInj & GeneralInjMiss)
    pos_units = [(i, cl[0].lhs, cl[0].rhs) for i, cl in enumerate(clauses) if len(cl) == 1 and isinstance(cl[0], EqLit) and cl[0].pos]
    neg_units = [(i, cl[0].lhs, cl[0].rhs) for i, cl in enumerate(clauses) if len(cl) == 1 and isinstance(cl[0], EqLit) and not cl[0].pos]
    if pos_units and neg_units:
        x0 = "X"
        X = Var(x0)
        unary_maps: List[Term] = []
        for f, ar in funcs:
            if ar == 1:
                unary_maps.append(App(f, (X,)))
            elif ar == 2:
                for c in consts:
                    unary_maps.append(App(f, (Const(c), X)))
                    unary_maps.append(App(f, (X, Const(c))))

        found_surj = False
        found_inj = False
        for f_term in unary_maps:
            for g_term in unary_maps:
                if found_surj and found_inj:
                    break
                fg = subst_term(f_term, {x0: g_term})
                p_fg = find_eq_proof(pos_units, fg, X, half_depth=2)
                if p_fg is None:
                    continue
                # A. Dual Dedekind (GeneralSurjNonInj): f(g(X))=X, f(a)=f(b), a!=b
                if not found_surj:
                    for nidx, a, b in neg_units:
                        fa = subst_term(f_term, {x0: a})
                        fb = subst_term(f_term, {x0: b})
                        p_fab = find_eq_proof(pos_units, fa, fb, half_depth=2)
                        if p_fab is not None:
                            certs.append(
                                f"(GeneralSurjNonInj {x0} {term_to_metta(f_term)} {term_to_metta(g_term)} "
                                f"{term_to_metta(a)} {term_to_metta(b)} {steps_to_metta(p_fg)} "
                                f"{steps_to_metta(p_fab)} {nidx})"
                            )
                            found_surj = True
                            break
                # B. Left-Inverse (GeneralInjMiss): f'(X)=g_term, g'(X)=f_term so g'(f'(X))=X,
                #    g'(c)=p, f'(p)!=c
                if not found_inj:
                    for nidx, s, t in neg_units:
                        for fp_cand, c_cand in ((s, t), (t, s)):
                            env = match_term(g_term, fp_cand, {})
                            if env is not None and x0 in env:
                                p_term = env[x0]
                                gc = subst_term(f_term, {x0: c_cand})
                                p_gc = find_eq_proof(pos_units, gc, p_term, half_depth=2)
                                if p_gc is not None:
                                    certs.append(
                                        f"(GeneralInjMiss {x0} {term_to_metta(g_term)} {term_to_metta(f_term)} "
                                        f"{term_to_metta(c_cand)} {term_to_metta(p_term)} "
                                        f"{steps_to_metta(p_fg)} {steps_to_metta(p_gc)} {nidx})"
                                    )
                                    found_inj = True
                                    break
                        if found_inj:
                            break

    # 2. Automatic structural obstruction detection (Cantor, StrictSerial, DirectInjMiss)
    # Cantor pairing: fst(pair(X,Y))=X, snd(pair(X,Y))=Y, a!=b
    for pair_f, ar in funcs:
        if ar != 2:
            continue
        fst_cands = []
        snd_cands = []
        for _, lhs, rhs in pos_units:
            for a, b in ((lhs, rhs), (rhs, lhs)):
                if (isinstance(a, App) and len(a.args) == 1
                        and isinstance(a.args[0], App) and a.args[0].func == pair_f and len(a.args[0].args) == 2
                        and isinstance(a.args[0].args[0], Var) and isinstance(a.args[0].args[1], Var)
                        and a.args[0].args[0] != a.args[0].args[1]):
                    if b == a.args[0].args[0]:
                        fst_cands.append(a.func)
                    elif b == a.args[0].args[1]:
                        snd_cands.append(a.func)
        if fst_cands and snd_cands:
            for _, a, b in neg_units:
                if isinstance(a, Const) and isinstance(b, Const) and a != b:
                    certs.append(f"(CantorObstruction {safe_sym(pair_f)} {safe_sym(fst_cands[0])} {safe_sym(snd_cands[0])} {safe_sym(a.name)} {safe_sym(b.name)})")
                    break

    # Strict serial order: ~lt(X,X), ~lt(X,Y)|~lt(Y,Z)|lt(X,Z), lt(X, s(X))
    for r, ar in rels:
        if ar != 2:
            continue
        has_irrefl = any(
            len(cl) == 1 and isinstance(cl[0], RelLit) and not cl[0].pos and cl[0].pred == r
            and isinstance(cl[0].args[0], Var) and cl[0].args[0] == cl[0].args[1]
            for cl in clauses
        )
        if not has_irrefl:
            continue
        has_trans = False
        for cl in clauses:
            if len(cl) == 3 and all(isinstance(l, RelLit) and l.pred == r for l in cl):
                negs = [l for l in cl if not l.pos]
                poss = [l for l in cl if l.pos]
                if len(negs) == 2 and len(poss) == 1:
                    (n1, n2), p1 = negs, poss[0]
                    for a, b in ((n1, n2), (n2, n1)):
                        if (isinstance(a.args[0], Var) and isinstance(a.args[1], Var) and isinstance(b.args[1], Var)
                                and a.args[1] == b.args[0] and p1.args[0] == a.args[0] and p1.args[1] == b.args[1]
                                and len({a.args[0], a.args[1], b.args[1]}) == 3):
                            has_trans = True
        if not has_trans:
            continue
        for cl in clauses:
            if (len(cl) == 1 and isinstance(cl[0], RelLit) and cl[0].pos and cl[0].pred == r
                    and isinstance(cl[0].args[0], Var) and isinstance(cl[0].args[1], App)
                    and len(cl[0].args[1].args) == 1 and cl[0].args[1].args[0] == cl[0].args[0]):
                certs.append(f"(StrictSerialObstruction {safe_sym(r)} {safe_sym(cl[0].args[1].func)})")
                break

    # Direct injective-miss: f(X)!=f(Y)|X=Y and f(X)!=c
    for f, ar in funcs:
        if ar != 1:
            continue
        has_inj = False
        for cl in clauses:
            if len(cl) == 2 and all(isinstance(l, EqLit) for l in cl):
                negs = [l for l in cl if not l.pos]
                poss = [l for l in cl if l.pos]
                if len(negs) == 1 and len(poss) == 1:
                    nl, pl = negs[0], poss[0]
                    if (isinstance(nl.lhs, App) and isinstance(nl.rhs, App)
                            and nl.lhs.func == f and nl.rhs.func == f
                            and isinstance(nl.lhs.args[0], Var) and isinstance(nl.rhs.args[0], Var)
                            and nl.lhs.args[0] != nl.rhs.args[0]
                            and {pl.lhs, pl.rhs} == {nl.lhs.args[0], nl.rhs.args[0]}):
                        has_inj = True
        if has_inj:
            for _, a, b in neg_units:
                for u, v in ((a, b), (b, a)):
                    if isinstance(u, App) and u.func == f and isinstance(u.args[0], Var) and isinstance(v, Const):
                        certs.append(f"(InjMissDirectObstruction {safe_sym(f)} {safe_sym(v.name)})")
                        break
    return certs


# ============================================================================
# 7. Running Vampire 5.0.1, E 3.3.3, and CeTTa Verification
# ============================================================================

def run_vampire_sat(tptp_text: str, use_lpo: bool = False, use_avatar: bool = False, timeout: int = 4) -> Tuple[str, List[Clause]]:
    with tempfile.NamedTemporaryFile("w", suffix=".p", delete=False) as fp:
        fp.write(tptp_text)
        path = pathlib.Path(fp.name)
    try:
        cmd = [str(VAMPIRE_BIN), "-sa", "discount", "-av", "on" if use_avatar else "off", "-t", str(timeout)]
        if use_lpo:
            cmd += ["-to", "lpo"]
        cmd.append(str(path))
        proc = subprocess.run(cmd, capture_output=True, text=True)
        out = proc.stdout
        status = "Unknown"
        for line in out.splitlines():
            if "SZS status" in line:
                status = line.split("SZS status", 1)[1].strip().split()[0]
                break
        sat_lines: List[str] = []
        in_sat = False
        for line in out.splitlines():
            if "SZS output start Saturation" in line:
                in_sat = True
            elif "SZS output end Saturation" in line:
                in_sat = False
            elif in_sat:
                sat_lines.append(line)
        parsed = TPTPParser("\n".join(sat_lines), strict=False).parse_cnfs(strict=False)
        return status, [cl for _, _, cl in parsed]
    finally:
        path.unlink(missing_ok=True)


def run_eprover_sat(tptp_text: str, timeout: int = 4) -> Tuple[str, List[Clause]]:
    with tempfile.NamedTemporaryFile("w", suffix=".p", delete=False) as fp:
        fp.write(tptp_text)
        path = pathlib.Path(fp.name)
    try:
        cmd = [
            str(EPROVER_BIN), "--auto", "--no-eq-unfolding",
            "--print-saturated=eigEIG", f"--cpu-limit={timeout}", str(path),
        ]
        proc = subprocess.run(cmd, capture_output=True, text=True)
        out = proc.stdout
        status = "Unknown"
        for line in out.splitlines():
            if "SZS status" in line:
                status = line.split("SZS status", 1)[1].strip().split()[0]
                break
        sat_lines: List[str] = []
        in_sat = False
        for line in out.splitlines():
            if line.startswith("% Processed positive unit clauses:"):
                in_sat = True
            elif line.startswith("% Unprocessed"):
                in_sat = False
            elif in_sat and not line.startswith("%"):
                sat_lines.append(line)
        parsed = TPTPParser("\n".join(sat_lines), strict=False).parse_cnfs(strict=False)
        return status, [cl for _, _, cl in parsed]
    finally:
        path.unlink(missing_ok=True)


def run_vampire_fmb(tptp_text: str, timeout: int = 2) -> Tuple[str, Optional[int]]:
    with tempfile.NamedTemporaryFile("w", suffix=".p", delete=False) as fp:
        fp.write(tptp_text)
        path = pathlib.Path(fp.name)
    try:
        cmd = [str(VAMPIRE_BIN), "-sa", "fmb", "-t", str(timeout), str(path)]
        proc = subprocess.run(cmd, capture_output=True, text=True)
        out = proc.stdout
        status = "Unknown"
        for line in out.splitlines():
            if "SZS status" in line:
                status = line.split("SZS status", 1)[1].strip().split()[0]
                break
        dom_size = None
        if status in ("Satisfiable", "CounterSatisfiable"):
            elems = set(re.findall(r"fmb_\$i_\d+", out))
            if elems:
                dom_size = len(elems)
        return status, dom_size
    finally:
        path.unlink(missing_ok=True)


def run_cetta_metta(code: str) -> str:
    with tempfile.NamedTemporaryFile("w", suffix=".metta", delete=False) as fp:
        fp.write(code)
        path = pathlib.Path(fp.name)
    try:
        proc = subprocess.run(
            [str(CETTA_BIN), "--quiet", "--lang", "petta", str(path)],
            capture_output=True,
            text=True,
            timeout=30,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"CeTTa failed ({proc.returncode}): {proc.stderr}\n{proc.stdout}")
        return proc.stdout.strip()
    finally:
        path.unlink(missing_ok=True)


def build_trs_metta_packet(
    consts: List[str],
    funcs: List[Tuple[str, int]],
    pos_eqs: List[Tuple[Term, Term]],
    neg_eqs: List[Tuple[Term, Term]],
    rules: List[Tuple[Term, Term]],
    term_cert_s: str,
    card_cert_s: str,
    fuel: int = 120,
    extra_queries: Sequence[str] = (),
) -> str:
    sig_cs = " ".join(safe_sym(c) for c in consts)
    sig_fs = " ".join(f"({safe_sym(f)} {ar})" for f, ar in funcs)
    pos_s = " ".join(f"(Eq {term_to_metta(l)} {term_to_metta(r)})" for l, r in pos_eqs)
    neg_s = " ".join(f"(Neq {term_to_metta(l)} {term_to_metta(r)})" for l, r in neg_eqs)
    rules_s = " ".join(f"(Rule {term_to_metta(l)} {term_to_metta(r)})" for l, r in rules)
    trs_lib = (HERE / "trs_model.metta").read_text()
    lines = [
        trs_lib,
        f"!(trs:verify-certificate (Problem (Sig ({sig_cs}) ({sig_fs})) ({pos_s}) ({neg_s})) "
        f"(TRSCert ({rules_s}) {term_cert_s} {card_cert_s} {fuel}))",
    ]
    lines.extend(extra_queries)
    return "\n".join(lines) + "\n"


def check_trs_from_saturation(
    name: str,
    input_clauses: List[Clause],
    sat_clauses: List[Clause],
    extra_queries: Sequence[str] = (),
) -> Dict[str, str]:
    if not all(len(cl) == 1 and isinstance(cl[0], EqLit) for cl in input_clauses):
        return {"model": "NonUnitInput", "cetta": "Skipped(NonUnit)"}
    if not all(len(cl) == 1 and isinstance(cl[0], EqLit) for cl in sat_clauses):
        return {"model": "NonUnitSaturation", "cetta": "Skipped(NonUnitSat)"}

    consts, funcs, _ = collect_signature(list(input_clauses) + list(sat_clauses))
    pos_in = [(cl[0].lhs, cl[0].rhs) for cl in input_clauses if cl[0].pos]
    neg_in = [(cl[0].lhs, cl[0].rhs) for cl in input_clauses if not cl[0].pos]
    pos_sat = [(cl[0].lhs, cl[0].rhs) for cl in sat_clauses if cl[0].pos]

    lin = find_linear_orientation(consts, funcs, pos_sat)
    term_cert_s = ""
    rules: List[Tuple[Term, Term]] = []
    order_kind = ""
    if lin is not None:
        cw, fw, oriented = lin
        rules = interreduce(oriented)
        cw_s = " ".join(f"({safe_sym(c)} {cw[c]})" for c in consts)
        fw_s = " ".join(f"({safe_sym(f)} ({fw[f][0]} ({' '.join(str(x) for x in fw[f][1])})))" for f, _ in funcs)
        term_cert_s = f"(LinearCert ({cw_s}) ({fw_s}))"
        order_kind = "LinearPoly"
    else:
        lpo = find_lpo_orientation(consts, funcs, pos_sat)
        if lpo is not None:
            prec, core = lpo
            rules = core
            term_cert_s = f"(LPOCert ({' '.join(safe_sym(s) for s in prec)}))"
            order_kind = "LPO"
        else:
            # Automatically escalate unorientable unit-equational saturations to Ground-Ordered / AC TRS.
            return check_ordered_trs_from_saturation(name, input_clauses, sat_clauses, allow_ps_completion=False)

    cover = discover_finite_cover(consts, funcs, rules, max_size=128)
    if cover is not None:
        card_cert_s = f"(FiniteCover ({' '.join(term_to_metta(t) for t in cover)}))"
    else:
        ray = discover_pumping_ray(consts, funcs, rules)
        if ray is not None:
            ctx, base = ray
            card_cert_s = f"(PumpingRay {term_to_metta(ctx)} {term_to_metta(base)})"
        else:
            card_cert_s = "CardinalityUnknown"

    packet = build_trs_metta_packet(consts, funcs, pos_in, neg_in, rules, term_cert_s, card_cert_s, 150, extra_queries)
    verdict = run_cetta_metta(packet)
    return {
        "order": order_kind,
        "rules_count": str(len(rules)),
        "cetta": verdict,
    }


def verify_affine_in_cetta(clauses: List[Clause], aff_cert_s: str) -> str:
    consts, funcs, rels = collect_signature(clauses)
    cs_s = " ".join(safe_sym(c) for c in consts)
    fs_s = " ".join(f"({safe_sym(f)} {ar})" for f, ar in funcs)
    rs_s = " ".join(f"({safe_sym(r)} {ar})" for r, ar in rels)
    cls_s = " ".join(clause_to_metta(cl) for cl in clauses)
    aff_lib = (HERE / "affine_fol_model.metta").read_text()
    code = f"{aff_lib}\n!(aff:verify-certificate (FOLProblem (FOLSig ({cs_s}) ({fs_s}) ({rs_s})) ({cls_s})) {aff_cert_s})\n"
    return run_cetta_metta(code)


def verify_obstruction_in_cetta(clauses: List[Clause], obs_cert_s: str) -> str:
    cls_s = " ".join(clause_to_metta(cl) for cl in clauses)
    trs_lib = (HERE / "trs_model.metta").read_text()
    obs_lib = (HERE / "infinity_obstruction.metta").read_text()
    gobs_lib = (HERE / "general_obstruction.metta").read_text()
    code = f"{trs_lib}\n{obs_lib}\n{gobs_lib}\n!(gobs:verify ({cls_s}) {obs_cert_s})\n"
    return run_cetta_metta(code)


# ============================================================================
# 8. 18-Benchmark Corpus (no hardcoded affine / DTA / obstruction certs)
# ============================================================================

BENCHMARKS: List[Tuple[str, str, Dict]] = [
    # --- Pillar 0: Convergent TRS (LinearPoly & LPO, Finite & Infinite) ---
    ("finite_z2", """
cnf(lid, axiom, m(e, X) = X).
cnf(rid, axiom, m(X, e) = X).
cnf(assoc, axiom, m(m(X, Y), Z) = m(X, m(Y, Z))).
cnf(aa, axiom, m(a, a) = e).
cnf(goal, negated_conjecture, a != e).
""", {}),

    ("etp_eq4_left_proj", """
cnf(eq4, axiom, m(X, Y) = X).
cnf(not_eq2, negated_conjecture, a != b).
""", {}),

    ("etp_4512_semigroup", """
cnf(assoc, axiom, m(m(X, Y), Z) = m(X, m(Y, Z))).
cnf(not_comm, negated_conjecture, m(a, b) != m(b, a)).
""", {}),

    ("bicyclic_monoid", """
cnf(lid, axiom, m(e, X) = X).
cnf(rid, axiom, m(X, e) = X).
cnf(assoc, axiom, m(m(X, Y), Z) = m(X, m(Y, Z))).
cnf(pq, axiom, m(p, q) = e).
cnf(not_qp, negated_conjecture, m(q, p) != e).
""", {}),

    ("cantor_pairing", """
cnf(fst_pair, axiom, fst(pair(X, Y)) = X).
cnf(snd_pair, axiom, snd(pair(X, Y)) = Y).
cnf(non_triv, negated_conjecture, a != b).
""", {}),

    ("non_left_linear_idem", """
cnf(idem_e, axiom, m(X, X) = e).
cnf(lid, axiom, m(e, X) = X).
cnf(rid, axiom, m(X, e) = X).
cnf(goal, negated_conjecture, m(a, b) != e).
""", {}),

    ("etp_151_involutive_magma", """
cnf(eq151, axiom, m(X, m(X, Y)) = Y).
cnf(not_comm, negated_conjecture, m(a, b) != m(b, a)).
""", {}),

    ("free_group_lpo", """
cnf(lid, axiom, m(e, X) = X).
cnf(linv, axiom, m(i(X), X) = e).
cnf(assoc, axiom, m(m(X, Y), Z) = m(X, m(Y, Z))).
cnf(not_comm, negated_conjecture, m(a, b) != m(b, a)).
""", {"lpo": True}),

    # --- Pillar 1 (Open Problem 1): Unorientable & AC Equations ---
    ("comm_magma_ordered", """
cnf(comm, axiom, m(X, Y) = m(Y, X)).
cnf(not_idem, negated_conjecture, m(a, a) != a).
""", {}),

    ("comm_idem_magma_ordered", """
cnf(comm, axiom, m(X, Y) = m(Y, X)).
cnf(idem, axiom, m(X, X) = X).
cnf(sep, negated_conjecture, a != b).
""", {}),

    ("ac_monoid_ordered", """
cnf(assoc, axiom, m(m(X, Y), Z) = m(X, m(Y, Z))).
cnf(comm, axiom, m(X, Y) = m(Y, X)).
cnf(lid, axiom, m(e, X) = X).
cnf(rid, axiom, m(X, e) = X).
cnf(sep, negated_conjecture, m(a, a) != a).
""", {}),

    ("semilattice_finite3_ordered", """
cnf(assoc, axiom, m(m(X, Y), Z) = m(X, m(Y, Z))).
cnf(comm, axiom, m(X, Y) = m(Y, X)).
cnf(idem, axiom, m(X, X) = X).
cnf(sep, negated_conjecture, a != b).
""", {"allow_ps_completion": True}),

    # --- Pillar 2 (Open Problem 2): Non-Unit / Constructor / DTA / AVATAR ---
    ("lists_adt_horn", """
cnf(app_nil, axiom, app(nil, Y) = Y).
cnf(app_cons, axiom, app(cons(X, XS), Y) = cons(X, app(XS, Y))).
cnf(cons_inj1, axiom, cons(X1, Y1) != cons(X2, Y2) | X1 = X2).
cnf(cons_inj2, axiom, cons(X1, Y1) != cons(X2, Y2) | Y1 = Y2).
cnf(cons_disj, axiom, cons(X, Y) != nil).
cnf(list_nil, axiom, is_list(nil)).
cnf(list_cons, axiom, ~is_list(XS) | is_list(cons(X, XS))).
cnf(sep, negated_conjecture, a != b).
""", {"nonunit": True}),

    ("parity_horn_infinite", """
cnf(even_z, axiom, even(z)).
cnf(even_to_odd, axiom, ~even(X) | odd(s(X))).
cnf(odd_to_even, axiom, ~odd(X) | even(s(X))).
cnf(disj_eo, axiom, ~even(X) | ~odd(X)).
cnf(s_inj, axiom, s(X) != s(Y) | X = Y).
cnf(s_nz, axiom, s(X) != z).
""", {"nonunit": True}),

    ("disjunctive_2color_avatar", """
cnf(root_red, axiom, red(z)).
cnf(no_adj_red, axiom, ~red(X) | ~red(s(X))).
cnf(no_adj_blue, axiom, ~blue(X) | ~blue(s(X))).
cnf(cover_rb, axiom, red(X) | blue(X)).
cnf(s_inj, axiom, s(X) != s(Y) | X = Y).
cnf(s_nz, axiom, s(X) != z).
""", {"nonunit": True, "test_avatar": True}),

    ("avatar_split_disj", """
cnf(split_root, axiom, p(X) | q(Y)).
cnf(no_both, axiom, ~p(X) | ~q(X)).
cnf(s_inj, axiom, s(X) != s(Y) | X = Y).
cnf(s_nz, axiom, s(X) != z).
""", {"nonunit": True, "test_avatar": True}),

    # --- Pillar 3 (Open Problem 3): General Equational Obstructions & Auto-Affine ---
    ("hilbert_shift_equational", """
cnf(surj, axiom, pred(succ(X)) = X).
cnf(coll, axiom, pred(a) = pred(b)).
cnf(diff, negated_conjecture, a != b).
""", {}),

    ("strict_serial_order", """
cnf(irrefl, axiom, ~lt(X, X)).
cnf(trans, axiom, ~lt(X, Y) | ~lt(Y, Z) | lt(X, Z)).
cnf(serial, axiom, lt(X, s(X))).
""", {"auto_affine": True}),

    ("successor_injective_miss", """
cnf(inj, axiom, s(X) != s(Y) | X = Y).
cnf(no_zero, axiom, s(X) != zero).
""", {"nonunit": True, "auto_affine": True}),

    ("disjoint_injections_parity", """
cnf(inj_f, axiom, f(X) != f(Y) | X = Y).
cnf(inj_g, axiom, g(X) != g(Y) | X = Y).
cnf(disj, axiom, f(X) != g(Y)).
""", {"auto_affine": True}),
]


def verify_finite_model_in_cetta(
    clauses: List[Clause],
    dom: Sequence[int],
    ctab: Dict[str, int],
    ftab: Dict[str, Dict[Tuple[int, ...], int]],
    rtab: Dict[str, Dict[Tuple[int, ...], bool]],
    extra_queries: Sequence[str] = (),
) -> Tuple[str, str]:
    """Verify an explicit finite Tarskian model in CeTTa.

    Returns (verdict_stdout, witness_sexpr).
    """
    consts, funcs, rels = collect_signature(clauses)
    cs_s = " ".join(safe_sym(c) for c in consts)
    fs_s = " ".join(f"({safe_sym(f)} {ar})" for f, ar in funcs)
    rs_s = " ".join(f"({safe_sym(r)} {ar})" for r, ar in rels)
    cls_s = " ".join(clause_to_metta(cl) for cl in clauses)

    dom_s = " ".join(str(x) for x in dom)
    ct_s = " ".join(f"({safe_sym(c)} {ctab[c]})" for c in consts)
    ft_parts = []
    for f, _ in funcs:
        rows = " ".join(
            f"(({' '.join(str(x) for x in tup)}) {val})"
            for tup, val in sorted(ftab[f].items())
        )
        ft_parts.append(f"({safe_sym(f)} ({rows}))")
    rt_parts = []
    for r, _ in rels:
        rows = " ".join(
            f"(({' '.join(str(x) for x in tup)}) {'True' if val else 'False'})"
            for tup, val in sorted(rtab[r].items())
        )
        rt_parts.append(f"({safe_sym(r)} ({rows}))")
    cert_s = f"(FiniteModelCert ({dom_s}) ({ct_s}) ({' '.join(ft_parts)}) ({' '.join(rt_parts)}))"

    trs_lib = (HERE / "trs_model.metta").read_text()
    fmod_lib = (HERE / "finite_model_checker.metta").read_text()
    lines = [
        trs_lib,
        fmod_lib,
        f"!(fmod:verify-certificate (FOLProblem (FOLSig ({cs_s}) ({fs_s}) ({rs_s})) ({cls_s})) {cert_s})",
    ]
    lines.extend(extra_queries)
    verdict = run_cetta_metta("\n".join(lines) + "\n")
    return verdict, cert_s


def _classify_cetta_verdict(verdict: str, expected_prefix: str) -> Outcome:
    if verdict.startswith(expected_prefix):
        return Outcome.ACCEPTED
    if verdict.startswith("HonestDecline"):
        return Outcome.DECLINED
    if verdict.startswith("Skipped"):
        return Outcome.UNSUPPORTED
    if "Rejected" in verdict:
        return Outcome.REJECTED
    if not verdict:
        return Outcome.CHECKER_ERROR
    return Outcome.UNKNOWN


def main() -> int:
    print(f"Vampire: {VAMPIRE_BIN}")
    print(f"EProver: {EPROVER_BIN}")
    print(f"CeTTa:   {CETTA_BIN}")
    print("=" * 96)

    sb = Scoreboard("vampire_extract_20", denominator_ids=[name for name, _, _ in BENCHMARKS])
    required_claims: List[Tuple[str, Claim]] = []

    for name, tptp, meta in BENCHMARKS:
        in_sha = sha256_str(tptp)
        parsed_in = [cl for _, _, cl in TPTPParser(tptp, strict=True).parse_cnfs(strict=True)]
        v_status, v_sat = run_vampire_sat(tptp, use_lpo=meta.get("lpo", False), use_avatar=False)
        e_status, e_sat = run_eprover_sat(tptp)
        fmb_status, fmb_size = run_vampire_fmb(tptp)

        print(f"[{name}]")
        print(f"  Vampire(-av off): {v_status} ({len(v_sat)} cl) | E 3.3.3: {e_status} ({len(e_sat)} cl) | FMB: {fmb_status} (size={fmb_size})")

        is_unit_eq = all(len(cl) == 1 and isinstance(cl[0], EqLit) for cl in parsed_in)

        if is_unit_eq:
            required_claims.append((name, Claim.MODEL_RECOVERED))
            did_ordered_or_trs = False
            if v_status in ("Satisfiable", "CounterSatisfiable") and v_sat:
                t0 = time.perf_counter()
                v_res = check_trs_from_saturation(name, parsed_in, v_sat)
                dt = (time.perf_counter() - t0) * 1000.0
                verdict = v_res.get("cetta", "")
                print(f"  Vampire->Model->CeTTa: {v_res}")
                outcome = _classify_cetta_verdict(verdict, "(Accepted")
                sb.add(ScoreRow(
                    problem_id=name, input_sha256=in_sha, run_id="vampire_discount",
                    provenance="fresh_vampire", claim=Claim.MODEL_RECOVERED,
                    method=f"cetta_{v_res.get('order', v_res.get('schema', 'trs'))}",
                    outcome=outcome,
                    witness_id=f"{name}:vampire:trs" if outcome == Outcome.ACCEPTED else "",
                    witness_sha256=sha256_str(verdict) if outcome == Outcome.ACCEPTED else "",
                    replay_ms=dt, detail=verdict,
                ))
                if outcome == Outcome.ACCEPTED:
                    did_ordered_or_trs = True

            if e_status in ("Satisfiable", "CounterSatisfiable") and e_sat:
                t0 = time.perf_counter()
                e_res = check_trs_from_saturation(name, parsed_in, e_sat)
                dt = (time.perf_counter() - t0) * 1000.0
                verdict = e_res.get("cetta", "")
                print(f"  EProver->Model->CeTTa: {e_res}")
                outcome = _classify_cetta_verdict(verdict, "(Accepted")
                sb.add(ScoreRow(
                    problem_id=name, input_sha256=in_sha, run_id="eprover_auto",
                    provenance="fresh_eprover", claim=Claim.MODEL_RECOVERED,
                    method=f"cetta_{e_res.get('order', e_res.get('schema', 'trs'))}",
                    outcome=outcome,
                    witness_id=f"{name}:eprover:trs" if outcome == Outcome.ACCEPTED else "",
                    witness_sha256=sha256_str(verdict) if outcome == Outcome.ACCEPTED else "",
                    replay_ms=dt, detail=verdict,
                ))
                if outcome == Outcome.ACCEPTED:
                    did_ordered_or_trs = True

            if not did_ordered_or_trs and meta.get("allow_ps_completion"):
                t0 = time.perf_counter()
                ps_res = check_ordered_trs_from_saturation(name, parsed_in, [], allow_ps_completion=True)
                dt = (time.perf_counter() - t0) * 1000.0
                verdict = ps_res.get("cetta", "")
                print(f"  PS-AC-Completion->CeTTa: {ps_res}")
                outcome = _classify_cetta_verdict(verdict, "(AcceptedOrderedModel")
                sb.add(ScoreRow(
                    problem_id=name, input_sha256=in_sha, run_id="ps_ac_completion",
                    provenance="synthetic_completion", claim=Claim.MODEL_RECOVERED,
                    method="cetta_ps_ac_ordered", outcome=outcome,
                    witness_id=f"{name}:ps_ac" if outcome == Outcome.ACCEPTED else "",
                    witness_sha256=sha256_str(verdict) if outcome == Outcome.ACCEPTED else "",
                    replay_ms=dt, detail=verdict,
                ))
        elif meta.get("nonunit"):
            required_claims.append((name, Claim.MODEL_RECOVERED))
            if v_status in ("Satisfiable", "CounterSatisfiable") and v_sat:
                t0 = time.perf_counter()
                rqm_v = check_regular_quotient_from_saturation(name, parsed_in, v_sat)
                dt = (time.perf_counter() - t0) * 1000.0
                verdict = rqm_v.get("cetta", "")
                print(f"  Vampire(-av off)->RegQuot/DTA->CeTTa: {rqm_v}")
                outcome = _classify_cetta_verdict(verdict, "(AcceptedRegularQuotientModel")
                sb.add(ScoreRow(
                    problem_id=name, input_sha256=in_sha, run_id="vampire_discount",
                    provenance="fresh_vampire", claim=Claim.MODEL_RECOVERED,
                    method="cetta_rqm_dta", outcome=outcome,
                    witness_id=f"{name}:vampire:rqm" if outcome == Outcome.ACCEPTED else "",
                    witness_sha256=sha256_str(verdict) if outcome == Outcome.ACCEPTED else "",
                    replay_ms=dt, detail=verdict,
                ))
            if e_status in ("Satisfiable", "CounterSatisfiable") and e_sat:
                t0 = time.perf_counter()
                rqm_e = check_regular_quotient_from_saturation(name, parsed_in, e_sat)
                dt = (time.perf_counter() - t0) * 1000.0
                verdict = rqm_e.get("cetta", "")
                print(f"  EProver->RegQuot/DTA->CeTTa: {rqm_e}")
                outcome = _classify_cetta_verdict(verdict, "(AcceptedRegularQuotientModel")
                sb.add(ScoreRow(
                    problem_id=name, input_sha256=in_sha, run_id="eprover_auto",
                    provenance="fresh_eprover", claim=Claim.MODEL_RECOVERED,
                    method="cetta_rqm_dta", outcome=outcome,
                    witness_id=f"{name}:eprover:rqm" if outcome == Outcome.ACCEPTED else "",
                    witness_sha256=sha256_str(verdict) if outcome == Outcome.ACCEPTED else "",
                    replay_ms=dt, detail=verdict,
                ))
            if meta.get("test_avatar"):
                va_status, va_sat = run_vampire_sat(tptp, use_avatar=True)
                print(f"  Vampire(-av on):  {va_status} ({len(va_sat)} cl)")
                if va_status in ("Satisfiable", "CounterSatisfiable") and va_sat:
                    t0 = time.perf_counter()
                    rqm_av = check_regular_quotient_from_saturation(name, parsed_in, va_sat)
                    dt = (time.perf_counter() - t0) * 1000.0
                    verdict = rqm_av.get("cetta", "")
                    print(f"  Vampire(-av on)->AVATAR-Proj+DTA->CeTTa: {rqm_av}")
                    outcome = _classify_cetta_verdict(verdict, "(AcceptedRegularQuotientModel")
                else:
                    verdict = f"AvatarSatStatus({va_status})"
                    outcome = Outcome.TIMEOUT if "Timeout" in va_status else Outcome.UNKNOWN
                    dt = 0.0
                sb.add(ScoreRow(
                    problem_id=name, input_sha256=in_sha, run_id="vampire_avatar",
                    provenance="fresh_vampire_avatar", claim=Claim.MODEL_RECOVERED,
                    method="cetta_avatar_rqm_dta", outcome=outcome,
                    witness_id=f"{name}:avatar:rqm" if outcome == Outcome.ACCEPTED else "",
                    witness_sha256=sha256_str(verdict) if outcome == Outcome.ACCEPTED else "",
                    replay_ms=dt, detail=verdict,
                ))

        # Automatic Affine/Presburger synthesis (zero hardcoded cert strings)
        if meta.get("auto_affine"):
            required_claims.append((name, Claim.ALTERNATIVE_MODEL))
            t0 = time.perf_counter()
            aff_cert = synthesize_affine_certificate(parsed_in)
            if aff_cert is None:
                print("  Auto-Affine: DECLINED (not synthesized)")
                sb.add(ScoreRow(
                    problem_id=name, input_sha256=in_sha, run_id="auto_affine",
                    provenance="direct_synth", claim=Claim.ALTERNATIVE_MODEL,
                    method="cetta_affine_fol", outcome=Outcome.DECLINED,
                    detail="No small affine model found",
                ))
            else:
                aff_res = verify_affine_in_cetta(parsed_in, aff_cert)
                dt = (time.perf_counter() - t0) * 1000.0
                print(f"  Auto-Affine->CeTTa: {aff_res} | cert={aff_cert}")
                outcome = _classify_cetta_verdict(aff_res, "(AcceptedInfiniteAffineModel")
                sb.add(ScoreRow(
                    problem_id=name, input_sha256=in_sha, run_id="auto_affine",
                    provenance="direct_synth", claim=Claim.ALTERNATIVE_MODEL,
                    method="cetta_affine_fol", outcome=outcome,
                    witness_id=f"{name}:affine" if outcome == Outcome.ACCEPTED else "",
                    witness_sha256=sha256_str(aff_cert) if outcome == Outcome.ACCEPTED else "",
                    replay_ms=dt, cert_bytes=len(aff_cert.encode("utf-8")), detail=aff_res,
                ))

        # Automatic General Equational & Structural Infinity Obstructions (zero hardcoded strings)
        obs_certs = synthesize_obstructions(parsed_in)
        for idx_o, obs_cert in enumerate(obs_certs):
            t0 = time.perf_counter()
            obs_res = verify_obstruction_in_cetta(parsed_in, obs_cert)
            dt = (time.perf_counter() - t0) * 1000.0
            print(f"  Auto-Obstruction->CeTTa: {obs_res}")
            outcome = _classify_cetta_verdict(obs_res, "(CertifiedNoFiniteModel")
            sb.add(ScoreRow(
                problem_id=name, input_sha256=in_sha, run_id=f"auto_obs_{idx_o}",
                provenance="direct_synth", claim=Claim.NO_FINITE_MODEL,
                method="cetta_gobs", outcome=outcome,
                witness_id=f"{name}:obs:{idx_o}" if outcome == Outcome.ACCEPTED else "",
                witness_sha256=sha256_str(obs_cert) if outcome == Outcome.ACCEPTED else "",
                replay_ms=dt, cert_bytes=len(obs_cert.encode("utf-8")), detail=obs_res,
            ))

        print("-" * 96)

    # Strict scoring: any missing required claim or any rejected/checker-error row fails.
    misses = sb.positive_failures(required_claims)
    hard_errors = [r for r in sb.rows if r.outcome in (Outcome.REJECTED, Outcome.CHECKER_ERROR)]
    summary = sb.summary()
    print("SCOREBOARD SUMMARY:", summary)
    if misses:
        print("UNACCEPTED POSITIVE CLAIMS:")
        for pid, clm, seen in misses:
            print(f"  FAIL {pid} ({clm.value}): {seen}")
    if hard_errors:
        print("HARD CHECKER/REJECTION ERRORS:")
        for r in hard_errors:
            print(f"  ERR  {r.problem_id} ({r.method}): {r.outcome.value} — {r.detail}")
    total_failures = len(misses) + len(hard_errors)
    print(f"TOTAL BENCHMARKS: {len(BENCHMARKS)} | REQUIRED CLAIMS: {len(required_claims)} | FAILURES: {total_failures}")
    return 1 if total_failures else 0


if __name__ == "__main__":
    sys.exit(main())
