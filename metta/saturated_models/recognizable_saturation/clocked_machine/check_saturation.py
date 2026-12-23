"""Check the selected overlaps of three fixed hand presentations, not Vampire output."""
import argparse
import hashlib
import itertools
from pathlib import Path
import re


cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("problem", type=Path)
cli.add_argument("--other-selection", action="store_true", help="negative control: select E's first literal")
args = cli.parse_args()
data = args.problem.read_bytes()
if hashlib.sha256(data).hexdigest() not in {
    "f235f547ee52fa0a692c161f59102d2d46271ae084f98ea5aa45887104790425",
    "9d785af8186465aa5cd90fbf1effdcfa32f7a16647ef53e5c8950ac2b74db41c",
    "0c5df32ff1db522766d9de398456dad066222df5bfd690295f5458b8b90fbe9f",
}:
    cli.error("not a supported clocked-machine fixture")


def parse(s):
    tok = re.findall(r'[A-Za-z0-9]+|\(|\)|,', s); i = [0]
    def t():
        f = tok[i[0]]; i[0] += 1
        if i[0] < len(tok) and tok[i[0]] == '(':
            i[0] += 1; a = [t()]
            while tok[i[0]] == ',': i[0] += 1; a.append(t())
            i[0] += 1; return (f, *a)
        return f if f[0].isupper() else (f,)
    return t()
isv = lambda t: isinstance(t, str)
def sub(t, s):
    if isv(t): return sub(s[t], s) if t in s else t
    return (t[0], *(sub(x, s) for x in t[1:]))
def occ(v, t, s):
    t = sub(t, s); return t == v if isv(t) else any(occ(v, x, s) for x in t[1:])
def unify(a, b, s):
    s = dict(s); st = [(a, b)]
    while st:
        x, y = st.pop(); x, y = sub(x, s), sub(y, s)
        if x == y: continue
        if isv(x) or isv(y):
            if not isv(x): x, y = y, x
            if occ(x, y, s): return None
            s[x] = y
        elif x[0] != y[0] or len(x) != len(y): return None
        else: st += list(zip(x[1:], y[1:]))
    return s
def match(p, t, s):
    if isv(p):
        if p in s: return s if s[p] == t else None
        return {**s, p: t}
    if isv(t) or p[0] != t[0] or len(p) != len(t): return None
    for a, b in zip(p[1:], t[1:]):
        s = match(a, b, s)
        if s is None: return None
    return s
PREC = {f: i for i, f in enumerate(['l', 'z', 'h0', 'h1', 'p', 'c', 'o', 'qa', 'qb', 'qc', 's', 'step', 'run'])}
def gt(a, b):  # LPO, left-to-right
    if a == b or isv(a): return False
    if isv(b): return any(x == b or gt(x, b) for x in a[1:])
    if any(x == b or gt(x, b) for x in a[1:]): return True
    if a[0] != b[0]: return PREC[a[0]] > PREC[b[0]] and all(gt(a, y) for y in b[1:])
    for x, y in zip(a[1:], b[1:]):
        if x != y: return gt(x, y) and all(gt(a, w) for w in b[1:])
    return False
rename = lambda C, k: [(pos, sub_all(l, k), sub_all(r, k)) for pos, l, r in C]
def sub_all(t, k): return None if t is None else t + '_' + k if isv(t) else (t[0], *(sub_all(x, k) for x in t[1:]))
lines = data.decode().splitlines()
units, neg, sepc = [], [], []
for ln in lines:
    m = re.match(r'cnf\((\w+),axiom, ?(.*)\)\.$', ln) or re.match(r'cnf\((\w+), ?axiom, ?(.*)\)\.$', ln)
    if not m:
        if not ln.strip() or ln.startswith("%"): continue
        cli.error("unparsed clause: " + ln)
    lits = []
    for q in m.group(2).split('|'):
        q = q.strip()
        if '!=' in q: a, b = q.split('!='); lits.append((False, parse(a), parse(b)))
        elif '=' in q: a, b = q.split('='); lits.append((True, parse(a), parse(b)))
        else: lits.append((not q.startswith('~'), parse(q.lstrip('~')), None))
    (sepc if any(r is None for _, _, r in lits) else units if lits[0][0] else neg).append((m.group(1), lits))
eqs = [(n, C[0][1], C[0][2]) for n, C in units]
if not all(gt(l, r) for _, l, r in eqs):
    cli.error("non-oriented rule")
# Derive both extra clauses from the supplied premises before checking closure.
(c1n, c1), (c2n, c2) = sepc
left, right = rename(c1, 'sepL'), rename(c2, 'sepR')
A, = [x for x in left if x[2] is None]
B, = [x for x in right if x[2] is None]
sigma = unify(A[1], B[1], {})
if not A[0] or B[0] or sigma is None or not all(isv(x[1][1]) for x in (A, B)):
    cli.error("invalid separator resolution")
resolvent = [(q, sub(x, sigma), sub(y, sigma)) for q, x, y in left + right if y is not None]
_, lhs, rhs = next(r for r in eqs if r[0] == "runs")
theta = unify(lhs, resolvent[0][1], {})
if theta is None:
    cli.error("clock rule does not overlap R0")
shifted = [(p, sub(rhs if i == 0 else x, theta), sub(y, theta))
           for i, (p, x, y) in enumerate(resolvent)]
derived = [("R0", rename(resolvent, "base")), ("E", rename(shifted, "shift"))]
selected = {"R0": 0, "E": 0 if args.other_selection else 1}
dist = (('h0',), ('h1',))
def subterms(t, path=()):
    yield path, t
    if not isv(t):
        for i, x in enumerate(t[1:], 1): yield from subterms(x, path + (i,))
def put(t, path, u): return u if not path else (*t[:path[0]], put(t[path[0]], path[1:], u), *t[path[0] + 1:])
def nf(t):
    while True:
        for path, u in subterms(t):
            if isv(u): continue
            for _, l, r in eqs:
                s = match(l, u, {})
                if s is not None: t = put(t, path, simsub(r, s)); break
            else: continue
            break
        else: return t
def simsub(t, s): return s.get(t, t) if isv(t) else (t[0], *(simsub(x, s) for x in t[1:]))
def simplify(C):
    C = [(p, nf(l), nf(r)) for p, l, r in C]
    while True:
        for i, (p, l, r) in enumerate(C):
            if not p and l == r: C = C[:i] + C[i + 1:]; break
            if not p and (isv(l) or isv(r)):
                v, t = (l, r) if isv(l) else (r, l)
                if not occ(v, t, {}): C = [(q, nf(simsub(a, {v: t})), nf(simsub(b, {v: t}))) for q, a, b in C[:i] + C[i + 1:]]; break
        else: return C
def subsumes(D, C, s=None):
    s = s or {}
    if not D: return True
    p, l, r = D[0]
    for i, (q, a, b) in enumerate(C):
        if p == q:
            for x, y in ((a, b), (b, a)):
                s1 = match(l, x, s); s1 = match(r, y, s1) if s1 is not None else None
                if s1 is not None and subsumes(D[1:], C[:i] + C[i+1:], s1): return True
    return False
def redundant(C):
    C = simplify(C)
    if not C: return None, C
    for p, l, r in C:
        if p and l == r: return 'tautology', C
        if not p and {l, r} == set(dist) and any({D[0][1], D[0][2]} == set(dist) for _, D in neg if len(D) == 1): return 'contains the axiom h0 != h1', C
    for n, D in derived + neg:
        if subsumes(D, C): return 'subsumed by ' + n, C
    return False, C
bad = 0; n = 0
def check(what, C):
    global bad, n
    n += 1; why, D = redundant(C)
    if not why: bad += 1
    if not why or not what.startswith('unit'): print(f'  {what:34s} -> {why or "NOT REDUNDANT: " + str(D)}')
for (a, la, ra), (b, lb, rb) in itertools.product(eqs, eqs):        # critical pairs of the equations
    l1, r1 = sub_all(la, '1'), sub_all(ra, '1'); l2, r2 = sub_all(lb, '2'), sub_all(rb, '2')
    for path, u in subterms(l2):
        if isv(u) or (a == b and not path): continue
        s = unify(l1, u, {})
        if s is None: continue
        n += 1
        if nf(sub(put(l2, path, r1), s)) != nf(sub(r2, s)): bad += 1; print('  critical pair fails', a, b)
for name, C in derived + neg:                                          # superposition into negative literals
    i = selected.get(name, 0); p, l, r = C[i]
    for a, la, ra in eqs:
        l1, r1 = sub_all(la, '1'), sub_all(ra, '1')
        for path, u in subterms(l):
            if isv(u): continue
            s = unify(l1, u, {})
            if s is None: continue
            D = [(q, sub(x, s), sub(y, s)) for q, x, y in C]; D[i] = (False, sub(put(l, path, r1), s), sub(r, s))
            check(f'{a} into {name}', D)
    s = unify(l, r, {})
    if s is not None: check(f'equality resolution on {name}', [(q, sub(x, s), sub(y, s)) for j, (q, x, y) in enumerate(C) if j != i])
check('c1 with c2 on sep', resolvent)
print(f'{args.problem.name}: {len(eqs)} equations, {n} inferences checked, not redundant: {bad}')
raise SystemExit(1 if bad else 0)
