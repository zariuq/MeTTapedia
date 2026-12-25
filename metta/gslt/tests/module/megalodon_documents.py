"""The theorems of a Megalodon export as questions to the kernel that MegalodonComputation.module gives.

Each question is a program of its own, with the declarations that it needs."""

import re
import sys

sys.setrecursionlimit(100000)
TOKEN = re.compile('\\(|\\)|"[^"]*"|[^\\s()"]+')


def read(line):
    stack, out = ([], None)
    for t in TOKEN.findall(line):
        if t == '(':
            stack.append([])
        elif t == ')':
            x = tuple(stack.pop())
            if stack:
                stack[-1].append(x)
            else:
                out = x
        else:
            stack[-1].append(t[1:-1] if t[0] == '"' else int(t) if t.lstrip('-').isdigit() else t)
    return out


class Document:
    """What an export declares, in its order: types and values of constants, propositions, theorems with proofs"""

    def __init__(self, path):
        self.types, self.values, self.known, self.order, self.prims, self.heights = {}, {}, {}, {}, {}, {}
        self.theorems = []
        last = None
        for line in open(path, encoding='utf-8'):
            if not line.startswith(('(DEF ', '(PRIM ', '(PARAM ', '(AXIOM ', '(THM ', '(PROOF ')):
                continue
            r = read(line)
            if r[0] == 'PRIM':
                _, i, name, h, T, _ = r
                self.prims[i] = h
                self.types.setdefault(h, (0, T))
            elif r[0] == 'PARAM':
                _, name, h, n, T, _ = r
                self.types.setdefault(h, (n, T))
            elif r[0] == 'DEF':
                _, name, h, n, T, t, _ = r
                if h in self.types:
                    continue
                self.types[h] = (n, T)
                self.values[h] = t
                self.heights[h] = 1 + max([0] + [self.heights.get(c, 0) for c in self.constants(t)])
            elif r[0] == 'AXIOM':
                _, name, h, n, p, _ = r
                self.known.setdefault(h, (n, p))
            elif r[0] == 'THM':
                _, name, h, _, n, p, _ = r
                last = (name, h, n, p)
            else:
                assert r[1] == last[0]
                self.theorems.append((*last, r[2]))
                self.known.setdefault(last[1], last[2:])
        self.types.setdefault('Eps', (1, ('AR', ('AR', ('TPVAR', 0), ('PROP',)), ('TPVAR', 0))))

    def head(self, t):
        """the constant that a term with its types is, and the types"""
        args = []
        while t[0] == 'TPAP':
            args.append(t[2])
            t = t[1]
        if t[0] == 'TMH':
            return (t[1], args[::-1])
        if t[0] == 'PRIM':
            return ('Eps' if t[1] == 0 else self.prims[t[1]], args[::-1])
        return (None, args[::-1])

    def constants(self, t, out=None):
        out = set() if out is None else out
        if t[0] in ('TMH', 'TPAP', 'PRIM'):
            out.add(self.head(t)[0])
            return out
        for x in t[1:]:
            if isinstance(x, tuple):
                self.constants(x, out)
        return out

    def cited(self, d, out):
        if d[0] == 'KNOWN':
            out.add(d[1])
        for x in d[1:]:
            if isinstance(x, tuple):
                self.cited(x, out)
        return out


def instance(T, types):
    if T[0] == 'TPVAR':
        return types[T[1]]
    return ('AR', instance(T[1], types), instance(T[2], types)) if T[0] == 'AR' else T


class Writer:
    """terms with their types, as the program writes them"""

    def __init__(self, doc, variables):
        self.doc, self.variables, self.n = (doc, variables, 0)

    def new(self, letter):
        self.n += 1
        return f'{letter}{self.n}'

    def type(self, T):
        if T[0] == 'TPVAR':
            return self.variables[T[1]]
        if T[0] in ('SET', 'PROP'):
            return {'SET': '("Set")', 'PROP': '("Prop")'}[T[0]]
        return f'("Fun" {self.type(T[1])} {self.type(T[2])})'

    def term(self, t, ctx):
        """(text, type); ctx is a list of (name, type), the innermost last"""
        k = t[0]
        if k == 'DB':
            return ctx[-1 - t[1]]
        if k in ('TMH', 'TPAP', 'PRIM'):
            c, args = self.doc.head(t)
            n, T = self.doc.types[c]
            assert n == len(args), (c, n, len(args))
            return (f'("{c}"' + ''.join((' ' + self.type(a) for a in args)) + ')', instance(T, args))
        if k == 'AP':
            f, F = self.term(t[1], ctx)
            a, A = self.term(t[2], ctx)
            assert F[0] == 'AR' and F[1] == A, ('an argument of another type', F, A)
            return (f'("Ap" {self.type(F[1])} {self.type(F[2])} {f} {a})', F[2])
        if k == 'LAM':
            x = self.new('x')
            b, B = self.term(t[2], ctx + [(x, t[1])])
            return (f'("Lam" {self.type(t[1])} {self.type(B)} ({x}. {b}))', ('AR', t[1], B))
        if k == 'IMP':
            (p, P), (q, Q) = (self.term(t[1], ctx), self.term(t[2], ctx))
            assert P == Q == ('PROP',)
            return (f'("Imp" {p} {q})', ('PROP',))
        if k == 'ALL':
            x = self.new('x')
            b, B = self.term(t[2], ctx + [(x, t[1])])
            assert B == ('PROP',)
            return (f'("All" {self.type(t[1])} ({x}. {b}))', B)
        raise ValueError(k)

    def proof(self, d, ctx, hyps):
        k = d[0]
        if k == 'HYP':
            return hyps[-1 - d[1]]
        if k in ('KNOWN', 'PTPAP'):
            args = []
            while d[0] == 'PTPAP':
                args.append(d[2])
                d = d[1]
            assert d[0] == 'KNOWN'
            return f'("k{d[1]}"' + ''.join((' ' + self.type(a) for a in args[::-1])) + ')'
        if k == 'PTMAP':
            a, A = self.term(d[2], ctx)
            return f'("PTmAp" {self.type(A)} {self.proof(d[1], ctx, hyps)} {a})'
        if k == 'PPFAP':
            return f'("PPfAp" {self.proof(d[1], ctx, hyps)} {self.proof(d[2], ctx, hyps)})'
        if k == 'PLAM':
            h = self.new('h')
            return f'("PLam" {self.term(d[1], ctx)[0]} ({h}. {self.proof(d[2], ctx, hyps + [h])}))'
        if k == 'TLAM':
            x = self.new('x')
            return f'("TLam" {self.type(d[1])} ({x}. {self.proof(d[2], ctx + [(x, d[1])], hyps)}))'
        raise ValueError(k)


def declared(sort, label, n, body):
    """a constructor with N types as parameters"""
    names = [f'A{i}' for i in range(n)]
    text = f'(result {body(names)})'
    for a in reversed(names):
        text = f'(Pi "Sort" ({a}. {text}))'
    return f'(telescope "{label}" {text})' if n else f'(result-sort "{label}" {body(names)})'


def program(doc, page, theorem, statement=None, budget=1000000):
    """The program that asks whether the proof of a theorem proves its statement, or the statement given"""
    name, h, n, p, d = theorem
    p = statement or p
    need, todo, cited = (set(), set(), doc.cited(d, set()))

    def of_proof(d):
        for x in d[1:]:
            if isinstance(x, tuple):
                if x[0] in ('AP', 'LAM', 'IMP', 'ALL', 'TMH', 'TPAP', 'PRIM'):
                    doc.constants(x, todo)
                elif d[0] not in ('TPAP',) and x[0] not in ('SET', 'PROP', 'AR', 'TPVAR', 'DB'):
                    of_proof(x)
    of_proof(d)
    doc.constants(p, todo)
    for k in cited:
        doc.constants(doc.known[k][1], todo)
    while todo:
        c = todo.pop()
        if c in need:
            continue
        need.add(c)
        if c in doc.values:
            todo |= doc.constants(doc.values[c]) - need
    signature, facts = ([], [])
    given = lambda n: ' '.join((f'($A{i} "Sort")' for i in range(n)))
    for c in doc.types:
        if c not in need:
            continue
        m, T = doc.types[c]
        signature.append(declared('A', c, m, lambda names: Writer(doc, names).type(T)))
        if c in doc.values:
            v = [f'$A{i}' for i in range(m)]
            w = Writer(doc, v)
            t, U = w.term(doc.values[c], [])
            assert U == T, c
            left = f'("{c}"' + ''.join((' ' + a for a in v)) + ')'
            facts.append(f'(infer d{c} ({given(m)}) --- (stands {w.type(T)} {left} {t}))')
            k = '("Ground")'
            for _ in range(doc.heights[c]):
                k = f'("Above" {k})'
            facts.append(f'(infer h{c} ({given(m)}) --- (height {w.type(T)} {left} {k}))')
    for k in cited:
        m, q = doc.known[k]
        signature.append(declared('Proof', 'k' + k, m, lambda names: '"Proof"'))
        v = [f'$A{i}' for i in range(m)]
        known = ' '.join([f'"k{k}"', *v])
        facts.append(f'(infer k{k} ({given(m)}) --- (shown ({known}) {Writer(doc, v).term(q, [])[0]}))')
    v = [f'$B{i}' for i in range(n)]
    w = Writer(doc, v)
    goal = f'(checks {w.proof(d, [], [])} {w.term(p, [])[0]})'
    for a in reversed(v):
        goal = f'(fresh ({a} "Sort") {goal})'
    page = page.replace('(object-signature)\n', '\n'.join(signature) + '\n(object-signature)\n', 1)
    page = page.replace('(mode shown ', '(mode question (in $n) (out) (first))\n(mode shown ', 1)
    question = [f'(infer Goal0 {goal} --- (question 0))', f'(budget {budget})', '(query question 0)', '']
    return page + '\n'.join([f.replace(' () ---', ' ---') for f in facts] + question)
