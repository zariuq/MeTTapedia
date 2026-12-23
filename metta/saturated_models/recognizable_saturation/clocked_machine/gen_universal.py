"""The 18 rules of Turing.ToPartrec (transcribed from mL/mR in EqFreeNoComputableModel.lean),
as step rules of a clocked run, plus the two separation clauses."""
def V(i): return 'X%d' % i
L = 'l'
def P(a, b): return f'p({a},{b})'
t0, t1, t2, t3, t4 = L, P(L, L), P(L, P(L, L)), P(P(L, L), L), P(P(L, L), P(L, L))
suc = lambda a: P(L, a)
cons = P
N = lambda c, k, v: P(t0, P(c, P(k, v)))
R = lambda k, v: P(t1, P(k, v))
Zero, Succ, Tail = P(t0, t0), P(t0, t1), P(t0, t2)
CC = lambda f, fs: P(t1, P(f, fs)); CComp = lambda f, g: P(t2, P(f, g))
CCase = lambda f, g: P(t3, P(f, g)); CFix = lambda f: P(t4, f)
Halt = t0
K1 = lambda fs, a, k: P(t1, P(fs, P(a, k))); K2 = lambda ns, k: P(t2, P(ns, k))
KComp = lambda f, k: P(t3, P(f, k)); KFix = lambda f, k: P(t4, P(f, k))
v = V
mL = [N(Zero, v(2), v(3)), N(Succ, v(2), L), N(Succ, v(2), cons(v(4), v(3))), N(Tail, v(2), L),
      N(Tail, v(2), cons(v(4), v(3))), N(CC(v(0), v(1)), v(2), v(3)), N(CComp(v(0), v(1)), v(2), v(3)),
      N(CCase(v(0), v(1)), v(2), L), N(CCase(v(0), v(1)), v(2), cons(L, v(3))),
      N(CCase(v(0), v(1)), v(2), cons(suc(v(5)), v(3))), N(CFix(v(0)), v(2), v(3)),
      R(K1(v(1), v(6), v(2)), v(3)), R(K2(L, v(2)), v(3)), R(K2(cons(v(4), v(6)), v(2)), v(3)),
      R(KComp(v(0), v(2)), v(3)), R(KFix(v(0), v(2)), L), R(KFix(v(0), v(2)), cons(L, v(3))),
      R(KFix(v(0), v(2)), cons(suc(v(5)), v(3)))]
mR = [R(v(2), cons(L, v(3))), R(v(2), cons(suc(L), L)), R(v(2), cons(suc(v(4)), L)), R(v(2), L),
      R(v(2), v(3)), N(v(0), K1(v(1), v(3), v(2)), v(3)), N(v(1), KComp(v(0), v(2)), v(3)),
      N(v(0), v(2), L), N(v(0), v(2), v(3)), N(v(1), v(2), cons(v(5), v(3))),
      N(v(0), KFix(v(0), v(2)), v(3)), N(v(1), K2(v(3), v(2)), v(6)), R(v(2), cons(L, v(3))),
      R(v(2), cons(v(4), v(3))), N(v(0), v(2), v(3)), R(v(2), L), R(v(2), v(3)),
      N(v(0), KFix(v(0), v(2)), v(3))]
if len(mL) != 18 or len(mR) != 18:
    raise ValueError('incomplete transition list')
out = ['cnf(run0,axiom, run(z,C) = C).', 'cnf(runs,axiom, run(s(T),C) = run(T,step(C))).',
       'cnf(runh0,axiom, run(T,h0) = h0).', 'cnf(runh1,axiom, run(T,h1) = h1).',
       'cnf(st0,axiom, step(h0) = h0).', 'cnf(st1,axiom, step(h1) = h1).']
out += [f'cnf(m{i},axiom, step({a}) = {b}).' for i, (a, b) in enumerate(zip(mL, mR))]
bl = lambda xs: L if not xs else P(xs[0], bl(xs[1:]))
out += [f'cnf(halt0,axiom, step({R(Halt, bl([L]))}) = h0).', f'cnf(halt1,axiom, step({R(Halt, bl([P(L, L)]))}) = h1).',
        'cnf(dist,axiom, h0 != h1).', 'cnf(c1,axiom, run(T,C) != h0 | sep(C)).', 'cnf(c2,axiom, run(T,C) != h1 | ~sep(C)).']
def render():
    return '\n'.join(out) + '\n'


if __name__ == '__main__':
    import argparse
    from pathlib import Path
    cli = argparse.ArgumentParser()
    cli.add_argument('path', type=Path, nargs='?', default=Path(__file__).with_name('universal.p'))
    cli.add_argument('--check', action='store_true')
    args = cli.parse_args()
    if args.check:
        if args.path.read_bytes() != render().encode():
            cli.error('input differs from the generated machine')
    else:
        with args.path.open('x') as stream:
            stream.write(render())
    print(len(out), 'clauses')
