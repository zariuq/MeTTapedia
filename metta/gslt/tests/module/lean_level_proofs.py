"""Write proofs that two universe levels are equal, for the theory LevelEquality of LeanLevelEquality.module.

A level is ('zero',), ('succ', l), ('max', l, m), ('imax', l, m) or ('par', name). `prove(l, m)` is the
text of a proof, or None when the two differ for some values of the parameters. In that text a parameter u
is the variable `u`, and its declaration is the variable `h_u`.

A level without imax has a normal form: its summands u + k, at most one for each parameter and in order,
and before them a number, where no other summand is as large for all values. A level with imax is zero, or
the maximum of both sides, as soon as the side that decides is known to be zero or positive. So a parameter
is split into the cases 0 and u + 1 only where an imax depends on it.
"""

import itertools

zero = ('zero',)
NAMES = {'zero': 'Zero', 'succ': 'Succ', 'max': 'Max', 'imax': 'IMax'}


def succ(l): return ('succ', l)
def larger(l, m): return ('max', l, m)
def imax(l, m): return ('imax', l, m)
def par(u): return ('par', u)


def text(l):
    if l[0] == 'par':
        return l[1]
    return f'("lean:{l[0]}"' + ''.join(' ' + text(x) for x in l[1:]) + ')'


def proof(label, *parts):
    return f'("proof:{label}"' + ''.join(' ' + part for part in parts) + ')'


def itself(l):
    """The proof that a level equals itself."""
    if l[0] == 'par':
        return 'h_' + l[1]
    return proof(NAMES[l[0]], *map(itself, l[1:]))


def value(l, at):
    """The number that a level is when the parameters have the values `at`."""
    if l[0] == 'par':
        return at[l[1]]
    parts = [value(x, at) for x in l[1:]]
    if l[0] == 'zero':
        return 0
    if l[0] == 'succ':
        return parts[0] + 1
    return max(parts) if l[0] == 'max' or parts[1] else 0


def params(l):
    return {l[1]} if l[0] == 'par' else set().union(*map(params, l[1:]))


def replace(l, u, by):
    if l[0] == 'par':
        return by if l[1] == u else l
    return (l[0], *(replace(x, u, by) for x in l[1:]))


# An equation is its left side, its right side and a proof.

def same(l): return l, l, itself(l)


def back(e): return e if e[0] == e[1] else (e[1], e[0], proof('LevelSymm', e[2]))


def chain(*equations):
    first, *rest = equations
    for e in rest:
        assert first[1] == e[0], (first[1], e[0])
        if first[0] == first[1]:
            first = e
        elif e[0] != e[1]:
            first = first[0], e[1], proof('LevelTrans', first[2], e[2])
    return first


def under(kind, *equations):
    return ((kind, *(e[0] for e in equations)), (kind, *(e[1] for e in equations)),
            proof(NAMES[kind], *(e[2] for e in equations)))


def law(name, left, right, *levels): return left, right, proof(name, *map(itself, levels))
def max_zero(l): return law('MaxZero', larger(l, zero), l, l)
def max_self(l): return law('MaxSelf', larger(l, l), l, l)
def max_swap(l, m): return law('MaxSwap', larger(l, m), larger(m, l), l, m)
def succ_above(l): return law('SuccAbove', larger(l, succ(l)), succ(l), l)
def imax_zero(l): return law('IMaxZero', imax(l, zero), zero, l)
def imax_succ(l, m): return law('IMaxSucc', imax(l, succ(m)), larger(l, succ(m)), l, m)


def regroup(l, m, n):
    return law('MaxRegroup', larger(larger(l, m), n), larger(l, larger(m, n)), l, m, n)


def succ_max(l, m):
    return law('SuccMax', succ(larger(l, m)), larger(succ(l), succ(m)), l, m)


# A summand is (k, u) for u + k, and (k, None) for the number k.

def summand(a):
    l = par(a[1]) if a[1] else zero
    for _ in range(a[0]):
        l = succ(l)
    return l


def maximum(summands):
    if not summands:
        return zero
    first, *rest = summands
    return larger(summand(first), maximum(rest)) if rest else summand(first)


def covers(b, a):
    """Is a at most b for all values of the parameters?"""
    return a[0] <= b[0] and (a[1] is None or a[1] == b[1])


def covered(a, b):
    """max a b = b, for a summand b that covers a."""
    if a == b:
        return max_self(summand(a))
    if a[0]:
        x, y = (a[0] - 1, a[1]), (b[0] - 1, b[1])
        return chain(back(succ_max(summand(x), summand(y))), under('succ', covered(x, y)))
    if a[1] is None:
        return chain(max_swap(zero, summand(b)), max_zero(summand(b)))
    l, below = summand(a), (b[0] - 1, b[1])
    step = succ_above(summand(below))
    if below == a:
        return step
    return chain(under('max', same(l), back(step)), back(regroup(l, summand(below), summand(b))),
                 under('max', covered(a, below), same(summand(b))), step)


def insert(a, summands):
    """The summands of max a (maximum summands), and the equation that says so."""
    A = summand(a)
    if not summands:
        return [a], max_zero(A)
    b, *rest = summands
    B, others = summand(b), maximum(rest)

    def first_two(equation):
        """max a (max b others) = max x others, from max a b = x."""
        return chain(back(regroup(A, B, others)), under('max', equation, same(others))) if rest else equation

    if covers(b, a):
        return summands, first_two(covered(a, b))
    if covers(a, b):
        found = first_two(chain(max_swap(A, B), covered(b, a)))
        if not rest:
            return [a], found
        out, equation = insert(a, rest)
        return out, chain(found, equation)
    if a[1] is None:
        here = not any(covers(c, a) for c in rest)
    else:
        here = b[1] is not None and a[1] < b[1]
    if here:
        return [a, *summands], same(larger(A, maximum(summands)))
    if not rest:
        return [b, a], max_swap(A, B)
    out, equation = insert(a, rest)
    return [b, *out], chain(first_two(max_swap(A, B)), regroup(B, A, others), under('max', same(B), equation))


def merge(s, t):
    """The summands of the maximum of two maxima."""
    if not s:
        return t, chain(max_swap(zero, maximum(t)), max_zero(maximum(t)))
    if not t:
        return s, max_zero(maximum(s))
    first, *rest = s
    if not rest:
        return insert(first, t)
    A = summand(first)
    inner, joined = merge(rest, t)
    out, inserted = insert(first, inner)
    return out, chain(regroup(A, maximum(rest), maximum(t)), under('max', same(A), joined), inserted)


def raised(summands):
    """The summands of the successor of a maximum."""
    if not summands:
        return [(1, None)], same(succ(zero))
    first, *rest = summands
    up = (first[0] + 1, first[1])
    if not rest:
        return [up], same(summand(up))
    others, equation = raised(rest)
    return [up, *others], chain(succ_max(summand(first), maximum(rest)),
                                under('max', same(summand(up)), equation))


class Undecided(Exception):
    """An imax depends on whether this parameter is zero."""


def normal(l):
    """The summands of a level, and the equation between the level and their maximum."""
    kind = l[0]
    if kind == 'zero':
        return [], same(zero)
    if kind == 'par':
        return [(0, l[1])], same(l)
    if kind == 'succ':
        inner, equation = normal(l[1])
        out, up = raised(inner)
        return out, chain(under('succ', equation), up)
    right, second = normal(l[2])
    if kind == 'max':
        left, first = normal(l[1])
        whole = under('max', first, second)
    else:
        if not right:
            return [], chain(under('imax', same(l[1]), second), imax_zero(l[1]))
        for k, u in right:
            if not k:
                raise Undecided(u)
        # The side is a successor: of the same summands, each lower by one.
        lower = [(k - 1, u) for k, u in right]
        if len(lower) > 1 and lower[0] == (0, None):
            lower = lower[1:]
        up, equation = raised(lower)
        if up != right:
            raise Undecided(right[1][1])
        left, first = normal(l[1])
        whole = chain(under('imax', first, chain(second, back(equation))),
                      imax_succ(maximum(left), maximum(lower)),
                      under('max', same(maximum(left)), equation))
    out, joined = merge(left, right)
    return out, chain(whole, joined)


fresh = itertools.count()


def prove(l, m):
    if l == m:
        return itself(l)
    try:
        (s, left), (t, right) = normal(l), normal(m)
    except Undecided as case:
        u = case.args[0]
        v = f'{u.split("_")[0]}_{next(fresh)}'
        at_zero = prove(replace(l, u, zero), replace(m, u, zero))
        above = at_zero and prove(replace(l, u, succ(par(v))), replace(m, u, succ(par(v))))
        if not above:
            return None
        x = f'x_{next(fresh)}'
        def function(k): return f'({x}. {text(replace(k, u, par(x)))})'
        return proof('LevelCases', function(l), function(m), 'h_' + u, at_zero, f'({v}. (h_{v}. {above}))')
    return chain(left, back(right))[2] if s == t else None


def equal(l, m, top=4):
    """Are the levels equal for all values of the parameters below `top`?"""
    names = sorted(params(l) | params(m))
    return all(value(l, dict(zip(names, values))) == value(m, dict(zip(names, values)))
               for values in itertools.product(range(top), repeat=len(names)))
