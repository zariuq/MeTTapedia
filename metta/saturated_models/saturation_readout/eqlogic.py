"""Terms, orders, rewriting, critical pairs and narrowing.

Terms are those of tptp.py: a variable is a str, an application a tuple (symbol, *arguments).

The narrowing search computes a set of unifiers modulo a convergent rewrite system R that covers every
solution. Every element of the model R generates (the quotient of the closed terms) has an R-normal value, so
it is enough to cover the solutions with normal values. This is Hullot's theorem (CADE 1980) with two
shortcuts. Goals are normalized between steps. A step that makes the value of a tracked variable reducible is
dropped; a variable is tracked while its value equals the solution's value as a term, not only modulo R, so
eliminating x = t with a symbol in t that a rule can rewrite releases every variable whose value contains x.
The search reports a branch it did not finish within its bound instead of guessing.
"""
from itertools import count

# ----------------------------------------------------------------------------------------------- terms


def is_var(t):
    return isinstance(t, str)


def variables(t, acc=None):
    acc = [] if acc is None else acc
    if is_var(t):
        if t not in acc:
            acc.append(t)
    else:
        for a in t[1:]:
            variables(a, acc)
    return acc


def size(t):
    return 1 if is_var(t) else 1 + sum(size(a) for a in t[1:])


def subst(t, s):
    if is_var(t):
        return s.get(t, t)
    if len(t) == 1:
        return t
    return (t[0], *(subst(a, s) for a in t[1:]))


def compose(s, r):
    """The substitution: first s, then r."""
    out = {x: subst(v, r) for x, v in s.items()}
    for x, v in r.items():
        out.setdefault(x, v)
    return {x: v for x, v in out.items() if v != x}


def positions(t, path=()):
    """Non-variable positions with their subterms, outermost first."""
    if is_var(t):
        return
    yield path, t
    for i, a in enumerate(t[1:], 1):
        yield from positions(a, path + (i,))


def at(t, path):
    for i in path:
        t = t[i]
    return t


def replace(t, path, new):
    if not path:
        return new
    i = path[0]
    return (*t[:i], replace(t[i], path[1:], new), *t[i + 1:])


def occurs(x, t):
    return t == x if is_var(t) else any(occurs(x, a) for a in t[1:])


def unify_all(pairs, s=None):
    """Most general unifier of a list of pairs (idempotent, as a dict), or None."""
    s = dict(s or {})
    todo = list(pairs)
    while todo:
        a, b = todo.pop()
        a, b = subst(a, s), subst(b, s)
        if a == b:
            continue
        if not is_var(a) and is_var(b):
            a, b = b, a
        if is_var(a):
            if occurs(a, b):
                return None
            s = {x: subst(v, {a: b}) for x, v in s.items()}
            s[a] = b
        elif a[0] != b[0] or len(a) != len(b):
            return None
        else:
            todo.extend(zip(a[1:], b[1:]))
    return s


def match(pattern, t, s=None):
    """A substitution with pattern s = t (t may contain variables, treated as constants), or None."""
    s = dict(s or {})
    todo = [(pattern, t)]
    while todo:
        p, u = todo.pop()
        if is_var(p):
            if p in s:
                if s[p] != u:
                    return None
            else:
                s[p] = u
        elif is_var(u) or p[0] != u[0] or len(p) != len(u):
            return None
        else:
            todo.extend(zip(p[1:], u[1:]))
    return s


_fresh = count()


def rename(t, s):
    """Rename the variables of t apart, extending the renaming s."""
    if is_var(t):
        if t not in s:
            s[t] = f"_{t}_{next(_fresh)}"
        return s[t]
    return (t[0], *(rename(a, s) for a in t[1:]))


def canonical(t, s=None):
    """Rename variables to V0, V1, ... in order of first occurrence."""
    s = {} if s is None else s
    if is_var(t):
        if t not in s:
            s[t] = f"V{len(s)}"
        return s[t]
    return (t[0], *(canonical(a, s) for a in t[1:]))


# ----------------------------------------------------------------------------------------------- orders


class LPO:
    """Lexicographic path order for a precedence: rank[f] > rank[g] means f is bigger."""

    def __init__(self, rank):
        self.rank = dict(rank)

    def describe(self):
        return {"order": "lpo", "precedence": sorted(self.rank, key=lambda f: -self.rank[f])}

    def gt(self, s, t):
        if is_var(s):
            return False
        if is_var(t):
            return s != t and occurs(t, s)
        if any(a == t or self.gt(a, t) for a in s[1:]):
            return True
        f, g = s[0], t[0]
        rf, rg = self.rank.get(f, -1), self.rank.get(g, -1)
        if f == g and len(s) == len(t):
            if not all(self.gt(s, b) for b in t[1:]):
                return False
            for a, b in zip(s[1:], t[1:]):
                if a != b:
                    return self.gt(a, b)
            return False
        if f != g and rf > rg:
            return all(self.gt(s, b) for b in t[1:])
        return False


class KBO:
    """Knuth-Bendix order: positive weights, variable weight w0 > 0, precedence rank."""

    def __init__(self, weight, rank, w0=1):
        self.weight, self.rank, self.w0 = dict(weight), dict(rank), w0
        if w0 <= 0 or any(w < w0 for w in self.weight.values()):
            raise ValueError("KBO here needs every weight at least the variable weight, which is positive")

    def describe(self):
        return {"order": "kbo", "weights": self.weight, "variable weight": self.w0,
                "precedence": sorted(self.rank, key=lambda f: -self.rank[f])}

    def w(self, t):
        return self.w0 if is_var(t) else self.weight.get(t[0], 1) + sum(self.w(a) for a in t[1:])

    def vars_ok(self, s, t):
        cs, ct = {}, {}
        for x in var_list(s):
            cs[x] = cs.get(x, 0) + 1
        for x in var_list(t):
            ct[x] = ct.get(x, 0) + 1
        return all(cs.get(x, 0) >= n for x, n in ct.items())

    def gt(self, s, t):
        if is_var(s) or not self.vars_ok(s, t):
            return False
        if is_var(t):
            return occurs(t, s)
        ws, wt = self.w(s), self.w(t)
        if ws != wt:
            return ws > wt
        rf, rg = self.rank.get(s[0], -1), self.rank.get(t[0], -1)
        if s[0] != t[0]:
            return rf > rg
        for a, b in zip(s[1:], t[1:]):
            if a != b:
                return self.gt(a, b)
        return False


def var_list(t):
    if is_var(t):
        yield t
    else:
        for a in t[1:]:
            yield from var_list(a)


def signature(terms):
    sig = {}
    for t in terms:
        for _, u in positions(t):
            sig[u[0]] = len(u) - 1
    return sig


# ----------------------------------------------------------------------------------------------- rewriting


class TRS:
    """A finite rewrite system; rules are (left, right) with every variable of right in left."""

    def __init__(self, rules):
        self.rules = [(l, r) for l, r in rules]
        for l, r in self.rules:
            if is_var(l) or not set(variables(r)) <= set(variables(l)):
                raise ValueError(f"not a rewrite rule: {l} -> {r}")
        self.index = {}
        for l, r in self.rules:
            self.index.setdefault((l[0], len(l)), []).append((l, r))
        self.memo = {}

    def step_root(self, t):
        for l, r in self.index.get((t[0], len(t)), ()):
            s = match(l, t)
            if s is not None:
                return subst(r, s)
        return None

    def normal(self, t):
        """Innermost normal form (variables count as constants)."""
        if is_var(t):
            return t
        hit = self.memo.get(t)
        if hit is not None:
            return hit
        u = t if len(t) == 1 else (t[0], *(self.normal(a) for a in t[1:]))
        while True:
            v = self.step_root(u)
            if v is None:
                break
            u = self.normal(v)
            break
        if len(self.memo) < 2_000_000:
            self.memo[t] = u
        return u

    def reducible(self, t):
        return any(self.step_root(u) is not None for _, u in positions(t))

    def critical_pairs(self):
        """(rule index i, rule index j, position, peak, left, right) for all overlaps of j into i."""
        out = []
        for i, (l1, r1) in enumerate(self.rules):
            for j, (l2, r2) in enumerate(self.rules):
                ren = {}
                l2r, r2r = rename(l2, ren), rename(r2, ren)
                for p, u in positions(l1):
                    if not p and i == j:
                        continue
                    s = unify_all([(u, l2r)])
                    if s is None:
                        continue
                    peak = subst(l1, s)
                    out.append((i, j, p, peak, subst(r1, s), subst(replace(l1, p, r2r), s)))
        return out

    def joinable_pairs(self):
        bad = []
        for i, j, p, peak, a, b in self.critical_pairs():
            if self.normal(a) != self.normal(b):
                bad.append((i, j, p, peak, a, b))
        return bad


def orient(equations, order):
    """Rules oriented by the order, or None if some equation is not oriented."""
    rules = []
    for s, t in equations:
        if order.gt(s, t):
            rules.append((s, t))
        elif order.gt(t, s):
            rules.append((t, s))
        elif s != t:
            return None
    return rules


def complete(equations, order, limit=400):
    """Knuth-Bendix completion. Returns (rules, log) or None. log records how each new rule arose."""
    rules, log, todo = [], [], [(s, t, ("input", k)) for k, (s, t) in enumerate(equations)]
    while todo:
        if len(rules) > limit:
            return None
        s, t, why = todo.pop(0)
        trs = TRS(rules)
        s, t = trs.normal(s), trs.normal(t)
        if s == t:
            continue
        if order.gt(s, t):
            rule = (s, t)
        elif order.gt(t, s):
            rule = (t, s)
        else:
            return None
        rules.append(rule)
        log.append({"rule": len(rules) - 1, "from": why})
        trs = TRS(rules)
        k = len(rules) - 1
        for i, j, p, peak, a, b in trs.critical_pairs():
            if k in (i, j):
                todo.append((a, b, ("overlap", i, j, list(p))))
        # interreduce left sides
        keep = []
        for n, (l, r) in enumerate(rules):
            others = TRS([x for m, x in enumerate(rules) if m != n])
            if n != k and others.reducible(l):
                todo.append((l, r, ("reduced", n)))
            else:
                keep.append((l, r))
        if len(keep) != len(rules):
            rules = keep
    return rules, log


# ----------------------------------------------------------------------------------------------- narrowing


class Open(Exception):
    """The search hit its bound: the covering is not finished."""


def instance_of(theta, general, names):
    """theta is an instance of general on names."""
    return match_list([general.get(x, x) for x in names], [theta.get(x, x) for x in names]) is not None


def match_list(ps, ts):
    s = {}
    for p, t in zip(ps, ts):
        s = match(p, t, s)
        if s is None:
            return None
    return s


def solve(goals, trs, names, depth=6, budget=200_000, without=frozenset()):
    """A complete set of unifiers modulo R for the equations `goals`, restricted to `names`.

    Completeness is meant modulo R: for every substitution sigma with a sigma = b sigma in the model for all
    goals there is a returned theta and some rho with theta rho equal to sigma in the model on `names`. The
    clause check only needs this, since truth in the model depends on equivalence classes.

    Steps that keep the solutions: normalizing both sides; eliminating a variable x = t with x not in t;
    decomposing two terms with the same constructor at the root (a symbol that is not the root of any left
    side), failing on two different constructors. Then a syntactic unifier is a solution, and narrowing at a
    non-variable position covers the remaining normalized solutions (Hullot 1980).

    Pruning: `tracked` holds the variables whose value theta(x) is known to equal the normalized solution
    syntactically, so that theta(x) must stay irreducible; a step that makes it reducible is dropped. All of
    `names` start tracked, and an innermost narrowing step keeps the property. An elimination a := b gives
    only equality modulo R, unless b consists of constructors and variables: then every variable whose value
    contains a is released. (Releasing only a itself loses solutions: with f(c(U)) -> U and g(c(U)) -> a the
    goals f(X) = g(Z), f(Z) = g(X) have the solution X = Z = c(a), which every order of steps then prunes.)

    Raises Open if a branch is not finished within `depth` narrowing steps or the node budget is used up.
    `without` switches optimizations off for audit_narrowing.py: prune, eliminate, decompose, subsume; and
    "release" restores the faulty rule above, as a test that the audit finds it."""
    defined = {(l[0], len(l)) for l, _ in trs.rules}
    solutions, counter = [], [0]

    def constructor(t):
        return not is_var(t) and (t[0], len(t)) not in defined

    def stays_normal(t):
        """Every instance of t by normal terms is normal: constructors over variables."""
        return is_var(t) or (constructor(t) and all(stays_normal(u) for u in t[1:]))

    def rigid_occurs(x, t):
        """x occurs in t below constructors only: then x = t has no solution."""
        if t == x:
            return True
        return constructor(t) and any(rigid_occurs(x, u) for u in t[1:])

    def simplify(gs, theta, tracked):
        gs = [(trs.normal(a), trs.normal(b)) for a, b in gs]
        while True:
            changed = False
            out = []
            for i, (a, b) in enumerate(gs):
                if a == b:
                    continue
                if is_var(b) and not is_var(a):
                    a, b = b, a
                if is_var(a) and not occurs(a, b) and "eliminate" not in without:
                    sub = {a: b}
                    if "release" in without:
                        tracked = tracked - {a}
                    elif not stays_normal(b):
                        tracked = {x for x in tracked if x != a and a not in variables(theta.get(x, x))}
                    theta = compose(theta, sub)
                    rest = [(trs.normal(subst(x, sub)), trs.normal(subst(y, sub))) for x, y in out + gs[i + 1:]]
                    gs, changed = rest, True
                    break
                if is_var(a) and rigid_occurs(a, b) and a != b:
                    return None
                if constructor(a) and constructor(b) and "decompose" not in without:
                    if a[0] != b[0] or len(a) != len(b):
                        return None
                    rest = out + list(zip(a[1:], b[1:])) + gs[i + 1:]
                    gs, changed = [(trs.normal(x), trs.normal(y)) for x, y in rest], True
                    break
                out.append((a, b))
            if not changed:
                return out, theta, tracked

    def visit(gs, theta, tracked, d):
        counter[0] += 1
        if counter[0] > budget:
            raise Open("node budget")
        r = simplify(gs, theta, tracked)
        if r is None:
            return
        gs, theta, tracked = r
        if not gs:
            solutions.append(theta)
            return
        mgu = unify_all(gs)
        if mgu is not None:
            solutions.append(compose(theta, mgu))
        live = set(variables(("g", *[x for g in gs for x in g])))
        steps = []
        for gi, (a, b) in enumerate(gs):
            for side, term in ((0, a), (1, b)):
                for p, u in positions(term):
                    for l, r in trs.index.get((u[0], len(u)), ()):
                        ren = {}
                        lr, rr = rename(l, ren), rename(r, ren)
                        sub = unify_all([(u, lr)])
                        if sub is None:
                            continue
                        bind = {x: v for x, v in sub.items() if x in live}
                        new_theta = compose(theta, bind)
                        # the value of a tracked variable is a normalized solution of the original goal up to
                        # instantiation, so it cannot become reducible
                        if "prune" not in without and any(trs.reducible(new_theta.get(x, x)) for x in tracked):
                            continue
                        new_term = subst(replace(term, p, rr), sub)
                        ng = [(subst(x, sub), subst(y, sub)) for x, y in gs]
                        ng[gi] = (new_term, subst(b, sub)) if side == 0 else (subst(a, sub), new_term)
                        steps.append((ng, new_theta))
        if not steps:
            return
        if d >= depth:
            raise Open("depth")
        for ng, nt in steps:
            visit(ng, nt, tracked, d + 1)

    visit(list(goals), {}, set(names), 0)
    out = []
    for s in solutions:
        r = {x: s[x] for x in names if x in s and s[x] != x}
        if "subsume" in without:
            out.append(r)
            continue
        if any(instance_of(r, o, names) for o in out):
            continue
        out = [o for o in out if not instance_of(o, r, names)] + [r]
    return out
