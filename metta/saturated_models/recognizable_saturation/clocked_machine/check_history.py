"""Replay the inferences that Vampire prints for a run, one by one, without Vampire.

  python3 -I -B check_history.py HISTORY PROBLEM REPORT [--witnesses OUT]

HISTORY is the output of a run with the recorded options and `--show_new on --show_active on --show_reductions on`. Every line
`[SA] new: N. CLAUSE [RULE P1,P2]` is checked: CLAUSE must be what RULE gives from the clauses P1, P2 printed before
it, for some literal, position and unifier, up to renaming of variables, order of literals and orientation of
equations. An input clause must be a clause of PROBLEM; an input that is reoriented at once is not printed, and its
reoriented form must then be a clause of PROBLEM. Every final clause of REPORT must occur in HISTORY.

Rules: superposition, resolution, equality resolution, forward demodulation (one occurrence or all occurrences of the
instance), forward subsumption resolution, trivial inequality removal, reorient equations. Any other rule, or a clause
that cannot be reproduced, is refused. This checks that each printed step is a correct instance of its rule; it does
not check the order restrictions or the choices of the prover, and it does not use the prover. Exit 0 if every step
is reproduced.

With --witnesses, OUT receives one line per step: the step number and what reproduced it (parents, substitutions,
literals, position, side of the equation), as a term. The Lean module PrintedSteps checks these lines without any
search, and proves that every checked clause holds in every model of the problem.
"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "horn_survey"))
from bottom_up import apply, match, rename, unify
from survey import read_clause, read_problem

NEW = re.compile(r"^\[SA\] new: (\d+)\. (.*) \[(.*)\]$")
RULE = re.compile(r"^([a-z][a-z ()]*?)\s*([\d,]*)$")


def lits_same(a, b, ren, inv):
    """Literal a equals literal b under a bijective renaming that extends (ren, inv); the new maps or None."""
    if a[0] != b[0]:
        return None
    for x, y in ([(a[1], b[1])] + ([(a[1], ("=", b[1][2], b[1][1]))] if b[1][0] == "=" else [])):
        r, i = dict(ren), dict(inv)
        if terms_same(x, y, r, i):
            return r, i
    return None


def terms_same(x, y, ren, inv):
    if isinstance(x, str) or isinstance(y, str):
        if not (isinstance(x, str) and isinstance(y, str)):
            return False
        if ren.setdefault(x, y) != y or inv.setdefault(y, x) != x:
            return False
        return True
    return x[0] == y[0] and len(x) == len(y) and all(terms_same(a, b, ren, inv) for a, b in zip(x[1:], y[1:]))


def same(c1, c2):
    """Equal up to renaming of variables, order of literals and orientation of equations."""
    if len(c1) != len(c2):
        return False

    def go(i, rest, ren, inv):
        if i == len(c1):
            return True
        for j in rest:
            m = lits_same(c1[i], c2[j], ren, inv)
            if m and go(i + 1, rest - {j}, *m):
                return True
        return False

    return go(0, frozenset(range(len(c2))), {}, {})


def apart(c, prefix):
    """The clause with its variables renamed, and the renaming."""
    names = {}
    return [(s, rename(a, names, prefix)) for s, a in c], names


def own(c):
    """The identity renaming of the variables of c."""
    names = {}

    def go(t):
        if isinstance(t, str):
            names.setdefault(t, t)
        else:
            for a in t[1:]:
                go(a)
    for _, a in c:
        go(a)
    return names


def sub(c, s):
    return [(sign, apply(a, s)) for sign, a in c]


def paths(t, at=()):
    """Non-variable subterms of a term, with their paths (argument indices from 0) and a function that replaces
    them."""
    if isinstance(t, str):
        return
    yield at, t, lambda new: new
    for i, a in enumerate(t[1:]):
        for p, u, put in paths(a, at + (i,)):
            yield p, u, lambda new, i=i, put=put: (*t[:i + 1], put(new), *t[i + 2:])


def atom_paths(a):
    """The same for an atom, which is not a term itself; the first index is the side of an equation or the
    argument of a predicate."""
    if a[0] == "=":
        for side in (1, 2):
            for p, u, put in paths(a[side]):
                yield (side - 1, *p), u, lambda new, side=side, put=put: (*a[:side], put(new), *a[side + 1:])
    else:
        for i, arg in enumerate(a[1:]):
            for p, u, put in paths(arg):
                yield (i, *p), u, lambda new, i=i, put=put: (*a[:i + 1], put(new), *a[i + 2:])


def text(t):
    if isinstance(t, str):
        return t
    return t[0] if len(t) == 1 else f"{t[0]}({','.join(text(a) for a in t[1:])})"


def n(i):
    return f"n{i}"


def substitution(s, names):
    """The substitution applied to a parent: each variable of the parent, through its renaming, under s."""
    pairs = [(x, apply(y, s)) for x, y in names.items()]
    pairs = [f"bind({x},{text(t)})" for x, t in pairs if t != x]
    return f"subst({','.join(pairs)})" if pairs else "subst"


def side(left):
    return "left" if left else "right"


def sides(eq):
    """The equation rewrites from left to right or from right to left."""
    return [(True, eq[1], eq[2]), (False, eq[2], eq[1])]


def superposition(c, d, nc, nd):
    """All conclusions of rewriting into c with a positive equation of d."""
    d, names = apart(d, "Y")
    for j, (sd, eq) in enumerate(d):
        if not sd or eq[0] != "=":
            continue
        for left, l, r in sides(eq):
            if isinstance(l, str):
                continue
            for i, (sc, a) in enumerate(c):
                for p, u, put in atom_paths(a):
                    s = unify(u, l, {})
                    if s is not None:
                        yield (sub([(sc, put(r))] + c[:i] + c[i + 1:] + d[:j] + d[j + 1:], s),
                               f"sup({n(nc)},{n(nd)},{substitution(s, own(c))},{substitution(s, names)},{n(i)},"
                               f"path({','.join(map(n, p))}),{n(j)},{side(left)})")


def resolution(c, d, nc, nd):
    d, names = apart(d, "Y")
    for i, (sc, a) in enumerate(c):
        for j, (sd, b) in enumerate(d):
            if sc != sd and a[0] != "=" and b[0] != "=":
                s = unify(a, b, {})
                if s is not None:
                    yield (sub(c[:i] + c[i + 1:] + d[:j] + d[j + 1:], s),
                           f"res({n(nc)},{n(nd)},{substitution(s, own(c))},{substitution(s, names)},{n(i)},{n(j)})")


def equality_resolution(c, nc):
    for i, (sc, a) in enumerate(c):
        if not sc and a[0] == "=":
            s = unify(a[1], a[2], {})
            if s is not None:
                yield sub(c[:i] + c[i + 1:], s), f"eqres({n(nc)},{substitution(s, own(c))},{n(i)})"


def replace_all(t, u, v):
    if t == u:
        return v
    return t if isinstance(t, str) else (t[0], *(replace_all(x, u, v) for x in t[1:]))


def demodulation(c, e, nc, ne):
    """Rewrite with an instance of the unit equation e: one occurrence, or every occurrence of that instance."""
    e, names = apart(e, "Y")
    if len(e) != 1 or not e[0][0] or e[0][1][0] != "=":
        return
    for left, l, r in sides(e[0][1]):
        for i, (sc, a) in enumerate(c):
            for p, u, put in atom_paths(a):
                s = match(l, u)
                if s is not None:
                    sigma = substitution(s, names)
                    yield (c[:i] + [(sc, put(apply(r, s)))] + c[i + 1:],
                           f"demod({n(nc)},{n(ne)},{sigma},{n(i)},path({','.join(map(n, p))}),{side(left)})")
                    yield ([(sd, replace_all(b, u, apply(r, s))) for sd, b in c],
                           f"demodall({n(nc)},{n(ne)},{sigma},{side(left)})")


def subsumption_resolution(c, d, nc, nd):
    """c without a literal m, if some instance of d is the complement of m plus literals of c."""
    d, names = apart(d, "Y")
    for i, (sm, m) in enumerate(c):
        rest = c[:i] + c[i + 1:]
        for j, (sl, l) in enumerate(d):
            if sl == sm:
                continue
            for x, y in ([(l, m)] + ([(l, ("=", m[2], m[1]))] if m[0] == "=" else [])):
                s = match(x, y)
                if s is not None and covers(sub(d[:j] + d[j + 1:], s), rest):
                    yield rest, f"subres({n(nc)},{n(nd)},{substitution(s, names)},{n(i)},{n(j)})"


def covers(lits, clause):
    """Every literal of lits is a literal of clause (they are closed after matching, as far as they matter)."""
    return all(any(s == t and (a == b or (a[0] == "=" and b == ("=", a[2], a[1]))) for t, b in clause) for s, a in lits)


def trivial(c, nc):
    yield [(s, a) for s, a in c if s or a[0] != "=" or a[1] != a[2]], f"trivial({n(nc)})"


def reorient(c, nc=None):
    for i, (s, a) in enumerate(c):
        if a[0] == "=":
            yield c[:i] + [(s, ("=", a[2], a[1]))] + c[i + 1:], f"reorient({n(nc)})"


def first(found, clause):
    """The witness of the first conclusion that is the printed clause, or None."""
    return next((w for x, w in found if same(x, clause)), None)


def check(history, problem, report, witnesses=None):
    """Count, final clauses, problems; with a list for witnesses, one line per step is added to it."""
    given = problem
    known, problems, count = {}, [], 0
    for line in history.splitlines():
        m = NEW.match(line.rstrip())
        if not m:
            continue
        num, clause, how = int(m[1]), read_clause(m[2]), m[3]
        r = RULE.match(how)
        rule, parents = (how, []) if not r else (r[1], [int(x) for x in r[2].split(",") if x])
        count += 1
        ps = [known.get(p) for p in parents]
        reason = "not reproduced"
        w = None
        if rule == "input(axiom)":
            w = "input" if any(same(clause, g) for g in given) else None
        elif rule == "reorient equations" and ps == [None]:
            w = "input" if any(same(x, g) for x, _ in reorient(clause) for g in given) else None
        elif None in ps:
            reason = "a parent is not printed before it"
        elif rule == "reorient equations":
            w = first(reorient(ps[0], parents[0]), clause)
        elif rule == "superposition" and len(ps) == 2:
            w = first(superposition(ps[0], ps[1], parents[0], parents[1]), clause) or \
                first(superposition(ps[1], ps[0], parents[1], parents[0]), clause)
        elif rule == "resolution" and len(ps) == 2:
            w = first(resolution(ps[0], ps[1], parents[0], parents[1]), clause)
        elif rule == "equality resolution" and len(ps) == 1:
            w = first(equality_resolution(ps[0], parents[0]), clause)
        elif rule == "forward demodulation" and len(ps) == 2:
            w = first(demodulation(ps[0], ps[1], parents[0], parents[1]), clause)
        elif rule == "forward subsumption resolution" and len(ps) == 2:
            w = first(subsumption_resolution(ps[0], ps[1], parents[0], parents[1]), clause)
        elif rule == "trivial inequality removal" and len(ps) == 1:
            w = first(trivial(ps[0], parents[0]), clause)
        if w is None:
            problems.append(f"{num}. {m[2]} [{how}]: {reason}")
        elif witnesses is not None:
            witnesses.append(f"step({n(num)},{w})")
        known[num] = clause
    final = re.findall(r"^cnf\([^,]+,\s*\w+,\s*(.*)\)\.$",
                       report.split("SZS output start Saturation")[1].split("SZS output end")[0], re.M)
    missing = [f for f in final if not any(same(read_clause(f), c) for c in known.values())]
    problems += [f"final clause not in the history: {f}" for f in missing]
    return count, len(final), problems


if __name__ == "__main__":
    args = sys.argv[1:]
    out = None
    if "--witnesses" in args:
        k = args.index("--witnesses")
        out = Path(args[k + 1])
        del args[k:k + 2]
    history, problem, report = (Path(x) for x in args[:3])
    lines = [] if out else None
    count, final, problems = check(history.read_text(), read_problem(problem, problem.parent), report.read_text(),
                                   lines)
    print("\n".join(problems) if problems else
          f"{count} printed steps reproduced; all {final} final clauses occur in the history")
    if out and not problems:
        out.write_text("% One line per printed step, written by check_history.py --witnesses; checked by the Lean "
                       "module PrintedSteps.\n" + "".join(x + "\n" for x in lines))
    sys.exit(1 if problems or not count else 0)
