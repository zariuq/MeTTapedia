"""Read a refutation found by the given-clause prover in CeTTa and check it step by step.

A certificate names clauses of the problem by position and gives for every step the parents, the literal,
the instance of all variables, the direction and the position. Each conclusion is recomputed here. The
problem is the receiver's; the digest in the certificate only says which file the sender had. Selection and
ordering are not checked: the result is that the clauses have no model, nothing about the search.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "finite_search"))
from exact import Refused, need, read_expr  # noqa: E402


def node(x, tag, size):
    need(type(x) is tuple and len(x) == size and x[0] == tag, f"certificate: expected {tag}")
    return x[1:]


def chain(x, nil, cons):
    """A linked list as a Python list."""
    out = []
    while x != (nil,):
        head, x = node(x, cons, 3)
        out.append(head)
    return out


def plain(s):
    need(type(s) is str and len(s) > 1 and s[0] == s[-1] == '"' and "\\" not in s, "certificate: bad name")
    return s[1:-1]


def scope(x):
    need(type(x) is tuple and len(x) >= 2, "certificate: bad scope")
    if x[0] == "fo-proof:derived-scope":
        return "derived", node(x, x[0], 2)[0]
    return "input", node(x, "fo-resolution:occurrence", 3)[1]


def variable(x):
    s, name = node(x, "fo-resolution:variable-id", 3)
    return (*scope(s), plain(node(name, "fo-resolution:variable-name", 2)[0]))


def symbol(x):
    kind, name = node(x, "fo-resolution:symbol-name", 3)
    need(kind == ("fo-resolution:symbol-lower",), "certificate: unsupported kind of symbol")
    return plain(name)


def term(x):
    if type(x) is tuple and x and x[0] == "fo-resolution:term-variable":
        return "var", variable(node(x, x[0], 2)[0])
    f, args = node(x, "fo-resolution:term-function", 3)
    return "app", symbol(f), tuple(term(a) for a in chain(args, "fo-resolution:terms-nil", "fo-resolution:terms-cons"))


def literal(x):
    need(type(x) is tuple and len(x) == 2, "certificate: bad literal")
    sign = {"fo-resolution:literal-positive": True, "fo-resolution:literal-negative": False}.get(x[0])
    need(sign is not None, "certificate: bad literal")
    a = x[1]
    if type(a) is tuple and a and a[0] == "fo-resolution:atom-equality":
        return ("eq", sign, *map(term, node(a, a[0], 3)))
    p, args = node(a, "fo-resolution:atom-predicate", 3)
    return "rel", sign, symbol(p), tuple(term(t) for t in chain(args, "fo-resolution:terms-nil", "fo-resolution:terms-cons"))


def instance(t, s):
    if t[0] == "var":
        need(t[1] in s, "certificate: a variable without a value")
        return s[t[1]]
    return "app", t[1], tuple(instance(a, s) for a in t[2])


def on_literal(lit, f):
    return (*lit[:2], f(lit[2]), f(lit[3])) if lit[0] == "eq" else (*lit[:3], tuple(map(f, lit[3])))


def names(t):
    if t[0] == "var":
        return {t[1]}
    return set().union(*map(names, t[2]))


def clause_names(c):
    return set().union(*(names(t) for l in c for t in (l[2:] if l[0] == "eq" else l[3])))


def replace(t, path, old, new):
    if not path:
        need(t == old, "the term at this position is not the left side")
        return new
    need(t[0] == "app" and 0 <= path[0] < len(t[2]), "no such position")
    return "app", t[1], tuple(replace(a, path[1:], old, new) if i == path[0] else a for i, a in enumerate(t[2]))


def replace_in(lit, path, old, new):
    need(path, "the position is a whole atom")
    args = lit[2:] if lit[0] == "eq" else lit[3]
    need(0 <= path[0] < len(args), "no such position")
    args = tuple(replace(a, path[1:], old, new) if i == path[0] else a for i, a in enumerate(args))
    return (*lit[:2], *args) if lit[0] == "eq" else (*lit[:3], args)


def sides(lit, d):
    need(lit[0] == "eq" and lit[1], "the literal is not a positive equation")
    need(d in (("fo-proof:left-to-right",), ("fo-proof:right-to-left",)), "certificate: bad direction")
    return lit[2:] if d[0].endswith("left-to-right") else (lit[3], lit[2])


def check(problem, cert):
    """`problem`: clauses (name, role, literals) as read by the receiver; returns the positions used.

    `cert` is the certificate as nested tuples. Raises `Refused` with the first defect."""
    digest, steps, root = node(cert, "fo-proof:certificate", 4)
    store = {}
    for i, (_, _, body) in enumerate(problem):
        def tag(t):
            return ("var", ("input", i, t[1])) if t[0] == "var" else ("app", t[1], tuple(map(tag, t[2])))
        store["input", i] = [on_literal(l, tag) for l in body], set()

    def key(x):
        if type(x) is tuple and x and x[0] == "fo-proof:derived-clause":
            return "derived", node(x, x[0], 2)[0]
        o = node(x, "fo-proof:input-clause", 2)[0]
        d, i = node(o, "fo-resolution:occurrence", 3)
        need(d == digest, "certificate: an input of another file")
        return "input", i

    def find(k):
        need(k in store, f"no clause {k[0]} {k[1]}")
        return store[k]

    def parent(x):
        """(instantiated clause, selected position, inputs behind it)"""
        k, j, s = node(x, "fo-proof:parent", 4)
        body, used = find(key(k))
        s = {variable(v): term(t) for v, t in (node(b, "fo-proof:binding", 3) for b in
             chain(node(s, "fo-proof:substitution", 2)[0], "fo-proof:bindings-nil", "fo-proof:bindings-cons"))}
        need(set(s) == clause_names(body), "the instance does not give a value to exactly the variables of the parent")
        need(type(j) is int and 0 <= j < len(body), "no such literal")
        return [on_literal(l, lambda t: instance(t, s)) for l in body], j, used | ({key(k)[1]} if key(k)[0] == "input" else set())

    for n, step in enumerate(chain(steps, "fo-proof:steps-nil", "fo-proof:steps-cons")):
        need(type(step) is tuple and len(step) >= 4, "certificate: bad step")
        rule, name, *data, claim = step
        rule = str(rule).removeprefix("fo-proof:")
        need(key(name) == ("derived", n), f"step {n}: wrong number")
        try:
            a, i, used = parent(data[0])
            rest = a[:i] + a[i + 1:]
            if rule == "step":
                need(len(data) == 2, "wrong number of parts")
                b, j, more = parent(data[1])
                need(a[i][0] == b[j][0] and a[i][1] != b[j][1] and a[i][2:] == b[j][2:], "the literals are not opposite")
                out, used = rest + b[:j] + b[j + 1:], used | more
            elif rule == "factoring":
                need(len(data) == 2, "wrong number of parts")
                j = data[1]
                need(type(j) is int and 0 <= j < len(a) and j != i and a[i] == a[j], "the literals are not equal")
                out = [a[i]] + [l for k, l in enumerate(a) if k not in (i, j)]
            elif rule == "equality-resolution":
                need(len(data) == 1, "wrong number of parts")
                need(a[i][0] == "eq" and not a[i][1] and a[i][2] == a[i][3], "not a disequation of equal terms")
                out = rest
            elif rule == "equality-factoring":
                need(len(data) == 4, "wrong number of parts")
                _, d, j, e = data
                need(type(j) is int and 0 <= j < len(a) and j != i, "no such literal")
                (s, t), (s2, u) = sides(a[i], d), sides(a[j], e)
                need(s == s2, "the equations do not share a side")
                out = [("eq", False, t, u), ("eq", True, s, u)] + [l for k, l in enumerate(a) if k not in (i, j)]
            elif rule == "superposition":
                need(len(data) == 4, "wrong number of parts")
                _, d, into, path = data
                old, new = sides(a[i], d)
                b, j, more = parent(into)
                path = chain(path, "fo-proof:position-nil", "fo-proof:position-cons")
                need(all(type(p) is int for p in path), "certificate: bad position")
                out, used = [replace_in(b[j], path, old, new)] + rest + b[:j] + b[j + 1:], used | more
            else:
                raise Refused(f"unknown rule {rule}")
            said = [literal(l) for l in chain(claim, "fo-resolution:literals-nil", "fo-resolution:literals-cons")]
            need(out == said, "the conclusion is not the one stated")
            need(all(v[:2] == ("derived", n) for v in clause_names(said)), "a variable of another clause")
        except Refused as e:
            raise Refused(f"step {n} ({rule}): {e}") from None
        store["derived", n] = said, used
    body, used = find(key(root))
    need(not body, "the last clause is not empty")
    return sorted(used)


def read(text):
    return read_expr(text)
