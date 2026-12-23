"""Translate Horn clauses with equality into unit equations.

  python3 -I -B encode.py PROBLEM [--specialised]

The default is the first encoding of Claessen and Smallbone (Efficient encodings of first-order Horn
formulas in equational logic, 2018): one function `ifeq` with the law ifeq(X,X,A,B) = A, and a clause
s = t -> u = v becomes ifeq(s,t,u,v) = v. With --specialised it is their third one: each step gets its
own function f with the two equations f(Y,Y,vars) = u and f(s,t,vars) = v.

A predicate becomes a function with value `true`, a clause without positive literal gets the positive
literal false = true, and the goal is false != true.
"""
import argparse
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "finite_search"))
from exact import need, read_problem, signature, variables  # noqa: E402

TRUE, FALSE = ("app", "true", ()), ("app", "false", ())


def app(f, *args):
    return ("app", f, tuple(args))


def size(t):
    return 1 if t[0] == "var" else 1 + sum(map(size, t[2]))


def equation(lit):
    return lit[2:] if lit[0] == "eq" else (("app", lit[2], lit[3]), TRUE)


def in_order(*terms):
    seen = []
    for t in terms:
        for x in variables(t):
            if x not in seen:
                seen.append(x)
    return [("var", x) for x in seen]


def unit_equations(clauses, specialised=False):
    """The translated problem, as clauses with one literal each."""
    fns, rels = signature(clauses)
    names = {c[0] for c in clauses}
    need(not {"true", "false", "ifeq"} & (set(fns) | set(rels)), "a symbol of the translation is in use")
    need(not any(s.startswith("case") for s in [*fns, *rels]), "a symbol of the translation is in use")
    need(not {"same", "goal"} & names, "a clause name of the translation is in use")
    out = [] if specialised else [("same", "axiom", (app("ifeq", *(("var", x) for x in "XXAB")), ("var", "A")))]
    for name, _, body in clauses:
        pos = [equation(l) for l in body if l[1]]
        neg = [equation(l) for l in body if not l[1]]
        need(len(pos) <= 1, f"{name}: not a Horn clause")
        u, v = pos[0] if pos else (FALSE, TRUE)
        if neg and size(v) > size(u):
            u, v = v, u
        # The last condition is discharged first, so it ends up innermost.
        for i, (s, t) in reversed(list(enumerate(neg, 1))):
            if specialised:
                xs, f = in_order(u, v), f"case_{name}_{i}"
                y = next(("var", y) for y in ("Y", "Y1", "Y2", "Y3") if ("var", y) not in xs)
                out.append((f"{name}_{i}", "axiom", (app(f, y, y, *xs), u)))
                u = app(f, s, t, *xs)
            else:
                u = app("ifeq", s, t, u, v)
        out.append((name, "axiom", (u, v)))
    out.append(("goal", "negated_conjecture", (FALSE, TRUE)))
    return [(n, r, [("eq", n != "goal", *e)]) for n, r, e in out]


def term(t):
    return t[1] if t[0] == "var" or not t[2] else f"{t[1]}({','.join(map(term, t[2]))})"


def text(problem):
    return "".join(f"cnf({n},{r}, {term(l[2])} {'=' if l[1] else '!='} {term(l[3])}).\n" for n, r, [l] in problem)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("problem", type=Path)
    ap.add_argument("--specialised", action="store_true")
    a = ap.parse_args()
    sys.stdout.write(text(unit_equations(read_problem(a.problem), a.specialised)))
