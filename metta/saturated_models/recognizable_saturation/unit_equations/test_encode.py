"""Checks of the translation on every structure with two elements.

For each small clause and both encodings:

- up:   a model of the clause, extended as in the paper, satisfies the equations;
- down: an algebra that satisfies the equations with false != true is a model of the clause.

Then the equations are altered and one of the two directions must fail. Only the goal false != true
may be dropped, and only for a clause with a positive literal. The stored problems must be what
`encode.py` writes.
"""
import itertools
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "finite_search")]
from encode import FALSE, TRUE, app, text, unit_equations  # noqa: E402
from exact import read_clauses, read_problem, signature, variables  # noqa: E402

B = (0, 1)
SMALL = {
    "one condition": "cnf(c,axiom, a != b | c = a).",
    "one condition, predicate": "cnf(c,axiom, a != b | r(c)).",
    "two conditions": "cnf(c,axiom, a != b | ~r(b) | c = b).",
    "no conclusion": "cnf(c,axiom, a != b | ~r(b)).",
    "one negative literal": "cnf(c,axiom, a != b).",
    "with a variable": "cnf(c,axiom, a != X | r(X)).",
    "variable only in the condition": "cnf(c,axiom, r(X) | b != a).",
}


def value(t, env, fns):
    return env[t[1]] if t[0] == "var" else fns[t[1]][tuple(value(a, env, fns) for a in t[2])]


def holds(body, fns, rels=None):
    """`body` is true for all values of its variables."""
    def true(lit, env):
        if lit[0] == "eq":
            return (value(lit[2], env, fns) == value(lit[3], env, fns)) == lit[1]
        args = tuple(value(a, env, fns) for a in lit[3])
        return (rels[lit[2]][args] if rels else fns[lit[2]][args] == fns["true"][()]) == lit[1]
    xs = sorted({x for lit in body for t in (lit[2:] if lit[0] == "eq" else lit[3]) for x in variables(t)})
    return all(any(true(l, dict(zip(xs, vs))) for l in body) for vs in itertools.product(B, repeat=len(xs)))


def tables(arities):
    """All families of tables; `ifeq` only with ifeq(x,x,a,b) = a."""
    names, choices = [], []
    for f, k in sorted(arities.items()):
        keys = list(itertools.product(B, repeat=k))
        rows = []
        for vs in itertools.product(B, repeat=k):
            rows.append((vs[2],) if f == "ifeq" and vs[0] == vs[1] else B)
        names.append((f, keys))
        choices.append(list(itertools.product(*rows)))
    for pick in itertools.product(*choices):
        yield {f: dict(zip(keys, row)) for (f, keys), row in zip(names, pick)}


def extend(fns, rels, problem):
    """The algebra of the paper on a structure: predicates as truth values, conditions decided."""
    out = dict(fns, true={(): 0}, false={(): 1}, ifeq={v: v[2] if v[0] == v[1] else v[3]
                                                       for v in itertools.product(B, repeat=4)})
    for r, t in rels.items():
        out[r] = {k: 0 if v else 1 for k, v in t.items()}
    last = {n: b[0] for n, _, b in problem}
    for name, _, [lit] in problem:
        if lit[2][0] == "app" and lit[2][1].startswith("case_") and "_" in name:
            f, args = lit[2][1], lit[2][2]
            v = last[f[len("case_"):].rsplit("_", 1)[0]][3]
            table = {}
            for vs in itertools.product(B, repeat=len(args)):
                env = {x[1]: a for x, a in zip(args[2:], vs[2:])}
                table[vs] = value(lit[3] if vs[0] == vs[1] else v, env, out)
            out[f] = table
    return out


def directions(clauses, problem):
    """(up, down) for one clause and its translation."""
    fns, rels = signature(clauses)
    up = True
    for f in tables(fns):
        for r in tables({k: v for k, v in rels.items()}):
            r = {k: {a: v == 1 for a, v in t.items()} for k, t in r.items()}
            if all(holds(b, f, r) for _, _, b in clauses):
                e = extend(f, r, problem)
                up = up and all(holds(b, e) for _, _, b in problem)
    arities, _ = signature(problem)
    arities.update(fns, **rels)
    down = all(all(holds(b, f) for _, _, b in clauses)
               for f in tables(arities) if all(holds(b, f) for _, _, b in problem))
    return up, down


def alterations(problem):
    """Changed translations, each with a reason why it is wrong."""
    for i, (n, r, [lit]) in enumerate(problem):
        if n == "goal":
            yield "goal dropped", problem[:i] + problem[i + 1:]
        elif n == "c":
            f, args = lit[2][1], lit[2][2]
            yield "conclusion made trivial", problem[:i] + [(n, r, [("eq", True, lit[3], lit[3])])] + problem[i + 1:]
            yield "condition dropped", problem[:i] + [(n, r, [("eq", True, app(f, args[0], args[0], *args[2:]), lit[3])])] + problem[i + 1:]


def main():
    wrong = total = 0

    def expect(label, got, wanted):
        nonlocal wrong, total
        total += 1
        wrong += got != wanted
        print(f"{label}: {got}" + ("" if got == wanted else f"   WRONG, expected {wanted}"))
    source = read_problem(HERE.parent / "clocked_machine" / "universal.p")
    for name, special in (("universal.p", False), ("universal_specialised.p", True)):
        expect(f"{name} is the translation", (HERE / "problems" / name).read_text() == text(unit_equations(source, special)), True)
    for label, src in SMALL.items():
        clauses = read_clauses(src)
        for special in (False, True):
            problem = unit_equations(clauses, special)
            kind = "own functions" if special else "ifeq"
            expect(f"{label}, {kind}: up, down", directions(clauses, problem), (True, True))
            for change, bad in alterations(problem):
                fine = change == "goal dropped" and any(l[1] for l in clauses[0][2])
                expect(f"{label}, {kind}, {change}: both directions hold", all(directions(clauses, bad)), fine)
    # A clause that is not Horn and a symbol that is already in use are refused.
    for label, src in (("two positive literals", "cnf(c,axiom, a = b | r(a))."), ("symbol in use", "cnf(c,axiom, ifeq(a,a,b,b) = b).")):
        try:
            unit_equations(read_clauses(src))
            expect(label, "accepted", "refused")
        except ValueError as e:
            expect(label, "refused" if "not a Horn clause" in str(e) or "is in use" in str(e) else str(e), "refused")
    print(f"{total} checks, {wrong} wrong")
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
