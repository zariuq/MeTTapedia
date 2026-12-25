"""Decide claims about a theory from evidence of different kinds.

    check.py [EVIDENCE.json]        default: out/evidence.json, made by produce.py

The receiver owns `claims.json`: the theory, the statement and the class of models it speaks about. An item
of evidence is one of

  derivation   steps, each a lemma with a refutation found by superposition, or the inversion of one unary
               function by another, which is valid in finite models only; then a refutation of the
               negated statement. A refutation names the clauses it starts from; fewer clauses than the
               theory has are enough, so a change elsewhere does not matter
  size         a proof that no model with exactly n elements falsifies the statement
  table        a finite structure
  normal forms the theory read as rewrite rules; nothing is supplied, everything is recomputed
  attempt      how a search ended when it found nothing

and every item is rebuilt from the receiver's own problem before it is checked. An item settles a claim only
if it is about the same class of models; otherwise the outcome says what it does show.
"""
import itertools
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "finite_search"))
sys.path.insert(0, str(HERE))
import exact  # noqa: E402
from exact import Refused, need  # noqa: E402
import superposition  # noqa: E402


# ------------------------------------------------------------ clauses as text
def show_term(t):
    return t[1] if t[0] == "var" or not t[2] else f"{t[1]}({','.join(map(show_term, t[2]))})"


def show_literal(l):
    if l[0] == "eq":
        return f"{show_term(l[2])} {'=' if l[1] else '!='} {show_term(l[3])}"
    return ("" if l[1] else "~ ") + show_term(("app", l[2], l[3]))


def write(problem):
    return "".join(f"cnf({n}, {r}, {' | '.join(map(show_literal, c)) or '$false'}).\n" for n, r, c in problem)


def show_expr(e):
    return "(" + " ".join(map(show_expr, e)) + ")" if type(e) is tuple else str(e)


def clause(text, name="statement"):
    (c,) = exact.read_clauses(f"cnf({name}, axiom, {text}).")
    return c


def theory(data, name):
    t = data["theories"][name]
    text = (HERE / t["file"]).read_text() if type(t) is dict else "\n".join(t)
    return exact.read_clauses(text)


def negated(problem, statement):
    """The problem together with the negation of a clause; its variables become new constants."""
    fns, rels = exact.signature([*problem, statement])
    fresh = (f"k{i}" for i in itertools.count() if f"k{i}" not in fns and f"k{i}" not in rels)
    xs = list(dict.fromkeys(x for l in statement[2] for t in (l[2:] if l[0] == "eq" else l[3]) for x in exact.variables(t)))
    new = {x: ("app", next(fresh), ()) for x in xs}
    units = [(f"negated{i}", "negated_conjecture", [superposition.on_literal((l[0], not l[1], *l[2:]), lambda t: put(t, new))])
             for i, l in enumerate(statement[2])]
    return [*problem, *units]


def put(t, s):
    return s.get(t[1], t) if t[0] == "var" else ("app", t[1], tuple(put(a, s) for a in t[2]))


# ------------------------------------------------------------ derivations
def inverse(equation):
    """From F(G(X)) = X, with one-place symbols F and G, the equation G(F(X)) = X."""
    c = equation[2]
    need(len(c) == 1 and c[0][0] == "eq" and c[0][1], "inversion: not an equation")
    l, x = c[0][2:]
    need(x[0] == "var" and l[0] == "app" and len(l[2]) == 1 and l[2][0][0] == "app" and l[2][0][2] == (x,),
         "inversion: not of the form F(G(X)) = X")
    return [("eq", True, ("app", l[2][0][1], (("app", l[1], (x,)),)), x)]


def derivation(problem, statement, item):
    """(class of models in which the statement is shown to hold, clauses of the theory that were used)"""
    now, finite, used = {n: (n, r, c) for n, r, c in problem}, False, set()

    def follows(goal, proof):
        names = proof["from"]
        need(len(set(names)) == len(names), "a clause is named twice")
        for n in names:
            need(n in now, f"no clause {n}")
        inputs = superposition.check(negated([now[n] for n in names], goal), superposition.read(proof["certificate"]))
        used.update(names[i] for i in inputs if i < len(names))

    for i, s in enumerate(item["steps"]):
        name = f"part{i}"
        need(name not in now, f"the theory has a clause {name}")
        try:
            if "invert" in s:
                need(s["invert"] in now, f"no clause {s['invert']}")
                new, finite = inverse(now[s["invert"]]), True
                used.add(s["invert"])
            else:
                follows(clause(s["lemma"]), s["proof"])
                new = clause(s["lemma"])[2]
        except Refused as e:
            raise Refused(f"part {i}: {e}") from None
        now[name] = name, "axiom", new
    try:
        follows(statement, item["proof"])
    except Refused as e:
        raise Refused(f"last part: {e}") from None
    return "every finite model" if finite else "every model", [n for n, _, _ in problem if n in used]


def translate(item, clauses, symbols):
    """Rewrite a derivation after clauses or symbols have been renamed. This needs no trust: the result is
    checked against the new theory like any other derivation."""
    def certificate(x):
        if type(x) is not tuple:
            return x
        if x and x[0] == "fo-resolution:symbol-name":
            name = superposition.plain(x[2])
            return (*x[:2], f'"{symbols.get(name, name)}"')
        return tuple(map(certificate, x))

    def rename(t):
        return t if t[0] == "var" else ("app", symbols.get(t[1], t[1]), tuple(map(rename, t[2])))

    def text(lemma):
        ls = [superposition.on_literal(l, rename) for l in clause(lemma)[2]]
        return " | ".join(show_literal(l if l[0] == "eq" else (*l[:2], symbols.get(l[2], l[2]), l[3])) for l in ls)

    def proof(p):
        return {"from": [clauses.get(n, n) for n in p["from"]],
                "certificate": show_expr(certificate(superposition.read(p["certificate"])))}

    steps = [{"invert": clauses.get(s["invert"], s["invert"])} if "invert" in s
             else {"lemma": text(s["lemma"]), "proof": proof(s["proof"])} for s in item["steps"]]
    return {"kind": item["kind"], "steps": steps, "proof": proof(item["proof"])}


# ------------------------------------------------------------ exact sizes and tables
def numbered(problem, n):
    """The reference encoding with a fixed order of atoms and clauses."""
    atoms = sorted(exact.atoms(problem, n), key=repr)
    num = {a: i for i, a in enumerate(atoms, 1)}
    clauses = sorted(sorted(num[a] * (1 if s else -1) for a, s in c) for c in exact.encode(problem, n))
    return clauses, {i: exact.show(a) for a, i in num.items()}, {i: a for a, i in num.items()}


def no_model(problem, statement, item):
    n = exact.nat(item["size"], "size")
    need(n > 0, "size: must be positive")
    clauses, _, atom = numbered(negated(problem, statement), n)
    steps = list(exact.metta_steps(exact.read_expr(item["certificate"])))
    if item["service"] == "sat":
        order = list(dict.fromkeys(abs(l) for c in clauses for l in [x for x in c if x > 0] + [x for x in c if x < 0]))
        new = {v: i for i, v in enumerate(order, 1)}
        exact.check_steps([[new[abs(l)] * (1 if l > 0 else -1) for l in c] for c in clauses], steps)
    elif item["service"] == "asp":
        lits = [[(atom[abs(l)], l > 0) for l in c] for c in clauses]
        exact.Completion(exact.normal_rules(exact.program([atom[i] for i in sorted(atom)], lits))).check(steps)
    else:
        raise Refused(f"unsupported service {item['service']}")
    return n


def structure(problem, statement, t):
    """Tables for the symbols of the theory and the statement; extra symbols are refused."""
    n = exact.nat(t["size"], "size")
    fns, rels = exact.signature([*problem, statement])
    given = {"fns": t.get("fns", {}), "rels": t.get("rels", {})}
    for kind, sig in (("fns", fns), ("rels", rels)):
        need(set(given[kind]) == set(sig), f"table: symbols {sorted(set(given[kind]) ^ set(sig))} do not match")
    return n, {kind: {(s, k): nested(given[kind][s], n, k) for s, k in sig.items()} for kind, sig in (("fns", fns), ("rels", rels))}


def nested(x, n, k):
    out = {}
    for a in itertools.product(range(n), repeat=k):
        v = x
        for i in a:
            need(type(v) is list and len(v) == n, "table: wrong shape")
            v = v[i]
        out[a] = v
    return out


def value_in(problem, statement, t):
    """Check that the table is a model of the theory; does the statement hold in it?"""
    n, tables = structure(problem, statement, t)
    bad = exact.failures(problem, n, tables)[1]
    need(not bad, f"the table fails {bad[0][0]}" if bad else "")
    return n, not exact.failures([statement], n, tables)[1]


# ------------------------------------------------------------ rewrite rules
def size(t, weights={}):
    """Symbols count 1 unless they have a larger weight; a variable counts as the smallest term."""
    return 1 if t[0] == "var" else weights.get(t[1], 1) + sum(size(a, weights) for a in t[2])


def match(p, t, s):
    if p[0] == "var":
        return s.setdefault(p[1], t) == t
    return t[0] == "app" and t[1] == p[1] and len(t[2]) == len(p[2]) and all(match(a, b, s) for a, b in zip(p[2], t[2]))


def normal(t, rules):
    if t[0] == "app":
        t = ("app", t[1], tuple(normal(a, rules) for a in t[2]))
    for l, r in rules:
        s = {}
        if match(l, t, s):
            return normal(put(r, s), rules)
    return t


def unify(a, b, s):
    a, b = walk(a, s), walk(b, s)
    if a == b:
        return s
    if a[0] == "var" or b[0] == "var":
        x, t = (a, b) if a[0] == "var" else (b, a)
        return None if occurs(x[1], t, s) else {**s, x[1]: t}
    if a[1] != b[1] or len(a[2]) != len(b[2]):
        return None
    for u, v in zip(a[2], b[2]):
        s = unify(u, v, s)
        if s is None:
            return None
    return s


def walk(t, s):
    while t[0] == "var" and t[1] in s:
        t = s[t[1]]
    return t


def occurs(x, t, s):
    t = walk(t, s)
    return t == ("var", x) if t[0] == "var" else any(occurs(x, a, s) for a in t[2])


def full(t, s):
    t = walk(t, s)
    return t if t[0] == "var" else ("app", t[1], tuple(full(a, s) for a in t[2]))


def positions(t):
    if t[0] == "app":
        yield (), t
        for i, a in enumerate(t[2]):
            for p, u in positions(a):
                yield (i, *p), u


def convergent(problem, weights={}):
    """The equations, left to right: every step makes a term smaller and all critical pairs join."""
    need(all(type(w) is int and w > 0 for w in weights.values()), "weights are positive integers")
    rules = []
    for name, _, c in problem:
        need(len(c) == 1 and c[0][0] == "eq" and c[0][1], f"{name}: not an equation")
        l, r = c[0][2:]
        need(l[0] == "app" and size(l, weights) > size(r, weights) and all(list(exact.variables(l)).count(x) >= list(exact.variables(r)).count(x)
             for x in exact.variables(r)), f"{name}: the right side is not smaller")
        rules.append((l, r))
    for (i, (l1, r1)), (j, (l2, r2)) in itertools.product(enumerate(rules), repeat=2):
        away = {x: ("var", (x,)) for x in exact.variables(l2)}
        l2, r2 = put(l2, away), put(r2, away)
        for p, u in positions(l1):
            if i == j and not p:
                continue
            s = unify(u, l2, {})
            if s is not None:
                left = normal(full(r1, s), rules)
                right = normal(full(superposition.replace(l1, p, u, r2), s), rules)
                need(left == right, f"rules {i} and {j} have a critical pair that does not join")
    return rules


def normal_forms(problem, statement, weights={}):
    """Does the statement hold in the algebra of normal forms over its own symbols?"""
    rules = convergent(problem, weights)
    unit = statement[2]
    need(len(unit) == 1 and unit[0][0] == "eq" and not clause_vars(unit), "normal forms: the statement is not a ground equation")
    return (normal(unit[0][2], rules) == normal(unit[0][3], rules)) == unit[0][1]


def clause_vars(c):
    return {x for l in c for t in (l[2:] if l[0] == "eq" else l[3]) for x in exact.variables(t)}


# ------------------------------------------------------------ claims
def settle(data, claim, item):
    """`established`, `refuted`, `open: …`; raises `Refused` for defective evidence."""
    problem, statement, about = theory(data, claim["theory"]), clause(claim["statement"]), claim["in"]
    sized = re.fullmatch(r"every model with (\d+) elements", about)
    n = int(sized[1]) if sized else None
    kind = item["kind"]
    if kind == "derivation":
        shown, used = derivation(problem, statement, item)
        if about == shown or about == "every finite model" or n or about.startswith("the table"):
            return f"established (uses {', '.join(used)})"
        return f"open: shown for {shown} only"
    if kind == "size":
        m = no_model(problem, statement, item)
        return "established" if n == m else f"open: shown for models with {m} elements only"
    if kind == "table":
        name = about.removeprefix("the table ")
        t = data["tables"][name] if name != about else item["table"]
        m, holds = value_in(problem, statement, t)
        if name != about:
            return "established" if holds else "refuted"
        if holds:
            return f"open: holds in this table with {m} elements"
        return "refuted" if about in ("every model", "every finite model") or n == m else f"open: fails in a table with {m} elements"
    if kind == "normal forms":
        holds = normal_forms(problem, statement)
        if about == "the normal-form algebra":
            return "established" if holds else "refuted"
        if about == "every model":
            return "open: holds in the normal-form algebra" if holds else "refuted"
        return "open: the normal-form algebra need not be finite"
    if kind == "attempt":
        return f"open: {item['service']} ended with {item['outcome']}"
    raise Refused(f"unsupported evidence {kind}")


def read_evidence(path=HERE / "out" / "evidence.json"):
    if not path.exists():
        sys.exit(f"no evidence in {path}; produce.py asks the provers and solvers")
    return json.loads(path.read_text())


def main():
    data = json.loads((HERE / "claims.json").read_text())
    evidence = read_evidence(*map(Path, sys.argv[1:]))
    need(set(evidence) == {c["name"] for c in data["claims"]}, "evidence for other claims")
    bad = 0
    for c in data["claims"]:
        print(f"{c['theory']} |= {c['statement']}   in {c['in']}")
        for item in evidence[c["name"]]:
            try:
                said = settle(data, c, item)
            except Refused as e:
                said, bad = f"REFUSED: {e}", bad + 1
            print(f"    {item['kind']}{' ' + str(item['size']) if 'size' in item else ''}{' ' + item['service'] if 'service' in item else ''}: {said}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
