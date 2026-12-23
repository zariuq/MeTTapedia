"""Models of clause problems with exactly n elements: read, evaluate, encode, and check answers.

Written independently of the Lean encoder. Everything is recomputed from the problem text; nothing in
an answer is trusted. Every refusal raises `Refused` with its reason (no `assert`, so `-O` is safe).
"""
import itertools
import json
import re


class Refused(ValueError):
    pass


def need(ok, reason):
    if not ok:
        raise Refused(reason)


# ---------------------------------------------------------------- problems
# term: ("var", x) | ("app", f, (terms)); literal: ("eq", sign, s, t) | ("rel", sign, p, (terms))

TOKEN = re.compile(r"\s+|%[^\n]*(?:\n|$)|(?P<t>[A-Za-z0-9_]+|!=|[()|,.=~])")
ROLES = {"axiom", "hypothesis", "negated_conjecture"}


def read_clauses(text):
    toks, i = [], 0
    while i < len(text):
        m = TOKEN.match(text, i)
        need(m, f"unexpected character {text[i]!r}")
        if m["t"]:
            toks.append(m["t"])
        i = m.end()
    pos = 0

    def take(want=None):
        nonlocal pos
        need(pos < len(toks), "unexpected end of text")
        t = toks[pos]
        need(want is None or t == want, f"expected {want!r}, found {t!r}")
        pos += 1
        return t

    def peek():
        return toks[pos] if pos < len(toks) else None

    def term():
        t = take()
        need(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", t), f"expected a term, found {t!r}")
        if t[0].isupper():
            return ("var", t)
        args = []
        if peek() == "(":
            take("(")
            args.append(term())
            while peek() == ",":
                take(",")
                args.append(term())
            take(")")
        return ("app", t, tuple(args))

    def literal():
        negated = peek() == "~"
        if negated:
            take("~")
        left = term()
        if peek() in ("=", "!="):
            need(not negated, "negated equation: write !=")
            sign = take() == "="
            return ("eq", sign, left, term())
        need(left[0] == "app", "a variable is not a literal")
        return ("rel", not negated, left[1], left[2])

    clauses = []
    while pos < len(toks):
        take("cnf")
        take("(")
        name = take()
        take(",")
        role = take()
        need(role in ROLES, f"unknown role {role!r}")
        take(",")
        outer = peek() == "("
        if outer:
            take("(")
        body = [literal()]
        while peek() == "|":
            take("|")
            body.append(literal())
        if outer:
            take(")")
        take(")")
        take(".")
        clauses.append((name, role, body))
    need(len({c[0] for c in clauses}) == len(clauses), "clause name used twice")
    signature(clauses)
    return clauses


def nat(x, what):
    need(type(x) is int and x >= 0, f"{what}: not a natural number")
    return x


def read_case(text):
    """A `one-law-case/1` object: (name, clauses, model or None)."""
    def pairs(items):
        need(len({k for k, _ in items}) == len(items), "field given twice")
        return dict(items)

    def fail(token):
        raise Refused(f"not JSON data: {token}")
    try:
        j = json.loads(text, object_pairs_hook=pairs, parse_constant=fail)
    except json.JSONDecodeError as e:
        raise Refused(f"not JSON: {e.msg}") from None
    need(type(j) is dict, "case: not an object")
    for k in j:
        need(k in ("schema", "case_id", "law", "query", "k", "model"), f"case: unknown field {k}")
    for k in ("schema", "case_id", "law", "query", "k"):
        need(k in j, f"case: missing field {k}")
    need(j["schema"] == "one-law-case/1", "case: unknown schema")
    need(type(j["case_id"]) is str and j["case_id"], "case: bad name")
    k = nat(j["k"], "k")
    need(k > 0, "k: must be positive")

    def tree(t, leaf):
        need(type(t) is list and t, "tree: expected a nonempty list")
        if t[0] == "v":
            need(len(t) == 2, "tree: a variable has one index")
            return leaf(nat(t[1], "index"))
        need(t[0] == "*" and len(t) == 3, "tree: expected ['*', left, right]")
        return ("app", "m", (tree(t[1], leaf), tree(t[2], leaf)))

    def name(i):
        need(i < k, "query: name out of range")
        return ("app", f"n{i}", ())
    for f in ("law", "query"):
        need(type(j[f]) is list and len(j[f]) == 2, f"{f}: expected an ordered pair")
    law = [tree(t, lambda i: ("var", f"X{i}")) for t in j["law"]]
    query = [tree(t, name) for t in j["query"]]
    clauses = [("law", "axiom", [("eq", True, *law)]), ("query", "negated_conjecture", [("eq", False, *query)])]
    model = None
    if "model" in j:
        m = j["model"]
        need(type(m) is dict and set(m) == {"size", "table", "assignment"}, "model: wrong fields")
        n = nat(m["size"], "size")
        need(n > 0, "size: must be positive")
        need(type(m["table"]) is list and len(m["table"]) == n
             and all(type(r) is list and len(r) == n for r in m["table"]), "table: not square")
        need(type(m["assignment"]) is list and len(m["assignment"]) == k, "assignment: wrong length")
        for x in [*itertools.chain(*m["table"]), *m["assignment"]]:
            need(nat(x, "table entry") < n, "table: entry out of range")
        fns = {("m", 2): {(a, b): m["table"][a][b] for a in range(n) for b in range(n)}}
        fns |= {(f"n{i}", 0): {(): v} for i, v in enumerate(m["assignment"])}
        model = (n, {"fns": fns, "rels": {}})
    return j["case_id"], clauses, model


def read_problem(path):
    text = path.read_text(encoding="utf-8")
    return read_case(text)[1] if path.suffix == ".json" else read_clauses(text)


def subterms(t):
    if t[0] == "app":
        yield t
        for a in t[2]:
            yield from subterms(a)


def variables(t):
    if t[0] == "var":
        yield t[1]
    else:
        for a in t[2]:
            yield from variables(a)


def signature(clauses):
    """Symbols with their arities; one arity and one kind per name."""
    fns, rels = {}, {}
    for _, _, body in clauses:
        for lit in body:
            if lit[0] == "rel":
                need(rels.setdefault(lit[2], len(lit[3])) == len(lit[3]), f"{lit[2]}: two arities")
            for t in (lit[2:] if lit[0] == "eq" else lit[3]):
                for u in subterms(t):
                    need(fns.setdefault(u[1], len(u[2])) == len(u[2]), f"{u[1]}: two arities")
    need(not set(fns) & set(rels), "a name is both a function and a relation")
    return fns, rels


# ---------------------------------------------------------------- direct evaluation

def failures(clauses, n, tables):
    """(assignments checked, those that make a clause false), by evaluating every clause."""
    fns, rels = signature(clauses)
    for kind, sig in (("fns", fns), ("rels", rels)):
        for s, k in sig.items():
            table = tables[kind].get((s, k))
            need(table is not None, f"no table for {s}")
            need(set(table) == set(itertools.product(range(n), repeat=k)), f"{s}: table is not total")
            for v in table.values():
                need(type(v) is (int if kind == "fns" else bool) and (kind == "rels" or 0 <= v < n), f"{s}: bad value")

    def value(t, env):
        return env[t[1]] if t[0] == "var" else tables["fns"][t[1], len(t[2])][tuple(value(a, env) for a in t[2])]

    def true(lit, env):
        if lit[0] == "eq":
            return (value(lit[2], env) == value(lit[3], env)) == lit[1]
        return tables["rels"][lit[2], len(lit[3])][tuple(value(a, env) for a in lit[3])] == lit[1]
    count, bad = 0, []
    for name, _, body in clauses:
        xs = sorted({x for lit in body for t in (lit[2:] if lit[0] == "eq" else lit[3]) for x in variables(t)})
        for vs in itertools.product(range(n), repeat=len(xs)):
            env = dict(zip(xs, vs))
            count += 1
            if not any(true(lit, env) for lit in body):
                bad.append((name, env))
    return count, bad


# ---------------------------------------------------------------- propositional clauses
# atom: ("f", args, v) for "f(args) has value v", ("p", args) for a relation; literal: (atom, sign)

def show(atom):
    args = ",".join(map(str, atom[1]))
    return f"{atom[0]}({args})" + (f"={atom[2]}" if len(atom) == 3 else "")


def atoms(clauses, n):
    fns, rels = signature(clauses)
    return ({(f, a, v) for f, k in fns.items() for a in itertools.product(range(n), repeat=k) for v in range(n)}
            | {(p, a) for p, k in rels.items() for a in itertools.product(range(n), repeat=k)})


def encode(clauses, n):
    """The set of propositional clauses that say: total single-valued tables that satisfy the problem."""
    fns, _ = signature(clauses)
    out = set()
    for f, k in fns.items():
        for a in itertools.product(range(n), repeat=k):
            out.add(frozenset(((f, a, v), True) for v in range(n)))
            for v, w in itertools.combinations(range(n), 2):
                out.add(frozenset({((f, a, v), False), ((f, a, w), False)}))
    for _, _, body in clauses:
        named = []          # compound terms that get a value, inner ones first
        for lit in body:
            if lit[0] == "rel":
                inside = [u for a in lit[3] for u in subterms(a)]
            elif not lit[1]:
                inside = [*subterms(lit[2]), *subterms(lit[3])]
            elif lit[2][0] == "app":
                inside = [*(u for a in lit[2][2] for u in subterms(a)), *subterms(lit[3])]
            else:
                inside = [u for a in (lit[3][2] if lit[3][0] == "app" else ()) for u in subterms(a)]
            named += [u for u in inside if u not in named]
        xs = sorted({x for lit in body for t in (lit[2:] if lit[0] == "eq" else lit[3]) for x in variables(t)})
        for vs in itertools.product(range(n), repeat=len(xs) + len(named)):
            val = dict(zip([("var", x) for x in xs] + named, vs))

            def cell(t, v):
                return (t[1], tuple(val[a] for a in t[2]), v)
            clause, true = {(cell(t, val[t]), False) for t in named}, False
            for lit in body:
                if lit[0] == "rel":
                    clause.add(((lit[2], tuple(val[a] for a in lit[3])), lit[1]))
                elif not lit[1]:
                    true |= val[lit[2]] != val[lit[3]]
                elif lit[2][0] == "app":
                    clause.add((cell(lit[2], val[lit[3]]), True))
                elif lit[3][0] == "app":
                    clause.add((cell(lit[3], val[lit[2]]), True))
                else:
                    true |= val[lit[2]] == val[lit[3]]
            if not true:
                out.add(frozenset(clause))
    return out


def pin(tables):
    """Unit clauses fixing every cell of the tables."""
    return ([[((f, a, v), True)] for (f, _), t in tables["fns"].items() for a, v in t.items()]
            + [[((p, a), v)] for (p, _), t in tables["rels"].items() for a, v in t.items()])


def tables_of(clauses, n, true_atoms):
    """Read tables from the set of true atoms; a cell must have exactly one value."""
    fns, rels = signature(clauses)
    need(true_atoms <= atoms(clauses, n), "unknown atom in the answer")
    out = {"fns": {}, "rels": {}}
    for f, k in fns.items():
        t = out["fns"][f, k] = {}
        for a in itertools.product(range(n), repeat=k):
            vs = [v for v in range(n) if (f, a, v) in true_atoms]
            need(len(vs) == 1, f"{f}{a}: {len(vs)} values")
            t[a] = vs[0]
    for p, k in rels.items():
        out["rels"][p, k] = {a: (p, a) in true_atoms for a in itertools.product(range(n), repeat=k)}
    return out


# ---------------------------------------------------------------- DIMACS

def read_dimacs(text, names):
    """Numbered clauses, and the same clauses over the atoms named in the dictionary text."""
    table = {}
    for line in names.splitlines():
        i, _, a = line.partition(" ")
        need(i.isdigit() and a and int(i) not in table, f"dictionary: bad line {line!r}")
        table[int(i)] = a
    need(len(set(table.values())) == len(table), "dictionary: a name is used twice")
    lines = text.splitlines()
    head = re.fullmatch(r"p cnf (\d+) (\d+)", lines[0] if lines else "")
    need(head, "DIMACS: bad header")
    clauses = []
    for line in lines[1:]:
        need(re.fullmatch(r"(-?[1-9]\d* )*0", line), f"DIMACS: bad line {line[:40]!r}")
        clauses.append([int(x) for x in line.split()[:-1]])
    need(len(clauses) == int(head[2]), "DIMACS: wrong number of clauses")
    need(set(table) == set(range(1, int(head[1]) + 1)), "dictionary: does not cover the variables")
    for c in clauses:
        for l in c:
            need(abs(l) in table, "DIMACS: variable out of range")
    return clauses, {frozenset((table[abs(l)], l > 0) for l in c) for c in clauses}, table


def same_problem(problem, n, dimacs, names):
    """The numbered clauses are exactly the encoding of the problem at size n."""
    numbered, found, table = read_dimacs(dimacs, names)
    need(set(table.values()) == {show(a) for a in atoms(problem, n)}, "dictionary: wrong set of atoms")
    want = {frozenset((show(a), s) for a, s in c) for c in encode(problem, n)}
    need(not want - found, f"{len(want - found)} clauses of the problem are missing")
    need(not found - want, f"{len(found - want)} clauses are not from the problem")
    return numbered, table


# ---------------------------------------------------------------- proofs by unit propagation

def follows(clause, premises):
    """Assume the clause false; each premise in turn must be unit or false."""
    false = set(clause)
    for p in premises:
        rest = [l for l in dict.fromkeys(p) if l not in false]
        if not rest:
            return True
        if len(rest) > 1:
            return False
        false.add(-rest[0])
    return False


def check_steps(inputs, steps, special=None):
    """Steps (kind, id, clause, data) over numbered inputs. The last must be the empty clause."""
    live = {i: list(c) for i, c in enumerate(inputs, 1)}
    done = False
    for kind, i, clause, data in steps:
        if kind == "delete":
            for h in data:
                need(h in live, f"step {i}: deletes unknown clause {h}")
                del live[h]
            continue
        need(i not in live, f"step {i}: name already used")
        if kind == "rup":
            for h in data:
                need(h in live, f"step {i}: unknown premise {h}")
            need(follows(clause, [live[h] for h in data]), f"step {i}: does not follow from its premises")
        else:
            need(special is not None, f"step {i}: {kind} steps are not accepted here")
            special(kind, i, clause, data)
        live[i] = list(clause)
        done = not clause
    need(done, "the proof does not end with the empty clause")


def read_lrat(text):
    for line in text.splitlines():
        w = line.split()
        if not w or w[0] == "c":
            continue
        need(w[0].isdigit() and w[-1] == "0", f"LRAT: bad line {line[:40]!r}")
        if w[1] == "d":
            yield ("delete", int(w[0]), None, [int(x) for x in w[2:-1]])
            continue
        k = w.index("0", 1)
        need(k < len(w) - 1, f"LRAT: step {w[0]} has no hints")
        hints = [int(x) for x in w[k + 1:-1]]
        need(all(h > 0 for h in hints), f"LRAT: step {w[0]} is not a RUP step")
        yield ("rup", int(w[0]), [int(x) for x in w[1:k]], hints)


# ---------------------------------------------------------------- ground programs
# statement: ("rule", h, pos, neg) | ("choice", a, pos, neg) | ("constraint", pos, neg)

def program(atom_order, clauses):
    """Every atom may hold; every clause is a constraint."""
    return ([("choice", a, (), ()) for a in atom_order]
            + [("constraint", tuple(a for a, s in c if not s), tuple(a for a, s in c if s)) for c in clauses])


def normal_rules(statements):
    """Rules head :- pos, not neg, with one head `falsum` for all constraints."""
    out = []
    for st in statements:
        if st[0] == "rule":
            out.append(st[1:])
        elif st[0] == "choice":
            _, a, p, q = st
            out += [(a, p, (*q, ("out", a))), (("out", a), p, (*q, a))]
        else:
            out.append(("falsum", st[1], (*st[2], "falsum")))
    return out


def is_stable(rules, model):
    """The model is the least model of its reduct, by a fixed point from the empty set."""
    left = [(h, p) for h, p, q in rules if not set(q) & model]
    true = set()
    while True:
        new = {h for h, p in left if set(p) <= true} - true
        if not new:
            return true == model
        true |= new


def stable_answer(statements, chosen):
    """The set of visible atoms extends to a stable model."""
    out = {("out", st[1]) for st in statements if st[0] == "choice" and st[1] not in chosen
           and set(st[2]) <= chosen and not set(st[3]) & chosen}
    return is_stable(normal_rules(statements), set(chosen) | out)


def last_places(xs):
    """Each element once, at its last occurrence."""
    return list(dict.fromkeys(reversed(xs)))[::-1]


class Completion:
    """The input clauses of a program's certificate and its special steps.

    Variables: atoms in order of last occurrence, then bodies with other than one literal. A literal is
    the number of its variable from 1; the atom lists of loop and Hall steps count from 0."""

    def __init__(self, rules):
        self.rules = rules
        heads = {}
        for r in rules:
            heads.setdefault(r[0], []).append(r)
        self.false = {h for h, rs in heads.items() if all(h in q for _, _, q in rs)}
        self.atoms = last_places([a for h, p, q in rules for a in (h, *p, *q)])
        bodies = last_places([("body", p, q) for h, p, q in rules if h not in self.false and len(p) + len(q) != 1])
        self.number = {v: i for i, v in enumerate([*self.atoms, *bodies], 1)}
        num, inputs = self.number, []
        for h, p, q in rules:
            if h in self.false:
                inputs.append([-num[a] for a in p] + [num[a] for a in q if a != h])
                continue
            inputs.append([-self.body(p, q), num[h]])
            if len(p) + len(q) != 1:
                b = num["body", p, q]
                inputs.append([b] + [-num[a] for a in p] + [num[a] for a in q])
                inputs += [[-b, num[a]] for a in p] + [[-b, -num[a]] for a in q]
        for a in self.atoms:
            inputs.append([-num[a]] + ([] if a in self.false else [self.body(p, q) for _, p, q in heads.get(a, [])]))
        self.inputs = [list(dict.fromkeys(c)) for c in inputs]

    def body(self, p, q):
        if len(p) + len(q) == 1:
            return self.number[p[0]] if p else -self.number[q[0]]
        return self.number["body", p, q]

    def special(self, kind, i, clause, data):
        if kind == "loop":
            names, a = data
            need(all(0 <= x < len(self.atoms) for x in [*names, a]) and a in names, f"step {i}: bad atom")
            U = {self.atoms[x] for x in names}
            need(not U & self.false, f"step {i}: constraint head in a loop")
            want = {-(a + 1)} | {self.body(p, q) for h, p, q in self.rules if h in U and not set(p) & U}
            need(set(clause) == want, f"step {i}: not the loop clause")
        elif kind == "hall":
            groups, cliques = data
            need(all(1 <= l <= len(self.atoms) for l in clause), f"step {i}: not a clause of positive atoms")
            flat = [x for c in cliques for x in c]
            need(all(cliques) and len(set(flat)) == len(flat), f"step {i}: cliques are empty or overlap")
            need(all(0 <= x < len(self.atoms) for x in flat), f"step {i}: bad atom in a clique")
            pairs = {frozenset(p) for h, p, q in self.rules if h in self.false and len(p) == 2 and set(q) <= {h}}
            for c in cliques:
                for a, b in itertools.combinations(c, 2):
                    need(frozenset((self.atoms[a], self.atoms[b])) in pairs, f"step {i}: pair not excluded")
            need(len(set(groups)) == len(groups) and all(0 <= g < len(self.rules) for g in groups), f"step {i}: bad group")
            seen, inside = set(), {x + 1 for x in flat} | set(clause)
            for g in groups:
                h, p, q = self.rules[g]
                need(h in self.false and not p, f"step {i}: not an at-least-one constraint")
                members = {self.number[a] for a in q if a != h}
                need(not members & seen, f"step {i}: groups overlap")
                need(members <= inside, f"step {i}: group atom outside the cliques")
                seen |= members
            need(len(cliques) < len(groups), f"step {i}: too many cliques")
        else:
            raise Refused(f"step {i}: unknown kind {kind}")

    def check(self, steps):
        check_steps(self.inputs, steps, self.special)


# ---------------------------------------------------------------- MeTTa answers

def read_expr(text):
    """One parenthesised expression as nested tuples; integers become int."""
    toks = re.findall(r"[()]|[^\s()]+", text)
    stack = [[]]
    for t in toks:
        if t == "(":
            stack.append([])
        elif t == ")":
            need(len(stack) > 1, "answer: unbalanced brackets")
            x = tuple(stack.pop())
            stack[-1].append(x)
        else:
            stack[-1].append(int(t) if re.fullmatch(r"-?\d+", t) else t)
    need(len(stack) == 1 and len(stack[0]) == 1, "answer: expected one expression")
    return stack[0][0]


def metta_steps(cert):
    need(type(cert) is tuple and cert and cert[0] == "certificate", "answer: no certificate")
    for s in cert[1:]:
        need(type(s) is tuple and len(s) >= 4 and s[0] in ("rup", "loop", "hall"), "answer: unknown step")
        yield (s[0], s[1], list(s[2]), list(s[3]) if s[0] == "rup" else s[3:])
