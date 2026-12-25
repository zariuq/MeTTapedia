"""First-order TPTP formulas (fof and cnf) and their truth in a finite model; independent of the provers.

  python3 -I -B fol.py PROBLEM.p VAMPIRE_FMB_OUTPUT --tptp TPTP

read_formulas parses fof and cnf statements with includes into a small syntax tree:
  ("atom", pred, args) ("eq", s, t) ("not", f) ("and"|"or", f, g) ("imp"|"iff"|"xor"|"nand"|"nor", f, g)
  ("all"|"ex", [vars], f) ("true",) ("false",); terms as in tptp.py (a variable is a str).
read_fmb reads a finite model from Vampire's FiniteModel block: domain elements, constants, functions,
predicates (closed-world: atoms not listed are false; a listed negative atom is false too).
check evaluates every formula (conjectures negated, as the problem asserts their negation) over all
assignments of the finite domain and reports the first false one.
"""
import sys as _sys, json, argparse, itertools, re, sys
from pathlib import Path

TOK = re.compile(r"""\s*(?:(%[^\n]*)|(/\*.*?\*/)|('(?:[^'\\]|\\.)*')|("(?:[^"\\]|\\.)*")|
                   ([A-Z][A-Za-z0-9_]*)|(\$?\$?[a-z][A-Za-z0-9_$]*)|([0-9]+)|
                   (<=>|<~>|=>|<=|~\||~&|!=|[(),.=~|&!?:\[\]>*]))""", re.S | re.X)


def tokens(text):
    out, pos = [], 0
    while pos < len(text):
        m = TOK.match(text, pos)
        if not m or m.end() == pos:
            if text[pos:].strip() == "":
                break
            raise ValueError(f"cannot read {text[pos:pos + 40]!r}")
        pos = m.end()
        if m[1] or m[2]:
            continue
        g = next(x for x in m.groups()[2:] if x is not None)
        if m[3] and re.fullmatch(r"'[a-z][A-Za-z0-9_]*'", g):
            g = g[1:-1]  # 'abc' and abc are the same name
        kind = "var" if m[5] else "word" if (m[3] or m[6] or m[7] or m[4]) else "p"
        out.append((kind, g))
    return out


class P:
    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else (None, None)

    def take(self, v=None):
        tok = self.peek()
        if tok[0] is None or (v is not None and tok[1] != v):
            raise ValueError(f"expected {v!r}, found {tok[1]!r} at {self.i}")
        self.i += 1
        return tok

    def term(self):
        kind, v = self.take()
        if kind == "var":
            return v
        if kind != "word":
            raise ValueError(f"term expected, found {v!r}")
        if v[0] == '"' or v[0].isdigit() or (v[0] == "$" and v not in ("$true", "$false")):
            raise ValueError(f"{v} has a fixed meaning that is not read here")
        if self.peek()[1] == "(":
            self.take("(")
            args = [self.term()]
            while self.peek()[1] == ",":
                self.take(",")
                args.append(self.term())
            self.take(")")
            return (v, *args)
        return (v,)

    def unit(self):
        kind, v = self.peek()
        if v == "~":
            self.take()
            return ("not", self.unit())
        if v == "(":
            self.take("(")
            f = self.formula()
            self.take(")")
            return f
        if v in ("!", "?"):
            self.take()
            self.take("[")
            vs = []
            while True:
                kind, x = self.take()
                if kind != "var":
                    raise ValueError(f"variable expected, found {x!r}")
                vs.append(x)
                if self.peek()[1] == ":":  # a typed variable X:$i
                    self.take(":")
                    if self.take()[1] != "$i":
                        raise ValueError("only the sort $i is read here")
                if self.peek()[1] != ",":
                    break
                self.take(",")
            self.take("]")
            self.take(":")
            return ("all" if v == "!" else "ex", vs, self.unit())
        left = self.term()
        if self.peek()[1] in ("=", "!="):
            op = self.take()[1]
            right = self.term()
            return ("eq", left, right) if op == "=" else ("not", ("eq", left, right))
        if left == ("$true",):
            return ("true",)
        if left == ("$false",):
            return ("false",)
        return ("atom", left[0], left[1:])

    def formula(self):
        f = self.unit()
        ops = {"&": "and", "|": "or", "=>": "imp", "<=": "pmi", "<=>": "iff", "<~>": "xor", "~|": "nor", "~&": "nand"}
        op = ops.get(self.peek()[1])
        if op in ("and", "or"):
            # a chain of one associative connective becomes a balanced tree, so that long conjunctions
            # and disjunctions do not nest deeply
            parts = [f]
            while ops.get(self.peek()[1]) == op:
                self.take()
                parts.append(self.unit())
            f = balanced(op, parts)
        elif op:
            self.take()
            g = self.unit()
            f = (op, f, g) if op != "pmi" else ("imp", g, f)
        if self.peek()[1] in ops:  # not in the grammar: E refuses a | b & c, Vampire reads a | (b & c)
            raise ValueError("two connectives without parentheses")
        return f

    def skip(self):
        depth = 0
        while True:
            kind, v = self.take()
            if v in "([":
                depth += 1
            elif v in ")]":
                depth -= 1
                if depth < 0:
                    self.i -= 1
                    return
            if depth == 0 and self.peek()[1] in (",", ")"):
                return

    def statements(self):
        while self.peek()[0] is not None:
            kind, v = self.take()
            if v == "include":
                self.take("(")
                name = self.take()[1].strip("'")
                if self.peek()[1] == ",":
                    self.take(",")
                    self.skip()
                self.take(")")
                self.take(".")
                yield ("include", name)
                continue
            if v not in ("fof", "cnf", "tff"):
                raise ValueError(f"unsupported statement {v}")
            self.take("(")
            name = self.take()[1]
            self.take(",")
            role = self.take()[1]
            self.take(",")
            if role == "type":
                self.skip()
                f = None
            else:
                f = self.formula()
            while self.peek()[1] == ",":
                self.take(",")
                self.skip()
            self.take(")")
            self.take(".")
            if f is not None:
                if v == "cnf":
                    f = ("all", sorted(set(free(f))), f)
                yield (role, name, f)


_sys.setrecursionlimit(max(_sys.getrecursionlimit(), 20000))


def balanced(op, parts):
    if len(parts) == 1:
        return parts[0]
    mid = len(parts) // 2
    return (op, balanced(op, parts[:mid]), balanced(op, parts[mid:]))


def free(f, bound=()):
    k = f[0]
    if k == "atom":
        return [x for t in f[2] for x in tvars(t) if x not in bound]
    if k == "eq":
        return [x for t in f[1:] for x in tvars(t) if x not in bound]
    if k in ("all", "ex"):
        return free(f[2], bound + tuple(f[1]))
    if k in ("true", "false"):
        return []
    return [x for g in f[1:] for x in free(g, bound)]


def tvars(t):
    if isinstance(t, str):
        return [t]
    return [x for a in t[1:] for x in tvars(a)]


def read_formulas(path, root):
    out = []

    def visit(p):
        for st in P(tokens(Path(p).read_text())).statements():
            if st[0] == "include":
                visit(root / st[1])
            else:
                out.append(st)
    visit(path)
    return out


def read_fmb(text):
    block = text.split("SZS output start FiniteModel")[1].split("SZS output end FiniteModel")[0]
    block = block.split("\n", 1)[1]
    stmts = list(P(tokens(block)).statements())
    dom, const, fun, pred = [], {}, {}, {}
    for role, name, f in stmts:
        body = f
        while body[0] == "all":
            body = body[2]
        for lit in flat(body):
            neg = lit[0] == "not"
            atom = lit[1] if neg else lit
            if name.strip("'").startswith("finite_domain"):
                if atom[0] == "eq":
                    dom.append(atom[2][0])
            elif atom[0] == "eq" and not neg:
                l, r = atom[1], atom[2]
                if len(l) == 1:
                    const[l[0]] = r[0]
                else:
                    fun[(l[0], tuple(a[0] for a in l[1:]))] = r[0]
            elif atom[0] == "atom":
                pred[(atom[1], tuple(a[0] for a in atom[2]))] = not neg
    if not dom:
        raise ValueError("the model has no domain")
    outside = {*const.values(), *fun.values(), *(x for _, args in [*fun, *pred] for x in args)} - set(dom)
    if outside:
        raise ValueError(f"{sorted(outside)[0]} is not an element of the domain")
    return dom, const, fun, pred


def flat(f):
    if f[0] in ("and", "or"):
        return flat(f[1]) + flat(f[2])
    return [f]


def value(t, rho, model):
    dom, const, fun, pred = model
    if isinstance(t, str):
        return rho[t]
    if len(t) == 1:
        if t[0] in const:
            return const[t[0]]
        if t[0] in dom:
            return t[0]
        raise KeyError(f"no value for the constant {t[0]}")
    key = (t[0], tuple(value(a, rho, model) for a in t[1:]))
    if key not in fun:
        raise KeyError(f"no value for {key}")
    return fun[key]


def true(f, rho, model, plain=False):
    k = f[0]
    if k == "true":
        return True
    if k == "false":
        return False
    if k == "atom":
        return model[3].get((f[1], tuple(value(a, rho, model) for a in f[2])), False)
    if k == "eq":
        return value(f[1], rho, model) == value(f[2], rho, model)
    if k == "not":
        return not true(f[1], rho, model, plain)
    if k == "and":
        return true(f[1], rho, model, plain) and true(f[2], rho, model, plain)
    if k == "or":
        return true(f[1], rho, model, plain) or true(f[2], rho, model, plain)
    if k == "imp":
        return (not true(f[1], rho, model, plain)) or true(f[2], rho, model, plain)
    if k == "iff":
        return true(f[1], rho, model, plain) == true(f[2], rho, model, plain)
    if k == "xor":
        return true(f[1], rho, model, plain) != true(f[2], rho, model, plain)
    if k == "nand":
        return not (true(f[1], rho, model, plain) and true(f[2], rho, model, plain))
    if k == "nor":
        return not (true(f[1], rho, model, plain) or true(f[2], rho, model, plain))
    if k in ("all", "ex"):
        parts = spread("and" if k == "ex" else "or", f[2], [])
        if len(parts) > 1 and not plain:
            found = search(f[1], parts, k == "ex", rho, model)
            return found if k == "ex" else not found
        q = all if k == "all" else any
        return q(true(f[2], {**rho, **dict(zip(f[1], vals))}, model, plain)
                 for vals in itertools.product(model[0], repeat=len(f[1])))
    raise ValueError(k)


def spread(op, f, out):
    """The operands of a chain of one connective."""
    if f[0] == op:
        spread(op, f[1], out)
        spread(op, f[2], out)
    else:
        out.append(f)
    return out


def search(vs, parts, want, rho, model):
    """Is there an assignment of the variables vs under which every part has the value want? Variables are
    assigned in the order in which the parts mention them, and each part is evaluated as soon as its
    variables are assigned (an "exists" over a conjunction looks for a witness; a "for all" over a
    disjunction looks for a counterexample)."""
    scope = set(vs)
    needs = [set(free(p)) & scope for p in parts]
    order = []
    for n in needs:
        for x in sorted(n - set(order), key=lambda x: (vs.index(x) if x in vs else 0)):
            order.append(x)
    position = {x: i for i, x in enumerate(order)}
    ready = [[] for _ in order]
    first = []
    for j, n in enumerate(needs):
        (ready[max(position[x] for x in n)] if n else first).append(j)
    if not all(true(parts[j], rho, model) == want for j in first):
        return False

    def go(i, r):
        if i == len(order):
            return True
        for v in model[0]:
            r2 = {**r, order[i]: v}
            if all(true(parts[j], r2, model) == want for j in ready[i]) and go(i + 1, r2):
                return True
        return False

    return go(0, rho)


def miniscope(f):
    """An equivalent formula over a nonempty domain with every quantifier moved as far in as it goes: one
    variable per quantifier, conjunctions under "all" and disjunctions under "ex" split, parts without the
    variable moved out. Evaluation then enumerates only the variables a part depends on."""
    memo = {}

    def fv(g):
        key = id(g)
        if key not in memo:
            memo[key] = (g, frozenset(free(g)))
        return memo[key][1]

    def push(q, x, g):
        if x not in fv(g):
            return g
        k = g[0]
        if k == "not":
            return ("not", push("ex" if q == "all" else "all", x, g[1]))
        if k == "imp":
            return push(q, x, ("or", ("not", g[1]), g[2]))
        if k in ("and", "or"):
            split = "and" if q == "all" else "or"
            if k == split:
                return (k, push(q, x, g[1]), push(q, x, g[2]))
            if x not in fv(g[1]):
                return (k, g[1], push(q, x, g[2]))
            if x not in fv(g[2]):
                return (k, push(q, x, g[1]), g[2])
        if k == q:
            # keep one block per kind, so that a witness search sees all its variables at once
            return (q, [x] + list(g[1]), g[2])
        return (q, [x], g)

    def go(g):
        k = g[0]
        if k in ("all", "ex"):
            body = go(g[2])
            for x in reversed(g[1]):
                body = push(k, x, body)
            return body
        if k == "not":
            return ("not", go(g[1]))
        if k in ("and", "or", "imp", "iff", "xor", "nand", "nor"):
            return (k, go(g[1]), go(g[2]))
        return g

    return go(f)


def check(formulas, model):
    """The first formula that is false in the model, or None. A conjecture is asserted negated."""
    if not formulas:
        raise ValueError("no formula was read")
    for role, name, f in formulas:
        g = ("not", f) if role == "conjecture" else f
        if not true(miniscope(g), {}, model):
            return name
    return None


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("problem", type=Path)
    ap.add_argument("fmb", type=Path)
    ap.add_argument("--tptp", type=Path, required=True)
    a = ap.parse_args()
    model = read_fmb(a.fmb.read_text())
    bad = check(read_formulas(a.problem, a.tptp), model)
    print(json.dumps({"domain": len(model[0]), "false": None if bad is None else str(bad)}))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
