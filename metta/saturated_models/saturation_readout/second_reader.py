"""A second reader for designated models of runs with a negative selection: bounded, and written
independently of negsel.py, eqlogic.py and tptp.py (it imports none of them).

  python3 -I -B second_reader.py PROBLEM OUTPUT CERTIFICATE --tptp DIR [--cap N]

It reads the problem with its includes and the prover output with its own parser. From the certificate it
takes only the name of the order (LPO or KBO with its precedence and weights). It orients the positive unit
equations of the output by that order, checks that every rule decreases and that every critical pair
joins, and evaluates every clause of the problem on every assignment of ground normal forms to its
variables, smallest first, up to a bound. It never declares a clause true: it reports how many instances it
checked and every instance it finds false. An atom is false exactly when no fact matches it, provided no
rule overlaps a fact pattern (then instances of facts by normal forms are normal); otherwise the search for
a fact instance is bounded and a counterexample that needs such an atom to be false is marked unconfirmed.
"""
import argparse, itertools, json, re, sys
from collections import Counter
from pathlib import Path

# terms: a variable is ("?", name); an application is (symbol, (arguments...))


def is_var(t):
    return t[0] == "?"


# ---------------------------------------------------------------- parsing

TOKEN = re.compile(r"""\s+|%[^\n]*|\#[^\n]*|/\*.*?\*/|'(?:[^'\\]|\\.)*'|"(?:[^"\\]|\\.)*"|!=|[A-Za-z0-9_$]+|[(),.|~=\[\]:&!?<>-]""", re.S)


def tokens(text):
    out, i = [], 0
    while i < len(text):
        m = TOKEN.match(text, i)
        if not m:
            raise ValueError(f"cannot read at {text[i:i + 30]!r}")
        s = m.group(0)
        i = m.end()
        if s[0].isspace() or s[0] in "%#" or s.startswith("/*"):
            continue
        if s[0] == "'" and "a" <= s[1] <= "z" and s[1:-1].replace("_", "a").isalnum() and s.isascii():
            s = s[1:-1]  # the quotes of 'abc' are not part of the name
        out.append(s)
    return out


class Reader:
    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else None

    def take(self, want=None):
        s = self.peek()
        if want is not None and s != want:
            raise ValueError(f"expected {want!r}, found {s!r}")
        self.i += 1
        return s

    def term(self):
        name = self.take()
        if name[0].isupper() or name[0] == "_":
            return ("?", name)
        args = []
        if self.peek() == "(":
            self.take("(")
            args.append(self.term())
            while self.peek() == ",":
                self.take(",")
                args.append(self.term())
            self.take(")")
        return (name, tuple(args))

    def literal(self):
        if self.peek() == "~":
            self.take("~")
            if self.peek() == "(":
                self.take("(")
                lit = self.literal()
                self.take(")")
            else:
                lit = self.literal()
            return (not lit[0], lit[1])
        left = self.term()
        if self.peek() == "=":
            self.take("=")
            return (True, ("=", (left, self.term())))
        if self.peek() == "!=":
            self.take("!=")
            return (False, ("=", (left, self.term())))
        return (True, left)

    def clause(self):
        depth = 0
        while self.peek() == "(":
            self.take("(")
            depth += 1
        lits = [self.literal()]
        while self.peek() == "|":
            self.take("|")
            lits.append(self.literal())
        for _ in range(depth):
            self.take(")")
        return lits

    def skip_to_close(self):
        depth = 0
        while True:
            s = self.take()
            if s in "([":
                depth += 1
            elif s in ")]":
                if depth == 0:
                    return
                depth -= 1


def statements(text):
    """Yield ('cnf', name, role, literals) and ('include', file, names or None)."""
    r = Reader(tokens(text))
    while r.peek() is not None:
        kind = r.take()
        r.take("(")
        if kind == "include":
            name = r.take().strip("'")
            names = None
            if r.peek() == ",":
                r.take(",")
                r.take("[")
                names = []
                while r.peek() != "]":
                    s = r.take()
                    if s != ",":
                        names.append(s.strip("'"))
                r.take("]")
            r.take(")")
            r.take(".")
            yield ("include", name, names)
        elif kind == "cnf":
            name = r.take().strip("'")
            r.take(",")
            role = r.take()
            r.take(",")
            lits = r.clause()
            if r.peek() == ",":
                r.take(",")
                r.skip_to_close()
            else:
                r.take(")")
            r.take(".")
            yield ("cnf", name, role, lits)
        else:
            raise ValueError(f"unsupported statement {kind}")


def read_problem(path, root, names=None):
    out = []
    for st in statements(Path(path).read_text()):
        if st[0] == "include":
            out += read_problem(Path(root) / st[1], root, st[2])
        elif names is None or st[1] in names:
            out.append((st[1], st[2], simplify(st[3])))
    return out


def simplify(lits):
    """Drop $false literals; None for a clause made true by $true."""
    out = []
    for pos, atom in lits:
        if atom == ("$true", ()):
            if pos:
                return None
            continue
        if atom == ("$false", ()):
            if not pos:
                return None
            continue
        out.append((pos, atom))
    return out


def read_output(path):
    """The final clauses, from the start of the saturation on. fresh_check.py adds the removed facts after its end."""
    text = Path(path).read_text()
    if "SZS output start Saturation" in text:
        text = text.split("SZS output start Saturation", 1)[1]
    chunks = re.findall(r"^cnf\(.*?\)\.\s*$", text, re.S | re.M)
    out = []
    for chunk in chunks:
        for st in statements(chunk):
            out.append((st[1], st[2], simplify(st[3])))
    return out


# ---------------------------------------------------------------- terms and orders

def variables(t, acc=None):
    acc = Counter() if acc is None else acc
    if is_var(t):
        acc[t] += 1
    else:
        for a in t[1]:
            variables(a, acc)
    return acc


def occurs(x, t):
    return t == x if is_var(t) else any(occurs(x, a) for a in t[1])


def size(t):
    return 1 if is_var(t) else 1 + sum(size(a) for a in t[1])


class Order:
    def __init__(self, spec, symbols):
        self.kind = spec["order"]
        prec = spec.get("precedence", [])
        self.rank = {f: len(prec) - i for i, f in enumerate(prec)}
        self.missing = sorted(set(symbols) - set(self.rank))
        self.w = spec.get("weights", {})
        self.w0 = spec.get("variable weight", 1)
        if self.kind == "kbo" and (self.w0 <= 0 or any(self.w.get(f, 1) < self.w0 for f in symbols)):
            raise ValueError("KBO weights must be at least the variable weight, which must be positive")

    def r(self, f):
        return self.rank.get(f, 0)

    def gt(self, s, t):
        return self.lpo(s, t) if self.kind == "lpo" else self.kbo(s, t)

    def lpo(self, s, t):
        if is_var(s):
            return False
        if is_var(t):
            return occurs(t, s)
        f, ss = s
        g, ts = t
        if any(a == t or self.lpo(a, t) for a in ss):
            return True
        if self.r(f) > self.r(g):
            return all(self.lpo(s, b) for b in ts)
        if f == g and len(ss) == len(ts):
            for a, b in zip(ss, ts):
                if a != b:
                    return self.lpo(a, b) and all(self.lpo(s, c) for c in ts)
        return False

    def weight(self, t):
        return self.w0 if is_var(t) else self.w.get(t[0], 1) + sum(self.weight(a) for a in t[1])

    def kbo(self, s, t):
        if is_var(s) or s == t:
            return False
        vs, vt = variables(s), variables(t)
        if any(vt[x] > vs[x] for x in vt):
            return False
        ws, wt = self.weight(s), self.weight(t)
        if ws != wt:
            return ws > wt
        if is_var(t):
            return occurs(t, s)
        f, ss = s
        g, ts = t
        if self.r(f) != self.r(g):
            return self.r(f) > self.r(g)
        if f == g and len(ss) == len(ts):
            for a, b in zip(ss, ts):
                if a != b:
                    return self.kbo(a, b)
        return False


# ---------------------------------------------------------------- rewriting

def match(p, t, s):
    if is_var(p):
        if p in s:
            return s if s[p] == t else None
        s = dict(s)
        s[p] = t
        return s
    if is_var(t) or p[0] != t[0] or len(p[1]) != len(t[1]):
        return None
    for a, b in zip(p[1], t[1]):
        s = match(a, b, s)
        if s is None:
            return None
    return s


def subst(t, s):
    if is_var(t):
        return s.get(t, t)
    return (t[0], tuple(subst(a, s) for a in t[1]))


class Rules:
    def __init__(self, rules):
        self.rules = rules
        self.memo = {}

    def step_root(self, t):
        for l, r in self.rules:
            s = match(l, t, {})
            if s is not None:
                return subst(r, s)
        return None

    def nf(self, t):
        if t in self.memo:
            return self.memo[t]
        u = t if is_var(t) else (t[0], tuple(self.nf(a) for a in t[1]))
        v = self.step_root(u) if not is_var(u) else None
        out = u if v is None else self.nf(v)
        self.memo[t] = out
        return out


def unify(a, b, s):
    a, b = walk(a, s), walk(b, s)
    if a == b:
        return s
    if is_var(a):
        return None if occurs_s(a, b, s) else {**s, a: b}
    if is_var(b):
        return None if occurs_s(b, a, s) else {**s, b: a}
    if a[0] != b[0] or len(a[1]) != len(b[1]):
        return None
    for x, y in zip(a[1], b[1]):
        s = unify(x, y, s)
        if s is None:
            return None
    return s


def walk(t, s):
    while is_var(t) and t in s:
        t = s[t]
    return t


def occurs_s(x, t, s):
    t = walk(t, s)
    return t == x if is_var(t) else any(occurs_s(x, a, s) for a in t[1])


def resolve(t, s):
    t = walk(t, s)
    return t if is_var(t) else (t[0], tuple(resolve(a, s) for a in t[1]))


def rename(t, tag):
    return ("?", t[1] + tag) if is_var(t) else (t[0], tuple(rename(a, tag) for a in t[1]))


def positions(t, path=()):
    if is_var(t):
        return
    yield path, t
    for i, a in enumerate(t[1]):
        yield from positions(a, path + (i,))


def replace(t, path, u):
    if not path:
        return u
    args = list(t[1])
    args[path[0]] = replace(args[path[0]], path[1:], u)
    return (t[0], tuple(args))


def critical_pairs(rules):
    for i, (l1, r1) in enumerate(rules):
        for j, (l2, r2) in enumerate(rules):
            l2r, r2r = rename(l2, "'"), rename(r2, "'")
            for path, sub in positions(l1):
                if i == j and not path:
                    continue
                s = unify(sub, l2r, {})
                if s is not None:
                    yield (i, j, path, resolve(r1, s), resolve(replace(l1, path, r2r), s))


# ---------------------------------------------------------------- the model

def ground_normal_forms(symbols, rules, limit, max_size=8):
    by_size = {1: [(f, ()) for f, n in sorted(symbols) if n == 0 and rules.step_root((f, ())) is None]}
    pool = list(by_size[1])
    for n in range(2, max_size + 1):
        layer = []
        for f, k in sorted(symbols):
            if k == 0:
                continue
            for split in compositions(n - 1, k):
                for args in itertools.product(*(by_size.get(m, []) for m in split)):
                    t = (f, tuple(args))
                    if rules.step_root(t) is None:
                        layer.append(t)
                        if len(pool) + len(layer) >= limit:
                            return pool + layer
        by_size[n] = layer
        pool += layer
    return pool


def compositions(n, k):
    if k == 1:
        if n >= 1:
            yield (n,)
        return
    for first in range(1, n - k + 2):
        for rest in compositions(n - first, k - 1):
            yield (first,) + rest


def check(problem, output, cert, root, cap):
    given = [c for c in read_problem(problem, root) if c[2] is not None]
    if not given:
        return {"result": "invalid", "reason": "no input clause was read"}
    final = [c for c in read_output(output) if c[2] is not None]
    units = [lits[0][1] for _, _, lits in final if len(lits) == 1 and lits[0][0]]
    symbols = set()

    def collect(t):
        if not is_var(t):
            symbols.add((t[0], len(t[1])))
            for a in t[1]:
                collect(a)

    for _, _, lits in given:
        for _, atom in lits:
            for a in (atom[1] if atom[0] == "=" else atom[1]):
                collect(a)
    for atom in units:
        for a in atom[1]:
            collect(a)
    if not any(n == 0 for _, n in symbols):
        symbols.add(("c0'", 0))
    order = Order(cert["order"], {f for f, _ in symbols})
    rule_list, facts = [], []
    for atom in units:
        if atom[0] == "=":
            l, r = atom[1]
            if order.gt(l, r):
                rule_list.append((l, r))
            elif order.gt(r, l):
                rule_list.append((r, l))
            else:
                return {"result": "invalid", "reason": f"the order does not orient {show(l)} = {show(r)}"}
        else:
            facts.append(atom)
    rules = Rules(rule_list)
    for i, j, path, a, b in critical_pairs(rule_list):
        if rules.nf(a) != rules.nf(b):
            return {"result": "invalid", "reason": f"critical pair of rules {i} and {j} at {path} does not join: "
                                                     f"{show(rules.nf(a))} and {show(rules.nf(b))}"}
    facts = [rules.nf(f) for f in facts]
    lhs = [l for l, _ in rule_list]
    exact = {}
    for f in facts:
        overlap = any(unify(sub, rename(l, "'"), {}) is not None for l in lhs for _, sub in positions(f)
                      if sub is not f)
        exact[f[0]] = exact.get(f[0], True) and not overlap
    pool = ground_normal_forms(symbols, rules, limit=400)
    small = pool[:30]
    instances = {}
    for f in facts:
        vs = sorted(variables(f), key=str)
        if not vs:
            instances.setdefault(f[0], set()).add(f)
            continue
        k = max(1, int(round(min(len(small), 4000 ** (1 / len(vs))))))
        for vals in itertools.product(small[:k], repeat=len(vs)):
            instances.setdefault(f[0], set()).add(rules.nf(subst(f, dict(zip(vs, vals)))))

    def atom_true(a):
        if a[0] == "=":
            return rules.nf(a[1][0]) == rules.nf(a[1][1]), True
        a = rules.nf(a)
        if any(match(f, a, {}) is not None for f in facts if f[0] == a[0] and len(f[1]) == len(a[1])):
            return True, True
        if a in instances.get(a[0], ()):
            return True, True
        return False, exact.get(a[0], True)

    report = {"rules": len(rule_list), "facts": len(facts), "normal forms": len(pool),
              "missing from precedence": order.missing, "clauses": []}
    for name, role, lits in given:
        vs = sorted(set().union(*[variables(a) for _, atom in lits for a in atom[1]]) if lits else set(), key=str)
        k = len(pool) if not vs else max(1, min(len(pool), int(cap ** (1 / len(vs)))))
        checked, false, unconfirmed = 0, [], 0
        for vals in itertools.product(pool[:k], repeat=len(vs)):
            s = dict(zip(vs, vals))
            sure, holds = True, False
            for pos, atom in lits:
                value, exactly = atom_true(subst(atom, s) if atom[0] != "=" else ("=", tuple(subst(a, s) for a in atom[1])))
                if value == pos:
                    holds = True
                    break
                if pos and not value and not exactly:
                    sure = False
            checked += 1
            if not holds:
                if sure:
                    false.append({show(v): show(t) for v, t in s.items()})
                    if len(false) >= 3:
                        break
                else:
                    unconfirmed += 1
        report["clauses"].append({"clause": name, "variables": len(vs), "instances": checked,
                                  "false": false, "unconfirmed": unconfirmed})
    bad = [c["clause"] for c in report["clauses"] if c["false"]]
    unsure = [c["clause"] for c in report["clauses"] if c["unconfirmed"] and not c["false"]]
    report["result"] = "false" if bad else ("unconfirmed" if unsure else "no counterexample")
    report["false clauses"], report["unconfirmed clauses"] = bad, unsure
    return report


def show(t):
    if is_var(t):
        return t[1]
    if t[0] == "=":
        return f"{show(t[1][0])} = {show(t[1][1])}"
    return t[0] if not t[1] else f"{t[0]}({','.join(show(a) for a in t[1])})"


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("problem")
    ap.add_argument("output")
    ap.add_argument("certificate")
    ap.add_argument("--tptp", required=True)
    ap.add_argument("--cap", type=int, default=20000, help="instances per clause")
    a = ap.parse_args()
    cert = json.loads(Path(a.certificate).read_text())
    rep = check(a.problem, a.output, cert, a.tptp, a.cap)
    print(json.dumps(rep))


if __name__ == "__main__":
    main()
