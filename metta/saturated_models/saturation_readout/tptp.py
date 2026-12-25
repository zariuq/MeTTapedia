"""A small reader for TPTP CNF, independent of the other tools in this repository.

Terms: a variable is a str; an application is a tuple (symbol, *arguments); a constant is (symbol,).
Literals: (positive, atom) with atom ("=", s, t) for equality, otherwise (predicate, *arguments).
Clauses: tuples of literals. Annotations (source, inference records) are skipped; the name and role are kept.
"""
import re
from pathlib import Path

TOKEN = re.compile(r"""\s*(?:(%[^\n]*)|(/\*.*?\*/)|('(?:[^'\\]|\\.)*')|("(?:[^"\\]|\\.)*")|
                       ([A-Z][A-Za-z0-9_]*)|(\$\$?[a-z][A-Za-z0-9_]*|[a-z][A-Za-z0-9_]*)|([0-9]+)|
                       (!=|=>|<=>|[(),.=~|\[\]:&!?]))""", re.S | re.X)


class ParseError(ValueError):
    pass


def tokens(text):
    out, pos = [], 0
    while pos < len(text):
        m = TOKEN.match(text, pos)
        if not m or m.end() == pos:
            if text[pos:].strip() == "":
                break
            raise ParseError(f"cannot read at {text[pos:pos + 40]!r}")
        pos = m.end()
        if m.group(1) or m.group(2):
            continue
        for kind, g in zip(("quoted", "string", "var", "word", "number", "punct"), m.groups()[2:]):
            if g is not None:
                if kind == "quoted" and re.fullmatch(r"'[a-z][A-Za-z0-9_]*'", g):
                    kind, g = "word", g[1:-1]  # 'abc' and abc are the same name
                out.append((kind, g))
                break
    return out


class Reader:
    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else (None, None)

    def take(self, value=None):
        tok = self.peek()
        if tok[0] is None or (value is not None and tok[1] != value):
            raise ParseError(f"expected {value!r}, found {tok[1]!r}")
        self.i += 1
        return tok

    def skip_balanced(self):
        """Skip one annotation term, whatever its shape."""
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

    def term(self):
        kind, v = self.take()
        if kind == "var":
            return v
        if kind not in ("word", "quoted", "number", "string"):
            raise ParseError(f"term expected, found {v!r}")
        if self.peek()[1] == "(":
            self.take("(")
            args = [self.term()]
            while self.peek()[1] == ",":
                self.take(",")
                args.append(self.term())
            self.take(")")
            return (v, *args)
        return (v,)

    def literal(self):
        if self.peek()[1] == "~":
            self.take("~")
            positive, atom = self.literal()
            return (not positive, atom)
        if self.peek()[1] == "(":
            self.take("(")
            lit = self.literal()
            self.take(")")
            return lit
        left = self.term()
        if self.peek()[1] in ("=", "!="):
            op = self.take()[1]
            right = self.term()
            return (op == "=", ("=", left, right))
        if isinstance(left, str):
            raise ParseError("a variable is not an atom")
        return (True, left)

    def disjunction(self):
        if self.peek()[1] == "(":
            # either a parenthesised disjunction or a parenthesised literal; read a disjunction
            save = self.i
            self.take("(")
            try:
                lits = self.disjunction()
                self.take(")")
                if self.peek()[1] in (",", ")"):
                    return lits
            except ParseError:
                pass
            self.i = save
        lits = [self.literal()]
        while self.peek()[1] == "|":
            self.take("|")
            lits.append(self.literal())
        return lits

    def statements(self):
        while self.peek()[0] is not None:
            kind, v = self.take()
            if v == "include":
                self.take("(")
                name = self.take()[1]
                self.take(")")
                self.take(".")
                yield ("include", name.strip("'"))
                continue
            if v != "cnf":
                raise ParseError(f"only cnf is supported, found {v!r}")
            self.take("(")
            name = self.take()[1]
            self.take(",")
            role = self.take()[1]
            self.take(",")
            lits = self.disjunction()
            while self.peek()[1] == ",":
                self.take(",")
                self.skip_balanced()
            self.take(")")
            self.take(".")
            yield ("cnf", name, role, tuple(drop_false(lits)))


def drop_false(lits):
    """$false as an atom is the empty disjunct; $true makes the clause a tautology (kept as written)."""
    return [l for l in lits if not (l[0] and l[1] == ("$false",))]


def read_text(text):
    return list(Reader(tokens(text)).statements())


def read_problem(path, root=None):
    """All clauses of a problem file with its includes, as (name, role, clause, origin)."""
    path = Path(path)
    root = Path(root) if root else path.parent
    out = []

    def visit(p, origin):
        for st in read_text(Path(p).read_text()):
            if st[0] == "include":
                visit(root / st[1], st[1])
            else:
                out.append((st[1], st[2], st[3], origin))

    visit(path, path.name)
    return out


def uses(clauses):
    """{symbol: (kind, number of arguments)} with the kinds "predicate" and "function". Raises ParseError for
    clauses that the checkers would misread: a symbol with a fixed meaning (numbers, distinct objects, words with
    $), a symbol with two arities, a name that is both a predicate and a function."""
    use = {}
    for clause in clauses:
        for _, atom in clause:
            found = [] if atom[0] == "=" else [("predicate", atom)]
            todo = list(atom[1:])
            while todo:
                t = todo.pop()
                if not isinstance(t, str):
                    found.append(("function", t))
                    todo.extend(t[1:])
            for kind, t in found:
                name, way = t[0], (kind, len(t) - 1)
                if name[0] in "$\"" or name[0].isdigit():
                    raise ParseError(f"the symbol {name} has a fixed meaning that is not read here")
                if use.setdefault(name, way) != way:
                    raise ParseError("{} is used as a {} with {} arguments and as a {} with {}".format(name, *use[name], *way))
    return use


def told_apart(clauses, use):
    """The clauses of a prover's output in which every symbol that is not used as in `use` has another name, such
    as sK1/f2 for a function with two arguments. The output is a proposal, so its other symbols may have any name;
    in particular two clausal forms of one problem can give one name to different Skolem functions."""
    use = dict(use)

    def name(kind, t):
        way = (kind, len(t) - 1)
        return t[0] if use.setdefault(t[0], way) == way else f"{t[0]}/{kind[0]}{way[1]}"

    def term(t):
        return t if isinstance(t, str) else (name("function", t), *map(term, t[1:]))

    def atom(a):
        return (a[0] if a[0] == "=" else name("predicate", a), *map(term, a[1:]))
    return [tuple((positive, atom(a)) for positive, a in clause) for clause in clauses]


def read_output(text):
    """The cnf statements of a prover's output. A statement may span lines; other lines are skipped."""
    out, i = [], 0
    while True:
        i = text.find("cnf(", i)
        if i < 0:
            return out
        if i > 0 and (text[i - 1].isalnum() or text[i - 1] == "_"):
            i += 4
            continue
        depth, j, quote = 0, i + 3, None
        while j < len(text):
            ch = text[j]
            if quote:
                if ch == "\\":
                    j += 1
                elif ch == quote:
                    quote = None
            elif ch in "'\"":
                quote = ch
            elif ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    break
            j += 1
        end = text.find(".", j)
        st = read_text(text[i:end + 1])
        out.extend((x[1], x[2], x[3]) for x in st if x[0] == "cnf")
        i = end + 1


def show(t):
    if isinstance(t, str):
        return t
    return t[0] if len(t) == 1 else f"{t[0]}({','.join(map(show, t[1:]))})"


def show_literal(lit):
    positive, a = lit
    if a[0] == "=":
        return f"{show(a[1])}{'=' if positive else '!='}{show(a[2])}"
    return ("" if positive else "~") + show(a)


def show_clause(c):
    return " | ".join(map(show_literal, c)) if c else "$false"
