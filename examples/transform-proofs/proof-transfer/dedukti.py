from common import COURSE, Missing
from lesson import display
from sources import DK, run
from transfer import Transfer, render
from lf_source import Module
from lf_replay import raw
import re, hashlib


class Parser:
    def __init__(self, s):
        self.t = re.findall(r":=|-->|->|=>|[\w\']+(?:\.[\w\']+)*|\S", s)
        self.i = 0

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def take(self, v=None):
        t = self.peek()
        if t is None or v is not None and t != v:
            raise ValueError(f"expected {v} before {t}")
        self.i += 1
        return t

    def atom(self):
        if self.peek() == "(":
            self.take()
            v = self.exp()
            self.take(")")
            return v
        v = self.take()
        if not re.fullmatch(r"[\w']+(?:\.[\w']+)*", v):
            raise ValueError(v)
        return v

    def app(self):
        v = self.atom()
        args = []
        while self.peek() not in (None, ":", ":=", ")", "->", "=>", "-->"):
            args.append(self.atom())
        return (v, *args) if args else v

    def exp(self):
        v = self.app()
        kind = self.peek()
        if kind == ":":
            self.take()
            ty = self.app()
            op = self.take()
            if op not in ("->", "=>") or not isinstance(v, str):
                raise ValueError(v)
            return ("forall" if op == "->" else "fn", ((v, ty),), self.exp())
        if kind == "->":
            self.take()
            return ("->", v, self.exp())
        if kind == "=>":
            self.take()
            return ("intro", (v,), self.exp())
        return v

    def statement(self):
        if self.peek() == "[":
            self.take()
            ctx = []
            while self.peek() != "]":
                k = self.take()
                if k != ",":
                    ctx.append(k)
            self.take()
            l = self.exp()
            self.take("-->")
            r = self.exp()

            def pat(t):
                return (
                    "?" + t
                    if isinstance(t, str) and t in ctx
                    else tuple(pat(v) for v in t)
                    if isinstance(t, tuple)
                    else t
                )

            out = ("compute", pat(l), pat(r))
        else:
            tag = "symbol"
            if self.peek() == "def":
                self.take()
                tag = "operation"
            n = self.take()
            ps = []
            while self.peek() == "(":
                self.take()
                v = self.take()
                self.take(":")
                ty = self.exp()
                self.take(")")
                ps.append((v, ty))
            self.take(":")
            ty = self.exp()
            if ps:
                ty = ("forall", tuple(ps), ty)
            out = (tag, n, ty)
            if self.peek() == ":=":
                self.take()
                b = self.exp()
                out = ("body", n, ty, ("fn", tuple(ps), b) if ps else b)
        if self.peek() is not None:
            raise ValueError(f"trailing token {self.peek()}")
        return out


def source(path, work):
    p = COURSE / path
    cc = "curriculum_positive.dk" in p.name
    run([DK, "check", *(["--coc"] if cc else []), p], work)
    cleaned = re.sub(r"\(;.*?;\)", "", p.read_text(), flags=re.S)
    return [Parser(x).statement() for x in cleaned.split(".") if x.strip()]


class Interpretation:
    def __init__(self, transfer, micro):
        self.t = transfer
        self.m = micro
        self.names = {}
        self.grants = {}
        self.base = {
            "nat": "N",
            "u_nat": "N",
            "z": "zero",
            "s": "succ",
            "o": "Prop",
            "U": "Type",
            "Prop": "Prop",
            "impI": "dkIntro",
            "impE": "dkElim",
            "NatRec": "rectT",
            "rfl": "rflN",
            "refl": "refl",
            "J": "J",
        }
        if micro:
            self.param("D", "Type", False)
            self.t.m.setup(
                [
                    (
                        "transparent",
                        "leibniz",
                        ("->", "pD", "pD", "Prop"),
                        (
                            "fn",
                            (("x", "pD"), ("y", "pD")),
                            (
                                "forall",
                                (("P", ("->", "pD", "Prop")),),
                                ("->", ("P", "x"), ("P", "y")),
                            ),
                        ),
                    )
                ]
            )
            self.t.code["rocq"].append(
                "Definition leibniz (x y:pD) := forall P:pD->Prop,P x->P y."
            )
            self.t.words["rocq"]["leibniz"] = "leibniz"
            self.base["eq"] = "leibniz"

    def param(self, n, ty, grant):
        k = "p" + n
        self.t.m.checker.declare(k, ty)
        self.t.words["rocq"][k] = k
        self.t.code["rocq"].append(
            "Variable "
            + k
            + " : "
            + render(raw(ty), self.t.words["rocq"], "rocq")
            + "."
        )
        self.names[n] = k
        self.grants[n] = {n} if grant else set()

    def expr(self, t, ctx=(), used=None):
        if isinstance(t, str):
            if t in ctx:
                return t
            if t in self.names:
                if used is not None:
                    used.update(self.grants.get(t, ()))
                return self.names[t]
            if t in self.base:
                return self.base[t]
            if t == "Type":
                return "Type"
            raise Missing("source-signature", t)
        h, *xs = t
        recur = lambda v: self.expr(v, ctx, used)
        if h in ("forall", "fn"):
            ps = []
            inner = ctx
            for n, ty in xs[0]:
                ps.append((n, self.expr(ty, inner, used)))
                inner = (*inner, n)
            return (h, tuple(ps), self.expr(xs[1], inner, used))
        if h == "intro":
            return ("intro", xs[0], self.expr(xs[1], (*ctx, *xs[0]), used))
        if h == "->":
            return ("->", *map(recur, xs))
        if h in ("prf", "El") and h not in ctx and len(xs) == 1:
            return recur(xs[0])
        if h == "imp" and len(xs) == 2:
            return ("->", *map(recur, xs))
        if h == "eqn" and len(xs) == 2:
            return ("eq", "N", *map(recur, xs))
        if h in ("u_id", "Id") and len(xs) == 3:
            return ("eq", *map(recur, xs))
        return (recur(h), *map(recur, xs))

    def admit(self, n, ty):
        if not self.m and n in ("A", "B", "set", "In", "a", "b", "axMem", "axSym"):
            self.param(n, self.expr(ty), n.startswith("ax"))


def check(path, group, work, shared):
    from replay import record

    fs = source(path, work)
    m = Module("cc" if "curriculum_positive.dk" in path else "lf")
    t = Transfer(["rocq"], work)
    interpret = Interpretation(t, path.startswith("Micromath/"))
    byname = {n: (l, k) for l, k, n in group}
    rows = []
    eqs = 0
    from common import timed_items

    for op, n, *args in timed_items(
        fs, shared, path, lambda f: f[1] if f[1] in byname else None
    ):
        if op == "compute":
            eqs += 1
            m.setup([("compute", "eq" + str(eqs), n, args[0])])
            continue
        ty = args[0]
        b = None
        identity = ""
        size = 0
        if op != "body":
            m.setup([("signature", n, ty)])
            interpret.admit(n, ty)
            if n not in byname:
                continue
            status, key, detail = (
                "declaration",
                "rewrite-declaration",
                "signature with computation clauses; no standalone proof term",
            )
        else:
            b = args[1]
            identity = hashlib.sha256(display(b).encode()).hexdigest()
            m.prove(("lf-def", n, ty, b), work)
            try:
                used = set()
                T = interpret.expr(ty, used=used)
                term = interpret.expr(b, used=used)
                if interpret.m and n == "holds":

                    def result_prop(g):
                        if g == "Type":
                            return "Prop"
                        if g[0] == "forall":
                            return (g[0], g[1], result_prop(g[2]))
                        if g[0] == "->":
                            return (*g[:-1], result_prop(g[-1]))
                        raise ValueError(g)

                    T = result_prop(T)
                k, *_ = t.add(n, T, term)
                size = len(display(t.last_wire))
                interpret.names[n] = k
                interpret.grants[n] = used
                status, key, detail = (
                    ("relative" if used else "accepted"),
                    " ",
                    ",".join(sorted(used)),
                )
            except Missing as e:
                status, key, detail = "open", e.capability, str(e)
        l, k = byname[n]
        rows.append(
            record(path, l, k, n, status, key.strip(), detail, size, "rocq", identity)
        )
    return rows
