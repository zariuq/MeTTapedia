"""Checked expressions and structural folds shared by the remaining source chapters."""

from dataclasses import dataclass
from hotg_objects import code
from judgment_check import chain
from lesson import HERE, native


def arrow(args, result):
    for a in reversed(args):
        result = ("to", a, result)
    return result


def read(t):
    if isinstance(t, str):
        return ("sym", t)
    h, *xs = t
    if h in ("fn", "all", "some"):
        body = read(xs[1])
        for x, ty in reversed(xs[0]):
            body = (h, x, ty, body)
        return body
    if h in ("implies", "and", "or"):
        return (h, *(read(x) for x in xs))
    out = read(h)
    for x in xs:
        out = ("app", out, read(x))
    return out


def encode(t, names):
    if t[0] == "sym":
        return code(t[1], tuple(reversed(names)))
    h, *xs = t
    if h in ("fn", "all", "some"):
        x, ty, b = xs
        return (h, ty, encode(b, [*names, x]))
    return ("call" if h == "app" else h, *(encode(x, names) for x in xs))


@dataclass
class Dialect:
    sorts: dict
    symbols: dict
    constructors: dict
    words: dict
    lang: str = "rocq"

    def sort(self, t):
        if isinstance(t, tuple):
            return f"({self.sort(t[1])} {'→' if self.lang == 'lean' else '->'} {self.sort(t[2])})"
        return self.sorts[t]

    def render(self, t, names=()):
        op, *xs = t
        if op == "bound":
            i, k = 0, xs[0]
            while k != "zero-index":
                if k[0] != "next-index":
                    raise ValueError(k)
                i, k = i + 1, k[1]
            return names[-i - 1]
        if op == "sym":
            return self.words.get(xs[0], xs[0])
        if op in ("fn", "all", "some"):
            x = "bound" + str(len(names))
            a, b = xs
            if self.lang == "lean":
                return (
                    "("
                    + {"fn": "fun ", "all": "∀ ", "some": "∃ "}[op]
                    + f"({x} : {self.sort(a)})"
                    + (" => " if op == "fn" else ", ")
                    + self.render(b, (*names, x))
                    + ")"
                )
            return (
                "("
                + {"fn": "fun ", "all": "forall ", "some": "exists "}[op]
                + f"({x} : {self.sort(a)})"
                + (" => " if op == "fn" else ", ")
                + self.render(b, (*names, x))
                + ")"
            )
        if op == "call":
            return f"({self.render(xs[0], names)} {self.render(xs[1], names)})"
        syms = (
            {"and": "∧", "or": "∨", "implies": "→"}
            if self.lang == "lean"
            else {"and": "/\\", "or": "\\/", "implies": "->"}
        )
        return "(" + f" {syms[op]} ".join(self.render(x, names) for x in xs) + ")"

    def facts(self):
        facts = [("object-sort", x) for x in self.sorts]
        sig = dict(self.symbols)
        for ty, cs in self.constructors.items():
            facts.append(("constructors", ty, chain([c for c, _ in cs])))
            for c, ts in cs:
                sig[c] = arrow(ts, ty)
                facts.append(("fields-of", ty, c, chain(ts)))
        return [*facts, *(("object-symbol", k, v) for k, v in sig.items())]

    def definition(self, form, work):
        tag, name, params, result, *rest = form
        if len(set(x for x, _ in params)) != len(params):
            raise ValueError("repeated parameter")
        ctx = [x for x, _ in params]
        ps = " ".join(f"({x} : {self.sort(s)})" for x, s in params)
        title = self.sort(result)
        if tag == "define":
            body = encode(read(("fn", params, rest[0])), [])
            ty = arrow([s for _, s in params], result)
            fs, _ = native(
                [
                    *self.facts(),
                    ("definition-body", name, ty, body),
                    ("object-request", "end", body, ty),
                ],
                work,
                [HERE / "object-types.tcalc"],
            )
            if ("checked-definition", name, ty, body) not in fs:
                raise ValueError(f"{name}: ill-typed body")
            return False, "", self.sort(ty), self.render(body)
        if tag != "fold":
            raise ValueError(tag)
        x, *cases = rest
        d = dict(params)[x]
        extra = [(p, t) for p, t in params if p != x]
        shapes = dict(self.constructors[d])
        bodies = {}
        branch_info = {}
        for pattern, expr in cases:
            c, *fields = pattern if isinstance(pattern, tuple) else (pattern,)
            if c in bodies or len(fields) != len(shapes[c]):
                raise ValueError("bad constructor case")
            rec = [v for v, t in zip(fields, shapes[c]) if t == d]
            locals_ = [p for p, _ in extra] + fields + ["rec-" + v for v in rec]
            if len(set(locals_)) != len(locals_):
                raise ValueError("repeated branch variable")
            candidate = encode(read(expr), locals_)
            bodies[c] = candidate
            branch_info[c] = (fields, rec)
        facts = [
            *self.facts(),
            ("fold", name, d, chain([s for _, s in extra]), result),
            *(("branch", name, c, t) for c, t in bodies.items()),
        ]
        fs, _ = native(
            facts,
            work,
            [HERE / "object-types.tcalc", HERE / "structural-closures.tcalc"],
        )
        if ("checked-fold", name) not in fs:
            raise ValueError(f"{name}: missing, ill-typed or non-structural branch")
        arms = []
        recursive = False
        for c in shapes:
            (body,) = (t[3] for t in fs if t[:3] == ("branch-ok", name, c))
            fields, rec = branch_info[c]
            args = [p for p, _ in extra] + fields
            for v in rec:
                # The continuation only ranges over parameters other than the
                # scrutinized argument. Its structural argument is fixed.
                apps = ["arg" + str(i) for i in range(len(extra))]
                inst = dict(zip([p for p, _ in extra], apps))
                inst[x] = v
                call = "(" + name + " " + " ".join(inst[p] for p in ctx) + ")"
                if extra:
                    call = (
                        "(fun "
                        + " ".join(
                            f"({a}:{self.sort(s)})" for a, (_, s) in zip(apps, extra)
                        )
                        + " => "
                        + call
                        + ")"
                    )
                args.append(call)
            rhs = self.render(body, tuple(args))
            recursive |= "(" + name + " " in rhs
            pat = " ".join(
                [self.words.get(("pattern", c), self.words.get(c, c)), *fields]
            )
            arms.append("| " + pat + (" => ") + rhs)
        match = f"match {x} with\n" + "\n".join(arms)
        if self.lang == "rocq":
            match += "\nend"
        return (
            recursive,
            ps + (f" {{struct {x}}}" if recursive and self.lang == "rocq" else ""),
            title,
            match,
        )
