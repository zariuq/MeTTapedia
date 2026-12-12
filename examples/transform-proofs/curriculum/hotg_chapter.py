"""Author HOTG natural deduction over the existing scoped Transform rules.

Typed surface quantifiers elaborate to the binder lane. Each imported schema
gets a stock type ascription in the original theory before it can be cited.
"""

import re
from lesson import HERE, native, source_forms
from sources import COURSE, MEG, run
from logical_chapter import RULES
from judgment_check import chain
from hotg_objects import arguments, code, definitions, signature

SET = "set"
PROP = "prop"


def arrow(*args):
    out = args[-1]
    for x in reversed(args[:-1]):
        out = ("to", x, out)
    return out


TYPES = {
    "Empty": SET,
    "omega": SET,
    "In": arrow(SET, SET, PROP),
    **{k: arrow(SET, SET) for k in ("single", "ordsucc", "Power", "Union", "UnivOf")},
    "union": arrow(SET, SET, SET),
    "nat_p": arrow(SET, PROP),
    "Eps_i": arrow(arrow(SET, PROP), SET),
    "sep": arrow(SET, arrow(SET, PROP), SET),
    "repl": arrow(SET, arrow(SET, SET), SET),
}
BIND = ("all", "some", "fn")


def bind(kind, params, body):
    for x, sort in reversed(params):
        body = (kind, x, sort, body)
    return body


def app(f, *args):
    for a in args:
        f = ("app", f, a)
    return f


def imp(*args):
    res = args[-1]
    for a in reversed(args[:-1]):
        res = ("implies", a, res)
    return res


def atoms(t):
    if isinstance(t, str):
        return {t}
    return set().union(*(atoms(x) for x in t))


def fresh(t):
    used = atoms(t)
    i = 0
    while f"cfVar{i}" in used:
        i += 1
    return f"cfVar{i}"


def expression(t):
    if t == "True":
        return ("all", "cfTruth", PROP, imp("cfTruth", "cfTruth"))
    if t == "False":
        return ("all", "cfFalse", PROP, "cfFalse")
    if isinstance(t, str):
        return t
    h, *xs = t
    if h in BIND:
        return bind(h, xs[0], expression(xs[1]))
    a = list(map(expression, xs))
    if h == "=>":
        return imp(*a)
    if h in ("and", "or"):
        return (h, *a)
    if h == "not":
        return imp(a[0], expression("False"))
    if h == "iff":
        return ("and", imp(*a), imp(*reversed(a)))
    if h == "sub":
        z = fresh(t)
        return ("all", z, SET, imp(app("In", z, a[0]), app("In", z, a[1])))
    if h in ("seq", "peq"):
        sort = SET if h == "seq" else PROP
        q = fresh(t)
        return ("all", q, arrow(sort, sort, PROP), imp(app(q, *a), app(q, *reversed(a))))
    return app(expression(h) if isinstance(h, tuple) else h, *a)


def sub(t, k, v):
    if isinstance(t, str):
        return v if k == t else t
    if t[0] in BIND:
        h, x, s, b = t
        if x == k:
            return t
        if x in atoms(v):
            y = fresh((t, v, k))
            b = sub(b, x, y)
            x = y
        return (h, x, s, sub(b, k, v))
    return (t[0], *(sub(a, k, v) for a in t[1:]))


def normal(t):
    if isinstance(t, str):
        return t
    if t[0] in BIND:
        return (*t[:3], normal(t[3]))
    xs = tuple(map(normal, t[1:]))
    if t[0] == "app" and isinstance(xs[0], tuple) and xs[0][0] == "fn":
        return normal(sub(xs[0][3], xs[0][1], xs[1]))
    return (t[0], *xs)


def db(t, scope=()):
    if isinstance(t, str):
        return ("v", scope.index(t)) if t in scope else ("c", t)
    if t[0] in BIND:
        return (t[0], t[2], db(t[3], (t[1], *scope)))
    return (t[0], *(db(a, scope) for a in t[1:]))


def named(t):
    if isinstance(t, str):
        return t
    if t[0] in BIND:
        return ({"all": "forall", "some": "exists", "fn": "fn"}[t[0]], t[1], named(t[3]))
    return (t[0], *(named(a) for a in t[1:]))


def sort_of(t, ctx):
    if isinstance(t, str):
        if t.isdecimal():
            return SET
        if t in ctx:
            return ctx[t]
        return TYPES[t]
    h = t[0]
    if h in BIND:
        _, x, ty, b = t
        result = sort_of(b, {**ctx, x: ty})
        if h == "fn":
            return arrow(ty, result)
        if result != PROP:
            raise ValueError("quantified body is not a proposition")
        return PROP
    if h == "app":
        f = sort_of(t[1], ctx)
        if isinstance(f, tuple) and f[0] == "to" and f[1] == sort_of(t[2], ctx):
            return f[2]
        raise ValueError(f"ill-typed object application {t}")
    if h in ("and", "or", "implies") and all(sort_of(a, ctx) == PROP for a in t[1:]):
        return PROP
    raise ValueError(f"ill-typed proposition {t}")


def mg_sort(t):
    return t if isinstance(t, str) else f"({mg_sort(t[1])} -> {mg_sort(t[2])})"


def mg(t):
    if isinstance(t, str):
        return t
    op = t[0]
    if op in BIND:
        _, x, s, b = t
        word = {"all": "forall", "some": "exists", "fn": "fun"}[op]
        return f"({word} {x}:{mg_sort(s)} {' =>' if op == 'fn' else ','} {mg(b)})"
    if op in ("and", "or", "implies"):
        sym = {"and": "/\\", "or": "\\/", "implies": "->"}[op]
        return f"({mg(t[1])} {sym} {mg(t[2])})"
    f = t
    args = []
    while isinstance(f, tuple) and f[0] == "app":
        args.insert(0, f[2])
        f = f[1]
    vs = list(map(mg, args))
    if f == "In" and len(vs) == 2:
        return f"({vs[0]} :e {vs[1]})"
    if f == "single" and len(vs) == 1:
        return "{" + vs[0] + "}"
    if f == "union" and len(vs) == 2:
        return f"({vs[0]} :\\/: {vs[1]})"
    if f in ("repl", "sep") and len(vs) == 2:
        x = fresh(t)
        if f == "repl":
            return "{" + f"{vs[1]} {x}|{x} :e {vs[0]}" + "}"
        return "{" + f"{x} :e {vs[0]}|{vs[1]} {x}" + "}"
    return "(" + " ".join([mg(f), *vs]) + ")"


class Derivation:
    def __init__(self, library):
        self.library = library
        self.used = set()
        self.obligations = []

    def synth(self, p, objects, hyps):
        if isinstance(p, str):
            if p in hyps:
                return hyps[p], p, p
            self.used.add(p)
            return self.library[p], ("cite", p), p
        op, *xs = p
        if op == "call":
            ty, term, text = self.synth(xs[0], objects, hyps)
            for x in xs[1:]:
                ty = normal(ty)
                if ty[0] == "all":
                    o = expression(x)
                    if sort_of(o, objects) != ty[2]:
                        raise ValueError(f"wrong sort in {p}")
                    self.obligations.append(arguments(objects, o, ty[2]))
                    a, word = named(o), mg(o)
                    ty = sub(ty[3], ty[1], o)
                elif ty[0] == "implies":
                    a, word = self.check(x, ty[1], objects, hyps)
                    ty = ty[2]
                else:
                    raise ValueError(f"extra argument in {p}")
                term = ("apply", term, a)
                text = f"({text} {word})"
            return normal(ty), term, text
        if op in ("fst", "snd"):
            ty, v, text = self.synth(xs[0], objects, hyps)
            a, b = ty[1:]
            goal = a if op == "fst" else b
            return (
                goal,
                (op, v),
                f"({text} {mg(goal)} (fun cfLeft cfRight => {'cfLeft' if op == 'fst' else 'cfRight'}))",
            )
        raise ValueError(f"cannot infer {p}")

    def check(self, p, g, objects, hyps):
        g = normal(g)
        if isinstance(p, tuple):
            op, *xs = p
            if op == "intro":
                vs, body = xs
                for x in vs:
                    if x in objects or x in hyps:
                        raise ValueError(f"shadowed proof input {x}")
                    if g[0] == "all":
                        objects = {**objects, x: g[2]}
                        g = sub(g[3], g[1], x)
                    elif g[0] == "implies":
                        hyps = {**hyps, x: g[1]}
                        g = g[2]
                    else:
                        raise ValueError(f"unexpected introduction {p}")
                native_p, word = self.check(body, g, objects, hyps)
                for x in reversed(vs):
                    native_p = ("intro", x, native_p)
                return native_p, "(fun " + " ".join(vs) + " => " + word + ")"
            if op == "pair":
                if g[0] != "and":
                    raise ValueError(g)
                a, pa = self.check(xs[0], g[1], objects, hyps)
                b, pb = self.check(xs[1], g[2], objects, hyps)
                return ("pair", a, b), f"(fun cfGoal cfJoin => cfJoin {pa} {pb})"
            if op in ("inl", "inr"):
                if g[0] != "or":
                    raise ValueError(g)
                a, pa = self.check(xs[0], g[1 if op == "inl" else 2], objects, hyps)
                return (
                    op,
                    a,
                ), f"(fun cfGoal cfLeft cfRight => {'cfLeft' if op == 'inl' else 'cfRight'} {pa})"
            if op == "either":
                t, x, l, y, r = xs
                ty, v, pv = self.synth(t, objects, hyps)
                if ty[0] != "or":
                    raise ValueError(ty)
                a, pa = self.check(l, g, objects, {**hyps, x: ty[1]})
                b, pb = self.check(r, g, objects, {**hyps, y: ty[2]})
                return (
                    "either",
                    v,
                    x,
                    a,
                    y,
                    b,
                ), f"({pv} {mg(g)} (fun {x} => {pa}) (fun {y} => {pb}))"
            if op == "witness":
                t = expression(xs[0])
                if g[0] != "some" or sort_of(t, objects) != g[2]:
                    raise ValueError(g)
                self.obligations.append(arguments(objects, t, g[2]))
                a, pa = self.check(xs[1], sub(g[3], g[1], t), objects, hyps)
                return ("witness", named(t), a), f"(fun cfGoal cfPack => cfPack {mg(t)} {pa})"
            if op == "open":
                t, x, h, body = xs
                ty, v, pv = self.synth(t, objects, hyps)
                if ty[0] != "some" or x in objects or x in atoms(g):
                    raise ValueError("escaping existential witness")
                a, pa = self.check(
                    body, g, {**objects, x: ty[2]}, {**hyps, h: sub(ty[3], ty[1], x)}
                )
                return ("open", v, x, h, a), f"({pv} {mg(g)} (fun {x} {h} => {pa}))"
        actual, term, text = self.synth(p, objects, hyps)
        if db(normal(actual)) != db(g):
            raise ValueError(f"proof {p} has a different conclusion: {actual} vs {g}")
        return term, text


def check(n, work, *, path=None, lesson=None):
    if path is None:
        (path,) = (COURSE / "Megalodon").glob(n + "_*.mg")
    source, defined = definitions(path.read_text(), work)
    forms = source_forms(lesson or HERE / "chapters" / f"mega{n}.tcalc")
    library = {}
    imports = {}
    done = []
    declared = set()
    checked_missing_grant = False
    for kind, name, params, body, *proof in forms:
        if kind not in ("import", "prove"):
            raise ValueError(f"unknown HOTG lesson declaration {kind}")
        formula = bind("all", params, expression(body))
        if sort_of(formula, {}) != PROP or name in library:
            raise ValueError(name)
        if kind == "import":
            imports[name] = formula
            library[name] = formula
            continue
        d = Derivation(library)
        p = ("intro", tuple(x for x, _ in params), proof[0]) if params else proof[0]
        term, text = d.check(p, formula, {}, {})
        target = named(formula)
        facts = [
            *(("constant", k) for k in TYPES),
            *(("source-grant", k, named(library[k])) for k in sorted(d.used)),
        ]
        nums = {
            x: SET
            for t in (formula, proof[0], *(library[k] for k in d.used))
            for x in atoms(t)
            if x.isdecimal()
        }
        obligations = [
            ("at", "end", code(t), PROP) for t in (formula, *(library[k] for k in d.used))
        ]
        facts.extend(
            [
                *signature({**TYPES, **nums}),
                ("sort-obligations", name, chain([*obligations, *d.obligations])),
            ]
        )
        from binder_admission import admit

        admit(
            [("claim", name, target, term)],
            work,
            [*RULES, HERE / "hotg-conversion.tcalc", HERE / "object-types.tcalc"],
            reserved=(*TYPES, *d.used),
        )
        fs, _ = native(
            [*facts, ("claim", name, target, term)],
            work,
            [*RULES, HERE / "hotg-conversion.tcalc", HERE / "object-types.tcalc"],
        )
        if ("shown", name, target) not in fs or not any(
            a[:2] == ("sorted-proof", name) and a[3] == term for a in fs
        ):
            raise ValueError(f"{name}: Transform did not publish the named claim")
        if d.used and not checked_missing_grant:
            missing = sorted(d.used)[0]
            denied = [a for a in facts if a[:2] != ("source-grant", missing)]
            control, _ = native(
                [*denied, ("claim", name, target, term)],
                work,
                [*RULES, HERE / "hotg-conversion.tcalc", HERE / "object-types.tcalc"],
            )
            if any(a[:2] == ("sorted-proof", name) for a in control):
                raise ValueError(f"{name} survived removal of {missing}")
            checked_missing_grant = True
        if n == "02" and name == "test_rewrite":

            def change(t):
                if t == ("fn", "a", ("fn", "b", "a")):
                    return ("fn", "a", ("fn", "b", "b"))
                return tuple(change(x) for x in t) if isinstance(t, tuple) else t

            wrong = change(term)
            if wrong == term:
                raise ValueError("the altered predicate control did not change")
            control, _ = native(
                [*facts, ("claim", name, target, wrong)],
                work,
                [*RULES, HERE / "hotg-conversion.tcalc", HERE / "object-types.tcalc"],
            )
            if any(a[:2] == ("sorted-proof", name) for a in control):
                raise ValueError("the proof used the wrong equality predicate")
        block = re.search(
            r"^Theorem " + re.escape(name) + r"\s*:(.*?)\.\s*\n.*?\bQed\.", source, re.M | re.S
        )
        if not block:
            raise ValueError(name)
        new = []
        for k in sorted(d.used & (imports.keys() - declared)):
            new.append(f"Theorem CourseGrant{k} : {mg(imports[k])}.\nexact {k}.\nQed.")
            declared.add(k)
        new.extend(
            [
                f"Theorem CourseProof{name} : {mg(formula)}.\nexact {text}.\nQed.",
                f"Theorem {name} : {block[1]}.\nexact CourseProof{name}.\nQed.",
            ]
        )
        source = source[: block.start()] + "\n".join(new) + source[block.end() :]
        library[name] = formula
        done.append(name)
    if set(done) != set(re.findall(r"^Theorem (\w+)\s*:", path.read_text(), re.M)):
        raise ValueError("unmapped source theorem")
    f = work / f"Return{n}.mg"
    f.write_text(source)
    cmd = [MEG, "-v", "4"] if defined else [MEG]
    side = path.with_suffix(".mg.pre")
    if side.exists():
        cmd += ["-I", MEG.parents[1] / "examples/egal" / side.read_text().strip()]
    output = run([*cmd, f], work)
    assignments = {
        m[1]: (m[2], m[3])
        for m in re.finditer(r"^(\w+) := (.*?) was assigned id ([0-9a-f]{64})$", output, re.M)
    }
    for k in defined:
        if k not in assignments or assignments[k] != assignments.get("CourseBody" + k):
            raise ValueError(f"{k}: returned and original stock body or identity differ")
    return [*defined, *done]
