"""Small certificate producer for lambda-Pi introduction, elimination and conversion.

The native rules check types and beta instances. Readback uses the resulting
nameless body. Signatures and computational equations belong to their theory.
"""

from functools import lru_cache
from lesson import HERE, native


def C(n):
    return ("const", n)


def app(f, *args):
    for x in args:
        f = ("app", f, x)
    return f


def pi(a, b):
    return ("pi", a, ("lam", b))


TYPE = C("Type")
KIND = C("Kind")


def rewrite_vars(t, action, depth=0):
    if t[0] == "var":
        return action(int(t[1]), depth)
    if t[0] == "const":
        return t
    if t[0] == "lam":
        return ("lam", rewrite_vars(t[1], action, depth + 1))
    return (t[0], *(rewrite_vars(x, action, depth) for x in t[1:]))


@lru_cache(maxsize=8192)
def binder_extent(t):
    if t[0] == "var":
        return int(t[1]) + 1
    if t[0] == "const":
        return 0
    return (t[0] == "lam") + max(binder_extent(child) for child in t[1:])


@lru_cache(maxsize=8192)
def instance(body, arg):
    def at(k, d):
        if k == d:
            return rewrite_vars(arg, lambda i, j: ("var", str(i + d if i >= j else i)))
        return ("var", str(k - 1 if k > d else k))

    return rewrite_vars(body, at)


def abstract(t, local, d=0):
    if t == local:
        return ("var", str(d))
    if t[0] == "const":
        return t
    if t[0] == "var":
        return ("var", str(int(t[1]) + int(int(t[1]) >= d)))
    if t[0] == "lam":
        return ("lam", abstract(t[1], local, d + 1))
    return (t[0], *(abstract(x, local, d) for x in t[1:]))


def raw(t, names=()):
    if isinstance(t, str):
        return ("var", str(names.index(t))) if t in names else C(t)
    h, *xs = t
    if h in ("forall", "fn"):
        params, body = xs
        if not params:
            return raw(body, names)
        key, ty = params[0]
        b = raw((h, params[1:], body), (key, *names))
        return ("lam", b) if h == "fn" else pi(raw(ty, names), b)
    if h == "->":
        if len(xs) == 1:
            return raw(xs[0], names)
        return pi(raw(xs[0], names), raw(("->", *xs[1:]), (None, *names)))
    return app(raw(h, names), *map(lambda a: raw(a, names), xs))


def match(p, t, env):
    if p[0] == "const" and isinstance(p[1], str) and p[1].startswith("?"):
        return env.setdefault(p[1], t) == t
    if p[0] != t[0]:
        return False
    if p[0] in ("var", "const"):
        return p == t
    return all(match(a, b, env) for a, b in zip(p[1:], t[1:], strict=True))


def instantiate(t, env):
    if t[0] == "const":
        return env.get(t[1], t)
    if t[0] == "var":
        return t
    return (t[0], *(instantiate(a, env) for a in t[1:]))


class Checker:
    def __init__(self, profile="lf"):
        self.profile = profile
        self.types = {"Type": KIND}
        self.sorts = (
            [TYPE, KIND] if profile in ("lf", "cc") else [C("Prop"), TYPE, KIND]
        )
        if profile in ("cic", "predicative", "level"):
            self.types["Prop"] = TYPE
        if profile in ("predicative", "level"):
            self.sorts.append(C("Upper"))
            self.types["Kind"] = C("Upper")
        self.ranks = {s: (i, 0) for i, s in enumerate(self.sorts)}
        if profile == "level":
            # (a,b) denotes max(a-1, u+b-1); b=0 omits the parameter.
            # Only the levels occurring in this chapter's symbolic telescope are needed.
            for a in range(1, 4):
                for b in range(1, a + 1):
                    name = (
                        "U"
                        if a == b == 1
                        else f"U{a - 1}"
                        if a == b
                        else f"Join{a}_{b}"
                    )
                    sort = C(name)
                    self.sorts.append(sort)
                    self.ranks[sort] = (a, b)
            by_rank = {rank: s for s, rank in self.ranks.items()}
            for s, (a, b) in self.ranks.items():
                if b and a < 3:
                    self.types[s[1]] = by_rank[a + 1, b + 1]
        self.defs = {}
        self.rewrites = []
        self.notation = {}
        self.laws = []
        self.clear()

    def clear(self):
        self.facts = []
        self.serial = 0
        self.wh = {}
        self.equal = {}
        self.formations = {}
        self.domains = {}
        self.instance_extent = 0

    def checked_instance(self, body, arg):
        # The native substitution walks the body, then shifts the argument
        # under those binders. An intermediate type can be deeper than the goal.
        self.instance_extent = max(self.instance_extent, binder_extent(body) + binder_extent(arg) + 1)
        return instance(body, arg)

    def new(self):
        self.serial += 1
        return "node" + str(self.serial)

    def action(self, h, *xs):
        k = self.new()
        self.facts.append((h, k, *xs))
        return k

    def declare(self, name, ty, body=None):
        if name in self.types:
            raise ValueError(f"duplicate declaration {name}")
        self.types[name] = raw(ty)
        if body is not None:
            self.defs[name] = raw(body)

    def add_rewrite(self, name, a, b):
        l, r = raw(a), raw(b)

        def vars(t):
            if t[0] == "const":
                return {t[1]} if t[1].startswith("?") else set()
            if t[0] == "var":
                return set()
            return set().union(*(vars(x) for x in t[1:]))

        if vars(r) - vars(l):
            raise ValueError("unbound variable in equation")
        self.rewrites.append((name, l, r, sorted(vars(l))))

    def pattern_view(self, pattern, t, at_head=True, instances=None):
        if instances is None:
            instances = {}
        if (
            pattern[0] == "const"
            and isinstance(pattern[1], str)
            and pattern[1].startswith("?")
        ):
            other = instances.setdefault(pattern[1], t)
            if other != t:
                try:
                    p = self.conv(t, other)
                except ValueError:
                    return t, None
                return other, p
            return t, None
        val, p = (t, None) if at_head else self.whnf(t)
        if val == t:
            p = None
        if pattern[0] == val[0] == "app":
            f, pf = self.pattern_view(pattern[1], val[1], True, instances)
            a, pa = self.pattern_view(pattern[2], val[2], False, instances)
            if pf or pa:
                q = self.action(
                    "lf-app-cong",
                    pf or self.action("lf-id", val[1]),
                    pa or self.action("lf-id", val[2]),
                )
                p = self.action("lf-chain", p, q) if p else q
                val = app(f, a)
        return val, p

    def whnf(self, t):
        if t in self.wh:
            return self.wh[t]
        base = t
        steps = []
        seen = set()
        while t not in seen:
            seen.add(t)
            if t[0] == "const" and t[1] in self.defs:
                steps.append(self.action("lf-delta", t[1]))
                t = self.defs[t[1]]
                continue
            if t[0] == "app":
                f, x = t[1:]
                g, p = self.whnf(f)
                if f != g:
                    q = self.action("lf-id", x)
                    steps.append(self.action("lf-app-cong", p, q))
                    t = app(g, x)
                if g[0] == "lam":
                    steps.append(self.action("lf-beta", g[1], x))
                    t = self.checked_instance(g[1], x)
                    continue
            matched = False
            for name, l, r, vs in self.rewrites:

                def spine(u):
                    arity = 0
                    while u[0] == "app":
                        arity += 1
                        u = u[1]
                    return u, arity

                if spine(l) != spine(t):
                    continue
                candidate, view = self.pattern_view(l, t)
                env = {}
                if match(l, candidate, env):
                    if view:
                        steps.append(view)
                    q = self.new()
                    args = tuple(env.get(v, C("unused")) for v in vs)
                    self.facts.append(("lf-equation-use", q, name, ("args", *args)))
                    steps.append(q)
                    t = instantiate(r, env)
                    matched = True
                    break
            if not matched:
                break
        else:
            raise ValueError("cyclic conversion")
        proof = self.action("lf-id", base) if not steps else steps[0]
        for q in steps[1:]:
            proof = self.action("lf-chain", proof, q)
        self.wh[base] = (t, proof)
        return t, proof

    def conv(self, a, b):
        key = (a, b)
        if key in self.equal:
            return self.equal[key]
        if a == b:
            return self.action("lf-id", a)
        x, p = self.whnf(a)
        y, q = self.whnf(b)
        if x == y:
            e = self.action("lf-id", x)
        elif x[0] == y[0] == "app":
            e = self.action("lf-app-cong", self.conv(x[1], y[1]), self.conv(x[2], y[2]))
        elif x[0] == y[0] and x[0] in ("lam", "pi"):
            k = self.new()
            v = C(("eigen", k))
            u = x[-1] if x[0] == "lam" else x[2][1]
            w = y[-1] if y[0] == "lam" else y[2][1]
            child = self.conv(self.checked_instance(u, v), self.checked_instance(w, v))
            e = self.action("lf-binder-cong", k, child, u, w)
            if x[0] == "pi":
                e = self.action("lf-pi-cong", self.conv(x[1], y[1]), e)
        else:
            raise ValueError(f"conversion mismatch: {x!s:.180} vs {y!s:.180}")
        result = self.action(
            "lf-chain", self.action("lf-chain", p, e), self.action("lf-sym", q)
        )
        self.equal[key] = result
        return result

    def cast(self, s, node, term, src, dst):
        if src == dst:
            return node, term, dst
        k = self.new()
        self.facts.append(("lf-cast", s, k, node, self.conv(src, dst)))
        return k, term, dst

    def term(self, t, ctx, s, want=None):
        if isinstance(t, str):
            if t in ctx:
                obj, ty = ctx[t]
            else:
                obj, ty = C(t), self.types[t]
            k = self.new()
            self.facts.append(("lf-ref", s, k, obj[1]))
        else:
            h, *xs = t
            if h == "inferred-lambda":
                binder, hint, body = xs
                if want is not None and self.whnf(want)[0][0] == "pi":
                    return self.term(("intro", (binder,), body), ctx, s, want)
                if hint is None:
                    raise ValueError("untyped lambda in synthesis position")
                return self.term(("fn", ((binder, hint),), body), ctx, s, want)
            if isinstance(h, tuple) and h[0] == "inferred-lambda" and xs:
                from lf_notation import surface

                _, binder, hint, body = h
                # One erased lambda can occur at distinct domain types. In a beta redex
                # use the actual argument at this occurrence to recover its domain.
                try:
                    _, _, domain = self.term(xs[0], ctx, s)
                except (KeyError, ValueError):
                    if hint is None:
                        raise
                else:
                    hint = surface(domain, ctx, domains=self.domains)
                return self.term((("fn", ((binder, hint),), body), *xs), ctx, s, want)
            if h in ("irrelevant", "eta") and "refl" in self.notation:
                domain, x, *other = xs
                q, a, _ = self.term(domain, ctx, s)
                left, lhs, _ = self.term(x, ctx, s, a)
                e = self.new()
                if h == "irrelevant":
                    right, rhs, _ = self.term(other[0], ctx, s, a)
                    self.facts.append(("lf-proof-comparison", s, e, q, left, right))
                    refl = self.notation["proof-refl"][0]
                else:
                    if want is None or want[0] != "app":
                        raise ValueError("eta needs an equality goal")
                    rhs = want[2]
                    self.facts.append(("lf-eta", s, e, left, rhs))
                    refl = self.notation["refl"][1]
                ref, body, ty = self.term((refl, domain, x), ctx, s)
                if ty[0] != "app" or ty[2] != lhs:
                    raise ValueError("unexpected reflexivity type")
                conv = self.action("lf-app-cong", self.action("lf-id", ty[1]), e)
                k = self.new()
                self.facts.append(("lf-cast", s, k, ref, conv))
                target = app(ty[1], rhs)
                return (
                    self.cast(s, k, body, target, want) if want else (k, body, target)
                )
            if h == "walk" and "leibniz-path" in self.notation:
                from lf_notation import walk

                return self.term(walk(xs, ctx), ctx, s, want)
            if h == "back" and "leibniz-path" in self.notation:
                from lf_notation import local_expression

                pred, eq, reverse = self.notation["leibniz-path"]
                _, _, ty = self.term(xs[0], ctx, s)
                args = []
                while ty[0] == "app":
                    args.insert(0, ty[2])
                    ty = ty[1]
                if ty != C(pred) or len(args) != 1:
                    raise ValueError("reverse needs an equality proof")
                eqty = args[0]
                if eqty[0] != "app" or eqty[1][0] != "app" or eqty[1][1] != C(eq):
                    raise ValueError("reverse needs two endpoints")
                a, b = (local_expression(v, ctx) for v in (eqty[1][2], eqty[2]))
                return self.term((reverse, a, b, xs[0]), ctx, s, want)
            if h in ("fn", "intro", "forall", "->"):
                if h == "->":
                    if len(xs) == 1:
                        return self.term(xs[0], ctx, s, want)
                    params = [("_", xs[0])]
                    body = ("->", *xs[1:])
                    h = "forall"
                else:
                    params, body = xs
                if not params:
                    return self.term(body, ctx, s, want)
                entry, *remaining = params
                g = self.whnf(want)[0] if want is not None else None
                if h == "intro":
                    if not g or g[0] != "pi":
                        raise ValueError("intro requires a product")
                    x = entry
                    a = g[1]
                    from lf_notation import surface

                    key = (s, a)
                    if key not in self.formations:
                        at, actual, sort = self.term(
                            surface(a, ctx, domains=self.domains), ctx, s
                        )
                        if actual != a or sort not in self.sorts:
                            raise ValueError("unformed binder domain")
                        self.formations[key] = at
                    at = self.formations[key]
                else:
                    x, tyform = entry
                    at, a, sort = self.term(tyform, ctx, s)
                    if self.whnf(sort)[0] not in self.sorts:
                        raise ValueError("not a type annotation")
                child = self.new()
                v = C(("eigen", child))
                subwant = (
                    self.checked_instance(g[2][1], v)
                    if g and g[0] == "pi" and h != "forall"
                    else None
                )
                inner = (h, tuple(remaining), body) if remaining else body
                bp, b, bt = self.term(inner, {**ctx, x: (v, a)}, child, subwant)
                k = self.new()
                if h == "forall":
                    obj = pi(a, abstract(b, v))
                    ty = bt
                    if self.profile in ("predicative", "level") and bt != C("Prop"):
                        dims = tuple(map(max, zip(self.ranks[sort], self.ranks[bt])))
                        ty = next(s for s, rank in self.ranks.items() if rank == dims)
                    if bt not in self.sorts:
                        raise ValueError("invalid product range")
                    self.facts.append(("lf-pi", s, k, child, at, bp, a, obj[2][1]))
                else:
                    obj = ("lam", abstract(b, v))
                    ty = pi(a, abstract(bt, v))
                    self.domains[obj] = a
                    self.facts.append(
                        ("lf-intro", s, k, child, a, ty[2][1], obj[1], bp, at)
                    )
            else:
                k, obj, ty = self.term(h, ctx, s)
                for x in xs:
                    g, p = self.whnf(ty)
                    if g[0] != "pi":
                        raise ValueError(f"extra argument to {h}")
                    k, _, _ = self.cast(s, k, obj, ty, g)
                    q, arg, _ = self.term(x, ctx, s, g[1])
                    out = self.new()
                    self.facts.append(("lf-apply", s, out, k, q))
                    k = out
                    obj = app(obj, arg)
                    ty = self.checked_instance(g[2][1], arg)
        return self.cast(s, k, obj, ty, want) if want is not None else (k, obj, ty)

    def level_facts(self):
        return [("lf-predicative-sort", s, str(a), str(b)) for s,(a,b) in self.ranks.items()]

    def run(self, name, tyform, body, work, alter=None):
        self.clear()
        q, typ, sort = self.term(tyform, {}, "root")
        if sort not in self.sorts:
            raise ValueError("invalid declared type")
        p, t, _ = self.term(body, {}, "root", typ)
        facts = [
            *(("lf-symbol", n, ty) for n, ty in self.types.items()),
            *(("lf-definition", n, b) for n, b in self.defs.items()),
        ]
        if self.profile in ("predicative", "level"):
            facts += [("lf-sort", s) for s in self.sorts]
            facts += self.level_facts()
        else:
            facts += [
                ("lf-product", TYPE, TYPE, TYPE),
                ("lf-product", TYPE, KIND, KIND),
            ]
        if self.profile in ("cc", "cic"):
            facts.extend(
                [("lf-product", KIND, TYPE, TYPE), ("lf-product", KIND, KIND, KIND)]
            )
        if self.profile == "cic":
            facts.append(("lf-sort", C("Prop")))
            for u in (C("Prop"), TYPE, KIND):
                for v in (C("Prop"), TYPE, KIND):
                    facts.append(("lf-product", u, v, v))
        # Compile the selected theory equations. Every application checks the
        # original parameter occurrences and closure at the insertion site.
        for n, l, r, vs in self.rewrites:
            env = {v: ("$" + str(i)) for i, v in enumerate(vs)}

            def pat(t):
                if t[0] == "const" and t[1] in env:
                    return env[t[1]]
                if t[0] in ("const", "var"):
                    return t
                return (t[0], *(pat(a) for a in t[1:]))

            if vs:
                facts.append(
                    (
                        "rule",
                        "inspect-" + n,
                        (
                            "read",
                            (
                                "lf-equation-use",
                                "$p",
                                n,
                                ("args", *(env[v] for v in vs)),
                            ),
                        ),
                        ("make", *(("want", ("within", "0", env[v])) for v in vs)),
                    )
                )
            facts.append(
                (
                    "rule",
                    "apply-" + n,
                    (
                        "read",
                        ("lf-equation-use", "$p", n, ("args", *(env[v] for v in vs))),
                        *(("is-within", "0", env[v]) for v in vs),
                    ),
                    ("make", ("lf-equal", "$p", pat(l), pat(r))),
                )
            )

        bound = 2 + max(self.instance_extent, *(binder_extent(x) for x in
                              [*self.types.values(), *self.defs.values(), t, typ]))
        facts.extend(("next", str(i), str(i + 1)) for i in range(bound))
        facts.extend(("constant", n) for n in self.types)
        facts.extend(
            ("constant", ("eigen", fact[2]))
            for fact in self.facts
            if fact[0] == "lf-binder-cong"
        )
        facts.extend(
            ("constant", ("eigen", fact[3]))
            for fact in self.facts
            if fact[0] in ("lf-pi", "lf-intro")
        )
        facts += self.laws
        facts += self.facts + [
            ("lf-request", name, "root", p, t, typ),
            ("lf-formation", name, q, typ),
        ]
        fs, _ = native(
            alter(facts) if alter else facts,
            work,
            [
                HERE.parent / "binders/lessons/nameless.tcalc",
                HERE / "lambda-framework.tcalc",
            ],
            select=("lf-verified",name,t,typ),
        )
        if ("lf-verified", name, t, typ) not in fs:
            raise ValueError(f"{name}: native typing obligation open")
        return t, typ
