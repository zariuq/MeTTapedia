from common import COURSE, Missing
from sources import MM0, run
from lesson import source_forms, display
from transfer import Transfer
import hashlib


def check(path, group, work, shared):
    from replay import record

    src = COURSE / path
    binary = work / "returned.mmb"
    spec = src.with_suffix(".mm0")
    run([MM0 / "mm0-rs/target/release/mm0-rs", "compile", "-s", src, binary], work)
    if binary.read_bytes() != src.with_suffix(".mmb").read_bytes():
        raise ValueError("MMU source bodies disagree with published binary")
    verifier = work / "mm0-c"
    run(["cc", "-O2", MM0 / "mm0-c/main.c", "-o", verifier], work)
    run([verifier, binary], work, data=spec.read_bytes())
    t = Transfer(["rocq"], work)
    byname = {n: (l, k) for l, k, n in group}
    rows = []
    laws = {}

    def obj(x):
        if x == ("point",):
            return "zero"
        if isinstance(x, str):
            return x
        raise Missing("mm0-term-constructor", display(x))

    def goal(g):
        if g[0] != "eq":
            raise Missing("mm0-judgment", display(g))
        return ("eq", "N", *map(obj, g[1:]))

    from common import timed_items

    for f in timed_items(
        source_forms(src), shared, path, lambda f: f[1] if f[1] in byname else None
    ):
        op, n, *args = f
        if n not in byname:
            continue
        line, kind = byname[n]
        if op != "theorem":
            if op == "axiom":
                params, ps, g = args
                xs = tuple(x for x, _, _ in params)
                if len(xs) == 1 and ps == () and g == ("eq", xs[0], xs[0]):
                    laws[n] = "refl"
                elif (
                    len(xs) == 3
                    and ps == (("eq", xs[0], xs[1]), ("eq", xs[1], xs[2]))
                    and g == ("eq", xs[0], xs[2])
                ):
                    laws[n] = "trans"
                else:
                    raise Missing("mm0-rule-interface", n)
            rows.append(
                record(
                    path,
                    line,
                    kind,
                    n,
                    "declaration",
                    "mm0-interface",
                    "receiver interprets the object and equality signature",
                )
            )
            continue
        params, hyps, g, extra, b = args
        if extra:
            raise Missing("mm0-local-variable", "fresh locals")
        types = tuple(
            (v, "N") for v, s, deps in params if s == "obj" and not deps
        ) + tuple((v, goal(a)) for v, a in hyps)
        if len(types) != len(params) + len(hyps):
            raise Missing("mm0-scope", "binding or non-object formal")
        env = {v: v for v, ty in types}
        saved = []

        def term(x):
            if isinstance(x, str):
                return env[x]
            h, *ds = x
            if h == ":let":
                var, proof, tail = ds
                if types:
                    raise Missing(
                        "shared-open-proof", "hoist a subproof over its local telescope"
                    )
                v = term(proof)
                if proof[0] not in laws or laws[proof[0]] != "refl":
                    raise Missing("mm0-intermediate-type", "infer saved step type")
                operand = obj(proof[1][0])
                k, *_ = t.add(var, ("eq", "N", operand, operand), v)
                env[var] = k
                saved.append((k, v))
                return term(tail)
            return (laws[h], "N", *map(obj, ds[0]), *map(term, ds[1:]))

        body = term(b)
        T = goal(g)
        if types:
            T = ("forall", types, T)
            body = ("intro", tuple(v for v, _ in types), body)
        t.add(n, T, body)
        rows.append(
            record(
                path,
                line,
                kind,
                n,
                "accepted",
                "",
                "equality rules interpreted by reflexivity and transitivity",
                len(display(("let", tuple(saved), body) if saved else body)),
                "rocq",
                hashlib.sha256(display(b).encode()).hexdigest(),
            )
        )
    return rows
