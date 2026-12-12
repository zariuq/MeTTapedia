from common import HERE, Missing
from lesson import parse
from sources import AGDA, WORKSPACE, run
from plfa_chapter import SOURCE, signatures
import os, re, shutil


def export(work):
    text = SOURCE.read_text().replace(
        "module plfa.part1.Induction where", "module SourceAgda where"
    )
    text = re.sub(r"^_(?=\s*[:=])", "unnamedProof", text, flags=re.M)
    names = [("unnamedProof" if n == "_" else n) for _, n, _ in signatures()]
    text += (
        "\n```agda\nimport Reflect\n"
        + "\n".join(
            "unquoteDecl = Reflect.entry (quote "
            + n
            + ")\nunquoteDecl = Reflect.helpers (quote "
            + n
            + ")"
            for n in names
        )
        + "\n```\n"
    )
    orig = work / "SourceAgda.lagda.md"
    orig.write_text(text)
    shutil.copyfile(HERE / "Reflect.agda", work / "Reflect.agda")
    stdlib = os.environ.get("AGDA_STDLIB", WORKSPACE / "repos/agda-stdlib-2.4/src")
    out = run(
        [
            AGDA,
            "--no-libraries",
            "-i",
            work,
            "-i",
            stdlib,
            "-v",
            "source.transfer:1",
            orig,
        ],
        work,
    )
    rs = {}
    helpers = {}
    for l in out.splitlines():
        if l.startswith(("XFER ", "HELP ")):
            _, n, T, b = parse(l[5:])
            n = n.removeprefix("SourceAgda.")
            (helpers if l.startswith("HELP ") else rs)[
                "(anonymous)" if n == "unnamedProof" else n
            ] = (T, b)
    if len(rs) != len(names):
        raise ValueError("incomplete Agda clause export")
    return rs, helpers


def check(path, group, work, shared):
    from replay import record
    from transfer import Transfer
    from lean_terms import numeral
    from lesson import display
    import hashlib

    entries, helpers = export(work)
    transfer = Transfer(["rocq"], work)
    published = {}
    rows = []
    nat = ("def", "Agda.Builtin.Nat.Nat")
    level = ("def", "Agda.Primitive.lzero")
    eqname = "Agda.Builtin.Equality._≡_"
    eqhead = ("def", eqname, level, nat)
    refname = eqname + ".refl"
    std = "Relation.Binary.PropositionalEquality.Core."
    reason = "Relation.Binary.Reasoning.Syntax."

    def ascribe(v, T):
        return (("fn", (("checkedValue", T),), "checkedValue"), v)

    from common import timed_items

    for line, kind, name in timed_items(group, shared, path, lambda r: r[2]):
        ty, body = entries[name]
        where = [None]
        size = 0

        def term(t, ctx, want=None):
            h, *xs = t
            if h == "num":
                return numeral(int(xs[0]))
            if h == "lam" and want == ("->", "N", "N"):
                v = "lambdaArg"
                return ("fn", ((v, "N"),), term(xs[0], (v, *ctx)))
            if h == "var":
                v = ctx[int(xs[0])]
                return (v, *(term(x, ctx) for x in xs[1:])) if len(xs) > 1 else v
            if h == "pi":
                x = "a" + str(len(ctx))
                return ("forall", ((x, term(xs[0], ctx)),), term(xs[1], (x, *ctx)))
            if h not in ("def", "con"):
                raise Missing("agda-reflection", h)
            n, *a = xs
            v = lambda x: term(x, ctx)

            def eq(x, y):
                return ("eq", "N", x, y)

            if n == nat[1]:
                return "N"
            if n == eqname and len(a) == 4 and a[:2] == [level, nat]:
                return eq(v(a[2]), v(a[3]))
            if n == "Agda.Builtin.Nat._+_":
                return ("plusL", *map(v, a))
            if n == nat[1] + ".zero":
                return "zero"
            if n == nat[1] + ".suc":
                return ("succ", v(a[0])) if a else "succ"
            if n == refname:
                if want and want[0] == "eq":
                    return ("refl", want[1], want[2])
                if len(a) == 3 and a[:2] == [level, nat]:
                    return ("refl", "N", v(a[2]))
                raise Missing(
                    "implicit-argument", "reflexivity operand has no expected type"
                )
            if n == std + "sym" and a[:2] == [level, nat]:
                x, y = map(v, a[2:4])
                return ("sym", "N", x, y, term(a[4], ctx, eq(x, y)))
            if n == std + "cong" and a[:4] == [level, nat, level, nat]:
                fn = term(a[4], ctx, ("->", "N", "N"))
                x, y = map(v, a[5:7])
                return ("cong", "N", "N", x, y, fn, term(a[7], ctx, eq(x, y)))
            if (
                n == reason + "begin-syntax.begin_"
                and len(a) == 12
                and a[:8] == [level, nat, level, nat, level, level, eqhead, eqhead]
            ):
                identity = (
                    "lam",
                    (
                        "lam",
                        (
                            "def",
                            "Function.Base.id",
                            level,
                            (*eqhead, ("var", "1"), ("var", "0")),
                        ),
                    ),
                )
                if a[8] != identity:
                    raise Missing("reasoning-dictionary", "non-identity beginning")
                g = eq(v(a[-3]), v(a[-2]))
                return ascribe(term(a[-1], ctx, g), g)
            if n.startswith(reason + "≡-syntax.step-") and a[:7] == [
                level,
                nat,
                level,
                nat,
                level,
                eqhead,
                ("def", std + "trans", level, nat),
            ]:
                if n.endswith("∣") and len(a) == 10:
                    g = eq(v(a[-3]), v(a[-2]))
                    return ascribe(term(a[-1], ctx, g), g)
                if n.endswith("⟩") and len(a) == 12:
                    x, y, z = map(v, a[7:10])
                    return (
                        "trans",
                        "N",
                        x,
                        y,
                        z,
                        term(a[-1], ctx, eq(x, y)),
                        term(a[-2], ctx, eq(y, z)),
                    )
            if (
                n == reason + "end-syntax._∎"
                and len(a) == 6
                and a[:4] == [level, nat, level, eqhead]
            ):
                if a[4][0] != "lam" or a[4][1][:2] != ("con", refname):
                    raise Missing("reasoning-dictionary", "non-reflexive ending")
                return ("refl", "N", v(a[-1]))
            if n.startswith("SourceAgda."):
                ref = n[len("SourceAgda.") :]
                args = list(map(v, a))
                if ref in helpers:
                    typ, clauses = helpers[ref]
                    ds = []
                    g = typ
                    while g[0] == "pi":
                        ds.append(g[1])
                        g = g[2]
                    if len(args) != len(ds) or len(clauses) != 2:
                        raise Missing("compiled-helper", ref)
                    _, tel, patterns, rhs = clauses[1]
                    dots = [j for j, p in enumerate(patterns) if p[0] == "dot"]
                    if len(dots) != 1 or patterns[-1] != ("con", refname):
                        raise Missing("indexed-inversion", ref)
                    (d,) = dots
                    args0 = args[:-1]
                    if ds[-1][:2] != ("def", eqname):
                        raise Missing("indexed-inversion", ref)
                    # The source clause distinguishes a free endpoint and its forced (dot) value.
                    left, right = ds[-1][-2:]
                    var = ("var", str(len(args0) - 1 - d))
                    if left != var and right != var:
                        raise Missing("indexed-inversion", ref)
                    cenv = [None] * len(tel)
                    for pat, arg in zip(patterns, args):
                        if pat[0] == "var":
                            cenv[int(pat[1])] = arg
                    if any(x is None for x in cenv):
                        raise Missing("agda-clause", ref)
                    forced = term(patterns[d][1], cenv)
                    actual = args0[d]
                    ep = term(right if left == var else left, tuple(reversed(args0)))
                    if ep != forced:
                        raise Missing(
                            "indexed-inversion", "forced endpoint under conversion"
                        )
                    hole = "rewriteSlot" + str(len(ctx))
                    with_hole = list(args0)
                    with_hole[d] = hole
                    motive = (
                        "fn",
                        ((hole, "N"),),
                        term(g, (None, *reversed(with_hole))),
                    )
                    at_base = list(args0)
                    at_base[d] = forced
                    base = term(rhs, cenv, term(g, (None, *reversed(at_base))))
                    e = (
                        ("sym", "N", actual, forced, args[-1])
                        if left == var
                        else args[-1]
                    )
                    return ("move", "N", forced, motive, base, actual, e)
                if ref == name:
                    if where[0] is None:
                        raise Missing(
                            "structural-fixpoint", "recursion without a split"
                        )
                    pos, smaller = where[0]
                    if args[pos] != smaller:
                        raise Missing(
                            "structural-fixpoint",
                            "recursive argument is not the predecessor",
                        )
                    args.pop(pos)
                    return ("ih", *args) if args else "ih"
                if ref in published:
                    return (published[ref], *args) if args else published[ref]
                raise Missing("compiled-helper", ref)
            raise Missing("library-interpretation", n)

        try:
            T = term(ty, ())
            ps = []
            end = ty
            while end[0] == "pi":
                if end[1] != nat:
                    raise Missing("inductive-presentation", display(end[1]))
                ps.append("a" + str(len(ps)))
                end = end[2]
            clauses = body[1:]

            def instance_goal(args):
                return term(end, tuple(reversed(args)))

            def branch(c, args):
                if c[0] != "clause" or len(c[2]) != len(args):
                    raise Missing("agda-clause", "unsupported telescope")
                ctx = [None] * len(c[1])
                for pat, val in zip(c[2], args):
                    if pat[0] == "var":
                        ctx[int(pat[1])] = val
                    elif (
                        pat[0] == "con"
                        and pat[1] == nat[1] + ".suc"
                        and pat[2][0] == "var"
                    ):
                        ctx[int(pat[2][1])] = val[1]
                    elif pat == ("con", nat[1] + ".zero"):
                        pass
                    else:
                        raise Missing("indexed-inversion", display(pat))
                if any(x is None for x in ctx):
                    raise Missing("agda-clause", "unbound pattern variable")
                return term(c[3], ctx, instance_goal(args))

            def intro(ns, b):
                return ("intro", tuple(ns), b) if ns else b

            if len(clauses) == 1:
                proof = intro(ps, branch(clauses[0], ps))
            elif len(clauses) == 2:
                p0, p1 = [c[2] for c in clauses]
                cuts = [
                    i
                    for i in range(len(ps))
                    if p0[i] == ("con", nat[1] + ".zero")
                    and p1[i][:2] == ("con", nat[1] + ".suc")
                ]
                if len(cuts) != 1:
                    raise Missing("agda-clause", "expected zero/successor partition")
                (i,) = cuts
                others = ps[:i] + ps[i + 1 :]

                def args(k):
                    return [*ps[:i], k, *ps[i + 1 :]]

                goal = instance_goal(args("k"))
                motive = (
                    "fn",
                    (("k", "N"),),
                    ("forall", tuple((v, "N") for v in others), goal)
                    if others
                    else goal,
                )
                base = intro(others, branch(clauses[0], args("zero")))
                where[0] = (i, "k")
                step = intro(
                    ["k", "ih", *others], branch(clauses[1], args(("succ", "k")))
                )
                proof = intro(ps, ("natInd", motive, base, step, ps[i], *others))
            else:
                raise Missing("agda-clause", str(len(clauses)))
            size = len(display(proof))
            new, *_ = transfer.add(name, T, proof)
            size = len(display(transfer.last_wire))
            published[name] = new
            status, key, detail = "accepted", "", ""
        except Missing as e:
            status, key, detail = "open", e.capability, str(e)
        rows.append(
            record(
                path,
                line,
                kind,
                name,
                status,
                key,
                detail,
                size,
                "rocq",
                hashlib.sha256(display(body).encode()).hexdigest(),
            )
        )
    return rows
