"""Install the actual family and constructor telescopes exported by the Rocq kernel."""

from common import Missing
from lf_replay import raw
from transfer import render
import re


def apply(f, *xs):
    return (f, *xs) if xs else f


def forall(ps, t):
    return ("forall", tuple(ps), t) if ps else t


def telescope(t):
    ps = []
    while isinstance(t, tuple) and t[0] == "forall":
        ps.extend(t[1])
        t = t[2]
    return ps, t


def spine(t):
    args = []
    while isinstance(t, tuple) and t[0] not in ("->", "forall", "fn", "intro"):
        args = [*t[1:], *args]
        t = t[0]
    return t, args


def ident(s):
    return re.sub(r"[^A-Za-z0-9_]", "_", s) or "anon"


class Families:
    def __init__(self, src, transfer, decls):
        self.src = src
        self.t = transfer
        self.all = decls
        self.constructors = {c: k for k, (_, _, cs) in decls.items() for c, _ in cs}
        self.ready = {}
        self.active = set()

    def decl(self, key):
        key = self.constructors.get(key, key)
        if key in self.ready:
            return self.ready[key]
        if key not in self.all:
            raise Missing("inductive-presentation", key)
        if key in self.active:
            raise Missing("mutual-inductives", key)
        self.active.add(key)
        try:
            return self.install(key)
        finally:
            self.active.remove(key)

    def install(self, key):
        count, tid, cs = self.all[key]
        src = self.src
        t = self.t
        local = (
            key.startswith("CourseOriginal.") or key == "Stdlib.Lists.List.NoDup/NoDup"
        )
        if not local and key not in src.known:
            raise Missing("inductive-presentation", key)
        ty = src.term(tid)
        ps, sort = telescope(ty)
        params, indices = ps[:count], ps[count:]
        if sort not in ("Type", "Prop"):
            raise Missing("family-sort", key)
        name = "data_" + ident(key.split("/")[-1]) if local else src.known[key]
        cnames = {
            cn: "ctor_" + ident(cn.split("/")[-1]) if local else src.known.get(cn)
            for cn, _ in cs
        }
        if not all(cnames.values()):
            raise Missing("constructor-interpretation", key)
        newkeys = {key: name, **cnames}
        before = {k: src.known.get(k) for k in newkeys}
        src.known.update(newkeys)
        try:
            constructors = []
            for cn, j in cs:
                cty = src.term(j)
                allps, ret = telescope(cty)
                if len(allps) < count:
                    raise Missing("constructor-telescope", cn)
                constructors.append((cnames[cn], cty, allps[count:], ret))
            if local:
                t.words["lean"][name] = name
                for cn, *_ in constructors:
                    t.words["lean"][cn] = "@" + name + "." + cn

                def pp(val, ctx=()):
                    ns = tuple(reversed(ctx))
                    return render(raw(val, ns), t.words["lean"], "lean", ns)

                scope = [x for x, _ in params]
                decl_ps = " ".join(
                    "(" + x + " : " + pp(T, scope[:i]) + ")"
                    for i, (x, T) in enumerate(params)
                )
                code = (
                    f"inductive {name} {decl_ps} : "
                    + pp(forall(indices, sort), scope)
                    + " where"
                )
                for cn, _, fields, ret in constructors:
                    code += "\n  | " + cn + " : " + pp(forall(fields, ret), scope)
                t.compile("lean", [*t.code["lean"], code])
                t.code["lean"].append(code)
                t.m.checker.declare(name, ty)
                for cn, cty, *_ in constructors:
                    t.m.checker.declare(cn, cty)
        except Exception:
            for k, old in before.items():
                if old is None:
                    src.known.pop(k, None)
                else:
                    src.known[k] = old
            raise
        self.ready[key] = name, params, indices, sort, constructors
        return self.ready[key]

    def eliminate(self, key, output, fold=False, source_scheme=False):
        name, params, indices, sort, ctors = self.decl(key)
        t = self.t
        if sort == "Prop" and output == "Type" and len(ctors) > 1:
            raise Missing("elimination-sort", "large elimination of " + key)
        names = [n for n, _ in params]
        ix = [n for n, _ in indices]
        target = apply(name, *names, *ix)
        # Standard Rocq induction over a proposition quantifies its indices in the motive.
        # Lean's recursor also binds the evidence. The adapter abstracts precisely that extra port.
        omit_proof = source_scheme and sort == "Prop"
        major = ("scrutinized", target)
        motive = forall([*indices, *([] if omit_proof else [major])], output)

        def result(idx, e):
            return apply("motive", *idx, *([] if omit_proof else [e]))

        tag = (
            ("scheme" if source_scheme else "fold" if fold else "case") + name + output
        )
        if tag in t.m.checker.types:
            return tag
        arms = []
        branch_calls = []
        details = []
        for cn, _, fields, ret in ctors:
            hd, args = spine(ret)
            if hd != name:
                raise Missing("constructor-result", key)
            c = apply(cn, *names, *(n for n, _ in fields))
            goal = result(args[len(params) :], c)
            ih = []
            interleaved = []
            for v, ft in fields:
                interleaved.append((v, ft))
                h, sub = spine(ft)
                if fold and h == name:
                    if sub[: len(params)] != names:
                        raise Missing("nonuniform-recursion", key)
                    hyp = ("ih" + v, result(sub[len(params) :], v))
                    ih.append(hyp)
                    interleaved.append(hyp)
            layout = interleaved if source_scheme else [*fields, *ih]
            arm = "branch" + cn
            arms.append((arm, forall(layout, goal)))
            branch_calls.append(
                ([v for v, _ in [*fields, *ih]], [v for v, _ in layout], arm)
            )
            details.append((fields, args[len(params) :], ih, layout))
        tail = result(ix, "scrutinized")
        prefix = [*params, ("motive", motive)]
        dom = (
            [*prefix, *arms, *indices, major]
            if fold
            else [*prefix, *indices, major, *arms]
        )
        ty = forall(dom, tail)
        receiver = t.words["lean"][name].lstrip("@")
        rec = "@" + receiver + (".rec" if fold else ".casesOn")
        if name in ("B", "opt"):
            rec = (
                "@"
                + ("fold" if fold else "cases")
                + ("CoqBool" if name == "B" else "CoqOpt")
            )
        if source_scheme:
            # Give the adapter a full signature. All source/receiver argument orders are checked by Lean.
            m = (
                (
                    "(fun "
                    + " ".join([*ix, "_h"])
                    + " => "
                    + " ".join(["motive", *ix])
                    + ")"
                )
                if omit_proof
                else "motive"
            )
            branches = [
                "(fun " + " ".join(lean) + " => " + " ".join([arm, *original]) + ")"
                if lean
                else arm
                for lean, original, arm in branch_calls
            ]
            text = (
                "def "
                + tag
                + " : "
                + render(raw(ty), t.words["lean"], "lean")
                + " := fun "
                + " ".join(v for v, _ in dom)
                + " => "
                + " ".join([rec, *names, m, *branches, *ix, "scrutinized"])
            )
            t.compile("lean", [*t.code["lean"], text])
            t.code["lean"].append(text)
            rec = tag
        t.m.checker.declare(tag, ty)
        t.words["lean"][tag] = rec
        pars = ["?" + v for v in names]
        bs = ["?branch" + str(i) for i in range(len(ctors))]
        for ci, ((cn, _, _, _), (fs, indicesOut, ih, layout)) in enumerate(
            zip(ctors, details)
        ):
            env = {
                **dict(zip(names, pars)),
                **{v: "?field" + str(i) for i, (v, _) in enumerate(fs)},
            }

            def subst(x):
                if isinstance(x, str):
                    return env.get(x, x)
                return tuple(subst(y) for y in x)

            obj = apply(cn, *pars, *(env[v] for v, _ in fs))

            def call(obj, indices):
                return (
                    apply(tag, *pars, "?M", *bs, *indices, obj)
                    if fold
                    else apply(tag, *pars, "?M", *indices, obj, *bs)
                )

            for v, ft in fs:
                sub, indicesOf = spine(ft)
                if fold and sub == name:
                    env["ih" + v] = call(
                        env[v], [subst(z) for z in indicesOf[len(params) :]]
                    )
            # Only first-order constructor-index patterns are installed. Any remaining computation
            # is left to explicit evidence or the receiver; no variable may be invented on the RHS.
            lhs = call(obj, [subst(z) for z in indicesOut])
            rhs = apply(bs[ci], *(env[v] for v, _ in layout))
            t.m.checker.add_rewrite(tag + str(ci), lhs, rhs)
        return tag
