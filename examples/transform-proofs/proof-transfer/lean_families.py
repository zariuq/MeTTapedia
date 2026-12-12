"""Transport source-local inductive and record telescopes, with checked receiver declarations."""

from common import Missing
from lf_replay import raw
from rocq_families import apply, forall, ident, telescope, spine
from transfer import render


class LeanFamilies:
    def __init__(self, src, transfer, specs):
        self.src, self.transfer, self.specs = src, transfer, specs
        self.owners = {
            c: key for key, (_, _, _, ctors, _) in specs.items() for c, _ in ctors
        }
        self.ready = {}

    def resolve(self, n, levels):
        key = n if n in self.specs else self.owners.get(n, n.rpartition(".")[0])
        if key not in self.specs:
            return
        if key in self.src.known and key not in self.ready:
            return
        if key not in self.ready:
            self.declare(key)
        op = n.removeprefix(key + ".")
        if op in ("rec", "casesOn", "below", "brecOn"):
            lv = [self.src.us.get(repr(u), u) for u in levels]
            if lv not in (["0"], [["succ", "0"]]):
                raise Missing("universe-instance", f"{n} at {lv}")
            return self.operation(key, op, "Prop" if lv == ["0"] else "Type")

    def declare(self, key):
        tid, np, ni, ctor_data, fields = self.specs[key]
        t = self.transfer
        s = self.src
        (lang,) = t.targets
        if ni:
            raise Missing("indexed-recursion", key)
        ty = s.term(tid)
        params, sort = telescope(ty)
        if len(params) != np or sort != "Type":
            raise Missing("family-sort", key)
        name = "D_" + ident(key)
        names = [n for n, _ in params]
        keys = {key: name, **{cn: "C_" + ident(cn) for cn, _ in ctor_data}}
        s.known.update(keys)
        words = {**t.words[lang], name: name}

        def pp(term, scope=(), target=None):
            parents = tuple(reversed(scope))
            read = tuple(reversed(target)) if target is not None else parents
            return render(raw(term, parents), words, lang, read)

        try:
            ps = " ".join(
                "(" + n + " : " + pp(typ, names[:j]) + ")"
                for j, (n, typ) in enumerate(params)
            )
            ctors = []
            for cn, j in ctor_data:
                cty = s.term(j)
                allps, result = telescope(cty)
                if spine(result) != (name, names):
                    raise Missing("constructor-result", cn)
                ctors.append((keys[cn], cty, allps[np:]))
            words.update(t.words[lang])
            record = fields is not None
            if record and (len(ctors) != 1 or len(fields) != len(ctors[0][2])):
                raise Missing("record-presentation", key)
            cdecl = []
            if record:
                c, _, fs = ctors[0]
                projs = ["field" + str(i) + "_" + name for i in range(len(fs))]
                decls = []
                for i, (v, ft) in enumerate(fs):
                    fty = pp(ft, names + [x for x, _ in fs[:i]], names + projs[:i])
                    decls.append(projs[i] + " : " + fty)
                if lang == "rocq":
                    cdecl = [
                        "Set Primitive Projections.",
                        f"Record {name} {ps} : Type := {c} {{ "
                        + " ; ".join(decls)
                        + " }.",
                        "Unset Primitive Projections.",
                    ]
                else:
                    cdecl = [
                        f"record {name} {ps} : Set where",
                        "  constructor " + c,
                        "  field",
                        *("    " + f for f in decls),
                    ]
            else:
                decls = [
                    f"Inductive {name} {ps} : Type :="
                    if lang == "rocq"
                    else f"data {name} {ps} : Set where"
                ]
                for c, cty, fs in ctors:
                    decls.append(
                        ("| " if lang == "rocq" else "  ")
                        + c
                        + " : "
                        + pp(forall(fs, apply(name, *names)), names)
                    )
                cdecl = decls + (["."] if lang == "rocq" else [])
            for c, cty, _ in ctors:
                words[c] = "@" + c if lang == "rocq" else c
                if lang == "agda" and params:
                    alias = "apply" + c
                    cdecl += [
                        alias + " : " + pp(cty),
                        alias
                        + " "
                        + " ".join(names)
                        + " = "
                        + c
                        + " "
                        + " ".join("{" + x + "}" for x in names),
                    ]
                    words[c] = alias
            projections = []
            if record:
                inst = apply(name, *names)
                replacements = {}

                def sub(x):
                    if isinstance(x, str):
                        return replacements.get(x, x)
                    return tuple(sub(a) for a in x)

                for i, (v, ft) in enumerate(fs):
                    k = "proj" + str(i) + "_" + name
                    proj_ty = forall([*params, ("self", inst)], sub(ft))
                    projections.append((k, proj_ty))
                    replacements[v] = apply(k, *names, "self")
                    if lang == "rocq":
                        words[k] = "@" + projs[i]
                    else:
                        words[k] = k
                        cdecl += [
                            k + " : " + pp(proj_ty),
                            k
                            + " "
                            + " ".join([*names, "self"])
                            + " = "
                            + name
                            + "."
                            + projs[i]
                            + " self",
                        ]
            code = "\n".join(cdecl)
            t.compile(lang, [*t.code[lang], code])
        except Exception:
            for k in keys:
                s.known.pop(k, None)
            raise
        t.code[lang].append(code)
        t.words[lang].update(words)
        kernel = t.m.checker
        kernel.declare(name, ty)
        for c, cty, _ in ctors:
            kernel.declare(c, cty)
        if record:
            kernel.record_fields[key] = name, [k for k, _ in projections]
            if not np:
                from judgment_check import chain

                kernel.laws.append(
                    ("lf-record", name, c, chain([k for k, _ in projections]))
                )
            args = ["?p" + str(i) for i in range(np)]
            vals = ["?f" + str(i) for i in range(len(fs))]
            for i, (k, proj_ty) in enumerate(projections):
                kernel.declare(k, proj_ty)
                kernel.add_rewrite(
                    k + "-mk", apply(k, *args, apply(c, *args, *vals)), vals[i]
                )
                s.known[key + "." + fields[i]] = k
        self.ready[key] = name, params, ctors
        return name

    def operation(self, key, op, output):
        name, params, ctors = self.ready[key]
        p = [v for v, _ in params]
        t = self.transfer
        (lang,) = t.targets
        inst = apply(name, *p)
        motive = ("->", inst, output)
        k = op + name + output
        if k in t.m.checker.types:
            return k
        if op in ("below", "brecOn"):
            return self.history(key, op, output)
        fold = op == "rec"
        arms = []
        branch_names = []
        shape = []
        for c, _, fs in ctors:
            vs = [v for v, _ in fs]
            obj = apply(c, *p, *vs)
            rec = [v for v, T in fs if T == inst]
            arm = forall(
                [*fs, *[("ih" + v, apply("M", v)) for v in rec if fold]],
                apply("M", obj),
            )
            arms.append(("step" + str(len(arms)), arm))
            branch_names.append(arms[-1][0])
            shape.append((c, vs, rec))
        major = ("v", inst)
        prefix = [*params, ("M", motive)]
        dom = [*prefix, *arms, major] if fold else [*prefix, major, *arms]
        ty = forall(dom, apply("M", "v"))
        # The target builds the same constructor split and recurses on the same direct fields.
        words = t.words[lang]

        def pp(v, names=()):
            return render(
                raw(v, tuple(reversed(names))), words, lang, tuple(reversed(names))
            )

        if lang == "rocq":
            ctx = []
            ds = []
            for v, T in dom:
                ds.append(f"({v} : {pp(T, ctx)})")
                ctx.append(v)
            lines = [
                ("Fixpoint" if fold and any(s[2] for s in shape) else "Definition")
                + " "
                + k
                + " "
                + " ".join(ds)
                + (" {struct v}" if fold and any(s[2] for s in shape) else "")
                + " : M v := match v as j return M j with"
            ]
        else:
            lines = [k + " : " + pp(ty)]
        for idx, (c, vs, rec) in enumerate(shape):
            target_c = c
            call = lambda x: "(" + " ".join([k, *p, "M", *branch_names, x]) + ")"
            rhs = " ".join([branch_names[idx], *vs, *(call(x) for x in rec if fold)])
            if lang == "rocq":
                pat = " ".join(["@" + target_c, *("_" for _ in p), *vs])
                lines.append("| " + pat + " => " + rhs)
            else:
                pat = "(" + " ".join([target_c, *vs]) + ")"
                args = (
                    [*p, "M", *branch_names, pat]
                    if fold
                    else [*p, "M", pat, *branch_names]
                )
                lines.append(" ".join([k, *args, "=", rhs]))
        if lang == "rocq":
            lines.append("end.")
        code = "\n".join(lines)
        t.compile(lang, [*t.code[lang], code])
        t.code[lang].append(code)
        words[k] = k
        t.m.checker.declare(k, ty)
        pars = ["?" + x for x in p]
        branches = ["?" + x for x in branch_names]
        for j, (c, vs, rec) in enumerate(shape):
            obj = apply(c, *pars, *("?" + x for x in vs))
            call = (
                lambda val: apply(k, *pars, "?M", *branches, val)
                if fold
                else apply(k, *pars, "?M", val, *branches)
            )
            t.m.checker.add_rewrite(
                k + str(j),
                call(obj),
                apply(
                    branches[j],
                    *("?" + x for x in vs),
                    *(call("?" + x) for x in rec if fold),
                ),
            )
        return k

    def history(self, key, op, output):
        if output != "Type":
            raise Missing("source-recursor", "proof-valued recursion history of " + key)
        t = self.transfer
        (lang,) = t.targets
        name, params, ctors = self.ready[key]
        p = [v for v, _ in params]
        inst = apply(name, *p)
        motive = ("->", inst, "Type")
        below = "below" + name
        history = "history" + name
        brec = "brec" + name
        if below in t.m.checker.types:
            return below if op == "below" else brec

        def hist(z):
            return apply(below, *p, "M", z)

        step = forall([("z", inst)], ("->", hist("z"), apply("M", "z")))
        bty = forall([*params, ("M", motive), ("v", inst)], "Type")
        hty = forall([*params, ("M", motive), ("F", step), ("v", inst)], hist("v"))
        fty = forall(
            [*params, ("M", motive), ("v", inst), ("F", step)], apply("M", "v")
        )
        words = {**t.words[lang], below: below, history: history, brec: brec}

        def pp(term, ns=()):
            return render(
                raw(term, tuple(reversed(ns))), words, lang, tuple(reversed(ns))
            )

        def clauses(fn, ty, kind):
            ds, _ = telescope(ty)
            ns = [x for x, _ in ds]
            if lang == "rocq":
                binders = " ".join(
                    "(" + x + " : " + pp(T, ns[:j]) + ")" for j, (x, T) in enumerate(ds)
                )
                out = "Type" if kind == "type" else pp(hist("v"), ns)
                head = (
                    "Fixpoint "
                    + fn
                    + " "
                    + binders
                    + " {struct v} : "
                    + out
                    + " := match v"
                    + (
                        " as j return " + pp(hist("j"), [*ns, "j"])
                        if kind == "value"
                        else ""
                    )
                    + " with"
                )
            else:
                head = fn + " : " + pp(ty)
            lines = [head]
            for c, _, fs in ctors:
                vs = [x for x, _ in fs]
                rs = [x for x, T in fs if T == inst]
                # Lean's structural below table for one or two direct recursive positions.
                if len(rs) > 2:
                    raise Missing(
                        "source-recursor",
                        "recursion history with more than two siblings",
                    )
                pairs = []
                for x in rs:
                    prev = apply(history, *p, "M", "F", x)
                    pairs.append(
                        apply("product", apply("M", x), hist(x))
                        if kind == "type"
                        else apply(
                            "pairT", apply("M", x), hist(x), apply("F", x, prev), prev
                        )
                    )
                if not pairs:
                    rhs = "Unit" if kind == "type" else "tt"
                elif len(pairs) == 1:
                    rhs = pairs[0]
                elif kind == "type":
                    rhs = apply("product", *pairs)
                else:
                    l, r = rs
                    rhs = apply(
                        "pairT",
                        apply("product", apply("M", l), hist(l)),
                        apply("product", apply("M", r), hist(r)),
                        *pairs,
                    )
                rhs = pp(rhs, [*ns[:-1], *vs])
                if lang == "rocq":
                    lines.append(
                        "| "
                        + " ".join(["@" + c, *("_" for _ in p), *vs])
                        + " => "
                        + rhs
                    )
                else:
                    lines.append(
                        " ".join(
                            [
                                fn,
                                *ns[:-1],
                                "(" + " ".join([c, *vs]) + ")",
                                "=",
                                "" + rhs,
                            ]
                        )
                    )
            if lang == "rocq":
                lines.append("end.")
            return "\n".join(lines)

        form = (
            "fn",
            tuple(params + [("M", motive), ("v", inst), ("F", step)]),
            apply("F", "v", apply(history, *p, "M", "F", "v")),
        )
        code = (
            clauses(below, bty, "type") + "\n" + clauses(history, hty, "value") + "\n"
        )
        code += (
            ("Definition " + brec + " : " + pp(fty) + " := " + pp(form) + ".")
            if lang == "rocq"
            else (brec + " : " + pp(fty) + "\n" + brec + " = " + pp(form))
        )
        t.compile(lang, [*t.code[lang], code])
        t.code[lang].append(code)
        t.words[lang].update(words)
        k = t.m.checker
        k.declare(below, bty)
        k.declare(history, hty)
        k.declare(brec, fty, form)
        ppv = ["?" + x for x in p]
        for c, _, fs in ctors:
            xs = ["?" + x for x, _ in fs]
            rr = ["?" + x for x, T in fs if T == inst]
            obj = apply(c, *ppv, *xs)
            tys = []
            vals = []
            for x in rr:
                m = apply("?m", x)
                h = apply(below, *ppv, "?m", x)
                v = apply(history, *ppv, "?m", "?f", x)
                tys.append(apply("product", m, h))
                vals.append(apply("pairT", m, h, apply("?f", x, v), v))
            typ = (
                "Unit" if not rr else tys[0] if len(rr) == 1 else apply("product", *tys)
            )
            val = (
                "tt"
                if not rr
                else vals[0]
                if len(rr) == 1
                else apply("pairT", *tys, *vals)
            )
            k.add_rewrite(below + c, apply(below, *ppv, "?m", obj), typ)
            k.add_rewrite(history + c, apply(history, *ppv, "?m", "?f", obj), val)
        return below if op == "below" else brec
