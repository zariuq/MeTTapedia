"""Replay a source-derived term, then publish only its checked body to a different prover."""

from common import HERE, Missing
from lesson import source_forms, display
from lf_source import Module
from sources import run, LEAN_ROOT, AGDA
import shutil


def render(t, symbols, lang, env=()):
    if t[0] == "var":
        return env[int(t[1])]
    if t[0] == "const":
        if t[1] not in symbols:
            raise Missing("receiver-symbol", str(t[1]))
        return symbols[t[1]]
    v = "v" + str(len(env))
    inner = (v, *env)
    if t[0] == "pi":
        a = render(t[1], symbols, lang, env)
        b = render(t[2][1], symbols, lang, inner)
        return (
            f"(forall ({v} : {a}), {b})"
            if lang == "rocq"
            else f"(({'∀ ' if lang == 'lean' else ''}{v} : {a}) → {b})"
            if lang == "agda"
            else f"(∀ ({v} : {a}), {b})"
        )
    if t[0] == "lam":
        b = render(t[1], symbols, lang, inner)
        return f"(λ {v} → {b})" if lang == "agda" else f"(fun {v} => {b})"
    args = []
    while t[0] == "app":
        args.insert(0, render(t[2], symbols, lang, env))
        t = t[1]
    return "(" + " ".join([render(t, symbols, lang, env), *args]) + ")"


def beta(t):
    from lf_replay import instance

    if t[0] in ("var", "const"):
        return t
    if t[0] == "app":
        f, x = beta(t[1]), beta(t[2])
        return beta(instance(f[1], x)) if f[0] == "lam" else ("app", f, x)
    return (t[0], *(beta(v) for v in t[1:]))


from lf_replay import Checker
from lf_notation import surface


class LocalDefinition(tuple):
    """A checked term and type, with the scope and occurrence that justify a citation."""

    def __new__(cls, value, typ, scope, proof):
        item = super().__new__(cls, (value, typ))
        item.scope = scope
        item.proof = proof
        return item


class CheckedSource(Checker):
    def term(self, t, ctx, s, want=None):
        if (
            isinstance(t, tuple)
            and t[0] in ("eq", "refl", "sym", "trans", "move")
            and len(t) > 1
        ):
            # Rocq's equality family also ranges over types. Select its level from the
            # actual carrier instead of silently interpreting Type : Type.
            _, _, sort = self.term(t[1], ctx, s)
            if sort == ("const", "Kind"):
                return self.term((t[0] + "Higher", *t[1:]), ctx, s, want)
        if (
            self.notation.get("refl")
            and want
            and isinstance(t, tuple)
            and t[0] in ("refl", "prefl")
            and len(t) == 3
        ):
            node, value, source = super().term(t, ctx, s)
            try:
                return self.cast(s, node, value, source, want)
            except ValueError as ex:
                failed = ex

            def args(term):
                a = []
                while term[0] == "app":
                    a.insert(0, term[2])
                    term = term[1]
                return term, a

            head, d = args(want)
            if head not in (("const", "eq"), ("const", "peq")) or len(d) != 3:
                raise failed
            dom, lhs, rhs = d
            # Tie the receiver's conversion law to this occurrence of source reflexivity.
            premise_type = ("app", want[1], lhs)
            premise, _, _ = self.cast(s, node, value, source, premise_type)
            surf = lambda x: surface(x, ctx, domains=self.domains)
            if rhs[0] == "lam" or dom in [
                ("const", k) for k, _ in self.record_fields.values()
            ]:
                alt = ("eta", surf(dom), surf(lhs))
            elif "proofPath" in self.types and args(dom)[0] == ("const", "carrier"):
                (code,) = args(dom)[1]
                alt = ("proofPath", surf(code), surf(lhs), surf(rhs))
            elif "subsetPath" in self.types and args(lhs)[0] == args(rhs)[0] == (
                "const",
                "withProof",
            ):
                left = args(lhs)[1]
                right = args(rhs)[1]
                alt = ("subsetPath", *map(surf, left), surf(right[-1]))
            elif "irrelWitness" in self.types:
                if head == ("const", "peq"):
                    alt = ("irrelWitness", *map(surf, d))
                else:
                    l, ls = args(lhs)
                    r, rs = args(rhs)
                    if (
                        l != ("const", "subPair")
                        or l != r
                        or len(ls) != 4
                        or len(rs) != 4
                    ):
                        raise failed
                    alt = ("subWitness", *map(surf, ls), surf(rs[-1]))
            else:
                raise failed
            checked, returned, typ = self.term(alt, ctx, s, want)
            k = self.new()
            self.facts.append(("finish-let", s, k, premise, premise_type, checked))
            return k, returned, typ
        if isinstance(t, str) and isinstance(ctx.get(t), LocalDefinition):
            local = ctx[t]
            term, typ = local
            k = self.new()
            self.facts.append(("cite-local", s, k, local.scope, local.proof))
            return self.cast(s, k, term, typ, want) if want else (k, term, typ)
        if isinstance(t, tuple) and t[0] == "let-value":
            _, n, T, v, body = t
            _, typ, sort = self.term(T, ctx, s)
            if sort not in self.sorts:
                raise Missing("typed-conversion", "let annotation is not a type")
            q, value, _ = self.term(v, ctx, s, typ)
            bp, b, bt = self.term(
                body, {**ctx, n: LocalDefinition(value, typ, s, q)}, s, want
            )
            k = self.new()
            self.facts.append(("finish-let", s, k, q, typ, bp))
            return k, b, bt
        if isinstance(t, tuple) and t[0] == "field":
            _, record, index, expr = t
            _, _, ty = self.term(expr, ctx, s)
            normal, _ = self.whnf(ty)
            args = []
            while normal[0] == "app":
                args.insert(0, normal[2])
                normal = normal[1]
            fields = {
                "PProd": ("product", ["firstT", "secondT"]),
                "Prod": ("product", ["firstT", "secondT"]),
                "Sigma": ("Sigma", ["firstS"]),
                "Subtype": ("Sub", ["subVal"]),
            }
            fields.update(self.record_fields)
            head, projs = fields[record]
            if normal != ("const", head) or int(index) >= len(projs):
                raise Missing("record-projection", record + "." + index)
            t = (
                projs[int(index)],
                *(surface(beta(a), ctx, domains=self.domains) for a in args),
                expr,
            )
        return super().term(t, ctx, s, want)


class Transfer:
    def __init__(self, targets, work, *, symbolic=False, cubical=False):
        profile = "level" if symbolic else "predicative"
        self.m = Module(profile)
        self.m.checker = CheckedSource(profile)
        self.m.checker.record_fields = {}
        self.m.checker.laws.extend(source_forms(HERE / "local-definitions.tcalc"))
        self.cubical = cubical
        self.receiver_label = "agda-cubical" if cubical else "+".join(targets)
        self.work = work
        self.targets = targets
        self.words = {
            k: {
                "Type": "Set" if k == "agda" else "Type",
                "Prop": "Set" if k == "agda" else "Prop",
            }
            for k in targets
        }
        self.code = {k: [] for k in targets}
        self.context = {k: [] for k in targets}
        for f in source_forms(HERE / "portable.tcalc"):
            h, n, *xs = f
            if h == "compute":
                self.m.setup([f])
                continue
            ty = xs.pop(0)
            if h == "transparent":
                self.m.setup([("transparent", n, ty, xs.pop(0))])
            else:
                self.m.setup([("signature", n, ty)])
            if len(xs) != 3:
                raise ValueError(n)
            for k, word in zip(("rocq", "lean", "agda"), xs):
                if k in targets:
                    self.words[k][n] = display(word)
        if cubical:
            for f in source_forms(HERE / "set-quotient.tcalc"):
                if f[0] == "compute":
                    self.m.setup([f])
                else:
                    _, n, ty, word = f
                    self.m.checker.declare(n, ty)
                    self.words["agda"][n] = word
        high = {"eq", "refl", "sym", "trans", "move"}

        def higher(term):
            if isinstance(term, tuple):
                return tuple(higher(x) for x in term)
            return (
                "Kind" if term == "Type" else term + "Higher" if term in high else term
            )

        for f in source_forms(HERE / "portable.tcalc"):
            if f[0] == "symbol" and f[1] in high:
                _, n, T, *words = f
                self.m.checker.declare(n + "Higher", higher(T))
                for lang, word in zip(("rocq", "lean", "agda"), words):
                    if lang in targets:
                        self.words[lang][n + "Higher"] = display(word)
        self.words_for_sort = {"rocq": "Type", "lean": "(Type 1)", "agda": "Set₁"}
        for lang in targets:
            self.words[lang]["Kind"] = self.words_for_sort[lang]
        self.symbolic = symbolic
        if symbolic:
            for lang in targets:
                self.words[lang].update(
                    U={
                        "rocq": "Type@{transfer_u}",
                        "lean": "(Type transfer_u)",
                        "agda": "(Set transferLevel)",
                    }[lang],
                    Kind={"rocq": "Type", "lean": "(Type 1)", "agda": "Set₁"}[lang],
                )
            for f in source_forms(HERE / "portable.tcalc"):
                if f[0] != "symbol" or f[1] not in self.level_symbols:
                    continue
                _, n, ty, *words = f
                self.m.checker.declare(n + "U", self.raise_type(ty))
                for lang, word in zip(("rocq", "lean", "agda"), words):
                    if lang in targets:
                        self.words[lang][n + "U"] = display(word)
            for form in source_forms(HERE / "portable.tcalc"):
                if form[0] == "compute" and form[2][0] in (
                    "bindO",
                    "optCases",
                    "listLen",
                    "appL",
                    "listRecP",
                ):
                    self.m.setup(
                        [
                            (
                                "compute",
                                form[1] + "U",
                                self.raise_type(form[2]),
                                self.raise_type(form[3]),
                            )
                        ]
                    )
        self.count = 0
        self.side_evidence = {}

    def lean_source(self):
        checker = self.m.checker
        checker.notation["refl"] = ("eq", "refl")
        checker.laws.append(("lf-allows", "function-eta"))
        if self.targets == ["rocq"]:
            for filename in (
                "Affine.v",
                "Monad.v",
                "Recursion.v",
                "ConstructiveSimp.v",
                "ConstructiveRecursion.v",
            ):
                self.context["rocq"].append(
                    (HERE / "compression" / filename).read_text()
                )
            for filename in (
                "affine.tcalc",
                "monad.tcalc",
                "recursion.tcalc",
                "constructive-simp.tcalc",
                "constructive-recursion.tcalc",
            ):
                for f in source_forms(HERE / "compression" / filename):
                    if f[0] == "compute":
                        self.m.setup([f])
                    else:
                        tag, name, ty, *rest = f
                        checker.declare(
                            name, ty, rest[0] if tag == "transparent" else None
                        )
                        self.words["rocq"][name] = rest[-1]
            for _, name, ty, word in source_forms(HERE / "lean-rocq-laws.tcalc"):
                checker.declare(name, ty)
                self.words["rocq"][name] = word

    level_symbols = {
        "eq",
        "refl",
        "move",
        "sym",
        "opt",
        "noneT",
        "someT",
        "bindO",
        "optCases",
        "listT",
        "nil",
        "cons",
        "listLen",
        "appL",
        "listRecP",
        "appendNil",
        "appendAssoc",
    }

    @classmethod
    def raise_type(cls, t):
        if isinstance(t, tuple):
            return tuple(cls.raise_type(x) for x in t)
        return "U" if t == "Type" else t + "U" if t in cls.level_symbols else t

    @property
    def evidence_size(self):
        return sum(len(k) for k in self.side_evidence)

    def add(self, name, ty, body):
        from portable_receipt import shorten

        self.last_wire, body = shorten(ty, body)
        # The original declaration is deliberately absent from the source theory at this point.
        try:
            t, T = self.m.checker.run("source-proof", ty, body, self.work)
        except (ValueError, KeyError) as e:
            raise Missing("typed-conversion", str(e)) from e
        alias = "transferred" + str(self.count)
        self.count += 1
        snippets = {}
        for lang in self.targets:
            a = render(beta(T), self.words[lang], lang)
            b = render(beta(t), self.words[lang], lang)
            if lang == "rocq":
                s = (
                    f"Polymorphic Definition {alias}@{{transfer_u +}} : {a} := {b}."
                    if "Type@{transfer_u}" in a or "Type@{transfer_u}" in b
                    else f"Definition {alias} : {a} := {b}."
                )
            elif lang == "lean":
                s = f"noncomputable def {alias} : {a} := {b}"
            else:
                s = f"{alias} : {a}\n{alias} = {b}"
            snippets[lang] = s
        # A failed receiver cannot leave a local theorem available for subsequent transfers.
        self.receiver_assumptions = set()
        for lang in self.targets:
            audit = {
                "rocq": [f"Print Assumptions {alias}."],
                "lean": [f"#print axioms {alias}"],
                "agda": [],
            }[lang]
            out = self.compile(lang, [*self.code[lang], snippets[lang], *audit])
            import re

            if lang == "rocq" and "Axioms:" in out:
                names = re.findall(
                    r"^([\w.']+)\s*:",
                    out.split("Axioms:")[-1].split("Warning:")[0],
                    re.M,
                )
                if not names:
                    raise ValueError("unrecognized Rocq assumption report")
                self.receiver_assumptions.update(names)
            if lang == "lean":
                match = re.search(r"depends on axioms:\s*\[([^\]]+)\]", out)
                if match:
                    self.receiver_assumptions.update(
                        n.strip() for n in match[1].split(",")
                    )
                elif "does not depend on any axioms" not in out:
                    raise ValueError("unrecognized Lean assumption report")

        self.m.checker.types[alias] = T
        self.m.checker.defs[alias] = t
        for lang in self.targets:
            self.code[lang].append(snippets[lang])
            self.words[lang][alias] = alias
        from common import save_directory

        folder = save_directory(name)
        if folder:
            folder = folder / self.receiver_label
            folder.mkdir(exist_ok=True)
            (folder / "source-derived.tcalc").write_text(
                display(("prove", name, ty, self.last_wire)) + "\n"
            )
            if self.side_evidence:
                (folder / "side-evidence.tcalc").write_text(
                    "\n".join(self.side_evidence) + "\n"
                )
            shutil.copyfile(self.work / "lesson.tcalc", folder / "replay.tcalc")
            for lang in self.targets:
                f = {
                    "rocq": "Returned.v",
                    "lean": "Returned.lean",
                    "agda": "Returned.agda",
                }[lang]
                shutil.copyfile(self.work / f, folder / f)
        return alias, t, T

    def compile(self, lang, code):
        file = {"rocq": "Returned.v", "lean": "Returned.lean", "agda": "Returned.agda"}[
            lang
        ]
        pre = HERE / ("Prelude." + file.rsplit(".", 1)[1])
        if self.cubical:
            pre = HERE / "CubicalReceiver.agda"
        out = self.work / file
        lines = [pre.read_text()]
        if lang == "rocq":
            lines.append("Section SourceWorld.")
        lines.extend([*self.context[lang], *code])
        if lang == "rocq":
            lines.append("End SourceWorld.")
        if lang == "lean":
            lines.append("end Received")
        out.write_text("\n".join(lines) + "\n")
        cmd = {
            "rocq": ["rocq", "c", out],
            "lean": ["lean", out],
            "agda": [AGDA, "--no-libraries", "-i", self.work, out],
        }[lang]
        if self.cubical:
            from common import WORKSPACE

            registry = self.work / "cubical-libraries"
            registry.write_text(
                str(
                    WORKSPACE
                    / "repos/itp-curriculum-sources/agda_cubical/cubical.agda-lib"
                )
                + "\n"
            )
            cmd = [
                AGDA,
                "--library-file=" + str(registry),
                "-l",
                "cubical",
                "--safe",
                "--cubical",
                "--guardedness",
                "-i",
                self.work,
                out,
            ]
        from live_tools import active
        try:
            if active() is not None and lang in ("rocq","lean"):
                from receiver_session import check_rocq,check_lean
                check=check_rocq if lang=="rocq" else check_lean
                return check(pre.read_text(),self.context[lang],code,self.work)
            return run(cmd, LEAN_ROOT if lang == "lean" else self.work)
        except ValueError as ex:
            raise Missing("receiver-typing-" + lang, str(ex)) from ex
