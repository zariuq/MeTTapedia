"""Recheck returned Lean terms at the original names, including anonymous examples."""

import re
from lesson import HERE, source_forms
from sources import COURSE, LEAN_ROOT, run
from lf_source import Module, render


class LeanChapter:
    def __init__(self, path):
        self.path = path
        self.source = (COURSE / path).read_text()
        # Name anonymous source objects for comparison without changing their bodies.
        counts = {"example": 0, "instance": 0}

        def name(m):
            tag = m[1]
            counts[tag] += 1
            return (
                ("theorem" if tag == "example" else tag)
                + " pinned_"
                + tag
                + "_"
                + str(counts[tag])
            )

        self.source = re.sub(
            r"^(example|instance)(?=\s+[:({\[])", name, self.source, flags=re.M
        )
        self.namespace = (re.findall(r"^namespace (\S+)", self.source, re.M) or [""])[0]
        self.code = []
        self.names = []

    def add(self, name, statement, proof, post=None):
        src = name.replace("#", "_")
        if "#" in name:
            src = "pinned_" + src
        alias = "native_" + src.replace(".", "_")
        self.code.append(f"noncomputable def {alias} : {statement} := {proof}")
        self.compare(name, alias, post)

    def compare(self, name, alias, post=None):
        src = ("pinned_" + name.replace("#", "_")) if "#" in name else name
        self.code.append(post or f"example : @{alias} = @{src} := rfl")
        self.code.extend([f"#print axioms {src}", f"#print axioms {alias}"])
        self.code.extend(
            [
                f"set_option pp.fullNames true in\nset_option pp.universes true in\n#check @{decl}"
                for decl in (src, alias)
            ]
        )
        self.names.append(name)

    def verify(self, work):
        out = work / "LeanReturn.lean"
        ns = self.namespace
        content = (
            self.source
            + "\nset_option linter.defProp false\nset_option linter.unusedVariables false\nset_option warn.classDefReducibility false\n"
            + (f"namespace {ns}\n" if ns else "")
            + "\n".join(self.code)
            + (f"\nend {ns}" if ns else "")
            + "\n"
        )
        out.write_text(content)
        text = run(["lean", out], LEAN_ROOT)

        # Compare dependency sets, allowing a constructive proof to spend fewer axioms.
        def aset(info):
            return set(info.split("[")[1][:-1].split(", ")) if "[" in info else set()

        for name in self.names:
            short = ("pinned_" + name.replace("#", "_")) if "#" in name else name
            fq = ns + "." if ns else ""

            def entry(k):
                pattern = "'" + k + "' "
                rows = [
                    l[len(pattern) :]
                    for l in text.splitlines()
                    if l.startswith(pattern)
                ]
                if not rows:
                    raise ValueError(f"missing Lean axiom audit: {k}")
                return aset(rows[-1])

            alias = fq + "native_" + short.replace(".", "_")

            def levels(k):
                m = re.search(
                    r"^@?" + re.escape(k) + r"(?:\.\{([^}]+)\})?\s*:", text, re.M
                )
                if not m:
                    raise ValueError(f"{name}: missing universe signature for {k}")
                return len(m[1].split(",")) if m[1] else 0

            if levels(alias) != levels(fq + short):
                raise ValueError(f"{name}: the number of universe parameters changed")
            if not entry(alias) <= entry(fq + short):
                raise ValueError(f"{name}: extra axiom in readback")
        return self.names


def lf_forms(ch, forms, m, work):
    for f in forms:
        if f[0] not in ("lf-proof", "lf-def", "lf-helper"):
            continue
        name = f[1]
        term, ty = m.prove(f, work)
        if f[0] == "lf-helper":
            ch.code.append(
                f"noncomputable def course_{name} : {render(ty, 'lean', m.words)} := {render(term, 'lean', m.words)}"
            )
            m.words[name] = "@course_" + name
            continue
        post = {
            "log2_one": "private theorem restored_one : log2 1 = 0 := by rw [← native_log2_agrees]; exact native_log2_one\nexample : restored_one = @log2_one := rfl",
            "log2": "theorem native_log2_agrees : native_log2 = log2 := by\n  funext n\n  induction n using Nat.strongRecOn with\n  | ind n ih =>\n    change Nat.lt_wfRel.wf.fix course_halfStep n = _\n    rw [WellFounded.fix_eq, log2.eq_1]\n    by_cases h : n ≤ 1\n    · simp [course_halfStep, h]\n    · simp [course_halfStep, h]\n      exact ih (n / 2) (Nat.div_lt_self (by omega) (by decide))",
            "Vec.head": "example : @native_Vec_head = @Vec.head := by funext A n v; cases v <;> rfl",
            "rev": "example : @native_rev = @rev := by funext A xs; induction xs with | nil => rfl | cons a xs ih => exact congrArg (fun t => t ++ [a]) ih",
            "Vec.map": "example : @native_Vec_map = @Vec.map := by funext A B n f v; induction v with | nil => rfl | cons x v ih => exact congrArg (Vec.cons (f x)) ih",
            "negb": "example : @native_negb = @negb := by funext b; cases b <;> rfl",
            "andb": "example : @native_andb = @andb := by funext a b; cases a <;> rfl",
            "double": "example : @native_double = @double := by funext n; induction n with | zero => rfl | succ k ih => exact congrArg (fun v => v+2) ih",
            "myAdd": "example : @native_myAdd = @myAdd := by funext n m; induction m with | zero => rfl | succ k ih => exact congrArg MyNat.succ ih",
            "myLength": "example : @native_myLength = @myLength := by funext A l; induction l with | nil => rfl | cons x xs ih => exact congrArg (fun v => v+1) ih",
            "Res.bind": "theorem native_bind_agrees : @native_Res_bind = @Res.bind := by funext E A B r f; cases r <;> rfl",
            "incr": "example : @native_incr = @incr := by funext E r; cases r <;> rfl",
        }.get(name)
        if name == "instance#1" and "Res.bind" in m.results:
            post = "example : @native_pinned_instance_1 = @pinned_instance_1 := by unfold native_pinned_instance_1; rw [native_bind_agrees]; rfl"
        ch.add(name, render(ty, "lean", m.words), render(term, "lean", m.words), post)
        src = ("pinned_" + name.replace("#", "_")) if "#" in name else name
        m.words[name] = "@native_" + src.replace(".", "_")


def chapter(n, work):
    (path,) = (COURSE / "Lean").glob(n + "_*.lean")
    ch = LeanChapter(path.relative_to(COURSE))
    m = Module()
    m.setup(source_forms(HERE / "chapters/remaining/base-lean.tcalc"))
    from chapter_inputs import inputs

    allowed = {"lf-proof", "lf-def", "lf-helper"}
    if n == "12":
        allowed |= {"macro-equality", "literal-equality"}
    if n == "16":
        allowed = {"define", "fold"}
    theory, fs = inputs("lean" + n, allowed)
    m.setup(theory)
    if n == "07":
        from levels_chapter import levels

        levels(ch, work, "lean")
    if n == "09":
        from levels_chapter import option_laws

        opt = [f for f in fs if f[0] == "lf-proof" and f[1].startswith("opt_")]
        option_laws(
            ch,
            [*source_forms(HERE / "chapters/remaining/base-lean.tcalc"), *theory],
            opt,
            work,
        )
        fs = [f for f in fs if f not in opt]
    lf_forms(ch, fs, m, work)
    extras(ch, fs, n, work)
    return ch.verify(work)


def extras(ch, forms, n, work):
    from lesson import native

    if n == "12":
        for tag, key, *xs in (
            f for f in forms if f[0] in ("macro-equality", "literal-equality")
        ):
            if tag == "macro-equality":
                sym, k, a, goal = xs
                proof = [
                    ("product-at", str(i), a, str(i * int(a)))
                    for i in range(int(k) + 1)
                ]
                inputs = [
                    ("macro-body", sym, "multiply", k),
                    ("macro-call", key, sym, a, goal),
                ]
                root = ("expanded", key, sym, a, goal)
                t = f"({k} * {a} : Nat)"
            else:
                sym, v, goal = xs
                proof = []
                inputs = [("literal-body", sym, v), ("literal-call", key, sym, goal)]
                root = ("literal-readback", key, sym, goal)
                t = f"({v} : Nat)"
            fs, _ = native(
                [*inputs, *proof], work, [HERE / "chapters/remaining/lean-macros.tcalc"]
            )
            if root not in fs:
                raise ValueError(f"{key}: no expansion receipt")
            ch.add(key, f"{t} = {goal}", "rfl")
    if n == "16":
        ch.code.append("open Tm")
        binder_definitions(ch, forms, work)
        binder = HERE.parent / "binders/lessons"
        inputs = source_forms(binder / "lean16-binders.tcalc")
        from binder_admission import admit

        admit(inputs, work, [binder / "nameless.tcalc"])
        fs, _ = native(inputs, work, [binder / "nameless.tcalc"])

        def render_t(t):
            if isinstance(t, str):
                return t
            return "(" + " ".join(map(render_t, t)) + ")"

        for _, name, e, _ in inputs:
            if ("is", e[1], e[2]) not in fs:
                raise ValueError(name)
            ch.add(
                name.replace("-", "_"), render_t(e[1]) + " = " + render_t(e[2]), "rfl"
            )


def binder_definitions(ch, forms, work):
    from portable_terms import Dialect, arrow

    ops = {
        "plus": ("Nat.add", "N", "N", "N"),
        "same": ("(fun (a b : Nat) => decide (a = b))", "N", "N", "B"),
        "lt": ("(fun (a b : Nat) => decide (a < b))", "N", "N", "B"),
        "ifTm": (
            "(fun (b : Bool) (x y : Tm) => if b then x else y)",
            "B",
            "Tm",
            "Tm",
            "Tm",
        ),
        "zero": ("0", "N"),
        "one": ("1", "N"),
    }
    d = Dialect(
        {"N": "Nat", "B": "Bool", "Tm": "Tm"},
        {k: arrow(v[1:-1], v[-1]) for k, v in ops.items()},
        {"Tm": [("var", ("N",)), ("lam", ("Tm",)), ("app", ("Tm", "Tm"))]},
        {k: v[0] for k, v in ops.items()},
        "lean",
    )
    for f in forms:
        _, name, ps, result, *_ = f
        rec, params, ty, body = d.definition(f, work)
        alias = "native_" + name
        body = body.replace("(" + name + " ", "(" + alias + " ")
        ch.code.append(f"def {alias} {params} : {ty} := {body}")
        cmp = {
            "shiftAbove": "theorem shiftAbove_agrees : native_shiftAbove = shiftAbove := by funext cut inc t; induction t generalizing cut inc <;> simp_all [native_shiftAbove,shiftAbove]",
            "shift": "theorem shift_agrees : native_shift = shift := by funext i; exact congrFun (congrFun shiftAbove_agrees 0) i",
            "subst": "example : native_subst = subst := by funext j v t; induction t generalizing j v <;> simp_all [native_subst,subst,shift_agrees]",
        }
        ch.compare(name, alias, cmp[name])
        d.words[name] = alias
        d.symbols[name] = arrow([s for _, s in ps], result)
