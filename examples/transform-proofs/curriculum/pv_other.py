from equational_chapter import load
from judgment_check import chain
from lean_finish import LeanChapter, lf_forms
from lf_source import Module
from lesson import HERE, native, source_forms
from sources import COURSE, holmake


def lean(work):
    ch = LeanChapter("ProgramVerification/Lean/01_verified_programs.lean")
    from chapter_inputs import inputs

    theory, forms = inputs("pvlean", {"lf-def", "prove"})
    m = Module()
    m.setup(source_forms(HERE / "chapters/remaining/base-lean.tcalc"))
    m.setup(theory)
    lf_forms(ch, forms, m, work)
    proves = [f for f in forms if f[0] == "prove"]
    c = load(proves, work)

    def term(t):
        if isinstance(t, str):
            return {"nil": "([] : List A)"}.get(t, t)
        op, *xs = t
        if op == "append":
            return "(" + term(xs[0]) + " ++ " + term(xs[1]) + ")"
        return (
            "("
            + " ".join(
                [
                    {
                        "append": "List.append",
                        "rev": "rev",
                        "len": "List.length",
                        "plus": "Nat.add",
                        "=": "Eq",
                    }[op],
                    *map(term, xs),
                ]
            )
            + ")"
        )

    ch.code.append("universe course_u")
    for _, name, params, g, _ in proves:
        tree = c.trees[name]
        sort = "Type course_u" if name == "length_append" else "Type"
        stmt = (
            f"∀ (A : {sort}) "
            + " ".join(f"({x} : List A)" for x, _ in params)
            + ", "
            + term(g)
        )
        deps = sorted(
            {
                step.rule.name
                for _, _, leaf in tree.arms
                for step in [*leaf.left, *leaf.right]
                if step.rule.kind == "lemma"
            }
        )
        # The checked split selects the variable and the earlier proofs usable in its branches.
        simp = ", ".join(
            ["rev", "List.append_assoc", "Nat.succ_add", *("native_" + x for x in deps)]
        )
        proof = (
            "by\n  intro A "
            + " ".join(x for x, _ in params)
            + "\n  induction "
            + tree.var
            + " <;> simp_all ["
            + simp
            + "]"
        )
        if name.startswith("append_"):
            ch.code.append(f"theorem native_{name} : {stmt} := {proof}")
        else:
            agreement = (
                f"example : @native_{name}.{{course_u}} = @{name}.{{course_u}} := rfl"
                if name == "length_append"
                else None
            )
            ch.add(name, stmt, proof, agreement)
    return ch.verify(work)


def hol(work):
    forms = source_forms(HERE / "chapters/remaining/pvhol.tcalc")
    _, fn, params, result, body = forms[0]
    ((x, ty),) = params
    from portable_terms import Dialect, arrow

    d = Dialect({"Nat": "num"}, {"+": arrow(["Nat", "Nat"], "Nat")}, {}, {"+": "+"})
    d.definition(("define", fn, params, result, body), work)
    if body != ("+", x, x):
        raise ValueError("unsupported doubling equation")

    def term(t):
        if isinstance(t, str):
            return t
        return (
            "("
            + (
                " + ".join(term(a) for a in t[1:])
                if t[0] == "+"
                else t[0] + " " + term(t[1])
            )
            + ")"
        )

    code = (COURSE / "ProgramVerification/HOL4CakeML/smokeScript.sml").read_text()
    checks = [
        f'val _ = if aconv (concl (SPEC_ALL dbl_def)) “dbl n = {term(body)}” then () else raise Fail "doubling definition";'
    ]
    names = ["dbl_def"]
    for _, name, params, (_, l, r), how in forms[1:]:
        if how != "normalize-add":
            raise ValueError(how)
        vs = [p for p, t in params if t == "Nat"]
        basis = chain(["unit", *vs])
        facts = [
            ("sum-claim", name, l, r, basis),
            ("sum-definition", fn, "twice"),
            *(("sum-variable", name, v) for v in vs),
        ]

        def collect(t, v):
            if isinstance(t, str):
                if t.isdecimal():
                    k = int(t) if v == "unit" else 0
                elif t in vs:
                    k = int(t == v)
                else:
                    raise ValueError(t)
            elif t[0] == "+":
                k = collect(t[1], v) + collect(t[2], v)
            elif t[0] == fn:
                k = collect(("+", t[1], t[1]), v)
            else:
                raise ValueError(t)
            facts.append(("coefficient", name, t, v, str(k)))
            return k

        for v in ["unit", *vs]:
            collect(l, v)
            collect(r, v)
        fs, _ = native(facts, work, [HERE / "nat-sums.tcalc"])
        if ("sum-equal", name, l, r, basis) not in fs:
            raise ValueError(name)
        goal = ("!" + " ".join(vs) + ". " if vs else "") + term(l) + " = " + term(r)
        checks += [
            f"val native_{name}=prove(“{goal}”, rw[dbl_def]);",
            f'val _=if aconv (concl native_{name}) (concl {name}) then () else raise Fail "goal differs";',
        ]
        names.append(name)
    out = work / "smokeScript.sml"
    out.write_text(
        code.replace(
            "val _ = export_theory();", "\n".join(checks) + "\nval _ = export_theory();"
        )
    )
    holmake([out], work / "hol")
    return names
