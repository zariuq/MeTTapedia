"""Refusals on emitted certificates and a positive renamed-binder check on both rule presentations."""

from chapter_inputs import ROOT, authored, inputs
from chapter_controls import must_refuse
from lesson import HERE, source_forms, native
from lf_source import Module
from lf_replay import C
from logical_chapter import RULES
from binder_admission import admit, checker
from sources import run
from lesson import display
from later_logic import signed_step


def check(work):
    theory, proofs = inputs("lean14", {"lf-proof"})
    m = Module()
    m.setup(source_forms(ROOT / "base-lean.tcalc"))
    m.setup(theory)
    names = []
    for number, remove in [
        (1, "proof-irrelevance"),
        (3, "function-eta"),
        (4, "record-eta"),
    ]:
        _, name, typ, term = next(f for f in proofs if f[1] == "example#" + str(number))
        m.checker.run(name, typ, term, work)

        def altered(facts):
            if remove == "record-eta":
                return [f for f in facts if f[0] != "lf-record"]
            return [f for f in facts if f != ("lf-allows", remove)]

        must_refuse(
            lambda: m.checker.run(name, typ, term, work, alter=altered),
            "native typing obligation open",
        )
        names.append(remove)
    # The same abstract parameter may occur on both sides of a max, and its successor remains distinct.
    c = Module("level").checker
    c.run("successor", "U1", "U", work)
    must_refuse(lambda: c.run("collapsed", "U", "U", work), "conversion mismatch")
    level_identity = ("forall", (("A", "U"),), ("->", "A", "A"))
    c.run("bind-at-level", level_identity, ("intro", ("A", "x"), "x"), work)

    def replace_max(facts):
        return [f for f in facts if f[:2] != ("lf-predicative-sort", C("U1"))]

    must_refuse(
        lambda: c.run(
            "bind-at-level",
            level_identity,
            ("intro", ("A", "x"), "x"),
            work,
            alter=replace_max,
        ),
        "native typing obligation open",
    )
    names.append("universe formation")
    # A recursive call must carry a proof of descent at the actual argument.
    tab, forms = inputs("lean07", {"lf-helper", "lf-def", "lf-proof"})
    m = Module()
    m.setup(source_forms(ROOT / "base-lean.tcalc"))
    m.setup(tab)
    _, name, typ, body = next(f for f in forms if f[0] == "lf-helper")
    m.checker.run(name, typ, body, work)

    def remove_decrease(facts):
        return [f for f in facts if f[:2] != ("lf-symbol", "div-decreases")]

    must_refuse(
        lambda: m.checker.run(name, typ, body, work, alter=remove_decrease),
        "native typing obligation open",
    )
    names.append("recursive descent")
    # A lift still has its respectfulness argument when the function ignores that obligation.
    tab, forms = inputs("lean13", {"lf-def", "lf-proof"})
    m = Module()
    m.setup(source_forms(ROOT / "base-lean.tcalc"))
    m.setup(tab)
    for f in forms:
        if f[1] == "par":
            proposed = (*f[3][:-1], ("intro", ("a", "b", "h"), ("refl", "N", "a")))
            must_refuse(
                lambda: m.checker.run("unjustified-lift", f[2], proposed, work),
                "conversion mismatch",
            )
            break
        m.prove(f, work)
    names.append("quotient compatibility")
    signed = next(f for f in authored(ROOT / "icl14.tcalc") if f[0] == "signed")
    must_refuse(lambda: signed_step(signed[:-1], work), "incomplete truth cases")
    names.append("induction cases")
    binders = HERE.parent / "binders/lessons"
    scoped = [
        binders / "scoped.tcalc",
        HERE / "logic.tcalc",
        binders / "scoped-names.tcalc",
    ]
    for rules in [RULES, scoped]:
        good = source_forms(binders / "renamed-variable-under-hypothesis.tcalc")
        admit(good, work, rules)
        (claim,) = (f for f in good if f[0] == "claim")
        expected = ("shown", claim[1], claim[2])
        if rules == scoped:
            out = run(
                [
                    checker(),
                    *rules,
                    "--lesson",
                    binders / "renamed-variable-under-hypothesis.tcalc",
                ],
                work,
            )
            accepted = (
                display(expected) in out.splitlines()
                and "(finished true)" in out.splitlines()[-1]
            )
        else:
            fs, _ = native(good, work, rules)
            accepted = expected in fs
        if not accepted:
            raise ValueError("renamed binder disappeared under a hypothesis")
        for fixture in [
            "declared-compound-exists-forall-refused",
            "table-binds-forall-refused",
            "table-successor-refused",
        ]:
            data = source_forms(binders / (fixture + ".tcalc"))
            must_refuse(lambda: admit(data, work, rules), "refused at load")
    names.append("quantifier declarations in both presentations")
    return names
