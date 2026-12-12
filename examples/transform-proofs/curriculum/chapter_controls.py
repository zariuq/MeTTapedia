"""Small discriminating controls for the chapter proof rules and receivers."""

from equational_chapter import Algebra, load
from judgment_check import chain
from definition_chapter import PROGRAMS, checked_program
from chapter_decisions import finite
from lesson import HERE, native, source_forms
from logical_chapter import RULES, BINDERS, check_logic


def must_refuse(action, message):
    try:
        action()
    except ValueError as ex:
        if message in str(ex):
            return
        raise
    raise ValueError("a negative case was accepted: " + message)


def check(work):
    sig = source_forms(HERE / "chapters/elementary-equations.tcalc")
    # Keep the emitted proof circuit; remove only one recursive case.
    c = load(source_forms(HERE / "chapters/plfa-induction.tcalc"), work)
    edge = next(t for t in c.forms if t[:2] == ("typed-leaf", ("child", ("root", "+-assoc"), "s")))
    c.forms.remove(edge)
    got = c.verify(work)
    if {"+-assoc", "+-rearrange"} & got or "+-suc" not in got:
        raise ValueError("missing constructor did not invalidate its dependants")
    # Even inside the successor case the root is not the smaller child.
    induction = load(
        [
            (
                "prove",
                "zero-law",
                (("n", "Nat"),),
                ("=", ("plus", "n", "zero"), "n"),
                ("induct", "n"),
            )
        ],
        work,
    )
    case = ("child", ("root", "zero-law"), "s")
    field = next(iter(induction.fields))
    whole = ("s", field)
    induction.forms.append(("rewrite", case, "wrong-ih", "ih0", ("plus", whole, "zero"), whole))
    if any(f[:3] == ("equation-at", case, "wrong-ih") for f in induction.replay(work)):
        raise ValueError("the root itself was considered a recursive child")
    # Well-typed terms of different sorts cannot license a rewrite between them.
    bad = Algebra(sig)
    bad.prove("mixed", (("b", "Bool"),), ("=", ("plus", "b", "zero"), "b"), "refl")
    if bad.verify(work):
        raise ValueError("accepted ill-sorted addition")
    typed = load(
        [("prove", "identity", (("n", "Nat"),), ("=", ("plus", "zero", "n"), "n"), "refl")], work
    )
    typed.forms = [
        (*t[:2], chain([("param", "n", "Bool")]), *t[3:])
        if t[:2] == ("conjecture", "identity")
        else t
        for t in typed.forms
    ]
    if typed.verify(work):
        raise ValueError("a typed proof survived a changed parameter sort")
    # A recursive call must be licensed by a real structural child.
    must_refuse(
        lambda: checked_program(
            PROGRAMS["plus"], work, alter=lambda a: [t for t in a if t[0] != "child-field"]
        ),
        "uncovered or ill-founded",
    )
    if finite(("decision", ("=", "x", "true"), ("=", "x", "true")), ["x"], work):
        raise ValueError("a certifying decision ignored its false input")
    # This applies the live binder team's own control to this proof program.
    fs, _ = native(source_forms(BINDERS / "index-as-constant-refused.tcalc"), work, RULES)
    if any(t[:2] == ("proved-nameless", "one-for-all") for t in fs):
        raise ValueError("a marked constant was read as a bound index")
    from binder_admission import admit

    for bad in (
        [("prop", ("P", "x"))],
        [("binds", "forall", "exists")],
        [("claim", "bad-name", ("forall", "0", ("=", "0", "0")), ("intro", "0", "refl"))],
    ):
        must_refuse(lambda: admit(bad, work, RULES), "refused at load")
    # The law can select a different absurdity. Both readings are required
    # by their respective clients.
    f = (
        "logic",
        "custom-bottom",
        (("void", "Prop"), ("P", "Prop")),
        ("implies", "void", "P"),
        ("intro", "h", ("abort", "h")),
    )
    check_logic(
        f,
        work,
        [
            ("allows", "false-elimination", ("const", "void")),
            ("allows", "false-elimination", "void"),
        ],
    )
    must_refuse(lambda: check_logic(f, work), "no checked nameless receipt")
