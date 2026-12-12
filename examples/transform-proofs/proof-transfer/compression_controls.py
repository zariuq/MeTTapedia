"""Refusal pairs at the new compression, theory-law and arithmetic boundaries."""

from common import Missing
from lesson import CETTA, display, parse
from sources import run
from transfer import Transfer
from hol_compression import LIB, Forms
from cumulative_import import TwoLevels


def run_rules(work, name, inputs):
    f = work / "control.tcalc"
    f.write_text(
        (LIB / name).read_text() + "\n" + "\n".join(map(display, inputs)) + "\n"
    )
    output = run(
        [CETTA, "--lang", "tcalc", "--profile", "step=every;observe=outcomes", f], work
    ).splitlines()
    if "(finished true)" not in output[-1]:
        raise ValueError("unfinished control")
    (world,) = (parse(s) for s in output if s.startswith("(outcome "))
    return set(world[1:])


def check(work):
    from portable_receipt import expand, shorten

    typ = ("forall", (("x", "N"),), ("forall", (("h", "B"),), "N"))
    body = ("fn", (("x", "N"),), ("fn", (("h", "B"),), "x"))
    wire, rebuilt = shorten(typ, body)
    assert rebuilt == body and wire[0] == "under"
    try:
        expand("N", wire)
    except ValueError:
        pass
    else:
        raise ValueError("an absent telescope was reconstructed")
    forms = Forms()
    old = (
        "call",
        "hol.APP_THM",
        "A",
        "B",
        "f",
        "f",
        "x",
        "y",
        ("call", "hol.REFL", ("call", "hol.arr", "A", "B"), "f"),
        "p",
    )
    encoded = forms.encode({"r": old}, {"r": "T"})
    assert forms.decode(encoded, {"r": "T"}, [], work) == {"r": old}
    changed = {"r": ("cong", "A", "B", "f", "y", "x", "p")}
    assert forms.decode(changed, {"r": "T"}, [], work)["r"] != old
    from hol_evaluation import native_normalize
    from hol_articles import observer
    from sources import DK, WORKSPACE
    import shutil

    shutil.copyfile(WORKSPACE / "repos/Holide/dedukti/hol.dk", work / "hol.dk")
    shutil.copyfile(LIB / "hol-proof-library.dk", work / "Derived.dk")
    run([DK, "check", "-e", "hol.dk", "Derived.dk"], work)
    run([observer(work), "--chain", "hol.dk", "Derived.dk"], work)
    sx = lambda x: ("ap", "s", x)
    ds = [
        ("c0", ("ap", "double", "z"), "z"),
        ("c1", ("ap", "double", sx("$x")), sx(sx(("ap", "double", "$x")))),
    ]
    assert len(native_normalize(("ap", "double", sx("z")), sx(sx("z")), ds, work)) == 2
    try:
        native_normalize(("ap", "double", sx("z")), sx("z"), ds, work)
    except ValueError:
        pass
    else:
        raise ValueError("recursive normalization accepted an unreachable literal")
    print("Telescope and congruence receipts preserve their operands.")

    v = ("cons", "0", "nil")
    w = ("cons", "1", "nil")

    def zero(vec):
        return (
            "impossible",
            ("bounds", "1", "0"),
            vec,
            "vs",
            (
                "tidy",
                ("bounds", "1", "unbounded"),
                vec,
                "vs",
                ("lower", "-1", vec, "vs", "lt"),
            ),
        )

    assert ("linear-conflict", "lt") in run_rules(work, "omega-leaf.tcalc", [zero(v)])
    assert ("linear-conflict", "lt") not in run_rules(
        work, "omega-leaf.tcalc", [zero(w)]
    )
    facts = [
        ("valuation", "x", "2"),
        ("origin", "u", "upper", "x", "2"),
        ("expect", "u", "-1", "2", "-1"),
        ("origin", "l", "remainder-at-least", "x", "2"),
        ("expect", "l", "1", "-2", "2"),
        ("intersection", "i", "u", "l"),
        ("expect", "i", "-1", "2", "-1"),
        ("expect", "i", "1", "-2", "2"),
        ("close", "i"),
    ]
    assert ("contradiction", "i") in run_rules(work, "interval.tcalc", facts)
    for wrong in [
        ("origin", "l", "remainder-at-least", "y", "2"),
        ("origin", "l", "remainder-at-least", "x", "3"),
    ]:
        assert ("contradiction", "i") not in run_rules(
            work,
            "interval.tcalc",
            [wrong if f[:2] == ("origin", "l") else f for f in facts],
        )
    x = ("var", "1")
    sx = ("plus", x, ("integer", ("succ", "zero")))
    ve = ("one", ("zvVar", "zero"))
    e = ("zvAdd", ve[1], ("zvLit", ("succ", "zero")))

    def mic(p, q, cert):
        rel = ("equal", p, q)
        return [
            ("ztauto", rel, cert, ("confirmed", rel, "nil"), ve),
            ("ask-polynomial", p, ve),
            ("zify-equality", "l", "r", e, e),
        ]

    marker = ("checked-reflection", "l", "r", e)
    assert marker in run_rules(work, "micromega-leaf.tcalc", mic(sx, sx, "nil"))
    assert marker not in run_rules(work, "micromega-leaf.tcalc", mic(sx, x, "nil"))
    assert marker not in run_rules(
        work, "micromega-leaf.tcalc", mic(sx, sx, "different")
    )
    from hol_sums import check as verify_coefficients

    plus = "k" + "".join(str(ord(x)) + "_" for x in "arithmetic.+")
    double = ("ap", "double", "$x")
    clause = ("c0", double, ("ap", ("ap", plus, "$x"), "$x"))
    lhs = ("ap", "double", "rigidX")
    assert verify_coefficients(
        lhs, ("ap", ("ap", plus, "rigidX"), "rigidX"), [clause], work
    )
    try:
        verify_coefficients(lhs, "rigidX", [clause], work)
    except ValueError:
        pass
    else:
        raise ValueError("mismatched additive coefficient accepted")
    print(
        "Arithmetic rejects a changed coefficient, valuation, divisor, polynomial or cone."
    )

    from lesson import HERE as CURRICULUM, native

    def decision(form, goal, law):
        facts = [
            ("formula", "p", "atom"),
            ("formula", "g", ("imp", "p", "p")),
            ("prop", "p"),
            ("catalog", ("cell", "p", "nil")),
            ("show", "lesson", ("valid", form), "decide"),
            ("interpret-goal", form, goal),
        ]
        if law:
            facts.append(("classical", "sourceDNE"))
        out, _ = native(
            facts,
            work,
            [
                CURRICULUM / "valuations.tcalc",
                LIB / "lesson-decision.tcalc",
                LIB / "boolean.tcalc",
            ],
        )
        return out

    valid = ("implies", "p", "p")
    ok = decision(valid, "g", True)
    assert any(
        f[0] == "checked-decision" and f[1] == ("cases", "p", "leaf", "leaf")
        for f in ok
    )
    assert not any(f[0] == "checked-decision" for f in decision(valid, "g", False))
    bad = decision("p", "p", True)
    assert any(f[0] == "countermodel" for f in bad) and not any(
        f[0] == "checked-decision" for f in bad
    )
    cs = (
        "more",
        ("ctor", "node", ("more", "recursive", ("more", "data", "end"))),
        "end",
    )

    def decl(v):
        return (
            "more",
            ("clause", "node", ("more", "x", ("more", "y", "end")), ("rec", v)),
            "end",
        )

    for v, ok in [("x", True), ("y", False), ("unknown", False)]:
        ds = decl(v)
        assert (
            ("admitted", ds)
            in run_rules(work, "definition.tcalc", [("declaration", cs, ds)])
        ) == ok
    assert ("admitted", "end") not in run_rules(
        work, "definition.tcalc", [("declaration", cs, "end")]
    )
    print(
        "Truth-table splitting requires its law. A structural recursion must cite a recursive field and cover every constructor."
    )

    for floor, ok in [(1, True), (0, False)]:
        c = TwoLevels([0, floor])
        T = c.names[floor + 1, 0, 1]
        try:
            c.run("raise", T, "Type", work)
        except ValueError:
            if ok:
                raise
        else:
            if not ok:
                raise ValueError("Set : Set v without the strict level bound")
    c = TwoLevels([0, 1])
    try:
        c.run("independent", c.names[2, 0, 1], c.names[1, 1, 0], work)
    except ValueError:
        pass
    else:
        raise ValueError("independent universe parameters became comparable")
    t = Transfer(["rocq"], work)
    t.lean_source()
    bad = (
        "fn",
        (
            ("n", "N"),
            ("rec", ("forall", (("m", "N"),), ("->", ("lessN", "m", "n"), "N"))),
        ),
        ("rec", "n", ("refl", "N", "n")),
    )
    try:
        t.add(
            "missing-decrease",
            ("recStep", "N", ("fn", (("n", "N"),), "N"), ("fn", (("n", "N"),), "n")),
            bad,
        )
    except Missing:
        pass
    else:
        raise ValueError(
            "well-founded recursion accepted an equality in place of a decrease"
        )
    # Both dictionaries implement precisely the same interface.
    p = ("pureIntro", "opt", ("fn", (("A", "Type"), ("a", "A")), ("noneT", "A")))
    val = ("runPure", "opt", p, "N", "zero")
    t.add(
        "selected-pure",
        ("eq", ("opt", "N"), val, ("noneT", "N")),
        ("refl", ("opt", "N"), val),
    )
    try:
        t.add(
            "changed-pure",
            ("eq", ("opt", "N"), val, ("someT", "N", "zero")),
            ("refl", ("opt", "N"), val),
        )
    except Missing:
        pass
    else:
        raise ValueError("dictionary projection ignored the selected instance")
    print(
        "A cumulative lift, well-founded call and dictionary projection each retain their specific evidence."
    )
