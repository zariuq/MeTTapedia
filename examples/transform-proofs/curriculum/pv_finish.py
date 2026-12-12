from lesson import HERE, source_forms
from rocq_chapter import Chapter
from sources import COURSE
from portable_terms import Dialect, arrow
from later_rocq import definitions


def lesson_files(n):
    if n in ("04", "05"):
        return ["stlc-definitions"]
    return (["imp-definitions"] if n in ("01", "02") else []) + ["pv" + n]


def check(n, work):
    (path,) = (COURSE / "ProgramVerification/CoqPLF").glob("PV" + n + "*.v")
    ch = Chapter(path.relative_to(COURSE))
    sorts = dict(
        N="nat",
        Bit="bool",
        A="aexp",
        BExp="bexp",
        Command="com",
        prop="Prop",
        Tm="tm",
        Ty="ty",
        OptTy="(option ty)",
    )
    st = ("to", "N", "N")
    ops = [
        ("zero", "0", "N"),
        ("one", "1", "N"),
        ("two", "2", "N"),
        ("add", "Nat.add", "N", "N", "N"),
        ("times", "Nat.mul", "N", "N", "N"),
        ("minus", "Nat.sub", "N", "N", "N"),
        ("eqn", "Nat.eqb", "N", "N", "Bit"),
        ("le", "Nat.leb", "N", "N", "Bit"),
        ("true", "true", "Bit"),
        ("false", "false", "Bit"),
        ("andb", "andb", "Bit", "Bit", "Bit"),
        ("notb", "negb", "Bit", "Bit"),
        ("runs", "ceval", "Command", st, st, "prop"),
        ("bvalue", "bvalue", "Tm", "prop"),
        ("nvalue", "nvalue", "Tm", "prop"),
        ("present", "(@Some ty)", "Ty", "OptTy"),
        ("none", "(@None ty)", "OptTy"),
    ]
    for suffix in ("N", "Tm", "Opt"):
        t = "OptTy" if suffix == "Opt" else suffix
        ops.append(
            (
                "if" + suffix,
                "(fun (b:bool) (t f:" + sorts[t] + ") => if b then t else f)",
                "Bit",
                t,
                t,
                t,
            )
        )
    cs = {
        "A": [
            ("ANum", ("N",)),
            ("AVar", ("N",)),
            *((c, ("A", "A")) for c in ("APlus", "AMinus", "AMult")),
        ],
        "BExp": [
            ("BTrue", ()),
            ("BFalse", ()),
            ("BEq", ("A", "A")),
            ("BLe", ("A", "A")),
            ("BNot", ("BExp",)),
            ("BAnd", ("BExp", "BExp")),
        ],
        "Command": [("CSeq", ("Command", "Command")), ("CAsgn", ("N", "A"))],
        "Tm": [("Var", ("N",)), ("App", ("Tm", "Tm")), ("Abs", ("N", "Ty", "Tm"))],
    }
    d = Dialect(
        sorts,
        {k: arrow(args[:-1], args[-1]) for k, _, *args in ops},
        cs,
        {k: w for k, w, *_ in ops},
    )
    forms = [
        f
        for file in lesson_files(n)
        for f in source_forms(HERE / "chapters/remaining" / (file + ".tcalc"))
    ]
    definitions(ch, forms, d, work)
    ch.verify(work)
    return ch.names
