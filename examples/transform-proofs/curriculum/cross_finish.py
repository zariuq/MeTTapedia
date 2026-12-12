from chapter_inputs import authored
from lesson import HERE, source_forms
from sources import COURSE
from lf_source import Module, add_proofs
from lean_finish import LeanChapter, lf_forms
from rocq_chapter import Chapter
import hotg_chapter


def check(path, work):
    lib = HERE / "chapters/remaining"
    if path.endswith(".mg"):
        return hotg_chapter.check(
            "Cross", work, path=COURSE / path, lesson=lib / "cross-mega.tcalc"
        )
    lean = path.endswith(".lean")
    ch = LeanChapter(path) if lean else Chapter(path)
    m = Module()
    base = source_forms(lib / ("base-lean.tcalc" if lean else "base-signature.tcalc"))
    for tag, n, *xs in base:
        if n == "cong":
            n = "cong-map"
        if n in ("bottom", "nothing"):
            n = "absurd"
        if n == "abort":
            xs = [("forall", (("P", "Prop"),), ("->", "absurd", "P")), xs[-1]]
        m.setup([(tag, n, *xs)])
    P, Q = ("P", "Prop"), ("Q", "Prop")
    m.setup(
        [
            (
                "signature",
                "first-proof",
                ("forall", (P, Q), ("->", ("both", "P", "Q"), "P")),
                "(@And.left)" if lean else "@proj1",
            )
        ]
    )
    symbols = [
        ("Prod", ("->", "Type", "Type", "Type"), "Prod" if lean else "prod"),
        (
            "pair",
            (
                "forall",
                (("A", "Type"), ("B0", "Type")),
                ("->", "A", "B0", ("Prod", "A", "B0")),
            ),
            "@Prod.mk" if lean else "@pair",
        ),
        (
            "first",
            (
                "forall",
                (("A", "Type"), ("B0", "Type")),
                ("->", ("Prod", "A", "B0"), "A"),
            ),
            "@Prod.fst" if lean else "@fst",
        ),
    ]
    m.setup(
        [
            *(("signature", *s) for s in symbols),
            (
                "compute",
                "first-pair",
                ("first", "?A", "?B", ("pair", "?A", "?B", "?a", "?b")),
                "?a",
            ),
        ]
    )
    forms = authored(lib / "cross-logic.tcalc")
    if lean:
        lf_forms(ch, forms, m, work)
        return ch.verify(work)
    add_proofs(ch, forms, m, work)
    ch.verify(work)
    return ch.names
