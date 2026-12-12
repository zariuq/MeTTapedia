"""Changed-body and zero-assumption controls for constructive simp Iff and measure unfolding."""

from common import Missing, lean_export
from lean_terms import LeanTerms
from transfer import Transfer
from lesson import display


def _expect_rejected(transfer, name, ty, body):
    try:
        transfer.add(name, ty, body)
    except Missing as err:
        if err.capability != "typed-conversion":
            raise
        return
    raise ValueError(f"{name} unexpectedly accepted")


def _replace_once(term, predicate, replacement):
    done = [False]

    def walk(t):
        if not done[0] and predicate(t):
            done[0] = True
            return replacement(t)
        if isinstance(t, tuple):
            return tuple(walk(x) for x in t)
        return t

    out = walk(term)
    if not done[0]:
        raise ValueError("control mutation target not found")
    return out


def _check_simp_discharges(work):
    # Lean/10 add_zero': zero Rocq axioms + changed eqSelfIff operand refused.
    d10 = work / "lean10"
    d10.mkdir()
    nodes, entries, helpers, families, levels = lean_export(
        "Lean/10_tactics.lean", ["add_zero'"], d10
    )
    t = Transfer(["rocq"], d10)
    t.lean_source()
    r = LeanTerms(nodes, helpers, t, families, levels)
    r.begin("L10.add_zero'")
    ty, body = (r.term(k) for k in entries["add_zero'"])
    t.add("add_zero'", ty, body)
    if t.receiver_assumptions:
        raise ValueError(f"add_zero' retained assumptions: {t.receiver_assumptions}")
    bad = _replace_once(
        body,
        lambda x: isinstance(x, tuple) and x[:2] == ("eqSelfIff", "N"),
        lambda x: ("eqSelfIff", "N", ("succ", x[2])),
    )
    _expect_rejected(t, "add_zero_mutated_eqself", ty, bad)

    # ProgramVerification/Lean/01: rev_append, rev_rev, length_append zero Rocq axioms + mutations refused.
    dpv = work / "pvlean"
    dpv.mkdir()
    pv_names = ["rev", "rev_append", "rev_rev", "length_append"]
    nodes, entries, helpers, families, levels = lean_export(
        "ProgramVerification/Lean/01_verified_programs.lean", pv_names, dpv
    )
    t = Transfer(["rocq"], dpv, symbolic=True)
    t.lean_source()
    r = LeanTerms(nodes, helpers, t, families, levels)
    saved = {}
    for name in pv_names:
        r.begin("PVLean." + name)
        ty, body = (r.term(k) for k in entries[name])
        alias, _, _ = t.add(name, ty, body)
        if t.receiver_assumptions:
            raise ValueError(f"{name} retained assumptions: {t.receiver_assumptions}")
        r.known["PVLean." + name] = alias
        saved[name] = (ty, body)

    # Mutate appendNil witness in rev_append base case.
    ra_ty, ra_body = saved["rev_append"]
    ra_bad = _replace_once(
        ra_body,
        lambda x: isinstance(x, tuple) and x[0] == "appendNil",
        lambda x: ("refl", ("listT", x[1]), x[2]),
    )
    _expect_rejected(t, "rev_append_mutated_appendNil", ra_ty, ra_bad)

    # Mutate IH in rev_rev cons step and mutate iffTrans intermediate proposition.
    rr_ty, rr_body = saved["rev_rev"]
    rr_bad_ih = _replace_once(
        rr_body,
        lambda x: isinstance(x, tuple)
        and len(x) == 7
        and x[0] == "cong"
        and x[6] == "x4",
        lambda x: (*x[:6], ("refl", x[1], x[4])),
    )
    _expect_rejected(t, "rev_rev_mutated_ih", rr_ty, rr_bad_ih)
    rr_bad_mid = _replace_once(
        rr_body,
        lambda x: isinstance(x, tuple) and len(x) == 6 and x[0] == "iffTrans",
        lambda x: ("iffTrans", x[1], ("eq", ("listT", "x0"), "x3", "x3"), x[3], x[4], x[5]),
    )
    _expect_rejected(t, "rev_rev_mutated_mid", rr_ty, rr_bad_mid)

    # Mutate addCancelIff operand in length_append cons step.
    la_ty, la_body = saved["length_append"]
    la_bad = _replace_once(
        la_body,
        lambda x: isinstance(x, tuple) and len(x) == 4 and x[0] == "addCancelIff",
        lambda x: ("addCancelIff", "zero", x[2], x[3]),
    )
    _expect_rejected(t, "length_append_mutated_cancel", la_ty, la_bad)


def _check_recursion_discharges(work):
    # Lean/07 log2 & log2_one: zero Rocq axioms + mutated recExt / step / leReflIff refused.
    d07 = work / "lean07"
    d07.mkdir()
    nodes, entries, helpers, families, levels = lean_export(
        "Lean/07_universes_recursors.lean", ["log2", "log2_one"], d07
    )
    t = Transfer(["rocq"], d07)
    t.lean_source()
    r = LeanTerms(nodes, helpers, t, families, levels)
    saved = {}
    for name in ("log2", "log2_one"):
        r.begin("L07." + name)
        ty, body = (r.term(k) for k in entries[name])
        alias, _, _ = t.add(name, ty, body)
        if t.receiver_assumptions:
            raise ValueError(f"{name} retained assumptions: {t.receiver_assumptions}")
        r.known["L07." + name] = alias
        saved[name] = (ty, body)

    l_ty, l_body = saved["log2_one"]
    printed = display(l_body)
    for required in ("unfoldMeasureExt", "dependentIfCong", "leftIfIff", "leReflIff", "useTruthIff", "eqSelfIff"):
        if required not in printed:
            raise ValueError(f"log2_one missing constructive helper {required}")
    for forbidden in ("unfoldMeasure ", "leftIfEq", "leReflTrue", "eqSelfTrue"):
        if forbidden in printed:
            raise ValueError(f"log2_one still referenced classical helper {forbidden}")

    # Mutate step functional inside unfoldMeasureExt while keeping original recExt witness.
    bad_step = _replace_once(
        l_body,
        lambda x: isinstance(x, tuple) and len(x) == 7 and x[0] == "unfoldMeasureExt",
        lambda x: (
            "unfoldMeasureExt",
            x[1],
            x[2],
            x[3],
            _replace_once(
                x[4],
                lambda y: isinstance(y, tuple) and len(y) == 3 and y[0] == "plus",
                lambda y: ("plus", y[1], ("succ", y[2])),
            ),
            x[5],
            x[6],
        ),
    )
    _expect_rejected(t, "log2_one_mutated_step", l_ty, bad_step)

    # Mutate recExt proof inside unfoldMeasureExt (drop recursive equality witness extSame).
    bad_ext = _replace_once(
        l_body,
        lambda x: isinstance(x, tuple) and len(x) == 3 and x[0] == "extSame",
        lambda x: ("refl", "N", ("extG", x[1], x[2])),
    )
    _expect_rejected(t, "log2_one_mutated_ext", l_ty, bad_ext)

    # Mutate leReflIff argument inside leftIfIff.
    bad_le = _replace_once(
        l_body,
        lambda x: isinstance(x, tuple) and len(x) == 2 and x[0] == "leReflIff",
        lambda _x: ("leReflIff", "zero"),
    )
    _expect_rejected(t, "log2_one_mutated_leRefl", l_ty, bad_le)

    # Dependent leNat then-branch: accepted constructively via leUnique + congP; bogus refl refused.
    ddep = work / "dep_if"
    ddep.mkdir()
    td = Transfer(["rocq"], ddep)
    td.lean_source()
    n = ("succ", "zero")
    P = ("leNat", n, n)
    A = ("Sub", "N", ("fn", (("k", "N"),), ("leNat", n, "k")))
    branch = ("fn", (("h", P),), ("subPair", "N", ("fn", (("k", "N"),), ("leNat", n, "k")), n, "h"))
    other = ("fn", (("nh", ("notP", P)),), ("subPair", "N", ("fn", (("k", "N"),), ("leNat", n, "k")), n, ("useTruthIff", P, ("leReflIff", n))))
    h_iff = ("leReflIff", n)
    goal = ("eq", A, ("dependentIf", A, P, ("decideLe", n, n), branch, other), (branch, ("useTruthIff", P, h_iff)))
    good_ext = (
        "fn",
        (("p", P), ("q", P)),
        ("congP", P, A, "p", "q", branch, ("leUnique", n, n, "p", "q")),
    )
    td.add("dep_left_if_good", goal, ("leftIfIff", A, P, ("decideLe", n, n), branch, other, h_iff, good_ext))
    if td.receiver_assumptions:
        raise ValueError(f"dep_left_if_good retained assumptions: {td.receiver_assumptions}")
    bogus_ext = ("fn", (("p", P), ("q", P)), ("refl", A, (branch, "p")))
    _expect_rejected(
        td,
        "dep_left_if_bogus_refl",
        goal,
        ("leftIfIff", A, P, ("decideLe", n, n), branch, other, h_iff, bogus_ext),
    )


def check(work):
    _check_simp_discharges(work)
    _check_recursion_discharges(work)
    print(
        "Constructive simp Iff and measure-unfolding discharges checked with zero Rocq assumptions; mutated operands, steps, and branch witnesses were refused."
    )


if __name__ == "__main__":
    from pathlib import Path
    from tempfile import TemporaryDirectory

    with TemporaryDirectory() as d:
        check(Path(d))
