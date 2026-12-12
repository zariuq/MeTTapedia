"""Two real source proofs of the same claim must survive as different witnesses."""

from pathlib import Path
from tempfile import TemporaryDirectory
from common import HERE, LEAN_ROOT, Missing
from sources import run
from transfer import Transfer
from lean_terms import LeanTerms
import json


def check(work):
    s = work / "Selection.lean"
    s.write_text(
        "import Lean\nnamespace Source\n"
        "def left (A : Type) (x y : A) := x\ndef right (A : Type) (x y : A) := y\nend Source\n"
        + (HERE / "Export.lean").read_text()
        + "\n#eval CurriculumTransfer.dump [``Source.left, ``Source.right]\n"
    )
    nodes = []
    roots = {}
    for l in run(["lean", s], LEAN_ROOT).splitlines():
        if l.startswith("XFER "):
            tag, *xs = json.loads(l[5:])
            if tag == "node":
                nodes.append(xs[1])
            elif tag == "entry":
                roots[xs[0]] = (xs[1], xs[2])
    if len(roots) != 2:
        raise ValueError("missing source proof")
    t = Transfer(["rocq", "agda"], work)
    r = LeanTerms(nodes)
    ret = []
    for n in ("Source.left", "Source.right"):
        ty, b = roots[n]
        ret.append(t.add(n, r.term(ty), r.term(b))[1:])
    if ret[0][1] != ret[1][1] or ret[0][0] == ret[1][0]:
        raise ValueError("source choices collapsed")
    leaf = lambda t: t[1][1][1]
    if [leaf(obj) for obj, _ in ret] != [("var", "1"), ("var", "0")]:
        raise ValueError("moved the selected premise")
    # Preserve the exported claim but return the carrier in place of its inhabitant.
    ty, b = roots["Source.left"]
    orig = r.term(b)

    def mutate(x):
        if isinstance(x, tuple) and x[0] == "fn":
            return ("fn", x[1], mutate(x[2]))
        return "x0"

    try:
        t.add("changed", r.term(ty), mutate(orig))
    except Missing as e:
        if e.capability != "typed-conversion":
            raise
    else:
        raise ValueError("checker accepted a changed source operand")
    print(
        "Both receivers distinguished the two inputs. A changed body for the same claim was refused by Transform."
    )


def check_local_evidence(work):
    from lesson import native, has_outcome_atom
    import sys

    marker = ("verified", "test")
    for inputs, expected in [([("wrapper", marker)], False), ([marker], True)]:
        facts, _ = native(inputs, work)
        selected, _ = native(inputs, work, select=marker)
        assert (marker in facts) == (marker in selected) == expected
    # A quoted match and a nested match straddle the selection buffer.
    receipt = work / "receipt.txt"
    quoted = '"\\" (verified test) )"'
    prefix = "(outcome " + quoted + " (nested (verified test)) "
    prefix += " " * ((1 << 20) - len(prefix) - 3)
    cmd = [
        sys.executable,
        "-c",
        "import sys; sys.stdout.buffer.write(open(sys.argv[1],'rb').read())",
        receipt,
    ]
    for payload, expected in [
        ("(verified test)", True),
        ("(nested (verified test))", False),
    ]:
        receipt.write_text(prefix + payload + ")\n(explored 1 (finished true))\n")
        assert has_outcome_atom(cmd, work, marker) == expected

    receipt.write_text(
        "(outcome markers (nested marker) other)\n(explored 1 (finished true))\n"
    )
    assert not has_outcome_atom(cmd, work, "marker")
    assert not has_outcome_atom(cmd, work, "outcome")
    assert has_outcome_atom(cmd, work, "other")
    t = Transfer(["rocq", "agda"], work)
    t.lean_source()
    typ = ("forall", (("a", "N"), ("b", "B")), "N")
    val = (
        "fn",
        (("a", "N"),),
        ("let-value", "outer", "N", "a", ("fn", (("b", "B"),), "outer")),
    )
    t.add("local-under-another-binder", typ, val)

    def rejected(name, typ, body):
        try:
            t.add(name, typ, body)
        except Missing as error:
            if error.capability != "typed-conversion":
                raise
            return
        raise ValueError(f"{name} unexpectedly accepted")

    rejected("ill-typed-unused-local", "N", ("let-value", "unused", "N", "no", "zero"))
    rejected(
        "wrong-refl-endpoint",
        ("eq", "N", "zero", ("succ", "zero")),
        ("refl", "N", "zero"),
    )
    rejected(
        "changed-lambda",
        (
            "eq",
            ("->", "N", "N"),
            ("fn", (("x", "N"),), "x"),
            ("fn", (("x", "N"),), "zero"),
        ),
        ("refl", ("->", "N", "N"), ("fn", (("x", "N"),), "x")),
    )

    # A local receipt cannot be used in a sibling scope, even with the same bound type.
    def sibling(facts):
        return [
            ("cite-local", f[1], f[2], "sibling", f[4]) if f[0] == "cite-local" else f
            for f in facts
        ]

    try:
        t.m.checker.run("scope-control", typ, val, work, alter=sibling)
    except ValueError as exc:
        if "native typing obligation open" not in str(exc):
            raise
    else:
        raise ValueError("the scope witness was ignored")
    print(
        "Terminal outcome selection, nested local definitions, scope isolation and changed equality endpoints passed."
    )


def quotient_control(work):
    t = Transfer(["agda"], work, cubical=True)
    rel = ("fn", (("x", "N"), ("y", "N")), ("eq", "N", "x", "y"))
    carrier = ("quotient", "N", rel)
    goal = ("lessN", "zero", ("succ", "zero"))
    motive = ("fn", (("q", carrier),), goal)
    law = ("fn", (("q", carrier),), ("lessIsProp", "zero", ("succ", "zero")))
    case = ("fn", (("n", "N"),), ("zeroLess", "zero"))

    def induction(evidence):
        return (
            "fn",
            (("q", carrier),),
            ("quotientInd", "N", rel, motive, evidence, case, "q"),
        )

    statement = ("->", carrier, goal)
    t.add("quotient-induction", statement, induction(law))
    try:
        t.add(
            "changed-quotient-motive",
            statement,
            induction(("fn", (("q", carrier),), ("lessIsProp", "zero", "zero"))),
        )
    except Missing as error:
        if error.capability != "typed-conversion":
            raise
    else:
        raise ValueError("quotient induction accepted evidence for a different motive")
    print(
        "Cubical Agda checked quotient induction. Transform refused a witness for another fiber."
    )


def matcher_control(work):
    from common import COURSE, lean_export
    from vector_matchers import certified_matchers

    chapter = "Lean/06_sigma_dependent.lean"
    nodes, _, helpers, families, _ = lean_export(chapter, ["Vec.head"], work)
    name = "ICL06.Vec.head.match_1"
    opaque = "ICL06.Vec.head.match_opaque"
    copied = work / "VectorControl.lean"
    # Both terms typecheck at the same dependent telescope. Only the original
    # computes at an arbitrary constructor with an arbitrary branch.
    copied.write_text(
        (COURSE / chapter).read_text()
        + """
opaque ICL06.Vec.head.match_opaque.{u} (A : Type) (n : Nat)
    (P : ICL06.Vec A (n+1) → Sort u) (v : ICL06.Vec A (n+1))
    (arm : ∀ a xs, P (@ICL06.Vec.cons A n a xs)) : P v :=
  @ICL06.Vec.head.match_1.{u} A n P v arm
"""
    )
    run(["lean", copied], LEAN_ROOT)
    views = certified_matchers(
        copied, nodes, {name: helpers[name], opaque: helpers[name]}, families, work
    )
    if views != {name: "nonemptyVector"}:
        raise ValueError(
            f"source constructor equations accepted the wrong matcher: {views}"
        )
    print(
        "Lean checked both matcher types. Only the reducing matcher received the vector interpretation."
    )


def induction_control(work):
    from rocq_terms import build_plugin, export, RocqTerms

    name = "even_plus"
    source = "Coq/ICL07_inductive_predicates.v"
    nodes, entries, families, levels, helpers = export(
        source, [name], work, build_plugin(work)
    )
    t = Transfer(["lean"], work)
    reader = RocqTerms(nodes, t, families, helpers)
    reader.begin("CourseOriginal." + name, levels[name])
    ty, proof = (reader.term(k) for k in entries[name])
    t.add(name, ty, proof)

    changed = 0

    def original_premise(term, scope):
        nonlocal changed
        if not isinstance(term, tuple):
            return term
        if term[0] == "fn":
            _, binders, body = term
            return (
                "fn",
                binders,
                original_premise(body, (*scope, *(x for x, _ in binders))),
            )
        if term[0] == "ctor_evSS" and term[-1] == scope[-1]:
            changed += 1
            return (*term[:-1], scope[-2])
        return tuple(original_premise(x, scope) for x in term)

    mutant = original_premise(proof, ())
    if changed != 1:
        raise ValueError(
            "could not locate the source constructor's induction hypothesis"
        )
    try:
        t.add("wrong-index", ty, mutant)
    except Missing as error:
        if error.capability != "typed-conversion":
            raise
    else:
        raise ValueError("an untransported constructor premise was accepted as the IH")
    print(
        "Rocq induction checked in Lean. Transform refused even n in place of even (n + m)."
    )


if __name__ == "__main__":
    with TemporaryDirectory() as d:
        check(Path(d))
        check_local_evidence(Path(d))
        quotient_control(Path(d))
        matcher_control(Path(d))
        induction_control(Path(d))
        from compression_controls import check as compression_check

        compression_check(Path(d))
        from constructive_controls import check as constructive_check

        constructive_check(Path(d))
        from qualification_controls import check as qualification_check

        qualification_check(Path(d))
